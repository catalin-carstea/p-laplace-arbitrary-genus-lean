import SurfaceDirichletLinearizedKernel
import SurfaceVolumeForcing

noncomputable section

set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Filter Set MeasureTheory Matrix TauCeti
open scoped NNReal ENNReal Manifold ContDiff Matrix BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
local notation "J" => SurfaceJets α c
local notation "D" => SurfaceDirichletJets α c

/-- When a Dirichlet jet solves the linearized equation with a Hölder right
hand side, its Sobolev section solves the same forced weak equation with
the reference-volume normalization. -/
theorem exists_surfaceLinearizedJet_weak_forcing
    (coeff : SurfaceResidualCoefficients c α reference g σ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D →L[ℝ] SurfaceHolder c α)
    (hL : ∀ v i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      (L v).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
          (surfaceDirichletJetsToSurfaceJets c v) hnc) i x)
    (z : D) :
    let C := SurfaceConductivityDensity.linearized hc horient hp g σ hσ hσpos
      (surfaceJetNoncriticalCovectors c hc horient z₀ hnc)
    ∃ u : U, T u = 0 ∧
      (∀ i, (W1p.value (u.val i) : ChartPlane → ℝ) =ᵐ[(a).chartMeasure i]
        surfaceJetChartValue c z i) ∧
      ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ (L z) i x *
          W1p.value (w.val i) x ∂(a).chartMeasure i) := by
  intro C
  let v := surfaceJetCovector c (surfaceDirichletJetsToSurfaceJets c z)
  let Jlin := surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
    (surfaceDirichletJetsToSurfaceJets c z) hnc
  let R (i : ι) (x : ChartPlane) := Real.sqrt (reference.coeff i x).det *
    domainRead (c i).coordinateClosure ((L z).val i) x
  have hR (i : ι) : ContinuousOn (R i) (c i).domain := by
    have hr : ContinuousOn (fun x => Real.sqrt (reference.coeff i x).det) (c i).coordinateClosure :=
      continuousOn_iff_continuous_domRestrict.mpr
        (Real.continuous_sqrt.comp ((reference.continuousOn i).domRestrict.matrix_det))
    have hu := continuousOn_domainRead (c i).coordinateClosure ((L z).val i).toBoundedContinuousFunction
    exact (hr.mul hu).mono ((c i).domain_subset_coordinateClosure (hc i))
  obtain ⟨u, htu, hvu, hgu⟩ := exists_surfaceZeroTraceSobolev_of_dirichletJet c hc horient
    oneLT twoFinite hcover z
  have hgrad (i : ι) : ∀ᵐ q ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.val i) q) = v i q := by
    filter_upwards [hgu i] with q hq
    exact hq.trans (surfaceJetCovector_dirichletIncl c z i q).symm
  have hd i : DifferentiableOn ℝ (Jlin i) (c i).domain :=
    surfaceJetLinearizedChartFlux_differentiableOn c hc horient coeff p z₀
      (surfaceDirichletJetsToSurfaceJets c z) hnc i
  have hdiv i q (hq : q ∈ (c i).domain) : coordinateDivergence (Jlin i) q = R i q := by
    let x : (c i).coordinateClosure := ⟨q, (c i).domain_subset_coordinateClosure (hc i) hq⟩
    have hn : (L z).val i x = normalizedChartResidual c reference Jlin i q := hL z i x hq
    have hpos := Real.sqrt_pos.2 (reference.posDef i q x.2).det_pos
    unfold normalizedChartResidual at hn
    have h := (div_eq_iff hpos.ne').mp hn.symm
    unfold R
    rw [domainRead_of_mem _ _ x.2, ← mul_comm]
    exact h
  obtain ⟨Q, hQ⟩ := exists_surfaceVolumeForcingL hc horient reference ρ (L z)
  have hQR (w : U) : Q w = ∑ i, ∫ x,
      ρ i ((c i).coordinates.symm x) * R i x * W1p.value (w.val i) x ∂(a).chartMeasure i := by
    rw [hQ]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [chartReferenceForcing, R, mul_assoc]
  refine ⟨u, htu, hvu, fun w hw => ?_⟩
  have hweak := surfaceDensityWeak_forcing_of_coordinateDivergence c hc horient
    C reference ρ hρ hcover u v hgrad hd R hR hdiv Q hQR w hw
  rw [hQ] at hweak
  exact hweak

#print axioms exists_surfaceLinearizedJet_weak_forcing

end PLaplaceGenus.DirichletHolder
