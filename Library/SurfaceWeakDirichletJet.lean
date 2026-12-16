import SurfaceContinuousSobolevRepresentative
import SurfacePoissonForcingUniqueness
import SurfaceLinearizedJetForcing

noncomputable section

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction NNReal ENNReal ContDiff Manifold BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) (a) twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
local notation "D" => SurfaceDirichletJets α c
local notation "J" => SurfaceJets α c
local notation "E" => ChartPlane

/-- Chartwise closed jets of a zero-trace weak solution assemble into the
compatible Dirichlet jet, including the exact pointwise boundary zeros. -/
theorem exists_surfaceDirichletJet_of_weak_chartJets
    (hcover : (⋃ i, (c i).innerSource) = univ) (u : U) (hT : T u = 0)
    (j : ∀ i, dirichletGraph (F := ℝ) α (c i).coordinateClosure
      (interior (c i).coordinateClosure) ∅)
    (hj : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i]
      domainRead (c i).coordinateClosure (j i).val.1) :
    ∃ w : D, ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i]
      surfaceJetChartValue c w i := by
  obtain ⟨f, hf, hRead, hu⟩ := exists_continuous_surface_of_chartRepresentatives c hc horient twoFinite
    hcover u (fun i => (j i).val.1) hj
  have hb := surface_eq_zero_at_boundary_of_zeroTrace c hc horient twoFinite oneLT hcover u hT hf hu
  let w₀ (i : ι) :
      dirichletGraph (F := ℝ) α (c i).coordinateClosure (interior (c i).coordinateClosure)
        {x | (c i).coordinates.symm x ∉ (𝓡∂ 2).interior M} :=
    ⟨(j i).val, (j i).property.1, (j i).property.2.1,
      fun x hx => (hRead i x).symm.trans (hb _ hx)⟩
  have hw : w₀ ∈ SurfaceDirichletJets α c := by
    apply mem_compatibleChartJets_iff.mpr
    intro i k x y hxy
    exact (hRead i x).symm.trans ((congrArg f hxy).trans (hRead k y))
  exact ⟨⟨w₀, hw⟩, hj⟩

variable [CompactSpace M]

/-- A compatible Dirichlet jet representing the weak linearized solution
solves the exact normalized equation in the Hölder atlas. -/
theorem surfaceLinearized_apply_eq_of_weak_dirichletJet
    {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
    (coeff : SurfaceResidualCoefficients c α reference g σ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
          (surfaceDirichletJetsToSurfaceJets c w) hnc) i x)
    (F : SurfaceHolder c α) (u : U)
    (hu : ∀ w : (T).ker,
      let C := SurfaceConductivityDensity.linearized hc horient hp g σ hσ hσpos
        (surfaceJetNoncriticalCovectors c hc horient z₀ hnc)
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (z : D)
    (hz : ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] surfaceJetChartValue c z i) :
    L z = F := by
  let C := SurfaceConductivityDensity.linearized hc horient hp g σ hσ hσpos
    (surfaceJetNoncriticalCovectors c hc horient z₀ hnc)
  obtain ⟨v, _, hv, hWeak⟩ := exists_surfaceLinearizedJet_weak_forcing c hc horient coeff hσ hσpos
    hcover ρ hρ hp z₀ hnc L hL z
  have huv : v = u := by
    apply Subtype.ext
    funext i
    exact W1p.ext_value (Lp.ext ((hv i).trans (hz i).symm))
  subst v
  apply surfaceDensityPoisson_forcing_unique hc horient reference C hcover ρ hρ (L z) F u
  intro Q hQ w
  rcases (mem_insert_iff.1 hQ) with h₁ | h₂
  · simpa only [h₁] using hWeak (w : U) w.property
  · have hF : Q = F := mem_singleton_iff.1 h₂
    simpa only [hF] using hu w

#print axioms exists_surfaceDirichletJet_of_weak_chartJets
#print axioms surfaceLinearized_apply_eq_of_weak_dirichletJet

end PLaplaceGenus.DirichletHolder
