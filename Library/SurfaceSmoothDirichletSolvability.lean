import SurfaceInteriorHolderPatch
import SurfaceBoundaryHolderPatch
import SurfacePoissonChartSmooth
import SurfacePoissonSmoothReadings
import SurfaceHolderPoisson
import SurfaceLinearizedSmoothReadings
import SurfaceLinearizedCoercive
import SurfaceLinearizedSurjectivityCriterion

noncomputable section

set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Function MeasureTheory Set TauCeti
open scoped NNReal ENNReal ContDiff Manifold Topology BigOperators

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "a" => toSobolevChartFamily c hc horient
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite
local notation "D" => SurfaceDirichletJets α c
local notation "E" => ChartPlane

/-- Smooth readings of the principal coefficient and forcing give a
homogeneous Dirichlet jet representing the global weak solution. -/
theorem exists_surfaceDirichletJet_of_smoothDensityPoisson
    [CompactSpace M] (hα : 0 < α) (hα₁ : α < 1)
    (reference : SurfaceMetricInCharts c) (C : SurfaceConductivityDensity c)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : SurfaceHolder c α) (u : U) (htrace : T u = 0)
    (hu : ∀ w : (T).ker,
      surfaceDensityFlux hc horient C ρ u.val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i))
    (hC : ∀ i j k, ContDiffOn ℝ ∞ (fun q => C.coeff i q j k) (c i).coordinateClosure)
    (hF : ∀ i, ContDiffOn ℝ ∞ (fun y => -(Real.sqrt (reference.coeff i y).det *
      domainRead (c i).coordinateClosure (F.val i) y)) (c i).coordinateClosure) :
    ∃ z : D, ∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i]
      surfaceJetChartValue c z i := by
  have hpatch (x : M) : Nonempty (SurfaceLocalHolderPatch (α := α) c hc horient u x) := by
    have hxCover : x ∈ ⋃ i, (c i).innerSource := by rw [hcover]; exact mem_univ x
    obtain ⟨i, hx⟩ := mem_iUnion.mp hxCover
    by_cases hxI : x ∈ (𝓡∂ 2).interior M
    · have hDom := (c i).domain_subset_coordinateClosure (hc i)
      obtain ⟨v, hv, hval⟩ := surfaceDensityPoisson_chart_exists_smooth hc horient
        reference C hcover ρ hρ F u hu i (fun j k => (hC i j k).mono hDom) ((hF i).mono hDom)
      exact nonempty_surfaceLocalHolderPatch_of_smoothInterior c hc horient hα₁.le u i x
        ((c i).innerSource_subset_source hx) hxI hv hval
    · have hxB : x ∈ (𝓡∂ 2).boundary M := by
        exact not_not.mp (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).not.mp hxI)
      exact nonempty_surfaceLocalHolderPatch_of_flatBoundary hc horient hα hα₁
        reference C hcover ρ hρ F u hu htrace i x hx hxB
        (fun j k => (hC i j k).of_le (by simp)) ((hF i).of_le (by simp))
  exact exists_surfaceDirichletJet_of_localHolderPatches c hc horient hα₁.le hcover u htrace
    (fun x => Classical.choice (hpatch x))

local instance : NormedAddCommGroup D :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})
local instance : NormedSpace ℝ D :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

/-- On a compact connected bordered surface, the actual noncritical
linearized Dirichlet operator of a smooth background is onto the
compatible Hölder forcing space. -/
theorem surfaceLinearizedDirichlet_surjective_of_smoothBackground
    [CompactSpace M] [PreconnectedSpace M]
    {reference g : SurfaceMetricInCharts c} {σ v : M → ℝ}
    (coeff : SurfaceResidualCoefficients c α reference g σ)
    (hα : 0 < α) (hα₁ : α < 1) {p : ℝ} (hp : 1 < p)
    (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (z₀ : SurfaceJets α c)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v)
    (hV : ∀ i (x : (c i).coordinateClosure),
      surfaceJetChartValue c z₀ i x = v ((c i).coordinates.symm x))
    (hRef : ∀ i j k, ContDiffOn ℝ ∞ (fun q => reference.coeff i q j k) (c i).coordinateClosure)
    (hg : ∀ i j k, ContDiffOn ℝ ∞ (fun q => g.coeff i q j k) (c i).coordinateClosure)
    (L : D →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀
          (surfaceDirichletJetsToSurfaceJets c w) hnc) i x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) : Surjective L := by
  obtain ⟨K, hK, hbound⟩ := exists_surfaceLinearizedDirichlet_coercive c hc horient
    coeff hα hα₁ hp hσ.continuous hσpos z₀ hnc L hL hcover root hroot ρ hρ
  refine surfaceLinearized_surjective_of_smoothForcing c hc horient coeff hα hα₁.le
    p z₀ hnc L hL hcover ρ hρ (C := K.toNNReal) ?_ ?_
  · simpa only [Real.coe_toNNReal K hK.le] using hbound
  · intro Q f hf hRead
    let C := SurfaceConductivityDensity.linearized hc horient hp g σ hσ.continuous hσpos
      (surfaceJetNoncriticalCovectors c hc horient z₀ hnc)
    obtain ⟨u, hu, _⟩ := existsUnique_surfaceDensityPoisson_of_HolderForcing hc horient
      C reference hcover root hroot ρ hρ Q
    have hC : ∀ i j k, ContDiffOn ℝ ∞ (fun q => C.coeff i q j k) (c i).coordinateClosure :=
      contDiffOn_surfaceJetLinearizedDensity_core c hc horient hp g hσ hσpos z₀ hnc hv hV hg
    have hF := contDiffOn_surfacePoissonForcing_core c hc reference hRef Q hf hRead
    have htrace : T (u : U) = 0 := u.property
    obtain ⟨z, hz⟩ := exists_surfaceDirichletJet_of_smoothDensityPoisson c hc horient hα hα₁
      reference C hcover ρ hρ Q (u : U) htrace hu hC hF
    exact ⟨z, surfaceLinearized_apply_eq_of_weak_dirichletJet c hc horient coeff
      hσ.continuous hσpos hcover ρ hρ hp z₀ hnc L hL Q (u : U) hu z hz⟩

#print axioms exists_surfaceDirichletJet_of_smoothDensityPoisson
#print axioms surfaceLinearizedDirichlet_surjective_of_smoothBackground

end PLaplaceGenus.DirichletHolder
