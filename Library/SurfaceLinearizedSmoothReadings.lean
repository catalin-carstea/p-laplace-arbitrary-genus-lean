import SurfaceDirichletLinearizedKernel
import SurfaceJetsFromSmooth
import SmoothConductivityReadings

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

open Filter Function Set Matrix TauCeti
open scoped NNReal ContDiff Manifold Topology Matrix

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

omit [Fintype ι] in
include hc in
/-- The differential readings of a smooth voltage are smooth within the
closed chart core, including along its physical face. -/
theorem contDiffOn_surfaceJetCovector_core_of_smoothValue
    (z : SurfaceJets α c) {v : M → ℝ} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v)
    (hV : ∀ i (x : (c i).coordinateClosure),
      surfaceJetChartValue c z i x = v ((c i).coordinates.symm x))
    (i : ι) (j : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => surfaceJetCovector c z i x j) (c i).coordinateClosure := by
  let S := (c i).coordinateClosure
  let f : E → ℝ := v ∘ (c i).coordinates.symm
  have hS : S = closure ((c i).domain : Set E) := (c i).coordinateClosure_eq_closure_domain (hc i)
  have hSub : ((c i).domain : Set E) ⊆ S := (c i).domain_subset_coordinateClosure (hc i)
  have hcv : Convex ℝ S := hS ▸ (c i).convex_domain.closure
  have hSi : (interior S).Nonempty := by
    exact (c i).interior_coordinateClosure_eq_domain (hc i) ▸ (c i).domain_nonempty
  have hfd : ContDiffOn ℝ ∞ (fderivWithin ℝ f S) S :=
    (contDiffOn_coordinateClosure_infty_of_contMDiff c hc hv i).fderivWithin
      (uniqueDiffOn_convex hcv hSi) (by simp)
  let eval : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e j)
  have hSmooth := eval.contDiff.comp_contDiffOn hfd
  have hEq : EqOn (fun x => surfaceJetCovector c z i x j) (fun x => eval (fderivWithin ℝ f S x))
      (c i).domain := by
    intro x hx
    have hn := (c i).domain.isOpen.mem_nhds hx
    have he : surfaceJetChartValue c z i =ᶠ[𝓝 x] f := by
      filter_upwards [hn] with q hq
      exact hV i ⟨q, hSub hq⟩
    change surfaceJetFirst c z i x (e j) = fderivWithin ℝ f S x (e j)
    rw [surfaceJetFirst_eq_fderiv c hc z i hx, he.fderiv_eq,
      fderivWithin_of_mem_nhds (mem_of_superset hn hSub)]
  have hContinuous : ContinuousOn (fun x => surfaceJetCovector c z i x j) S :=
    eval.continuous.comp_continuousOn (continuousOn_domainRead _ _)
  exact hSmooth.congr (hEq.of_subset_closure hContinuous hSmooth.continuousOn hSub hS.le)

omit [Fintype ι] in
include hc horient in
/-- Smooth metric, weight and voltage readings give smooth entries of the
actual linearized conductivity on the full closed atlas cores. -/
theorem contDiffOn_surfaceJetLinearizedDensity_core
    {p : ℝ} (hp : 1 < p) (g : SurfaceMetricInCharts c) {σ : M → ℝ}
    (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (z : SurfaceJets α c) (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z i x ≠ 0)
    {v : M → ℝ} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v)
    (hV : ∀ i (x : (c i).coordinateClosure),
      surfaceJetChartValue c z i x = v ((c i).coordinates.symm x))
    (hg : ∀ i j k, ContDiffOn ℝ ∞ (fun x => g.coeff i x j k) (c i).coordinateClosure)
    (i : ι) (j k : Fin 2) :
    let C := SurfaceConductivityDensity.linearized hc horient hp g σ hσ.continuous hσpos
      (surfaceJetNoncriticalCovectors c hc horient z hnc)
    ContDiffOn ℝ ∞ (fun x => C.coeff i x j k) (c i).coordinateClosure := by
  intro C
  have hσi := contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσ i
  have hvi l := contDiffOn_surfaceJetCovector_core_of_smoothValue c hc z hv hV i l
  have hCi := contDiffOn_conductivity_entry p (hg i) hvi (g.posDef i)
    (fun x hx => hnc i ⟨x, hx⟩) j k
  exact hσi.mul hCi

#print axioms contDiffOn_surfaceJetLinearizedDensity_core

end PLaplaceGenus.DirichletHolder
