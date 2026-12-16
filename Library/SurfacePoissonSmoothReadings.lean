import SmoothConductivityReadings
import SurfaceHolderRange
import SurfaceJetsFromSmooth

noncomputable section

set_option maxHeartbeats 1900000

open Filter Function Set Matrix TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

include hc in
/-- A smoothly represented forcing retains its regularity on a closed
chart core after inserting the exact reference volume density. -/
theorem contDiffOn_surfacePoissonForcing_core
    (reference : SurfaceMetricInCharts c)
    (hRef : ∀ i j k, ContDiffOn ℝ ∞ (fun x => reference.coeff i x j k) (c i).coordinateClosure)
    (F : SurfaceHolder c α) {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hRead : ∀ i (x : (c i).coordinateClosure), F.val i x = f ((c i).coordinates.symm x))
    (i : ι) :
    ContDiffOn ℝ ∞ (fun x => -(Real.sqrt (reference.coeff i x).det *
      domainRead (c i).coordinateClosure (F.val i) x)) (c i).coordinateClosure := by
  have hR := (contDiffOn_det_two (hRef i)).sqrt
    (fun x hx => (reference.posDef i x hx).det_pos.ne')
  have hF : ContDiffOn ℝ ∞ (fun x => domainRead (c i).coordinateClosure (F.val i) x)
      (c i).coordinateClosure := by
    refine (contDiffOn_coordinateClosure_infty_of_contMDiff c hc hf i).congr ?_
    intro x hx
    rw [domainRead_of_mem _ _ hx]
    exact hRead i ⟨x, hx⟩
  exact (hR.mul hF).neg

#print axioms contDiffOn_surfacePoissonForcing_core

end PLaplaceGenus.DirichletHolder
