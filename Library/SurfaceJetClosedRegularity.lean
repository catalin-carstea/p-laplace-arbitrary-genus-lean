import ClosedJetOneSidedReadings
import SurfaceJetReadings

noncomputable section

set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped ContDiff Manifold NNReal

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

include hc in
/-- The value represented by a compatible jet is C² with Hölder second
derivative on every closed chart core. -/
theorem surfaceJetValue_contDiffOn_two_and_holderWithin
    (z : SurfaceJets α c) {f : M → ℝ}
    (hRead : ∀ i (x : (c i).coordinateClosure),
      f ((c i).coordinates.symm x) = surfaceJetChartValue c z i x) (i : ι) :
    let K := (c i).coordinateClosure
    let g := f ∘ (c i).coordinates.symm
    ContDiffOn ℝ 2 g K ∧
      ∃ C : ℝ≥0, HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ g K) K) K := by
  intro K g
  have hK : K = closure ((c i).domain : Set ChartPlane) :=
    (c i).coordinateClosure_eq_closure_domain (hc i)
  have hKi : interior K = (c i).domain := (c i).interior_coordinateClosure_eq_domain (hc i)
  have hKu : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex (hK ▸ (c i).convex_domain.closure) (hKi ▸ (c i).domain_nonempty)
  let w := surfaceJetChartValue c z i
  have hreg : ContDiffOn ℝ 2 w K ∧
      ∃ C : ℝ≥0, HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ w K) K) K := by
    have hcv : Convex ℝ (interior K) := hKi ▸ (c i).convex_domain
    have hcl : K = closure (interior K) := by rw [hKi]; exact hK
    exact dirichletGraph_contDiffOn_two_and_holderWithin hcv hcl hKu (z.val i)
  have hEq : EqOn g w K := fun x hx => hRead i ⟨x, hx⟩
  obtain ⟨C, hC⟩ := hreg.2
  have h₁ : EqOn (fderivWithin ℝ g K) (fderivWithin ℝ w K) K :=
    fun x hx => fderivWithin_congr hEq (hEq hx)
  have h₂ : EqOn (fderivWithin ℝ (fderivWithin ℝ g K) K)
      (fderivWithin ℝ (fderivWithin ℝ w K) K) K :=
    fun x hx => fderivWithin_congr h₁ (h₁ hx)
  refine ⟨hreg.1.congr hEq, C, ?_⟩
  intro x hx y hy
  rw [h₂ hx, h₂ hy]
  exact hC x hx y hy

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceJetValue_contDiffOn_two_and_holderWithin
