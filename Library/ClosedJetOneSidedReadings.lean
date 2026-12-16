import ConvexBoundaryJets
import ClosedHolderJets
import TauCeti.Topology.MetricSpace.Holder

noncomputable section

set_option maxHeartbeats 2100000

open Set TauCeti
open scoped ContDiff NNReal

namespace PLaplaceGenus.DirichletHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A closed jet from an interior equation provides the corresponding
one-sided derivatives, including the Hölder Hessian, on the full core. -/
theorem dirichletGraph_contDiffOn_two_and_holderWithin
    {S K : Set E} (hS : Convex ℝ S) (hK : K = closure S) (hU : UniqueDiffOn ℝ K)
    {α : ℝ≥0} {B : Set K}
    (j : dirichletGraph (F := ℝ) α K S B) :
    let f := domainRead K j.val.1
    ContDiffOn ℝ 2 f K ∧
      ∃ C : ℝ≥0, HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ f K) K) K := by
  intro f
  let D := domainRead K j.val.2.1
  let H := domainRead K j.val.2.2.toBoundedContinuousFunction
  have hfC : ContinuousOn f K := continuousOn_domainRead _ _
  have hDC : ContinuousOn D K := continuousOn_domainRead _ _
  have hHC : ContinuousOn H K := continuousOn_domainRead _ _
  have hdf : ∀ x ∈ K, HasFDerivWithinAt f (D x) K x := by
    rw [hK] at hfC hDC ⊢
    exact fun x hx => hasFDerivWithinAt_closure_of_convex hS hfC hDC j.property.1 hx
  have hdD : ∀ x ∈ K, HasFDerivWithinAt D (H x) K x := by
    rw [hK] at hDC hHC ⊢
    exact fun x hx => hasFDerivWithinAt_closure_of_convex hS hDC hHC j.property.2.1 hx
  have hD : ContDiffOn ℝ 1 D K := by
    have h := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (n := 0) (f := D) hU).mpr ⟨by simp, H, contDiffOn_zero.mpr hHC, hdD⟩
    simpa using h
  have hF : ContDiffOn ℝ 2 f K := by
    have h := (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn
      (n := 1) (f := f) hU).mpr ⟨by simp, D, hD, hdf⟩
    norm_num at h
    exact h
  refine ⟨hF, ‖j.val.2.2‖₊, ?_⟩
  have hD' : EqOn (fderivWithin ℝ f K) D K := fun x hx => (hdf x hx).fderivWithin (hU x hx)
  have hH' : EqOn (fderivWithin ℝ (fderivWithin ℝ f K) K) H K := by
    intro x hx
    rw [fderivWithin_congr hD' (hD' hx)]
    exact (hdD x hx).fderivWithin (hU x hx)
  intro x hx y hy
  rw [hH' hx, hH' hy]
  change edist (domainRead K j.val.2.2.toBoundedContinuousFunction x)
    (domainRead K j.val.2.2.toBoundedContinuousFunction y) ≤ _
  rw [domainRead_of_mem _ _ hx, domainRead_of_mem _ _ hy]
  exact j.val.2.2.holderWith_nnnorm ⟨x, hx⟩ ⟨y, hy⟩

#print axioms dirichletGraph_contDiffOn_two_and_holderWithin

end PLaplaceGenus.DirichletHolder
