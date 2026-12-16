import CompactWithinHolderComposition

noncomputable section

set_option maxHeartbeats 2100000
set_option backward.isDefEq.respectTransparency false

open Function Metric Set TauCeti
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A local coordinate change transfers a one-sided Hölder Hessian to a
smaller open patch of the original compact chart core. -/
theorem exists_local_contDiffOn_two_holderWithin_of_change
    {K T V : Set E} (hK : IsCompact K) (hKc : Convex ℝ K) (hKi : (interior K).Nonempty)
    (hT : IsCompact T) (hTc : Convex ℝ T) (hTU : UniqueDiffOn ℝ T)
    (hV : IsOpen V) {x : E} (hx : x ∈ K) (hxV : x ∈ V)
    {φ : E → E} {f u : E → ℝ} (hφ : ContDiffOn ℝ 3 φ (K ∩ V)) (hf : ContDiffOn ℝ 2 f T)
    (hmap : MapsTo φ (K ∩ V) T) (hEq : EqOn u (f ∘ φ) (K ∩ V))
    {α C : ℝ≥0} (hα : α ≤ 1)
    (hC : HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ f T) T) T) :
    ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
      ContDiffOn ℝ 2 u (K ∩ W) ∧ ∃ A : ℝ≥0,
      HolderOnWith A α (fderivWithin ℝ (fderivWithin ℝ u (K ∩ W)) (K ∩ W)) (K ∩ W) := by
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hxV)
  let W := ball x r
  let S := K ∩ closedBall x r
  have hSc : Convex ℝ S := hKc.inter (convex_closedBall _ _)
  have hS : IsCompact S := hK.inter_right isClosed_closedBall
  have hKcl : closure (interior K) = K :=
    (hKc.closure_interior_eq_closure_of_nonempty_interior hKi).trans hK.isClosed.closure_eq
  have hxCl : x ∈ closure (interior K ∩ W) :=
    isOpen_ball.closure_inter ⟨hKcl.symm ▸ hx, mem_ball_self hr⟩
  have hSi : (interior S).Nonempty := by
    have hnCl : (closure (interior K ∩ W)).Nonempty := ⟨x, hxCl⟩
    have hne : (interior K ∩ W).Nonempty := hnCl.of_closure
    rw [show interior S = interior K ∩ W from by
      rw [show S = K ∩ closedBall x r from rfl, interior_inter, interior_closedBall _ hr.ne']]
    exact hne
  have hSU := uniqueDiffOn_convex hSc hSi
  have hSub : S ⊆ K ∩ V := fun _ hy => ⟨hy.1, hrV hy.2⟩
  have hSmall : K ∩ W ⊆ S := inter_subset_inter_right _ ball_subset_closedBall
  have hE : K ∩ W = S ∩ W := by
    ext y
    exact ⟨fun hy => ⟨hSmall hy, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
  obtain ⟨A, hA⟩ := exists_holderOnWith_secondWithin_comp_of_compact hS hT hSc hTc hSU hTU
    (hφ.mono hSub) hf (hmap.mono_left hSub) hα hC
  have hU : EqOn (fderivWithin ℝ u (K ∩ W)) (fderivWithin ℝ (f ∘ φ) S) (K ∩ W) := by
    intro y hy
    rw [fderivWithin_congr (hEq.mono (hSmall.trans hSub)) (hEq (hSmall.trans hSub hy)), hE,
      fderivWithin_inter (isOpen_ball.mem_nhds hy.2)]
  have hH : EqOn (fderivWithin ℝ (fderivWithin ℝ u (K ∩ W)) (K ∩ W))
      (fderivWithin ℝ (fderivWithin ℝ (f ∘ φ) S) S) (K ∩ W) := by
    intro y hy
    rw [fderivWithin_congr hU (hU hy)]
    nth_rw 1 [hE]
    exact fderivWithin_inter (isOpen_ball.mem_nhds hy.2)
  refine ⟨W, isOpen_ball, mem_ball_self hr, ?_, A, ?_⟩
  · exact (hf.comp ((hφ.mono (hSmall.trans hSub)).of_le (by norm_num))
      (hmap.mono_left (hSmall.trans hSub))).congr (hEq.mono (hSmall.trans hSub))
  · intro y hy z hz
    rw [hH hy, hH hz]
    exact hA y (hSmall hy) z (hSmall hz)

#print axioms exists_local_contDiffOn_two_holderWithin_of_change

end PLaplaceGenus
