import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

open Filter Function Set Topology
open scoped ENNReal BigOperators

namespace PLaplaceGenus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A derivative computed in the ambient space lands in the closed submodule
when the original function takes its values there near the base point. -/
theorem hasFDerivAt_mem_closedSubmodule
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F)) {f : E → F} {x : E} {D : E →L[ℝ] F}
    (hf : HasFDerivAt f D x) (hmem : ∀ᶠ y in 𝓝 x, f y ∈ S) (v : E) : D v ∈ S := by
  let : IsClosed (S : Set F) := hS
  have hzero : (S.mkQL ∘ f) =ᶠ[𝓝 x] (fun _ => (0 : F ⧸ S)) :=
    hmem.mono fun y hy => (Submodule.Quotient.mk_eq_zero S).2 hy
  have hcomp : HasFDerivAt (S.mkQL ∘ f) (S.mkQL.comp D) x :=
    S.mkQL.hasFDerivAt.comp x hf
  have h0 := (hasFDerivAt_const (𝕜 := ℝ) (0 : F ⧸ S) x).congr_of_eventuallyEq hzero
  exact (Submodule.Quotient.mk_eq_zero S).1
    (DFunLike.congr_fun (hcomp.unique h0) v)

/-- Taking values in a closed submodule preserves the ambient derivative. -/
theorem hasFDerivAt_closedSubmodule_subtype
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F)) {f : E → S} {x : E} {D : E →L[ℝ] F}
    (hf : HasFDerivAt (fun y => (f y : F)) D x) :
    let hD := hasFDerivAt_mem_closedSubmodule S hS hf (Eventually.of_forall fun y => (f y).2)
    HasFDerivAt f (D.codRestrict S hD) x := by
  intro hD
  have hcont : ContinuousAt f x :=
    S.isEmbedding_subtypeL.tendsto_nhds_iff.2 hf.continuousAt
  have hDcomp : S.subtypeL.comp (D.codRestrict S hD) = D := rfl
  apply HasFDerivAt.of_comp_of_isEmbedding hcont S.subtypeL.hasFDerivAt
    S.isEmbedding_subtypeL
  · rwa [hDcomp]
  · rfl

/-- A locally range-valued analytic map is analytic in the closed submodule norm.
The normalized iterated derivatives provide its power series in the submodule. -/
theorem analyticAt_closedSubmodule_subtype [CompleteSpace F]
    (S : Submodule ℝ F) (hS : IsClosed (S : Set F)) {f : E → S} {x : E}
    (hf : AnalyticAt ℝ (fun y => (f y : F)) x) :
    AnalyticAt ℝ f x := by
  classical
  let : IsClosed (S : Set F) := hS
  let g : E → F := fun y => f y
  obtain ⟨p, r, hp⟩ := hf
  have hg : AnalyticAt ℝ g x := ⟨p, r, hp⟩
  let A (n : ℕ) := iteratedFDeriv ℝ n g x
  have hA (n : ℕ) (v : Fin n → E) : A n v ∈ S := by
    have hz : S.mkQL ∘ g = (0 : E → F ⧸ S) :=
      funext fun y => (Submodule.Quotient.mk_eq_zero S).2 (f y).2
    have h := S.mkQL.iteratedFDeriv_comp_left (hg.contDiffAt (n := ⊤))
      (i := n) (by simp)
    rw [hz, iteratedFDeriv_zero] at h
    exact (Submodule.Quotient.mk_eq_zero S).1
      (congrArg (fun L : E [×n]→L[ℝ] (F ⧸ S) => L v) h.symm)
  let q : FormalMultilinearSeries ℝ E S :=
    fun n => (n.factorial : ℝ)⁻¹ • (A n).codRestrict S (hA n)
  have hnorm (n : ℕ) : ‖q n‖ ≤ ‖p n‖ := by
    apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
    intro v
    have hpos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hsum : ‖A n v‖ ≤ (n.factorial : ℝ) * (‖p n‖ * ∏ i, ‖v i‖) := by
      rw [show A n v = ∑ σ : Equiv.Perm (Fin n), p n (fun i => v (σ i)) from
        hp.iteratedFDeriv_eq_sum_of_completeSpace v]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : Equiv.Perm (Fin n), ‖p n‖ * ∏ i, ‖v i‖ := by
          apply Finset.sum_le_sum
          intro σ _
          have h := (p n).le_opNorm (fun i => v (σ i))
          rw [Equiv.prod_comp σ (fun i => ‖v i‖)] at h
          exact h
        _ = _ := by simp [Fintype.card_perm, nsmul_eq_mul]
    change ‖(n.factorial : ℝ)⁻¹ • (A n v)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hpos.le)).trans_eq <| by
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  refine ⟨q, r, ⟨hp.r_le.trans (FormalMultilinearSeries.radius_le_of_le hnorm), hp.r_pos, ?_⟩⟩
  intro y hy
  have hs := hp.hasSum_iteratedFDeriv hy
  apply (S.isEmbedding_subtypeL.tendsto_nhds_iff).2
  change Tendsto (fun s : Finset ℕ => ((∑ n ∈ s, q n (fun _ => y) : S) : F))
    atTop (𝓝 (g (x + y)))
  simpa only [HasSum, SummationFilter.unconditional_filter, Submodule.coe_sum, q, smul_apply, A,
    ContinuousMultilinearMap.codRestrict_apply_coe, Submodule.coe_smul] using hs

end PLaplaceGenus

#print axioms PLaplaceGenus.hasFDerivAt_mem_closedSubmodule
#print axioms PLaplaceGenus.hasFDerivAt_closedSubmodule_subtype
#print axioms PLaplaceGenus.analyticAt_closedSubmodule_subtype
