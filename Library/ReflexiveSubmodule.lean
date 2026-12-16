import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

open NormedSpace Set
open scoped NNReal

namespace PLaplaceGenus

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Bidual surjectivity is invariant under continuous linear equivalence. -/
theorem surjective_inclusionInDoubleDual_of_equiv (e : V ≃L[𝕜] W)
    (href : Function.Surjective (inclusionInDoubleDual 𝕜 V)) :
    Function.Surjective (inclusionInDoubleDual 𝕜 W) := by
  intro L
  let R : StrongDual 𝕜 V →L[𝕜] StrongDual 𝕜 W :=
    (ContinuousLinearMap.compL 𝕜 W V 𝕜).flip e.symm.toContinuousLinearMap
  obtain ⟨x, hx⟩ := href (L.comp R)
  refine ⟨e x, ?_⟩
  ext f
  have hRf : R (f.comp e.toContinuousLinearMap) = f := by
    ext y
    change f (e (e.symm y)) = f y
    rw [e.apply_symm_apply]
  have h := DFunLike.congr_fun hx (f.comp e.toContinuousLinearMap)
  exact h.trans (congrArg L hRf)

/-- A closed submodule of a reflexive normed space is reflexive. -/
theorem surjective_inclusionInDoubleDual_submodule (S : Submodule 𝕜 V)
    (hS : IsClosed (S : Set V)) (href : Function.Surjective (inclusionInDoubleDual 𝕜 V)) :
    Function.Surjective (inclusionInDoubleDual 𝕜 S) := by
  intro L
  let R : StrongDual 𝕜 V →L[𝕜] StrongDual 𝕜 S :=
    (ContinuousLinearMap.compL 𝕜 S V 𝕜).flip S.subtypeL
  obtain ⟨x, hx⟩ := href (L.comp R)
  have hxS : x ∈ S := by
    by_contra hnot
    let : IsClosed (S : Set V) := hS
    let q : V →L[𝕜] V ⧸ S := S.mkQL
    have hq : q x ≠ 0 := fun h => hnot ((Submodule.Quotient.mk_eq_zero S).mp h)
    obtain ⟨g, _, hg⟩ := exists_dual_vector 𝕜 (q x) (norm_ne_zero_iff.mpr hq)
    let f : StrongDual 𝕜 V := g.comp q
    have hf : R f = 0 := by
      ext y
      change g (q y) = 0
      rw [show q (y : V) = 0 from (Submodule.Quotient.mk_eq_zero S).mpr y.property, map_zero]
    have h := DFunLike.congr_fun hx f
    change g (q x) = L (R f) at h
    rw [hg, hf, map_zero] at h
    exact (norm_ne_zero_iff.mpr hq) (by exact_mod_cast h)
  refine ⟨⟨x, hxS⟩, ?_⟩
  ext f
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq S f
  have hRg : R g = f := by
    ext y
    exact hg y
  have h := DFunLike.congr_fun hx g
  change g x = L (R g) at h
  rw [hRg] at h
  exact (hg ⟨x, hxS⟩).symm.trans h

/-- A complete space with an antilipschitz continuous linear map into a
reflexive normed space is reflexive. -/
theorem surjective_inclusionInDoubleDual_of_antilipschitz [CompleteSpace W]
    (A : W →L[𝕜] V) {C : ℝ≥0} (hA : AntilipschitzWith C A)
    (href : Function.Surjective (inclusionInDoubleDual 𝕜 V)) :
    Function.Surjective (inclusionInDoubleDual 𝕜 W) := by
  have hclosed : IsClosed (range A) := hA.isClosed_range A.uniformContinuous
  have hrefRange := surjective_inclusionInDoubleDual_submodule A.range hclosed href
  let e := LinearEquiv.ofInjective A.toLinearMap hA.injective
  let e' : W ≃L[𝕜] A.range := e.toContinuousLinearEquivOfBounds ‖A‖ C
    (fun x => A.le_opNorm x) (fun y => by
      have h := A.bound_of_antilipschitz hA (e.symm y)
      have hy : A (e.symm y) = (y : V) := congrArg Subtype.val (e.apply_symm_apply y)
      change ‖e.symm y‖ ≤ (C : ℝ) * ‖(y : V)‖
      rwa [hy] at h)
  exact surjective_inclusionInDoubleDual_of_equiv e'.symm hrefRange

/-- A Poincaré estimate converts reflexivity of the gradient target to
reflexivity of the complete variation space. -/
theorem surjective_inclusionInDoubleDual_of_norm_bound [CompleteSpace W]
    (A : W →L[𝕜] V) {C : ℝ≥0} (hA : ∀ w, ‖w‖ ≤ (C : ℝ) * ‖A w‖)
    (href : Function.Surjective (inclusionInDoubleDual 𝕜 V)) :
    Function.Surjective (inclusionInDoubleDual 𝕜 W) :=
  surjective_inclusionInDoubleDual_of_antilipschitz A (A.antilipschitz_of_bound hA) href

end PLaplaceGenus

#print axioms PLaplaceGenus.surjective_inclusionInDoubleDual_of_equiv
#print axioms PLaplaceGenus.surjective_inclusionInDoubleDual_submodule
#print axioms PLaplaceGenus.surjective_inclusionInDoubleDual_of_antilipschitz
#print axioms PLaplaceGenus.surjective_inclusionInDoubleDual_of_norm_bound
