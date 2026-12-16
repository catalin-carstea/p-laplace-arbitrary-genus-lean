# Adaptation of Tau Ceti 66dd4d8

The bundled files come from Tau Ceti commit `66dd4d8d998fcbed48790b21b52684eac07e215c`, which uses Lean v4.37.0-rc2 and Mathlib `a7bad5ae`. They were adapted to Lean v4.36.0-rc2 and Mathlib `2ddf59c8f14245864e6c0ed227a2dab76b9efea2`. No `sorry` or axiom was added. These notes cover the whole adaptation; a few of the modules they mention are not needed here and are not bundled.

Two further proofs were rewritten for kernel replay, with unchanged statements. `TauCeti.BergmanSpace.restrict` is now built from `MemLp.toLp` along the inequality of restricted measures; the body of this definition changed. `TauCeti.Contour.Cycle.isLocallyConstant_windingNumber` rewrites the empty sum before its final step.

Theorem statements are unchanged except for these cases:

* Mathlib identifiers were renamed to their names in the older Mathlib. For example
  `continuous_subtypeVal` became `continuous_subtype_val`, and `FreeAddCommGroup` became
  `FreeAbelianGroup`.
* `TauCeti/Backport/AIsPowMul.lean` defines `IsPowMul'`, the general predicate. The old Mathlib
  `IsPowMul` covers only `R → ℝ`. Three lemmas of `TauCeti.Algebra.Order.Ring.IsPowMul` are stated
  with it. For `ℝ`-valued functions it is definitionally the old `IsPowMul`.
* The older Mathlib uses the name `MeasureTheory.NoAtoms` for a deprecated alias of
  `NullSingletonClass`. The class of atomless measures from Mathlib `a7bad5ae` is therefore
  declared as `MeasureTheory.NoAtoms'`. This is in
  `TauCeti/Backport/Mathlib/MeasureTheory/Measure/Typeclasses/NoAtoms.lean`. Four Tau Ceti files
  use `NoAtoms'` in place of `NoAtoms`.
* **Omitted:** three theorems of `TauCeti/MeasureTheory/Function/Lp/Basic.lean`
  are kept only as comments marked `BACKPORT-OMITTED`:
  * `TauCeti.nontrivial_Lp_iff`
  * `TauCeti.subsingleton_Lp_iff`
  * `MeasureTheory.MemLp.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top`

  These statements are false at `p = 0` under the older Mathlib's `Lp`. Adding a `p ≠ 0`
  hypothesis would weaken them. Nothing in the closure uses them.
  `TauCeti.MeasureTheory.exists_eq_sum_indicatorConstLp_fiber` in
  `TauCeti/MeasureTheory/Function/Lp/Indicator.lean` is omitted in the same way, for the same
  reason.
* **Weakened in place:** in `TauCeti/MeasureTheory/Function/SimpleFunc/Dense.lean`,
  `integrable_toLp`, `Lp.simpleFunc.memLp_toSimpleFunc_of_ne_top` and
  `Lp.simpleFunc.memLp_of_ne_top` take an extra hypothesis `(hp0 : p ≠ 0)`. Only callers in the
  same file use them, and those callers already have it. `TauCeti/Backport/GLpPurelyInfinite.lean`
  likewise states the a7bad5ae lemma `MemLp.ae_eq_zero_restrict_of_forall_measure_eq_zero_or_top`
  under a new name with `hp0 : p ≠ 0`.
* **Instance departures:** the older Mathlib's `Matrix.rank` needs
  `[Fintype n]` where `a7bad5ae` needs `[Finite n]`. The affected theorems of
  `TauCeti/LinearAlgebra/Matrix/Rank.lean` and `.../Rank/Block.lean` therefore assume `Fintype`
  (tauceti-backport.tsv gives the list). `natCard_matrix_rank_eq_natCard_linearMap_finrank_range` also
  needs `CommSemiring`.
  `TauCeti/Analysis/Matrix/GramFactorization.lean` likewise assumes `[Fintype n]` instead of
  `[Finite n]` in `PosSemidef.exists_eq_conjTranspose_mul_self_of_rank_le`,
  `posSemidef_and_rank_le_iff_eq_conjTranspose_mul_self` and `posSemidef_and_rank_le_iff_eq_gram`.
* The older Mathlib's `cokernel.map`, `kernel.map` and `CochainComplex.mkHom` take their
  commutation hypothesis in the opposite orientation. Where such a hypothesis appears in a
  statement (for example in `FilteredSpace.ChainFunctor` and `FilteredSpace.Basic`), the
  `.symm` is dropped or added. The resulting statements are equivalent.
* `TauCeti/AlgebraicTopology/Cohomology/HomotopyInvariance.lean`: two `@[simp]` lemma statements
  lose a `dsimp% only [...]` annotation, which the older Lean does not support. Their meaning is
  unchanged, but the carrier type is shown unreduced.
* `TauCeti/LinearAlgebra/PiTensorProduct/Map.lean` states `isEmptyEquiv_map` and
  `map_eq_zero_of_eq_zero` with the semilinear `mapₛₗ` from `Backport/IPiTensorProductSemilinear.lean`.
  This keeps their generality.
* **Omitted, third round:**
  * `TauCeti/Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Sqrt/Basic.lean`: 18 of its
    22 declarations are kept only as `BACKPORT-OMITTED` comments. These are `Commute.cfcSqrt`,
    `Commute.cfcSqrt_one_sub`, `Commute.cfcSqrt_one_sub_mul_self`, `unop_sqrt`, `op_sqrt` and the
    thirteen `conjSqrt` lemmas. Their proofs use the `ℝ≥0` functional calculus without
    `[NonnegSpectrumClass ℝ A]`. Mathlib `a7bad5ae` provides that; the older Mathlib needs the class,
    and adding it would weaken the statements. The kept lemmas `smul_nonneg`, `sqrt_smul`,
    `sqrt_le_algebraMap` and `algebraMap_le_sqrt` are unchanged. `Analysis.Matrix.Sqrt` uses only
    `sqrt_smul`.
  * `TauCeti.MeasureTheory.SimpleFunc.memLp_iff_eq_top_or_integrable` in
    `TauCeti/MeasureTheory/Function/SimpleFunc/Basic.lean` is false at `p = 0` under the older
    Mathlib's `MemLp`. Nothing in the closure uses it.
* **Instance departure, third round:** `TauCeti/Analysis/Matrix/Sqrt.lean`
  assumes `[Fintype m]` instead of `[Finite m]` in `PosDef.rank_mul_mul_conjTranspose`. As above,
  the older `Matrix.rank` needs `Fintype`.
* `TauCeti/Analysis/Normed/Operator/Holder.lean`: the statement of `holderOnWith_smulRightL_flip_comp`
  names `ContinuousLinearMap.smulRightL`, the older Mathlib's name for `StrongDual.smulRightL`.
* `TauCeti/Backport/JPosSemidefIndexFree.lean` states six index-free lemmas under primed names
  (`PosSemidef.conjTranspose_mul_mul_same'`, `PosSemidef.mul_mul_conjTranspose_same'`,
  `posSemidef_conjTranspose_mul_self'`, `posSemidef_self_mul_conjTranspose'`,
  `posSemidef_vecMulVec_self_star'`, `posSemidef_vecMulVec_star_self'`). The older Mathlib has the
  unprimed names with a `[Fintype]` assumption on the summed index. The primed lemmas carry the
  `a7bad5ae` statements, and `TauCeti/LinearAlgebra/Matrix/PosSemidef.lean` calls them.
* Binder renames (`hp` to `_hp`) and dropped unused instance arguments (`omit ... in`) are noted in
  tauceti-backport.tsv.

Declarations that are missing from the older Mathlib are added, with proofs, in `TauCeti/Backport/`:

* `TauCeti/Backport/Mathlib/**` holds copies of whole Mathlib `a7bad5ae` modules that do not exist
  in the older Mathlib, with drift fixes noted in each file header.
* The other `TauCeti/Backport/*.lean` files hold single declarations. Each comment names the Mathlib
  file the declaration comes from.

[tauceti-backport.tsv](tauceti-backport.tsv) lists every file bundled here, including verbatim copies (0 changed lines). It gives the module, the number of
changed lines (diff against upstream), the nature of the change and a short summary.
