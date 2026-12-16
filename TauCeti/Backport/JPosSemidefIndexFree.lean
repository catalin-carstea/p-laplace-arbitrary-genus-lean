-- Backport from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727 (the Mathlib pinned by
-- Tau Ceti 66dd4d8), `Mathlib/LinearAlgebra/Matrix/PosDef.lean`, of the index-free
-- `Matrix.PosSemidef` API. The definition of `Matrix.PosSemidef` (finitely supported test
-- vectors) is the same in the project's Mathlib 2ddf59c8, but there several lemmas assume
-- `[Finite _]` on an index type that a7bad5ae leaves arbitrary.
--
-- * `Matrix.posSemidef_iff_submatrix_of_forall_finset`, `Matrix.posDef_iff_submatrix_finset` and
--   `Matrix.posDef_iff_submatrix_of_forall_finset` are absent from 2ddf59c8 and are added under
--   their a7bad5ae names.
-- * The lemmas below whose a7bad5ae names already exist in 2ddf59c8 with an extra `[Finite _]`
--   hypothesis are added with a prime (`'`) and the a7bad5ae statement (no `Finite` hypothesis on
--   that index). Their proofs are the a7bad5ae proofs. Callers in the Tau Ceti copies use the
--   primed names (proof-only change, recorded in BACKPORT.tsv).
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Backport.GPosSemidefSubmatrixFinset

@[expose] public section

open Function Matrix

namespace Matrix

variable {m n R : Type*}
variable [Ring R] [PartialOrder R] [StarRing R]

/-- From `Mathlib/LinearAlgebra/Matrix/PosDef.lean` (Mathlib a7bad5ae). A matrix `M : Matrix n n R`
is positive semidefinite iff `M.submatrix (f i) (f i)` is positive semidefinite for a family of
maps `f` whose ranges cover every finite subset of `n`. -/
theorem posSemidef_iff_submatrix_of_forall_finset {ι : Type*} {κ : ι → Type*}
    (f : ∀ i, κ i → n) (hf : ∀ s : Finset n, ∃ i, (s : Set n) ⊆ Set.range (f i))
    {M : Matrix n n R} :
    M.PosSemidef ↔ ∀ i, (M.submatrix (f i) (f i)).PosSemidef := by
  refine ⟨fun h i ↦ h.submatrix _, fun h ↦ posSemidef_iff_submatrix_finset.mpr fun s ↦ ?_⟩
  obtain ⟨i, hi⟩ := hf s
  choose g hg using fun x : s ↦ hi x.property
  exact funext hg ▸ (h i).submatrix g

/-- From `Mathlib/LinearAlgebra/Matrix/PosDef.lean` (Mathlib a7bad5ae). A matrix `M : Matrix n n R`
is positive definite iff every finite principal submatrix is positive definite. -/
theorem posDef_iff_submatrix_finset {M : Matrix n n R} :
    M.PosDef ↔ ∀ s : Finset n, (M.submatrix (↑) (↑) : Matrix s s R).PosDef := by
  refine ⟨fun hM s ↦ hM.submatrix Subtype.coe_injective, fun h ↦ ⟨?_, fun x hx ↦ ?_⟩⟩
  · exact (posSemidef_iff_submatrix_finset.mpr fun s ↦ (h s).posSemidef).isHermitian
  · classical
    simp_rw [Finsupp.sum, ← Finset.sum_attach x.support, ← Finset.subtype_mem_eq_attach,
      ← Finsupp.subtypeDomain_apply, ← Finsupp.support_subtypeDomain]
    exact (h x.support).2 <| by simpa [← Finsupp.support_nonempty_iff] using hx

/-- From `Mathlib/LinearAlgebra/Matrix/PosDef.lean` (Mathlib a7bad5ae). A matrix `M : Matrix n n R`
is positive definite iff `M.submatrix (f i) (f i)` is positive definite for a family of injective
maps `f` whose ranges cover every finite subset of `n`. -/
theorem posDef_iff_submatrix_of_forall_finset {ι : Type*} {κ : ι → Type*}
    (f : ∀ i, κ i → n) (hf_inj : ∀ i, Injective (f i))
    (hf : ∀ s : Finset n, ∃ i, (s : Set n) ⊆ Set.range (f i)) {M : Matrix n n R} :
    M.PosDef ↔ ∀ i, (M.submatrix (f i) (f i)).PosDef := by
  refine ⟨fun h i ↦ h.submatrix (hf_inj i), fun h ↦ posDef_iff_submatrix_finset.mpr fun s ↦ ?_⟩
  obtain ⟨i, hi⟩ := hf s
  choose g hg using fun x : s ↦ hi x.property
  have hfg : f i ∘ g = (↑) := funext hg
  exact hfg ▸ (h i).submatrix (.of_comp (hfg ▸ Subtype.coe_injective))

namespace PosSemidef

/-- `Matrix.PosSemidef.conjTranspose_mul_mul_same` of Mathlib a7bad5ae
(`Mathlib/LinearAlgebra/Matrix/PosDef.lean`), with no finiteness assumption on `m`. -/
lemma conjTranspose_mul_mul_same' [Fintype n] {A : Matrix n n R} (hA : PosSemidef A)
    (B : Matrix n m R) : PosSemidef (Bᴴ * A * B) := by
  rw [posSemidef_iff_submatrix_finset]
  intro s
  refine of_dotProduct_mulVec_nonneg ((isHermitian_conjTranspose_mul_mul B hA.1).submatrix _)
    fun x ↦ ?_
  trans star x ⬝ᵥ ((B.submatrix id (↑))ᴴ * A * B.submatrix id (↑)) *ᵥ x
  · simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using
      hA.dotProduct_mulVec_nonneg (B.submatrix id (↑) *ᵥ x)
  · rfl

/-- `Matrix.PosSemidef.mul_mul_conjTranspose_same` of Mathlib a7bad5ae, with no finiteness
assumption on `m`. -/
lemma mul_mul_conjTranspose_same' [Fintype n] {A : Matrix n n R} (hA : PosSemidef A)
    (B : Matrix m n R) : PosSemidef (B * A * Bᴴ) := by
  simpa only [conjTranspose_conjTranspose] using hA.conjTranspose_mul_mul_same' Bᴴ

end PosSemidef

/-- `Matrix.posSemidef_conjTranspose_mul_self` of Mathlib a7bad5ae, with no finiteness assumption
on `n`. -/
theorem posSemidef_conjTranspose_mul_self' [Fintype m] [StarOrderedRing R] (A : Matrix m n R) :
    PosSemidef (Aᴴ * A) := by
  classical
  simpa using PosSemidef.one.conjTranspose_mul_mul_same' A

/-- `Matrix.posSemidef_self_mul_conjTranspose` of Mathlib a7bad5ae, with no finiteness assumption
on `m`. -/
theorem posSemidef_self_mul_conjTranspose' [Fintype n] [StarOrderedRing R] (A : Matrix m n R) :
    PosSemidef (A * Aᴴ) := by
  simpa only [conjTranspose_conjTranspose] using posSemidef_conjTranspose_mul_self' Aᴴ

/-- `Matrix.posSemidef_vecMulVec_self_star` of Mathlib a7bad5ae, with no finiteness assumption
on `n`. -/
theorem posSemidef_vecMulVec_self_star' [StarOrderedRing R] (a : n → R) :
    (vecMulVec a (star a)).PosSemidef := by
  simp [vecMulVec_eq Unit, ← conjTranspose_replicateCol, posSemidef_self_mul_conjTranspose']

/-- `Matrix.posSemidef_vecMulVec_star_self` of Mathlib a7bad5ae, with no finiteness assumption
on `n`. -/
theorem posSemidef_vecMulVec_star_self' [StarOrderedRing R] (a : n → R) :
    (vecMulVec (star a) a).PosSemidef := by
  simp [vecMulVec_eq Unit, ← conjTranspose_replicateRow, posSemidef_conjTranspose_mul_self']

end Matrix
