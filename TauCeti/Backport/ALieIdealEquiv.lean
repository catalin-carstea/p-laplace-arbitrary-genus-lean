-- Backport from Mathlib a7bad5ae `Mathlib/Algebra/Lie/Ideal.lean`:
-- `LieIdeal.map_equiv_eq_comap_symm`, `LieIdeal.comap_equiv_eq_map_symm`,
-- `LieIdeal.mem_map_equiv`, `LieIdeal.coe_map_equiv` (proofs adapted to Mathlib 2ddf59c8).
module

public import Mathlib.Algebra.Lie.Ideal

public section

namespace LieIdeal

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [LieRing L']
  [LieAlgebra R L'] (e : L ≃ₗ⁅R⁆ L') (I : LieIdeal R L) (J : LieIdeal R L')

lemma map_equiv_eq_comap_symm : map e.toLieHom I = comap e.symm.toLieHom I := by
  apply le_antisymm
  · simp [map_le, Set.subset_def]
  simp_rw [IsConcreteLE.le_iff, mem_comap, LieEquiv.coe_coe]
  intro x hx
  simpa using mem_map (f := e.toLieHom) hx

lemma comap_equiv_eq_map_symm (I : LieIdeal R L') :
    comap e.toLieHom I = map e.symm.toLieHom I := by
  symm; simpa using map_equiv_eq_comap_symm e.symm I

variable {e I} in
@[simp]
lemma mem_map_equiv {x} : x ∈ map e I ↔ e.symm x ∈ I := by
  simp [map_equiv_eq_comap_symm]

@[simp]
lemma coe_map_equiv : (↑(map e.toLieHom I) : Set L') = e '' I := by
  simp [Set.ext_iff, e.symm.surjective.exists]

end LieIdeal
