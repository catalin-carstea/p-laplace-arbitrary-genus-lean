/-
Backport from Mathlib a7bad5ae, `Mathlib/LinearAlgebra/ExteriorPower/WedgePairing.lean`:
`exteriorPower.wedgePairing_basis_exteriorPower` (split out of the proof of
`wedgePairing_eq_apply_topVector_smul` in the older Mathlib).
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.WedgePairing

@[expose] public section

open Function Module Set

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k l : ℕ}
  (vol : ⋀[R]^(finrank R M) M ≃ₗ[R] R) (hkl : k + l = finrank R M)

private lemma apply_eqRec' {N : Type*} [AddCommGroup N] [Module R N]
    (h : k = l) (f : ⋀[R]^l M →ₗ[R] N)
    {x : ⋀[R]^k M} {y : ⋀[R]^l M} (hxy : (x : ExteriorAlgebra R M) = y) :
    (h ▸ f) x = f y := by
  subst h
  exact congrArg f (Subtype.ext hxy)

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nontrivial R] (b : Basis ι R M)

lemma wedgePairing_basis_exteriorPower (I : powersetCard ι k) (J : powersetCard ι l) :
    wedgePairing vol hkl (b.exteriorPower k I) (b.exteriorPower l J) =
      powersetCard.sign I • vol b.topVector • if Disjoint I.val J.val then 1 else 0 := by
  have hkl' : k + l = Fintype.card ι := by rw [hkl, finrank_eq_card_basis b]
  by_cases hdisjoint : Disjoint I.val J.val
  · have hIJ : (I : Finset ι) ∪ (J : Finset ι) = Finset.univ :=
      Finset.eq_univ_of_card _ <| by simp [hdisjoint, hkl']
    have : (wedge R M k l (b.exteriorPower k I) (b.exteriorPower l J) : ExteriorAlgebra R M) =
        (powersetCard.sign I • b.topVector : ⋀[R]^(finrank R M) M) := by
      rw [wedge_apply_of_disjoint b hkl' hdisjoint, hIJ, SetLike.val_smul_of_tower, b.coe_topVector]
    simp_rw [wedgePairing, LinearMap.compr₂_apply, apply_eqRec' hkl _ this, map_zsmul_unit,
      LinearEquiv.coe_coe, hdisjoint, reduceIte, smul_eq_mul, mul_one]
  · rw [wedgePairing, LinearMap.compr₂_apply, wedge_apply_of_not_disjoint b hdisjoint, map_zero]
    simp [hdisjoint]

end exteriorPower
