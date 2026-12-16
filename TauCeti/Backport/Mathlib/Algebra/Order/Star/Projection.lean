-- Backport: verbatim copy of `Mathlib.Algebra.Order.Star.Projection` from Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- (the Mathlib pinned by Tau Ceti 66dd4d8; Apache-2.0), which is absent from the project's Mathlib
-- 2ddf59c8f14245864e6c0ed227a2dab76b9efea2. Only imports of other backported modules are renamed;
-- any further drift fix is listed in immersion/native-66dd4d8/BACKPORT.tsv.
/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar, Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import TauCeti.Backport.Mathlib.Algebra.Star.Orthogonal

/-!
# Ordering star projections in star-ordered rings

## Main results

+ `IsStarProjection.sub_tfae`: equivalent conditions for `IsStarProjection (q - p)` in a star ring
  when `p` and `q` are star projections.
+ `IsStarProjection.le_tfae`: equivalent conditions for `p ≤ q` when `p` and `q` are star
  projections in a star-ordered ring with a proper star (e.g., a C⋆-algebra).
  This list subsumes the one appearing in `IsStarProjection.sub_tfae`.
-/

public section

open scoped StarRing

-- Backport note: `StarOrderedRing.induction_on` and `star_left_conjugate_eq_zero_iff` are also from Mathlib/Algebra/Order/Star/Basic.lean.
-- Backport note: `List.TFAE.cons`/`List.TFAE.concat` (Mathlib/Data/List/Pairwise.lean) and
-- `IsStarProjection.mul_right_and_mul_left_of_nonneg_of_le'`/`conjugate_of_nonneg_of_le'`
-- (Mathlib/Algebra/Order/Star/Basic.lean) are from a7bad5ae, absent in the old Mathlib.
namespace List.TFAE

variable {l : List Prop} {a b : Prop}

theorem cons {c : Prop} (hl : TFAE l) (hab : a → b) (hca : c → a)
    (hb : b ∈ l := by simp) (hc : c ∈ l := by simp) : TFAE (a :: l) :=
  (tfae_cons hb).mpr ⟨⟨hab, fun h ↦ hca ((hl _ hb _ hc).mp h)⟩, hl⟩

theorem concat {c : Prop} (hl : TFAE l) (hab : a → b) (hca : c → a)
    (hb : b ∈ l := by simp) (hc : c ∈ l := by simp) : TFAE (l ++ [a]) :=
  (List.perm_append_singleton a l).tfae_iff.mpr <| hl.cons hab hca hb hc

end List.TFAE

section StarConj

lemma StarOrderedRing.induction_on {R : Type*} [NonUnitalSemiring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] {motive : {r : R} → 0 ≤ r → Prop}
    (star_mul_self : ∀ x, motive (star_mul_self_nonneg x)) (zero : motive le_rfl)
    (add : ∀ x y hx hy, motive hx → motive hy → motive (r := x + y) (add_nonneg hx hy))
    {r : R} (hr : 0 ≤ r) :
    motive hr := by
  rw [StarOrderedRing.nonneg_iff] at hr
  induction hr using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨x, rfl⟩ := hx
    exact star_mul_self x
  | zero => exact zero
  | add x y hx hy ihx ihy =>
    rw [← StarOrderedRing.nonneg_iff] at hx hy
    exact add x y hx hy (ihx hx) (ihy hy)

lemma star_left_conjugate_eq_zero_iff {R : Type*} [NonUnitalSemiring R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] {a c : R} (ha : 0 ≤ a) :
    star c * a * c = 0 ↔ a * c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [mul_assoc, h]⟩
  induction ha using StarOrderedRing.induction_on with
  | star_mul_self x =>
    have : star (x * c) * (x * c) = 0 := by simpa [mul_assoc] using h
    rw [mul_assoc, star_mul_self_eq_zero.mp this, mul_zero]
  | zero => simp
  | add x y hx hy ihx ihy =>
    rw [mul_add, add_mul, add_eq_zero_iff_of_nonneg (star_left_conjugate_nonneg hx c)
      (star_left_conjugate_nonneg hy c)] at h
    rw [add_mul, ihx h.1, ihy h.2, add_zero]

alias ⟨mul_eq_zero_of_star_left_conjugate_eq_zero, _⟩ := star_left_conjugate_eq_zero_iff

end StarConj

namespace IsStarProjection

section ConjOfLe

variable {R : Type*} [NonUnitalRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [IsProperStar R]

lemma mul_right_and_mul_left_of_nonneg_of_le' {a e : R} (he : IsStarProjection e) (ha : 0 ≤ a)
    (hae : a ≤ e) : a * e = a ∧ e * a = a := by
  suffices a * e = a from
    ⟨this, by simpa [ha.star_eq, he.isSelfAdjoint.star_eq] using congr(star $this)⟩
  rw [eq_comm, ← sub_eq_zero, ← mul_star_self_eq_zero, sub_mul, mul_assoc, ← mul_sub]
  apply mul_eq_zero_of_star_left_conjugate_eq_zero ha
  refine le_antisymm ?_ <| star_left_conjugate_nonneg ha _
  grw [star_left_conjugate_le_conjugate hae, mul_assoc, mul_sub, ← mul_assoc,
    he.isIdempotentElem.eq, sub_self, mul_zero]

lemma conjugate_of_nonneg_of_le' {a e : R} (he : IsStarProjection e) (ha : 0 ≤ a)
    (hae : a ≤ e) : e * a * e = a := by
  grind [he.mul_right_and_mul_left_of_nonneg_of_le' ha hae]

end ConjOfLe

end IsStarProjection

namespace IsStarProjection


variable {R : Type*} [NonUnitalRing R] [StarRing R]

section HasUniqueDiv

variable [HasUniqueDiv R] {p q : R}

/-- For star projections `p` and `q` in a star ring with no additive torsion, the following are
equivalent:
1. `q - p` is a star projection
2. `q - p` is idempotent
3. `p ⋆⟂ (q - p)`
4. `q * p = p`
5. `p * q = p`
6. `q * p * q = p` -/
lemma sub_tfae (hp : IsStarProjection p) (hq : IsStarProjection q) :
    List.TFAE
      [IsStarProjection (q - p),
      IsIdempotentElem (q - p),
      p ⋆⟂ (q - p),
      q * p = p,
      p * q = p,
      q * p * q = p] := by
  tfae_have 1 ↔ 2 := by simp [isStarProjection_iff, hq.isSelfAdjoint.sub hp.isSelfAdjoint]
  tfae_have 1 ↔ 4 := hp.sub_iff_mul_eq_right hq
  tfae_have 1 ↔ 5 := hp.sub_iff_mul_eq_left hq
  tfae_have 5 → 6 := by grind
  tfae_have 6 → 4 := fun h ↦ by rw [← h, ← mul_assoc, ← mul_assoc, hq.isIdempotentElem.eq]
  tfae_have 5 ↔ 3 := by
    rw [hp.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero (hq.isSelfAdjoint.sub hp.isSelfAdjoint),
      mul_sub, hp.isIdempotentElem.eq, sub_eq_zero]
  tfae_finish

end HasUniqueDiv

section IsProperStar

-- Backport note: `StarOrderedRing.hasUniqueDiv` comes from upstream `Mathlib/Algebra/Order/Star/Basic.lean`
-- (a7bad5ae), absent in the old Mathlib.
lemma StarOrderedRing.hasUniqueDiv {R : Type*} [NonUnitalRing R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] [IsProperStar R] : HasUniqueDiv R where
  nsmul_right_injective n hn x y h := by
    rw [← sub_eq_zero, ← star_mul_self_eq_zero]
    apply le_antisymm ?_ (star_mul_self_nonneg _)
    replace h : n • (star (x - y) * (x - y)) = 0 := by simp [← mul_smul_comm, smul_sub, h]
    grw [le_self_nsmul (star_mul_self_nonneg _) hn, h]

variable [PartialOrder R] [StarOrderedRing R] [IsProperStar R] {p q : R}

/-- For star projections `p` and `q` in a star-ordered ring with a proper star (e.g., a
C⋆-algebra), the following are equivalent:
1. `p ≤ q`
2. `q - p` is a star projection
3. `q - p` is idempotent
4. `p ⋆⟂ (q - p)`
5. `q * p = p`
6. `p * q = p`
7. `q * p * q = p`
8. `p * q * p = p` -/
lemma le_tfae (hp : IsStarProjection p) (hq : IsStarProjection q) :
    List.TFAE
      [p ≤ q,
      IsStarProjection (q - p),
      IsIdempotentElem (q - p),
      p ⋆⟂ (q - p),
      q * p = p,
      p * q = p,
      q * p * q = p,
      p * q * p = p] := by
  have := StarOrderedRing.hasUniqueDiv (R := R)
  tfae_have 2 → 1 := fun h ↦ by simpa using h.nonneg
  tfae_have 1 → 7 := fun h ↦ hq.conjugate_of_nonneg_of_le' hp.nonneg h
  tfae_have 6 → 8 := fun h ↦ by rw [h, hp.isIdempotentElem.eq]
  tfae_have 8 → 6 := fun h ↦ by
    rw [← sub_eq_zero, ← mul_star_self_eq_zero]
    simp [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, mul_sub, sub_mul, ← mul_assoc,
      hp.isIdempotentElem.eq, hq.isIdempotentElem.mul_mul_self, h]
  exact hp.sub_tfae hq |>.cons tfae_1_to_7 tfae_2_to_1 |>.concat tfae_8_to_6 tfae_6_to_8

lemma le_iff_mul_eq_right (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ q * p = p :=
  hp.le_tfae hq |>.out 1 5

lemma le_iff_mul_eq_left (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ p * q = p :=
  hp.le_tfae hq |>.out 1 6

lemma le_iff_isStarProjection_sub (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ IsStarProjection (q - p) :=
  hp.le_tfae hq |>.out 1 2

lemma le_iff_isIdempotentElem_sub (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ IsIdempotentElem (q - p) :=
  hp.le_tfae hq |>.out 1 3

@[deprecated (since := "2026-11-15")] alias le_iff_sub := le_iff_isStarProjection_sub
@[deprecated (since := "2026-11-15")] alias le_iff_idempotent_sub := le_iff_isIdempotentElem_sub

lemma le_iff_conjugate_right_eq (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ q * p * q = p :=
  hp.le_tfae hq |>.out 1 7

lemma le_iff_conjugate_left_eq (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ p * q * p = p :=
  hp.le_tfae hq |>.out 1 8

lemma le_iff_isStarOrtho_sub (hp : IsStarProjection p) (hq : IsStarProjection q) :
    p ≤ q ↔ p ⋆⟂ (q - p) :=
  hp.le_tfae hq |>.out 1 4

/-- If `p ≤ q` are star projections, then `q * p * q = p`.
This is a special case of the more general lemma `IsStarProjection.conjugate_of_nonneg_of_le'`
where `p` need only be nonnegative, but we retain it for discoverability and the parallelism
with `IsStarProjection.conjugate_left_eq_of_le`. -/
alias ⟨conjugate_right_eq_of_le, _⟩ := le_iff_conjugate_right_eq

/-- If `p ≤ q` are star projections, then `p * q * p = p`. -/
alias ⟨conjugate_left_eq_of_le, _⟩ := le_iff_conjugate_left_eq

lemma commute_of_le (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ≤ q) :
    Commute p q := by
  rw [commute_iff_eq, hp.le_iff_mul_eq_right hq |>.mp h, hp.le_iff_mul_eq_left hq |>.mp h]

end IsProperStar

end IsStarProjection
