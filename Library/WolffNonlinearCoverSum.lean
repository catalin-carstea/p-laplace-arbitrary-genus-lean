import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PLaplaceGenus.Wolff

/-- Sum the local quadratic Lipschitz inequalities while keeping the
difference in the square-summable factor. A bounded-overlap cover gives
the three square-sum bounds in the normalized Sobolev application. -/
theorem sum_sq_le_of_local_nonlinear_bound {ι : Type*} (S : Finset ι)
    (a b d e : ι → ℝ) {A B D C : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : ∀ i ∈ S, 0 ≤ d i) (he : ∀ i ∈ S, 0 ≤ e i)
    (haSum : ∑ i ∈ S, (a i)^2 ≤ A^2)
    (hbSum : ∑ i ∈ S, (b i)^2 ≤ B^2)
    (hdSum : ∑ i ∈ S, (d i)^2 ≤ D^2)
    (hlocal : ∀ i ∈ S, e i ≤ C * (a i + b i) * d i) :
    ∑ i ∈ S, (e i)^2 ≤ C^2 * (A+B)^2 * D^2 := by
  have hpoint {f : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
      (hMsum : ∑ i ∈ S, (f i)^2 ≤ M^2) {i : ι} (hi : i ∈ S) : f i ≤ M := by
    by_contra! hlt
    have hsingle : (f i)^2 ≤ ∑ j ∈ S, (f j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (f j)) hi
    exact (not_lt_of_ge (hsingle.trans hMsum))
      (pow_lt_pow_left₀ hlt hM (by decide : (2 : ℕ) ≠ 0))
  have hlocalSq (i : ι) (hi : i ∈ S) : (e i)^2 ≤ (C*(A+B))^2 * (d i)^2 := by
    have hsum : a i + b i ≤ A + B :=
      add_le_add (hpoint hA haSum hi) (hpoint hB hbSum hi)
    have hbound := (hlocal i hi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC) (hd i hi))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (he i hi) hbound _
  calc
    ∑ i ∈ S, (e i)^2 ≤ ∑ i ∈ S, (C*(A+B))^2 * (d i)^2 :=
      Finset.sum_le_sum hlocalSq
    _ = (C*(A+B))^2 * ∑ i ∈ S, (d i)^2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (C*(A+B))^2 * D^2 := mul_le_mul_of_nonneg_left hdSum (sq_nonneg _)
    _ = C^2 * (A+B)^2 * D^2 := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.sum_sq_le_of_local_nonlinear_bound
