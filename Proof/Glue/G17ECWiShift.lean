import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Endpoint clauses for Theorem 1.7: lifts with an integer shift

`φ (t + 1) = φ t + ε` iterates to integer shifts, and with `ε = ±1` a continuous such `φ` is
surjective.
-/

noncomputable section

open Set Function

namespace PLaplaceGenus.EndpointClauses17

theorem shift_int {φ : ℝ → ℝ} {ε : ℝ} (hφper : ∀ t, φ (t + 1) = φ t + ε) (t : ℝ) :
    ∀ n : ℤ, φ (t + n) = φ t + n * ε := by
  intro n
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := hφper (t + n)
    push_cast at ih ⊢
    rw [show t + (n + 1) = t + n + 1 by ring, this, ih]
    ring
  | pred n ih =>
    have := hφper (t + (-(n : ℝ) - 1))
    push_cast at ih ⊢
    rw [show t + (-(n : ℝ) - 1) + 1 = t + -(n : ℝ) by ring, ih] at this
    linarith

theorem surjective_of_shift {φ : ℝ → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hφper : ∀ t, φ (t + 1) = φ t + ε) : Surjective φ := by
  intro y
  obtain ⟨n, hn⟩ := exists_nat_gt |y - φ 0|
  have h1 := shift_int hφper 0 n
  have h2 := shift_int hφper 0 (-n)
  simp only [zero_add, Int.cast_natCast, Int.cast_neg] at h1 h2
  have hn' := abs_lt.mp hn
  have hab : y ∈ uIcc (φ (n : ℝ)) (φ (-(n : ℝ))) := by
    rw [h1, h2]
    rcases hε with rfl | rfl
    · rw [mem_uIcc]
      right
      constructor <;> linarith [hn'.1, hn'.2]
    · rw [mem_uIcc]
      left
      constructor <;> linarith [hn'.1, hn'.2]
  obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hφ.continuousOn hab
  exact ⟨t, ht⟩

end PLaplaceGenus.EndpointClauses17
