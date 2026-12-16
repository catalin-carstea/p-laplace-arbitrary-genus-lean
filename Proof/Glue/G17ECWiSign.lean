import BoundaryCirclePeriod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Endpoint clauses for Theorem 1.7: the degree of a circle lift

A `C¹` lift `φ` of a simple closed curve through `standardBoundaryCircle`, with nonvanishing
derivative and `φ (t + 1) = φ t + n`, has `n = ±1`, and its derivative has the sign of `n`.
-/

noncomputable section

open Set Function

namespace PLaplaceGenus.EndpointClauses17

theorem int_not_mem_Ioo (m : ℤ) : (m : ℝ) ∉ Ioo (0 : ℝ) 1 := by
  rintro ⟨h1, h2⟩
  have h1' : (0 : ℤ) < m := by exact_mod_cast h1
  have h2' : m < 1 := by exact_mod_cast h2
  omega

theorem deriv_sign_const {φ : ℝ → ℝ} (hc : Continuous (deriv φ)) (hd : ∀ t, deriv φ t ≠ 0) :
    (∀ t, 0 < deriv φ t) ∨ (∀ t, deriv φ t < 0) := by
  have key : ∀ a b, 0 < deriv φ a → deriv φ b < 0 → False := by
    intro a b ha hb
    have h0 : (0 : ℝ) ∈ uIcc (deriv φ a) (deriv φ b) := by
      rw [mem_uIcc]; right; exact ⟨hb.le, ha.le⟩
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hc.continuousOn h0
    exact hd s hs
  rcases lt_or_gt_of_ne (hd 0) with h | h
  · right
    intro t
    rcases lt_or_gt_of_ne (hd t) with h' | h'
    · exact h'
    · exact (key t 0 h' h).elim
  · left
    intro t
    rcases lt_or_gt_of_ne (hd t) with h' | h'
    · exact (key 0 t h h').elim
    · exact h'

/-- **Degree of a simple lift.** -/
theorem exists_sign_of_lift {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hd : ∀ t, deriv φ t ≠ 0)
    {n : ℤ} (hn : ∀ t, φ (t + 1) = φ t + n)
    (hinj : ∀ s t, standardBoundaryCircle (φ s) = standardBoundaryCircle (φ t) →
      ∃ m : ℤ, t = s + m) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ t, φ (t + 1) = φ t + ε) ∧ (∀ t, 0 < ε * deriv φ t) := by
  have hcont : Continuous φ := hφ.continuous
  have hdc : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hn0 := hn 0
  rw [zero_add] at hn0
  -- no parameter in `(0, 1)` has the circle point of `0`
  have hno : ∀ s ∈ Ioo (0 : ℝ) 1, standardBoundaryCircle (φ s) ≠ standardBoundaryCircle (φ 0) := by
    intro s hs heq
    obtain ⟨m, hm⟩ := hinj s 0 heq
    have : s = ((-m : ℤ) : ℝ) := by push_cast; linarith
    exact int_not_mem_Ioo (-m) (this ▸ hs)
  rcases deriv_sign_const hdc hd with hpos | hneg
  · have hmono : StrictMono φ := strictMono_of_deriv_pos hpos
    have h01 : φ 0 < φ 1 := hmono zero_lt_one
    have hn1 : (1 : ℤ) ≤ n := by
      have : (0 : ℝ) < n := by linarith
      have : (0 : ℤ) < n := by exact_mod_cast this
      omega
    have hneq : n = 1 := by
      by_contra hne
      have h2 : (2 : ℤ) ≤ n := by omega
      have h2' : (2 : ℝ) ≤ n := by exact_mod_cast h2
      have hmem : φ 0 + 1 ∈ Ioo (φ 0) (φ 1) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Ioo zero_le_one hcont.continuousOn hmem
      apply hno s hs
      rw [hs', periodic_standardBoundaryCircle]
    refine ⟨1, Or.inl rfl, fun t => ?_, fun t => by rw [one_mul]; exact hpos t⟩
    rw [hn t, hneq, Int.cast_one]
  · have hanti : StrictAnti φ := strictAnti_of_deriv_neg hneg
    have h01 : φ 1 < φ 0 := hanti zero_lt_one
    have hn1 : n ≤ -1 := by
      have : (n : ℝ) < 0 := by linarith
      have : n < 0 := by exact_mod_cast this
      omega
    have hneq : n = -1 := by
      by_contra hne
      have h2 : n ≤ -2 := by omega
      have h2' : (n : ℝ) ≤ -2 := by exact_mod_cast h2
      have hmem : φ 0 - 1 ∈ Ioo (φ 1) (φ 0) := ⟨by linarith, by linarith⟩
      obtain ⟨s, hs, hs'⟩ := intermediate_value_Ioo' zero_le_one hcont.continuousOn hmem
      apply hno s hs
      rw [hs', ← periodic_standardBoundaryCircle (φ 0 - 1), sub_add_cancel]
    refine ⟨-1, Or.inr rfl, fun t => ?_, fun t => by linarith [hneg t]⟩
    rw [hn t, hneq]
    push_cast
    ring

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.exists_sign_of_lift
