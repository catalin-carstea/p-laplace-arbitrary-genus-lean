import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Function

noncomputable section

namespace PLaplaceGenus

/-- Coordinates of the naturally weighted gradient for a prescribed
tangential ordinary derivative. -/
def naturalTraceNormal (s b a : ℝ) := a * (a ^ 2 + b ^ 2) ^ (s / 2)
def naturalTraceTangent (s b a : ℝ) := b * (a ^ 2 + b ^ 2) ^ (s / 2)

private theorem traceFactor_hasDerivAt (s : ℝ) {b : ℝ} (hb : b ≠ 0) (a : ℝ) :
    HasDerivAt (fun x : ℝ => (x ^ 2 + b ^ 2) ^ (s / 2))
      ((s / 2) * (a ^ 2 + b ^ 2) ^ (s / 2 - 1) * (2 * a)) a := by
  have hQ : 0 < a ^ 2 + b ^ 2 := by positivity
  have h := (((hasDerivAt_id a).pow 2).add_const (b ^ 2)).rpow_const (p := s / 2) (Or.inl hQ.ne')
  convert h using 1 <;> simp
  ring

private theorem naturalTrace_coord_hasDerivAt (s : ℝ) {b : ℝ} (hb : b ≠ 0) (a : ℝ) :
    let K := (a ^ 2 + b ^ 2) ^ (s / 2 - 1)
    HasDerivAt (naturalTraceNormal s b) (K * ((1 + s) * a ^ 2 + b ^ 2)) a ∧
    HasDerivAt (naturalTraceTangent s b) (K * (s * a * b)) a := by
  intro K
  have h := traceFactor_hasDerivAt s hb a
  have hQ : 0 < a ^ 2 + b ^ 2 := by positivity
  have hr : (a ^ 2 + b ^ 2) ^ (s / 2) = K * (a ^ 2 + b ^ 2) := by
    change _ = (a ^ 2 + b ^ 2) ^ (s / 2 - 1) * _
    rw [← Real.rpow_add_one hQ.ne']
    congr 1
    ring
  constructor
  · have hn := (hasDerivAt_id a).mul h
    change HasDerivAt (naturalTraceNormal s b) _ a at hn
    convert hn using 1
    change K * ((1 + s) * a ^ 2 + b ^ 2) =
      1 * (a ^ 2 + b ^ 2) ^ (s / 2) + a * ((s / 2) * K * (2 * a))
    rw [hr]
    ring
  · have ht := h.const_mul b
    change HasDerivAt (naturalTraceTangent s b) _ a at ht
    convert ht using 1
    change (a ^ 2 + b ^ 2) ^ (s / 2 - 1) * (s * a * b) = _
    ring

private theorem trace_pair_derivative_bound {s a b : ℝ} (hs : 0 ≤ s) :
    |s * a * b| ≤ (s / 2) * ((1 + s) * a ^ 2 + b ^ 2) := by
  rw [abs_mul, abs_mul, abs_of_nonneg hs]
  have h1 : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  have h2 : a ^ 2 + b ^ 2 ≤ (1 + s) * a ^ 2 + b ^ 2 := by
    nlinarith [mul_nonneg hs (sq_nonneg a)]
  have h := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ s / 2 by positivity)
  nlinarith only [h]

/-- The natural tangential trace is a uniformly Lipschitz graph over the
natural normal trace. This pairwise form includes the degenerate trace slope
and gives a constant independent of the prescribed tangential derivative. -/
theorem naturalTraceTangent_lipschitz_in_normal {s : ℝ} (hs : 0 ≤ s) (b a₁ a₂ : ℝ) :
    |naturalTraceTangent s b a₂ - naturalTraceTangent s b a₁| ≤
      (s / 2) * |naturalTraceNormal s b a₂ - naturalTraceNormal s b a₁| := by
  by_cases hb : b = 0
  · simp only [hb, naturalTraceTangent, zero_mul, sub_self, abs_zero]
    positivity
  let N := naturalTraceNormal s b
  let T := naturalTraceTangent s b
  let L := s / 2
  have hL : 0 ≤ L := by positivity
  have hmono (c : ℝ) (hc : c = 1 ∨ c = -1) :
      Monotone (fun a => L * N a + c * T a) := by
    apply monotone_of_deriv_nonneg
    · intro a
      obtain ⟨hn, ht⟩ := naturalTrace_coord_hasDerivAt s hb a
      exact ((hn.const_mul L).add (ht.const_mul c)).differentiableAt
    · intro a
      obtain ⟨hn, ht⟩ := naturalTrace_coord_hasDerivAt s hb a
      have hder : HasDerivAt (fun a => L * N a + c * T a)
          (L * ((a ^ 2 + b ^ 2) ^ (s / 2 - 1) * ((1 + s) * a ^ 2 + b ^ 2)) +
          c * ((a ^ 2 + b ^ 2) ^ (s / 2 - 1) * (s * a * b))) a :=
        (hn.const_mul L).add (ht.const_mul c)
      rw [hder.deriv]
      have hLip := trace_pair_derivative_bound (a := a) (b := b) hs
      have hq : 0 ≤ (a ^ 2 + b ^ 2) ^ (s / 2 - 1) := by positivity
      have hAb := abs_le.mp hLip
      have haux : 0 ≤ L * ((1 + s) * a ^ 2 + b ^ 2) + c * (s * a * b) := by
        dsimp only [L]
        rcases hc with rfl | rfl
        · linarith only [hAb.1]
        · linarith only [hAb.2]
      convert mul_nonneg hq haux using 1
      ring
  have hcase (a c : ℝ) (hac : a ≤ c) :
      |T c - T a| ≤ L * |N c - N a| := by
    have hP := hmono 1 (Or.inl rfl) hac
    have hM := hmono (-1) (Or.inr rfl) hac
    have h := max_le_iff.2
      (show T c - T a ≤ L * (N c - N a) ∧ -(T c - T a) ≤ L * (N c - N a) by
        constructor <;> linarith)
    rw [← abs_eq_max_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hL)
  rcases le_total a₁ a₂ with h | h
  · exact hcase a₁ a₂ h
  · simpa only [abs_sub_comm (T a₁), abs_sub_comm (N a₁)] using hcase a₂ a₁ h

end PLaplaceGenus

#print axioms PLaplaceGenus.naturalTraceTangent_lipschitz_in_normal
