import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PLaplaceGenus

/-- A bounded target shear preserves an inhomogeneous planar distortion
bound. The derivative of its boundary parameter produces a square integrable
lower-order error. The signed Jacobian is kept throughout the estimate. -/
theorem exists_distortion_constants_after_boundary_shear {K C B : ℝ}
    (hK : 0 < K) (hC : 0 ≤ C) (hB : 0 ≤ B) :
    ∃ K' C' B' : ℝ, 0 < K' ∧ 0 ≤ C' ∧ 0 ≤ B' ∧
      ∀ a b c d h δ f : ℝ,
        |h| ≤ B →
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 ≤ K * (a * d - b * c) + C * f ^ 2 →
        let c' := c - h * a
        let d' := d - h * b + δ
        a ^ 2 + b ^ 2 + c' ^ 2 + d' ^ 2 ≤
          K' * (a * d' - b * c') + C' * f ^ 2 + B' * δ ^ 2 := by
  let M := 4 + 4 * B ^ 2
  let J := M * K
  have hM : 0 < M := by dsimp [M]; positivity
  have hJ : 0 < J := mul_pos hM hK
  refine ⟨2 * J, 2 * M * C, 8 + J ^ 2, by positivity, by positivity, by positivity, ?_⟩
  intro a b c d h δ f hh hI c' d'
  let E := a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2
  let E' := a ^ 2 + b ^ 2 + c' ^ 2 + d' ^ 2
  let A := a * d - b * c
  let A' := a * d' - b * c'
  have hhs : h ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs h]
    exact (sq_le_sq₀ (abs_nonneg _) hB).2 hh
  have hc' : c' ^ 2 ≤ 4 * (c ^ 2 + B ^ 2 * a ^ 2) := by
    dsimp [c']
    nlinarith [sq_nonneg (c + h * a), mul_le_mul_of_nonneg_right hhs (sq_nonneg a)]
  have hd' : d' ^ 2 ≤ 4 * (d ^ 2 + B ^ 2 * b ^ 2) + 4 * δ ^ 2 := by
    dsimp [d']
    nlinarith [sq_nonneg (d + h * b), sq_nonneg (d - h * b - δ),
      mul_le_mul_of_nonneg_right hhs (sq_nonneg b), sq_nonneg δ]
  have hE : E' ≤ M * E + 4 * δ ^ 2 := by
    dsimp only [E', E, M]
    nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg c), mul_nonneg (sq_nonneg B) (sq_nonneg d),
      sq_nonneg a, sq_nonneg b, mul_nonneg (sq_nonneg B) (sq_nonneg a),
      mul_nonneg (sq_nonneg B) (sq_nonneg b)]
  have hA : A = A' - a * δ := by dsimp [A, A', c', d']; ring
  have hEI : E' ≤ J * A' - J * a * δ + (M * C) * f ^ 2 + 4 * δ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hI hM.le
    change M * E ≤ M * (K * A + C * f ^ 2) at h
    rw [hA] at h
    dsimp only [J]
    nlinarith only [hE, h]
  have hY : -J * a * δ ≤ (E' + J ^ 2 * δ ^ 2) / 2 := by
    have hsq := sq_nonneg (a + J * δ)
    dsimp only [E']
    nlinarith [sq_nonneg b, sq_nonneg c', sq_nonneg d']
  change E' ≤ 2 * J * A' + (2 * M * C) * f ^ 2 + (8 + J ^ 2) * δ ^ 2
  nlinarith only [hEI, hY]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_distortion_constants_after_boundary_shear
