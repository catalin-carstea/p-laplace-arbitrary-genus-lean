import Proof.WolffCarleman
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

open scoped InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The scaled Sobolev norm of the derivatives used by the coframe
Carleman proof, with each mixed derivative counted once. -/
noncomputable def coframeScaledH2Norm (X Y : Module.End ℝ V) (h : ℝ) (v : V) : ℝ :=
  Real.sqrt (‖v‖ ^ 2 + h ^ 2 * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2) +
    h ^ 4 * (‖(X ^ 2) v‖ ^ 2 + ‖(X * Y) v‖ ^ 2 + ‖(Y ^ 2) v‖ ^ 2))

/-- The scaled H² estimate follows on the common test space from the
coframe commutator and the bounded affine multiplier. Its constant is
independent of the convexification parameter and wavelength. -/
theorem adapted_carleman_scaledH2_estimate (X Y A : Module.End ℝ V) (h L c M C : ℝ)
    (hh : 0 < h) (hL : 0 ≤ L) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hXA : X * A - A * X = -L • 1)
    (hYA : Commute Y A) (hYX : Commute Y X)
    (hX : ∀ u v, ⟪X u, v⟫_ℝ = -⟪u, X v⟫_ℝ)
    (hY : ∀ u v, ⟪Y u, v⟫_ℝ = -⟪u, Y v⟫_ℝ)
    (hA : ∀ u v, ⟪A u, v⟫_ℝ = ⟪u, A v⟫_ℝ)
    (hAm : ∀ v, h * ‖A v‖ ≤ M * ‖v‖)
    (hc : h ^ 2 * |c| ≤ C) (v : V) :
    let S := X ^ 2 + Y ^ 2 + A ^ 2 - c • (1 : Module.End ℝ V)
    let K := (2 : ℝ) • (A * X) - L • (1 : Module.End ℝ V)
    coframeScaledH2Norm X Y h v ≤
      2 * (1 + M ^ 2 + C) * (h ^ 2 * ‖(S + K) v‖ + ‖v‖) := by
  intro S K
  let Δ := X ^ 2 + Y ^ 2
  let N := h ^ 2 * ‖(S + K) v‖ + ‖v‖
  let B := 1 + M ^ 2 + C
  have hN : 0 ≤ N := by
    dsimp [N]
    positivity
  have hB : 1 ≤ B := by
    dsimp [B]
    linarith [sq_nonneg M]
  have hmix := adapted_carleman_norm_sq X Y A L c hXA hYA hYX hX hY hA v
  change ‖(S + K) v‖ ^ 2 = ‖S v‖ ^ 2 + ‖K v‖ ^ 2 +
    4 * L * ‖X v‖ ^ 2 + 4 * L * ‖A v‖ ^ 2 at hmix
  have hSv : ‖S v‖ ≤ ‖(S + K) v‖ := by
    have hv : ‖S v‖ ^ 2 ≤ ‖(S + K) v‖ ^ 2 := by
      rw [hmix]
      nlinarith [sq_nonneg ‖K v‖,
        mul_nonneg hL (sq_nonneg ‖X v‖), mul_nonneg hL (sq_nonneg ‖A v‖)]
    nlinarith [norm_nonneg (S v), norm_nonneg ((S + K) v)]
  have hAA : h ^ 2 * ‖(A ^ 2) v‖ ≤ M ^ 2 * ‖v‖ := by
    rw [pow_two A, mul_apply_eq_comp]
    calc
      h ^ 2 * ‖A (A v)‖ = h * (h * ‖A (A v)‖) := by ring
      _ ≤ h * (M * ‖A v‖) := mul_le_mul_of_nonneg_left (hAm (A v)) hh.le
      _ = M * (h * ‖A v‖) := by ring
      _ ≤ M * (M * ‖v‖) := mul_le_mul_of_nonneg_left (hAm v) hM
      _ = M ^ 2 * ‖v‖ := by ring
  have hΔeq : Δ v = (S v - (A ^ 2) v) + c • v := by
    simp only [S, Δ, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self]
    abel
  have hΔ : h ^ 2 * ‖Δ v‖ ≤ B * N := by
    have hTriangle : ‖Δ v‖ ≤ ‖S v‖ + ‖(A ^ 2) v‖ + |c| * ‖v‖ := by
      rw [hΔeq]
      calc
        ‖(S v - (A ^ 2) v) + c • v‖ ≤ ‖S v - (A ^ 2) v‖ + ‖c • v‖ := norm_add_le _ _
        _ ≤ ‖S v‖ + ‖(A ^ 2) v‖ + |c| * ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add_left (norm_sub_le _ _) _
    calc
      h ^ 2 * ‖Δ v‖ ≤ h ^ 2 * (‖S v‖ + ‖(A ^ 2) v‖ + |c| * ‖v‖) :=
        mul_le_mul_of_nonneg_left hTriangle (sq_nonneg _)
      _ ≤ h ^ 2 * ‖(S + K) v‖ + (M ^ 2 + C) * ‖v‖ := by
        have hs := mul_le_mul_of_nonneg_left hSv (sq_nonneg h)
        have hc' := mul_le_mul_of_nonneg_right hc (norm_nonneg v)
        nlinarith only [hs, hc', hAA]
      _ ≤ B * N := by
        have hBQ := mul_le_mul_of_nonneg_right hB
          (show 0 ≤ h ^ 2 * ‖(S + K) v‖ by positivity)
        have hBV := mul_le_mul_of_nonneg_right (show M ^ 2 + C ≤ B by dsimp [B]; linarith)
          (norm_nonneg v)
        dsimp only [N]
        nlinarith only [hBQ, hBV]
  have hV : ‖v‖ ≤ B * N := by
    calc
      ‖v‖ ≤ N := le_add_of_nonneg_left (by positivity)
      _ = 1 * N := by rw [one_mul]
      _ ≤ B * N := mul_le_mul_of_nonneg_right hB hN
  have hDeriv := scaled_derivatives_sq_le X Y h hX hY hYX.symm v
  change h ^ 2 * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2) +
    h ^ 4 * (‖(X ^ 2) v‖ ^ 2 + 2 * ‖(X * Y) v‖ ^ 2 + ‖(Y ^ 2) v‖ ^ 2) ≤
      ‖v‖ ^ 2 / 2 + 3 * (h ^ 2 * ‖Δ v‖) ^ 2 / 2 at hDeriv
  have hDeriv' :
      ‖v‖ ^ 2 + h ^ 2 * (‖X v‖ ^ 2 + ‖Y v‖ ^ 2) +
        h ^ 4 * (‖(X ^ 2) v‖ ^ 2 + ‖(X * Y) v‖ ^ 2 + ‖(Y ^ 2) v‖ ^ 2) ≤
      (2 * B * N) ^ 2 := by
    have hx : ‖v‖ ^ 2 ≤ (B * N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hV _
    have hy : (h ^ 2 * ‖Δ v‖) ^ 2 ≤ (B * N) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hΔ _
    nlinarith only [hDeriv, hx, hy, mul_nonneg (show 0 ≤ h ^ 4 by positivity)
      (sq_nonneg ‖(X * Y) v‖), sq_nonneg (B * N)]
  exact (Real.sqrt_le_left (mul_nonneg (by linarith) hN)).2 hDeriv'

#print axioms adapted_carleman_scaledH2_estimate

end PLaplaceGenus.Wolff
