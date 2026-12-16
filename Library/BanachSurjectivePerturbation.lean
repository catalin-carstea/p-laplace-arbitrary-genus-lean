import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section

open Filter Function
open scoped Topology BigOperators

namespace PLaplaceGenus

/-- Approximate preimages with geometric contraction and controlled size produce
exact preimages by summing successive corrections in the Banach domain. -/
theorem exists_preimage_norm_le_of_half_error {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : X →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ y, ∃ x, ‖y - L x‖ ≤ (1 / 2 : ℝ) * ‖y‖ ∧ ‖x‖ ≤ C * ‖y‖) :
    ∀ y, ∃ x, L x = y ∧ ‖x‖ ≤ 2 * C * ‖y‖ := by
  choose g hg using hg
  intro y
  let h (z : Y) := z - L (g z)
  have hle : ∀ z, ‖h z‖ ≤ (1 / 2 : ℝ) * ‖z‖ := fun z => (hg z).1
  have hnle : ∀ n : ℕ, ‖h^[n] y‖ ≤ (1 / 2 : ℝ) ^ n * ‖y‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n IH =>
      rw [iterate_succ']
      exact (hle _).trans (by rw [pow_succ', mul_assoc]; gcongr)
  let u (n : ℕ) := g (h^[n] y)
  have ule (n : ℕ) : ‖u n‖ ≤ (1 / 2 : ℝ) ^ n * (C * ‖y‖) := by
    calc
      ‖u n‖ ≤ C * ‖h^[n] y‖ := (hg _).2
      _ ≤ C * ((1 / 2) ^ n * ‖y‖) := mul_le_mul_of_nonneg_left (hnle n) hC
      _ = _ := by ring
  have hs := Summable.mul_right (C * ‖y‖) summable_geometric_two
  have hsu : Summable fun n => ‖u n‖ := .of_nonneg_of_le (fun n => norm_nonneg _) ule hs
  let x := ∑' n, u n
  have hb : ‖x‖ ≤ 2 * C * ‖y‖ := by
    calc
      ‖x‖ ≤ ∑' n, ‖u n‖ := norm_tsum_le_tsum_norm hsu
      _ ≤ ∑' n, (1 / 2 : ℝ) ^ n * (C * ‖y‖) := hsu.tsum_le_tsum ule hs
      _ = _ := by rw [tsum_mul_right, tsum_geometric_two, mul_assoc]
  have hsum (n : ℕ) : L (∑ i ∈ Finset.range n, u i) = y - h^[n] y := by
    induction n with
    | zero => simp
    | succ n IH => rw [Finset.sum_range_succ, L.map_add, IH, iterate_succ_apply', sub_add]
  have hL : Tendsto (fun n => L (∑ i ∈ Finset.range n, u i)) atTop (𝓝 (L x)) :=
    (L.continuous.tendsto x).comp hsu.of_norm.hasSum.tendsto_sum_nat
  simp only [hsum] at hL
  have h0 : Tendsto (fun n => h^[n] y) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) hnle ?_
    rw [← zero_mul ‖y‖]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul tendsto_const_nhds
  have he := tendsto_nhds_unique hL (tendsto_const_nhds.sub h0)
  exact ⟨x, by simpa only [sub_zero] using he, hb⟩

/-- Surjectivity of a bounded operator between Banach spaces persists under
sufficiently small operator-norm perturbation. -/
theorem exists_surjective_perturbation_radius {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (L : X →L[ℝ] Y) (hL : Surjective L) :
    ∃ δ > 0, ∀ B : X →L[ℝ] Y, ‖B‖ ≤ δ → Surjective (L + B) := by
  obtain ⟨C, hC, hpre⟩ := L.exists_preimage_norm_le hL
  let δ := (2 * C)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδC : δ * C = 1 / 2 := by dsimp [δ]; field_simp
  refine ⟨δ, hδ, fun B hB y => ?_⟩
  have happrox (z : Y) :
      ∃ w, ‖z - (L + B) w‖ ≤ (1 / 2 : ℝ) * ‖z‖ ∧ ‖w‖ ≤ C * ‖z‖ := by
    obtain ⟨w, hw, hN⟩ := hpre z
    refine ⟨w, ?_, hN⟩
    calc
      ‖z - (L + B) w‖ = ‖B w‖ := by rw [add_apply, hw, sub_add_cancel_left, norm_neg]
      _ ≤ ‖B‖ * ‖w‖ := B.le_opNorm w
      _ ≤ δ * (C * ‖z‖) := mul_le_mul hB hN (norm_nonneg _) hδ.le
      _ = 1 / 2 * ‖z‖ := by rw [← mul_assoc, hδC]

  obtain ⟨x, h, _⟩ := exists_preimage_norm_le_of_half_error (L + B) hC.le happrox y
  exact ⟨x, h⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surjective_perturbation_radius
