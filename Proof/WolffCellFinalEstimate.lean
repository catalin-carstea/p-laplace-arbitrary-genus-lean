import Proof.WolffCellVariationProperties

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- The normalized cell solution and its derivative are bounded uniformly by the forcing L¹ norm. -/
theorem normalized_cell_solution_C1_L1_bound {p : ℝ} (hp : 1 < p) :
    ∃ C ≥ 0, ∀ (u F : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) F →
      Function.Periodic F (period p) →
      (∫ s in (0 : ℝ)..period p, cellWeight hp s * profile hp s * F s = 0) →
      (∫ s in (0 : ℝ)..period p, cellWeight hp s * velocity hp s * F s = 0) →
      (∀ s, cellOperator hp u s = F s) →
      cellPair hp u (profile hp) = 0 → cellPair hp u (velocity hp) = 0 →
      ∀ s ∈ Icc 0 (period p),
      |u s| ≤ C * ∫ t in (0 : ℝ)..period p, |F t| ∧
      |deriv u s| ≤ C * ∫ t in (0 : ℝ)..period p, |F t| := by
  obtain ⟨C₁, hC₁, hvar⟩ := variationSolution_C1_bound hp
  obtain ⟨C₂, hC₂, hnorm⟩ := normalized_C1_bound hp
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun u F hu hF hper horth₁ horth₂ hsol hu₁ hu₂ s hs => ?_⟩
  have hL : 0 ≤ ∫ t in (0 : ℝ)..period p, |F t| := intervalIntegral.integral_nonneg (period_pos hp).le (fun _ _ => abs_nonneg _)
  obtain ⟨hv, hvp, hve⟩ := variationSolution_regular_periodic_solution hp F hF hper horth₁ horth₂
  obtain ⟨hn, _, hne, hn₁, hn₂⟩ := normalized_solution hp (variationSolution hp F) F hv hvp hve
  have he : u = normalized hp (variationSolution hp F) :=
    normalized_cell_solution_unique hp u _ F hu hn hsol hne hu₁ hu₂ hn₁ hn₂
  rw [he]
  have hb := hnorm (variationSolution hp F) (C₁ * ∫ t in (0 : ℝ)..period p, |F t|)
    (mul_nonneg hC₁ hL) (hv.differentiable (by simp)) (hvar F hF.continuous) s hs
  simpa only [mul_assoc] using hb

/-- A uniform L¹ forcing bound implies an integrated L² bound. -/
theorem interval_square_bound_of_L1 (T C : ℝ) (hT : 0 < T) (hC : 0 ≤ C)
    (f F : ℝ → ℝ) (hf : Continuous f) (hF : Continuous F)
    (hb : ∀ s ∈ Icc 0 T, |f s| ≤ C * ∫ t in (0 : ℝ)..T, |F t|) :
    (∫ s in (0 : ℝ)..T, f s ^ 2) ≤ (T ^ 2 * C ^ 2) * ∫ s in (0 : ℝ)..T, F s ^ 2 := by
  let L := ∫ t in (0 : ℝ)..T, |F t|
  have hL : 0 ≤ L := intervalIntegral.integral_nonneg hT.le (fun _ _ => abs_nonneg _)
  have hsquare : ∀ s ∈ Icc 0 T, f s ^ 2 ≤ (C * L) ^ 2 := by
    intro s hs
    have hh := (sq_le_sq₀ (abs_nonneg (f s)) (mul_nonneg hC hL)).2 (hb s hs)
    simpa only [sq_abs] using hh
  have hi := intervalIntegral.integral_mono_on hT.le ((hf.pow 2).intervalIntegrable 0 T)
    (continuous_const.intervalIntegrable (μ := volume) 0 T) hsquare
  have hL2 := interval_L1_sq_le_L2 T hT F hF
  have hm := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hT.le (sq_nonneg C))
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi
  change (∫ s in (0 : ℝ)..T, f s ^ 2) ≤ T * (C * L) ^ 2 at hi
  dsimp [L] at hi
  nlinarith

/-- Forcing-only L² bounds for the normalized solution and its first two derivatives. -/
theorem normalized_cell_solution_H2_bound {p : ℝ} (hp : 1 < p) :
    ∃ C ≥ 0, ∀ (u F : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u → ContDiff ℝ (⊤ : ℕ∞) F →
      Function.Periodic F (period p) →
      (∫ s in (0 : ℝ)..period p, cellWeight hp s * profile hp s * F s = 0) →
      (∫ s in (0 : ℝ)..period p, cellWeight hp s * velocity hp s * F s = 0) →
      (∀ s, cellOperator hp u s = F s) →
      cellPair hp u (profile hp) = 0 → cellPair hp u (velocity hp) = 0 →
      (∫ s in (0 : ℝ)..period p, u s ^ 2) +
      (∫ s in (0 : ℝ)..period p, deriv u s ^ 2) +
      (∫ s in (0 : ℝ)..period p, deriv (deriv u) s ^ 2) ≤
      C * ∫ s in (0 : ℝ)..period p, F s ^ 2 := by
  obtain ⟨C, hC, hpoint⟩ := normalized_cell_solution_C1_L1_bound hp
  obtain ⟨K, hK, hsecond⟩ := cell_second_derivative_L2_reduction hp
  let B := (period p) ^ 2 * C ^ 2
  have hB : 0 ≤ B := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine ⟨2 * B + K * (1 + 2 * B), by positivity, fun u F hu hF hper horth₁ horth₂ hsol hu₁ hu₂ => ?_⟩
  have hd : Continuous (deriv u) := (contDiff_infty_iff_deriv.mp hu).2.continuous
  have hb := hpoint u F hu hF hper horth₁ horth₂ hsol hu₁ hu₂
  have hzero : (∫ s in (0 : ℝ)..period p, u s ^ 2) ≤ B * ∫ s in (0 : ℝ)..period p, F s ^ 2 :=
    interval_square_bound_of_L1 (period p) C (period_pos hp) hC u F hu.continuous hF.continuous (fun s hs => (hb s hs).1)
  have hone : (∫ s in (0 : ℝ)..period p, deriv u s ^ 2) ≤ B * ∫ s in (0 : ℝ)..period p, F s ^ 2 :=
    interval_square_bound_of_L1 (period p) C (period_pos hp) hC (deriv u) F hd hF.continuous (fun s hs => (hb s hs).2)
  have htwo := hsecond u F hu hF.continuous hsol
  have hmult := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left hone (∫ s in (0 : ℝ)..period p, F s ^ 2)) hzero) hK
  nlinarith

#print axioms normalized_cell_solution_H2_bound
#print axioms interval_square_bound_of_L1
#print axioms normalized_cell_solution_C1_L1_bound
end PLaplaceGenus.Wolff
