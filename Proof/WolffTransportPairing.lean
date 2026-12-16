import Proof.WolffCellFinalEstimate

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- Alternating transport pairing after the weighted integration by parts. -/
noncomputable def transportAlternating {p : ℝ} (hp : 1 < p) (a v : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..period p, cellWeight hp s * B22 hp s * (a s * deriv v s - deriv a s * v s)

/-- The alternating transport matrix on the two fundamental modes. -/
theorem transportAlternating_fundamental_pair {p : ℝ} (hp : 1 < p) :
    transportAlternating hp (profile hp) (profile hp) = 0 ∧
    transportAlternating hp (velocity hp) (velocity hp) = 0 ∧
    transportAlternating hp (profile hp) (velocity hp) = -(Real.pi * p) ∧
    transportAlternating hp (velocity hp) (profile hp) = Real.pi * p := by
  have hw : deriv (profile hp) = velocity hp := funext fun s => (profile_hasDerivAt hp s).deriv
  have hv : deriv (velocity hp) = acceleration hp := funext fun s => (velocity_hasDerivAt hp s).deriv
  have he : (∫ s in (0 : ℝ)..period p, cellWeight hp s * B22 hp s * (profile hp s * acceleration hp s - velocity hp s ^ 2)) = -(Real.pi * p) := by
    calc
      _ = ∫ _ in (0 : ℝ)..period p, -(p - 1) := by
        apply intervalIntegral.integral_congr
        intro s _
        exact weighted_wronskian hp s
      _ = -(Real.pi * p) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, period]
        have hn : p - 1 ≠ 0 := by linarith
        field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold transportAlternating
    have hz : (fun s => cellWeight hp s * B22 hp s * (profile hp s * deriv (profile hp) s - deriv (profile hp) s * profile hp s)) = 0 := by funext s; change _ = 0; ring
    rw [hz]
    change (∫ _ in (0 : ℝ)..period p, (0 : ℝ)) = 0
    exact intervalIntegral.integral_zero
  · unfold transportAlternating
    have hz : (fun s => cellWeight hp s * B22 hp s * (velocity hp s * deriv (velocity hp) s - deriv (velocity hp) s * velocity hp s)) = 0 := by funext s; change _ = 0; ring
    rw [hz]
    change (∫ _ in (0 : ℝ)..period p, (0 : ℝ)) = 0
    exact intervalIntegral.integral_zero
  · simpa only [transportAlternating, hw, hv, pow_two] using he
  · have hneg : transportAlternating hp (velocity hp) (profile hp) = -transportAlternating hp (profile hp) (velocity hp) := by
      unfold transportAlternating
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro s _
      ring
    rw [hneg]
    simpa only [transportAlternating, hw, hv, neg_neg, pow_two] using congrArg Neg.neg he

/-- Second transport differential expression in the manuscript. -/
noncomputable def transportC2 {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  p * B12 hp s * v s + 2 * B22 hp s * deriv v s + deriv (B22 hp) s * v s

/-- Periodic integration by parts converts the C₂ pairing to the alternating form. -/
theorem transportC2_pairing_eq_alternating {p : ℝ} (hp : 1 < p) (a v : ℝ → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hap : Function.Periodic a (period p)) (hvp : Function.Periodic v (period p)) :
    cellPair hp a (transportC2 hp v) = transportAlternating hp a v := by
  let m := cellWeight hp
  let b := B22 hp
  let g : ℝ → ℝ := fun s => a s * m s * b s * v s
  have hms : ContDiff ℝ (⊤ : ℕ∞) m := (cellWeight_smooth hp).of_le le_top
  have hbs : ContDiff ℝ (⊤ : ℕ∞) b := (B22_smooth hp).of_le le_top
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := ((ha.mul hms).mul hbs).mul hv
  have hgp : Function.Periodic g (period p) := by
    intro s
    simp [g, m, b, hap s, hvp s, cellWeight_periodic hp, B22_periodic hp]
  have hgd : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hgs).2.continuous
  have hgi : (∫ s in (0 : ℝ)..period p, deriv g s) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := period p)
      (f := g) (f' := deriv g) (fun s _ => ((hgs.differentiable (by simp)) s).hasDerivAt)
      (hgd.intervalIntegrable _ _)
    have hp0 := hgp 0
    simp only [zero_add] at hp0
    rw [hp0, sub_self] at h
    exact h
  have hpoint (s : ℝ) : cellWeight hp s * a s * transportC2 hp v s -
      cellWeight hp s * B22 hp s * (a s * deriv v s - deriv a s * v s) = deriv g s := by
    have hh := ((((ha.differentiable (by simp)) s).hasDerivAt.mul ((hms.differentiable (by simp)) s).hasDerivAt).mul
      ((hbs.differentiable (by simp)) s).hasDerivAt).mul ((hv.differentiable (by simp)) s).hasDerivAt
    have hgd' := hh.deriv
    change deriv g s = _ at hgd'
    have hbal := cellWeight_derivative_balance hp s
    dsimp [m, b] at hgd'
    dsimp [transportC2]
    linear_combination -hgd' - a s * v s * hbal
  have hc : Continuous (transportC2 hp v) := by
    change Continuous (fun s => p * B12 hp s * v s + 2 * B22 hp s * deriv v s + deriv (B22 hp) s * v s)
    exact (((continuous_const.mul (B12_smooth hp).continuous).mul hv.continuous).add
      ((continuous_const.mul (B22_smooth hp).continuous).mul (contDiff_infty_iff_deriv.mp hv).2.continuous)).add
      ((contDiff_infty_iff_deriv.mp hbs).2.continuous.mul hv.continuous)
  have hi₁ := cellPair_integrable hp ha.continuous hc
  have hi₂ : IntervalIntegrable (fun s => cellWeight hp s * B22 hp s * (a s * deriv v s - deriv a s * v s)) volume 0 (period p) :=
    (((cellWeight_smooth hp).continuous.mul (B22_smooth hp).continuous).mul
      ((ha.continuous.mul (contDiff_infty_iff_deriv.mp hv).2.continuous).sub
       ((contDiff_infty_iff_deriv.mp ha).2.continuous.mul hv.continuous))).intervalIntegrable _ _
  have he : cellPair hp a (transportC2 hp v) - transportAlternating hp a v = 0 := by
    unfold cellPair transportAlternating
    rw [← intervalIntegral.integral_sub hi₁ hi₂]
    calc
      _ = ∫ s in (0 : ℝ)..period p, deriv g s := by
        apply intervalIntegral.integral_congr
        intro s _
        exact hpoint s
      _ = 0 := hgi
  exact sub_eq_zero.mp he

/-- Exact C₂ transport matrix on the two null modes. -/
theorem transportC2_fundamental_pair {p : ℝ} (hp : 1 < p) :
    cellPair hp (profile hp) (transportC2 hp (profile hp)) = 0 ∧
    cellPair hp (velocity hp) (transportC2 hp (velocity hp)) = 0 ∧
    cellPair hp (profile hp) (transportC2 hp (velocity hp)) = -(Real.pi * p) ∧
    cellPair hp (velocity hp) (transportC2 hp (profile hp)) = Real.pi * p := by
  have hw : ContDiff ℝ (⊤ : ℕ∞) (profile hp) := (profile_smooth hp).of_le le_top
  have hv : ContDiff ℝ (⊤ : ℕ∞) (velocity hp) := (velocity_smooth hp).of_le le_top
  rw [transportC2_pairing_eq_alternating hp _ _ hw hw (profile_periodic hp) (profile_periodic hp),
      transportC2_pairing_eq_alternating hp _ _ hv hv (velocity_periodic hp) (velocity_periodic hp),
      transportC2_pairing_eq_alternating hp _ _ hw hv (profile_periodic hp) (velocity_periodic hp),
      transportC2_pairing_eq_alternating hp _ _ hv hw (velocity_periodic hp) (profile_periodic hp)]
  exact transportAlternating_fundamental_pair hp

/-- First transport differential expression. -/
noncomputable def transportC1 {p : ℝ} (hp : 1 < p) (v : ℝ → ℝ) (s : ℝ) : ℝ :=
  p * B11 hp s * v s + 2 * B12 hp s * deriv v s + deriv (B12 hp) s * v s

/-- The weighted, integrated form of the first transport pairing. -/
theorem transportC1_pairing_integrated {p : ℝ} (hp : 1 < p) (a v : ℝ → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hap : Function.Periodic a (period p)) (hvp : Function.Periodic v (period p)) :
    cellPair hp a (transportC1 hp v) =
      ∫ s in (0 : ℝ)..period p, cellWeight hp s *
        (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * a s * v s +
          B12 hp s * (a s * deriv v s - deriv a s * v s)) := by
  let m := cellWeight hp
  let b := B12 hp
  let g : ℝ → ℝ := fun s => a s * m s * b s * v s
  have hms : ContDiff ℝ (⊤ : ℕ∞) m := (cellWeight_smooth hp).of_le le_top
  have hbs : ContDiff ℝ (⊤ : ℕ∞) b := (B12_smooth hp).of_le le_top
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := ((ha.mul hms).mul hbs).mul hv
  have hgp : Function.Periodic g (period p) := by
    intro s
    simp [g, m, b, hap s, hvp s, cellWeight_periodic hp, B12_periodic hp]
  have hgd : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hgs).2.continuous
  have hgi : (∫ s in (0 : ℝ)..period p, deriv g s) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := period p)
      (f := g) (f' := deriv g) (fun s _ => ((hgs.differentiable (by simp)) s).hasDerivAt)
      (hgd.intervalIntegrable _ _)
    have hp0 := hgp 0
    simp only [zero_add] at hp0
    rw [hp0, sub_self] at h
    exact h
  have hpoint (s : ℝ) : cellWeight hp s * a s * transportC1 hp v s -
      cellWeight hp s * (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * a s * v s +
          B12 hp s * (a s * deriv v s - deriv a s * v s)) = deriv g s := by
    have hh := ((((ha.differentiable (by simp)) s).hasDerivAt.mul ((hms.differentiable (by simp)) s).hasDerivAt).mul
      ((hbs.differentiable (by simp)) s).hasDerivAt).mul ((hv.differentiable (by simp)) s).hasDerivAt
    have hgd' := hh.deriv
    change deriv g s = _ at hgd'
    have hbal := cellWeight_derivative_balance hp s
    have hn : B22 hp s ≠ 0 := (B22_pos hp s).ne'
    dsimp [m, b] at hgd'
    dsimp [transportC1]
    field_simp
    linear_combination -B22 hp s * hgd' - a s * v s * B12 hp s * hbal
  have hc : Continuous (transportC1 hp v) := by
    change Continuous (fun s => p * B11 hp s * v s + 2 * B12 hp s * deriv v s + deriv (B12 hp) s * v s)
    exact (((continuous_const.mul (B11_smooth hp).continuous).mul hv.continuous).add
      ((continuous_const.mul (B12_smooth hp).continuous).mul (contDiff_infty_iff_deriv.mp hv).2.continuous)).add
      ((contDiff_infty_iff_deriv.mp hbs).2.continuous.mul hv.continuous)
  have hi₁ := cellPair_integrable hp ha.continuous hc
  have hdiv : Continuous (fun s => B12 hp s ^ 2 / B22 hp s) :=
    ((B12_smooth hp).continuous.pow 2).div (B22_smooth hp).continuous (fun s => (B22_pos hp s).ne')
  have hi₂ : IntervalIntegrable (fun s => cellWeight hp s *
      (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * a s * v s +
        B12 hp s * (a s * deriv v s - deriv a s * v s))) volume 0 (period p) :=
    ((cellWeight_smooth hp).continuous.mul
      ((((continuous_const.mul ((B11_smooth hp).continuous.sub hdiv)).mul ha.continuous).mul hv.continuous).add
       ((B12_smooth hp).continuous.mul ((ha.continuous.mul (contDiff_infty_iff_deriv.mp hv).2.continuous).sub
        ((contDiff_infty_iff_deriv.mp ha).2.continuous.mul hv.continuous))))).intervalIntegrable _ _
  have he : cellPair hp a (transportC1 hp v) -
      (∫ s in (0 : ℝ)..period p, cellWeight hp s *
        (p * (B11 hp s - B12 hp s ^ 2 / B22 hp s) * a s * v s +
          B12 hp s * (a s * deriv v s - deriv a s * v s))) = 0 := by
    unfold cellPair
    rw [← intervalIntegral.integral_sub hi₁ hi₂]
    calc
      _ = ∫ s in (0 : ℝ)..period p, deriv g s := by
        apply intervalIntegral.integral_congr
        intro s _
        exact hpoint s
      _ = 0 := hgi
  exact sub_eq_zero.mp he

#print axioms transportC1_pairing_integrated
#print axioms transportC2_fundamental_pair
#print axioms transportC2_pairing_eq_alternating
#print axioms transportAlternating_fundamental_pair
end PLaplaceGenus.Wolff
