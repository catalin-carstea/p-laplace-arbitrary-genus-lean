import Proof.WolffCellUniqueness

open Filter Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- Compact-period coefficient control for the second derivative. This is the
pointwise step used to upgrade an H¹ bound and an L² forcing bound to H². -/
theorem cell_second_derivative_pointwise_bound {p : ℝ} (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u F : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) u →
      (∀ s, cellOperator hp u s = F s) → ∀ s ∈ Icc 0 (period p),
      |deriv (deriv u) s| ≤ C * (|F s| + |deriv u s| + |u s|) := by
  have h12s : ContDiff ℝ (⊤ : ℕ∞) (B12 hp) := (B12_smooth hp).of_le le_top
  have h22s : ContDiff ℝ (⊤ : ℕ∞) (B22 hp) := (B22_smooth hp).of_le le_top
  have h11 : Continuous (B11 hp) := (B11_smooth hp).continuous
  have h12 : Continuous (B12 hp) := h12s.continuous
  have h22 : Continuous (B22 hp) := h22s.continuous
  have h12' : Continuous (deriv (B12 hp)) := (contDiff_infty_iff_deriv.mp h12s).2.continuous
  have h22' : Continuous (deriv (B22 hp)) := (contDiff_infty_iff_deriv.mp h22s).2.continuous
  have hn : ∀ s, B22 hp s ≠ 0 := fun s => (B22_pos hp s).ne'
  have hA : Continuous (odeA hp) := ((continuous_const.mul h12).add h22').neg.div h22 hn
  have hB : Continuous (odeB hp) := ((continuous_const.mul h11).add h12').neg.div h22 hn
  have hC : Continuous (fun s => (B22 hp s)⁻¹) := h22.inv₀ hn
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := period p)).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := period p)).exists_bound_of_continuousOn hB.continuousOn
  obtain ⟨K₃, hK₃⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := period p)).exists_bound_of_continuousOn hC.continuousOn
  let C := max 0 (max K₁ (max K₂ K₃))
  have hC0 : 0 ≤ C := le_max_left _ _
  have hC₁ : K₁ ≤ C := (le_max_left K₁ _).trans (le_max_right 0 _)
  have hC₂ : K₂ ≤ C := (le_max_left K₂ K₃).trans ((le_max_right K₁ _).trans (le_max_right 0 _))
  have hC₃ : K₃ ≤ C := (le_max_right K₂ K₃).trans ((le_max_right K₁ _).trans (le_max_right 0 _))
  refine ⟨C, hC0, fun u F hu hF s hs => ?_⟩
  have heq : deriv (deriv u) s = (B22 hp s)⁻¹ * F s + odeA hp s * deriv u s + odeB hp s * u s := by
    have h := hF s
    rw [cellOperator_expanded hp u hu] at h
    dsimp [odeA, odeB]
    field_simp [hn s]
    linarith
  rw [heq]
  have hboundA : |odeA hp s| ≤ C := by simpa only [Real.norm_eq_abs] using (hK₁ s hs).trans hC₁
  have hboundB : |odeB hp s| ≤ C := by simpa only [Real.norm_eq_abs] using (hK₂ s hs).trans hC₂
  have hboundC : |(B22 hp s)⁻¹| ≤ C := by simpa only [Real.norm_eq_abs] using (hK₃ s hs).trans hC₃
  calc
    _ ≤ |(B22 hp s)⁻¹ * F s| + |odeA hp s * deriv u s| + |odeB hp s * u s| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |(B22 hp s)⁻¹| * |F s| + |odeA hp s| * |deriv u s| + |odeB hp s| * |u s| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ C * |F s| + C * |deriv u s| + C * |u s| := by
      gcongr
    _ = C * (|F s| + |deriv u s| + |u s|) := by ring

#print axioms cell_second_derivative_pointwise_bound
end PLaplaceGenus.Wolff
