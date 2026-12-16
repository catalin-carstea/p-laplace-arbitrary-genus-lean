import TauCeti.Analysis.Calculus.ContDiff.IntervalExtension

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

/-- One prescribed endpoint jet, with all strictly lower derivatives
uniformly small. This uses the scalar endpoint Borel construction of
Tau Ceti's `Analysis.Calculus.ContDiff.IntervalExtension`. -/
theorem exists_small_scalarEndpointJet (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧
      (∀ m < k, ∀ x, ‖iteratedFDeriv ℝ m g x‖ ≤ ε) ∧
      ∀ m, iteratedDeriv m g 0 = if m = k then 1 else 0 := by
  obtain ⟨u, hu, hujet⟩ :=
    TauCeti.exists_smooth_endpoint_jets (fun m : ℕ ↦ if m = k then (1 : ℝ) else 0)
  let β : ContDiffBump (0 : ℝ) := default
  let φ : ℝ → ℝ := fun x ↦ β x • u x
  have hφ : ContDiff ℝ ∞ φ := β.contDiff.smul hu
  have hsupp : HasCompactSupport φ := β.hasCompactSupport.smul_right
  have hφu : φ =ᶠ[𝓝 0] u := by
    filter_upwards [β.eventuallyEq_one] with x hx
    simp only [φ, hx, Pi.one_apply, one_smul]
  have hjet (m : ℕ) := (hφu.iteratedDeriv_eq m).trans (hujet m)
  obtain ⟨B, hB0, hB⟩ := hsupp.exists_bound_iteratedFDeriv hφ k
  let C := 1 + B
  have hC : 0 < C := by dsimp only [C]; linarith
  let r := min 1 (ε / C)
  have hr : 0 < r := lt_min zero_lt_one (div_pos hε hC)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrC : r * C ≤ ε := (le_div_iff₀ hC).mp (min_le_right 1 (ε / C))
  let g : ℝ → ℝ := fun x ↦ r ^ k • φ (r⁻¹ * x)
  have hg : ContDiff ℝ ∞ g := (hφ.comp (contDiff_const.mul contDiff_id)).const_smul (r ^ k)
  have hgsupp : HasCompactSupport g := by
    change HasCompactSupport ((r ^ k) • (fun x : ℝ ↦ φ (r⁻¹ • x)))
    exact (hsupp.comp_smul (inv_ne_zero hr.ne')).smul_left
  have hderiv (m : ℕ) (x : ℝ) :
      iteratedFDeriv ℝ m g x =
        (r ^ k * (r⁻¹) ^ m) • iteratedFDeriv ℝ m φ (r⁻¹ * x) := by
    have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hc : ContDiff ℝ ∞ (fun y : ℝ ↦ φ (r⁻¹ • y)) :=
      hφ.comp ((contDiff_id : ContDiff ℝ ∞ (id : ℝ → ℝ)).const_smul r⁻¹)
    have hgdef : g = (fun x ↦ r ^ k • φ (r⁻¹ • x)) := rfl
    rw [hgdef, iteratedFDeriv_const_smul_apply' (i := m) (a := r ^ k)
      (hc.of_le hm).contDiffAt, iteratedFDeriv_comp_const_smul r⁻¹ (hφ.of_le hm)]
    simp only [smul_smul, smul_eq_mul]
  refine ⟨g, hg, hgsupp, ?_, ?_⟩
  · intro m hm x
    have hfactor : r ^ k * (r⁻¹) ^ m = r ^ (k - m) := by
      rw [pow_sub₀ r hr.ne' hm.le, inv_pow]
    have hpow : r ^ (k - m) ≤ r := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one hr.le hr1 (show 1 ≤ k - m by omega)
    rw [hderiv, hfactor, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hr.le _)]
    calc
      r ^ (k - m) * ‖iteratedFDeriv ℝ m φ (r⁻¹ * x)‖ ≤ r ^ (k - m) * C :=
        mul_le_mul_of_nonneg_left
          ((hB m hm.le _).trans (by dsimp only [C]; linarith)) (pow_nonneg hr.le _)
      _ ≤ r * C := mul_le_mul_of_nonneg_right hpow hC.le
      _ ≤ ε := hrC
  · intro m
    change iteratedDeriv m (fun x ↦ r ^ k • φ (r⁻¹ * x)) 0 = _
    rw [iteratedDeriv_fun_const_smul_field, iteratedDeriv_comp_const_mul
      (hφ.of_le (by simp : (m : ℕ∞ω) ≤ ∞))]
    simp only [mul_zero, hjet m, smul_eq_mul]
    by_cases h : m = k
    · subst m
      simp [hr.ne']
    · simp [h]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_small_scalarEndpointJet
