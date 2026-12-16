import FactoredGradientFlux
import RadialGradientSmoothness
import HomogeneousMapAtZero

open Set Function
open scoped ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem radialGradientPower_pos_smul (a : ℝ) {t : ℝ} (ht : 0 < t) (z : E) :
    radialGradientPower a (t • z) = t ^ (a + 1) • radialGradientPower a z := by
  rw [radialGradientPower, radialGradientPower, norm_smul, Real.norm_of_nonneg ht.le,
    Real.mul_rpow ht.le (norm_nonneg _), smul_smul, smul_smul, Real.rpow_add ht, Real.rpow_one]
  congr 1
  ring

theorem factoredGradientFlux_pos_smul (a : ℝ) (L : E →L[ℝ] E) {t : ℝ} (ht : 0 < t) (z : E) :
    factoredGradientFlux a L (t • z) = t ^ (a + 1) • factoredGradientFlux a L z := by
  rw [factoredGradientFlux, factoredGradientFlux, map_smul, radialGradientPower_pos_smul a ht, map_smul]

/-- The p-flux expressed as a function of the natural gradient, with
s = (p-2)/2. An operator parameter carries the metric dependence. -/
def naturalizedFactoredFlux (s : ℝ) (w : (E →L[ℝ] E) × E) : E :=
  factoredGradientFlux (2 * s) w.1 (radialGradientPower ((s + 1)⁻¹ - 1) w.2)

theorem naturalizedFactoredFlux_radialGradientPower {s : ℝ} (hs : -1 < s)
    (L : E →L[ℝ] E) (v : E) :
    naturalizedFactoredFlux s (L, radialGradientPower s v) = factoredGradientFlux (2 * s) L v := by
  rw [naturalizedFactoredFlux, radialGradientPower_inverse hs]

theorem naturalizedFactoredFlux_zero (s : ℝ) (L : E →L[ℝ] E) :
    naturalizedFactoredFlux s (L, 0) = 0 := by
  simp [naturalizedFactoredFlux, factoredGradientFlux, radialGradientPower]

theorem naturalizedFactoredFlux_pos_smul (s : ℝ) (L : E →L[ℝ] E) {t : ℝ} (ht : 0 < t) (v : E) :
    naturalizedFactoredFlux s (L, t • v) =
      t ^ ((s + 1)⁻¹ * (2 * s + 1)) • naturalizedFactoredFlux s (L, v) := by
  dsimp only [naturalizedFactoredFlux, Prod.fst, Prod.snd]
  rw [radialGradientPower_pos_smul _ ht, sub_add_cancel,
    factoredGradientFlux_pos_smul _ _ (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le]

private theorem contDiff_adjoint_real {n : ℕ∞ω} :
    ContDiff ℝ n (fun L : E →L[ℝ] E => L.adjoint) := by
  let A : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  exact A.contDiff

theorem contDiffOn_naturalizedFactoredFlux_off_zero {s : ℝ} (hs : 0 ≤ s) :
    ContDiffOn ℝ 1 (naturalizedFactoredFlux s : ((E →L[ℝ] E) × E) → E)
      {w : (E →L[ℝ] E) × E | w.2 ≠ 0} := by
  let O := E →L[ℝ] E
  let V : Set (O × E) := {w | w.2 ≠ 0}
  have hi : ContDiffOn ℝ 1
      (fun w : O × E => radialGradientPower ((s + 1)⁻¹ - 1) w.2) V :=
    (contDiffOn_radialGradientPower_ne_zero _).comp contDiff_snd.contDiffOn
      (fun _ h => h)
  have hL : ContDiffOn ℝ 1
      (fun w : O × E => w.1 (radialGradientPower ((s + 1)⁻¹ - 1) w.2)) V :=
    contDiff_fst.contDiffOn.clm_apply hi
  have hR := (contDiff_one_radialGradientPower (E := E) (a := 2 * s) (by positivity)).comp_contDiffOn hL
  have hA := (contDiff_adjoint_real (E := E)).comp_contDiffOn
    (contDiff_fst.contDiffOn : ContDiffOn ℝ 1 (Prod.fst : O × E → O) V)
  exact hA.clm_apply hR

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem contDiff_one_naturalizedFactoredFlux {s : ℝ} (hs : 0 ≤ s) :
    ContDiff ℝ 1 (naturalizedFactoredFlux s : ((E →L[ℝ] E) × E) → E) := by
  rcases hs.eq_or_lt with rfl | hs'
  · have h0 : (naturalizedFactoredFlux 0 : ((E →L[ℝ] E) × E) → E) = fun w => w.1.adjoint (w.1 w.2) := by
      funext w
      simp [naturalizedFactoredFlux, factoredGradientFlux, radialGradientPower]
    rw [h0]
    exact ((contDiff_adjoint_real (E := E)).comp contDiff_fst).clm_apply
      (contDiff_fst.clm_apply contDiff_snd)
  have hDegree : 1 < (s + 1)⁻¹ * (2 * s + 1) := by
    rw [← div_eq_inv_mul]
    exact (lt_div_iff₀ (by linarith : 0 < s + 1)).2 (by linarith)
  exact (contDiff_one_of_fiber_homogeneous hDegree (naturalizedFactoredFlux_zero s)
    (contDiffOn_naturalizedFactoredFlux_off_zero hs) (fun L v t ht => naturalizedFactoredFlux_pos_smul s L ht v)).1

/-- For a compact family of metric factors the naturalized flux has
quadratic value growth, quadratic growth along the factor direction
and linear growth along the gradient direction. -/
theorem exists_naturalizedFactoredFlux_growth_constants {s : ℝ} (hs : 0 ≤ s)
    {K : Set (E →L[ℝ] E)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L ∈ K, ∀ z : E,
      ‖naturalizedFactoredFlux s (L,z)‖ ≤ C * (1 + ‖z‖^2) ∧
      ∀ v : (E →L[ℝ] E) × E,
        ‖fderiv ℝ (naturalizedFactoredFlux s) (L,z) v‖ ≤
          C * ((1 + ‖z‖^2) * ‖v.1‖ + (1 + ‖z‖) * ‖v.2‖) := by
  let d := (s + 1)⁻¹ * (2 * s + 1)
  have hd : 1 ≤ d := by
    dsimp only [d]
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ (by linarith : 0 < s + 1)).2 (by linarith)
  have hd₂ : d < 2 := by
    dsimp only [d]
    rw [← div_eq_inv_mul]
    exact (div_lt_iff₀ (by linarith : 0 < s + 1)).2 (by linarith)
  have hS := fun (L : E →L[ℝ] E) (v : E) (t : ℝ) (ht : 0 < t) =>
    naturalizedFactoredFlux_pos_smul s L (t := t) ht v
  obtain ⟨C, hC, hBounds⟩ := exists_growth_constants_of_fiber_homogeneous hd
    (naturalizedFactoredFlux_zero s) (contDiffOn_naturalizedFactoredFlux_off_zero hs) hS hK
  have hPower {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) {n : ℕ} (hn : a ≤ n) :
      r ^ a ≤ 1 + r^n := by
    rcases le_total r 1 with h | h
    · exact (Real.rpow_le_one hr h ha).trans (le_add_of_nonneg_right (by positivity))
    · exact ((Real.rpow_le_rpow_of_exponent_le h hn).trans_eq (Real.rpow_natCast _ _)).trans
        (le_add_of_nonneg_left zero_le_one)
  refine ⟨C, hC, fun L hL z => ⟨?_, fun v => ?_⟩⟩
  · exact (hBounds L hL z).1.trans
      (mul_le_mul_of_nonneg_left (hPower (norm_nonneg _) (by linarith) (n := 2) (by simpa using hd₂.le)) hC)
  · let U := {y : E | ‖fderiv ℝ (naturalizedFactoredFlux s) (L,y) v‖ ≤
      C * ((1 + ‖y‖^2) * ‖v.1‖ + (1 + ‖y‖) * ‖v.2‖)}
    have hU : IsClosed U := by
      apply isClosed_le
      · exact ((ContinuousLinearMap.apply ℝ E v).continuous.comp
          (((contDiff_one_naturalizedFactoredFlux hs).continuous_fderiv one_ne_zero).comp
            (continuous_const.prodMk continuous_id))).norm
      · fun_prop
    have hNonzero : ({0}ᶜ : Set E) ⊆ U := by
      intro y hy
      change y ≠ 0 at hy
      refine ((hBounds L hL y).2 hy v).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (hPower (norm_nonneg _) (by linarith) (n := 2) (by simpa using hd₂.le))
          (norm_nonneg _)) ?_) hC
      have he : ‖y‖ ^ (d - 1) ≤ 1 + ‖y‖ := by
        have hb := hPower (norm_nonneg y) (by linarith : 0 ≤ d - 1)
          (n := 1) (by norm_num; linarith)
        simpa only [pow_one] using hb
      exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
    have hAll := closure_minimal hNonzero hU
    rw [(dense_compl_singleton (0 : E)).closure_eq] at hAll
    exact hAll (mem_univ z)

end PLaplaceGenus

#print axioms PLaplaceGenus.naturalizedFactoredFlux_radialGradientPower
#print axioms PLaplaceGenus.contDiff_one_naturalizedFactoredFlux
#print axioms PLaplaceGenus.exists_naturalizedFactoredFlux_growth_constants
