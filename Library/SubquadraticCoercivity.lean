import IntegratedBregmanCoercivity
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Matrix Set
open scoped ENNReal

namespace PLaplaceGenus

private theorem memLp_rpow_nonneg_of_integrable
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u : X → ℝ}
    (hu : Integrable u μ) (hun : 0 ≤ᵐ[μ] u) {q : ℝ} (hq : 0 < q) :
    MemLp (fun x => u x ^ q) (ENNReal.ofReal q⁻¹) μ := by
  have h := (memLp_one_iff_integrable.mpr hu).norm_rpow_div (ENNReal.ofReal q)
  rw [ENNReal.toReal_ofReal hq.le, one_div, ← ENNReal.ofReal_inv_of_pos hq] at h
  change MemLp (fun x => ‖u x‖ ^ q) (ENNReal.ofReal q⁻¹) μ at h
  refine MemLp.ae_eq ?_ h
  filter_upwards [hun] with x hx
  exact congrArg (fun r : ℝ => r ^ q) (Real.norm_of_nonneg hx)

/-- Hölder interpolation for a product of complementary powers of
nonnegative integrable functions. -/
theorem integral_rpow_mul_rpow_le_interpolate
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}
    (hu : Integrable u μ) (hv : Integrable v μ)
    (hun : 0 ≤ᵐ[μ] u) (hvn : 0 ≤ᵐ[μ] v) {q r : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hqr : q + r = 1) :
    Integrable (fun x => u x ^ q * v x ^ r) μ ∧
      (∫ x, u x ^ q * v x ^ r ∂μ) ≤ (∫ x, u x ∂μ) ^ q * (∫ x, v x ∂μ) ^ r := by
  have hconj := Real.HolderConjugate.inv_inv hq hr hqr
  let := hconj.ennrealOfReal
  have hU := memLp_rpow_nonneg_of_integrable hu hun hq
  have hV := memLp_rpow_nonneg_of_integrable hv hvn hr
  refine ⟨hU.integrable_mul hV, ?_⟩
  have hUeq : (∫ x, (u x ^ q) ^ q⁻¹ ∂μ) = ∫ x, u x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hun] with x hx
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ hq.ne', Real.rpow_one]
  have hVeq : (∫ x, (v x ^ r) ^ r⁻¹ ∂μ) = ∫ x, v x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hvn] with x hx
    rw [← Real.rpow_mul hx, mul_inv_cancel₀ hr.ne', Real.rpow_one]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (hun.mono fun _ hx => Real.rpow_nonneg hx q)
    (hvn.mono fun _ hx => Real.rpow_nonneg hx r) hU hV
  simpa only [hUeq, hVeq, one_div, inv_inv] using h

/-- Weighted Hölder interpolation for the singular range. A vanishing weight
must have a vanishing direction there. -/
theorem integral_rpow_le_weighted_interpolation
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {D B : X → ℝ} {p : ℝ}
    (hp : 0 < p) (hp₂ : p < 2) (hDn : 0 ≤ᵐ[μ] D) (hBn : 0 ≤ᵐ[μ] B)
    (hzero : ∀ᵐ x ∂μ, D x = 0 → B x = 0)
    (hD : Integrable (fun x => D x ^ p) μ)
    (hW : Integrable (fun x => D x ^ (p - 2) * B x ^ (2 : ℕ)) μ) :
    Integrable (fun x => B x ^ p) μ ∧
      (∫ x, B x ^ p ∂μ) ≤
        (∫ x, D x ^ (p - 2) * B x ^ (2 : ℕ) ∂μ) ^ (p / 2) *
          (∫ x, D x ^ p ∂μ) ^ ((2 - p) / 2) := by
  have hWn : 0 ≤ᵐ[μ] fun x => D x ^ (p - 2) * B x ^ (2 : ℕ) :=
    hDn.mono fun x hDx => mul_nonneg (Real.rpow_nonneg hDx _) (sq_nonneg _)
  obtain ⟨hint, hle⟩ := integral_rpow_mul_rpow_le_interpolate hW hD hWn
    (hDn.mono fun _ hx => Real.rpow_nonneg hx p)
    (show 0 < p / 2 by linarith) (show 0 < (2 - p) / 2 by linarith) (by ring)
  have heq : (fun x => (D x ^ (p - 2) * B x ^ (2 : ℕ)) ^ (p / 2) *
      (D x ^ p) ^ ((2 - p) / 2)) =ᵐ[μ] fun x => B x ^ p := by
    filter_upwards [hDn, hBn, hzero] with x hDx hBx hx
    by_cases hD0 : D x = 0
    · have hB0 := hx hD0
      simp [hD0, hB0, Real.zero_rpow hp.ne', Real.zero_rpow (show p / 2 ≠ 0 by linarith)]
    · have hDpos : 0 < D x := lt_of_le_of_ne hDx (Ne.symm hD0)
      rw [Real.mul_rpow (Real.rpow_nonneg hDx _) (sq_nonneg _),
        ← Real.rpow_natCast (B x) 2, ← Real.rpow_mul hBx, ← Real.rpow_mul hDx,
        ← Real.rpow_mul hDx, show (↑(2 : ℕ) : ℝ) * (p / 2) = p by push_cast; ring]
      calc
        _ = (D x ^ ((p - 2) * (p / 2)) * D x ^ (p * ((2 - p) / 2))) * B x ^ p := by ring
        _ = B x ^ p := by
          rw [← Real.rpow_add hDpos, show (p - 2) * (p / 2) + p * ((2 - p) / 2) = 0 by ring,
            Real.rpow_zero, one_mul]
  exact ⟨hint.congr heq, (integral_congr_ae heq).symm.trans_le hle⟩

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The scaled flat remainder uniformly controls the endpoint-weighted
quadratic density for nonzero perturbation scales. -/
theorem exists_scaledBregman_endpoint_weight_bound_flat {p : ℝ} (hp : 1 < p) :
    ∃ C > 0, ∀ (a b : Plane) (t : ℝ), t ≠ 0 →
      (‖a‖ + ‖a + t • b‖) ^ (p - 2) * ‖b‖ ^ (2 : ℕ) ≤
        C * scaledBregman p 1 (WithLp.ofLp a) (WithLp.ofLp b) t := by
  obtain ⟨c, hc, hlo⟩ := bregman_lower_euclidean hp
  have hC : 0 < (2 * c)⁻¹ := inv_pos.mpr (mul_pos two_pos hc)
  refine ⟨(2 * c)⁻¹, hC, ?_⟩
  intro a b t ht
  let W := (‖a‖ + ‖a + t • b‖) ^ (p - 2) * ‖b‖ ^ (2 : ℕ)
  have h := hlo (WithLp.ofLp a) (WithLp.ofLp (a + t • b))
  have hsub : WithLp.ofLp (a + t • b) - WithLp.ofLp a = WithLp.ofLp (t • b) := by
    rw [WithLp.ofLp_add, add_sub_cancel_left]
  rw [hsub, lengthSq_one_eq_norm_sq, lengthSq_one_eq_norm_sq,
    lengthSq_one_eq_norm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
  have hf : fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp (t • b)) =
      t * fluxPair p 1 (WithLp.ofLp a) (WithLp.ofLp b) := by
    rw [WithLp.ofLp_smul, ← dotProduct_fluxVector, smul_dotProduct, smul_eq_mul, dotProduct_fluxVector]
  rw [hf, WithLp.ofLp_add, WithLp.ofLp_smul] at h
  have he : (2 / t ^ 2) * (c * (‖a‖ + ‖a + t • b‖) ^ (p - 2) * (t ^ 2 * ‖b‖ ^ 2)) =
      (2 * c) * W := by
    dsimp [W]
    field_simp [ht]
  have hlow : (2 * c) * W ≤ scaledBregman p 1 (WithLp.ofLp a) (WithLp.ofLp b) t := by
    unfold scaledBregman
    exact he ▸ mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / t ^ (2 : ℕ))
  calc
    _ = (2 * c)⁻¹ * ((2 * c) * W) := by rw [inv_mul_cancel_left₀ (ne_of_gt (mul_pos two_pos hc))]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hC.le

/-- Integrated coercivity for the subquadratic flat Bregman remainder. -/
theorem exists_subquadratic_scaledBregmanLp_coercivity
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2) :
    ∃ C > 0, ∀ {X : Type*} [MeasurableSpace X] {μ : Measure X}
      (a b : Lp Plane p μ) (t : ℝ), t ≠ 0 →
      let D (x : X) := ‖a x‖ + ‖a x + t • b x‖
      let W (x : X) := D x ^ (p.toReal - 2) * ‖b x‖ ^ (2 : ℕ)
      let F (x : X) := scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t
      Integrable (fun x => D x ^ p.toReal) μ ∧ Integrable W μ ∧
      (∫ x, W x ∂μ) ≤ C * (∫ x, F x ∂μ) ∧
      ‖b‖ ^ p.toReal ≤ (C * (∫ x, F x ∂μ)) ^ (p.toReal / 2) *
          (∫ x, D x ^ p.toReal ∂μ) ^ ((2 - p.toReal) / 2) := by
  have hpTop : p ≠ ⊤ := ne_of_lt (hp₂.trans ENNReal.ofNat_lt_top)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using
      ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hp₂
  obtain ⟨C, hC, hlo⟩ := exists_scaledBregman_endpoint_weight_bound_flat hpR
  refine ⟨C, hC, ?_⟩
  intro X _ μ a b t ht D W F
  have hDn (x : X) : 0 ≤ D x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hD : MemLp D p μ := by
    have h := (Lp.memLp a).norm.add (Lp.memLp (a + t • b)).norm
    refine MemLp.ae_eq ?_ h
    filter_upwards [Lp.coeFn_add a (t • b), Lp.coeFn_smul t b] with x hx hy
    simp only [Pi.add_apply, hy, Pi.smul_apply] at hx
    simp only [Pi.add_apply, hx, D]
  have hDint := hD.integrable_norm_rpow hp0 hpTop
  have hDint' : Integrable (fun x => D x ^ p.toReal) μ :=
    hDint.congr (Eventually.of_forall fun x => by simp only [Real.norm_of_nonneg (hDn x)])
  have hF : Integrable F μ := integrable_scaledBregman_flat hp hpTop a b t
  have hWmeas : AEStronglyMeasurable W μ :=
    (hD.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable b).norm.pow 2)
  have hWn (x : X) : 0 ≤ W x := mul_nonneg (Real.rpow_nonneg (hDn x) _) (sq_nonneg _)
  have hcmp : ∀ᵐ x ∂μ, W x ≤ C * F x := Eventually.of_forall fun x => hlo (a x) (b x) t ht
  have hWint : Integrable W μ :=
    (hF.const_mul C).mono' hWmeas (hcmp.mono fun x hx => by simpa only [Real.norm_of_nonneg (hWn x)] using hx)
  have hI : (∫ x, W x ∂μ) ≤ C * (∫ x, F x ∂μ) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hWint (hF.const_mul C) hcmp
  have hzero (x : X) (hx : D x = 0) : ‖b x‖ = 0 := by
    change ‖a x‖ + ‖a x + t • b x‖ = 0 at hx
    have ha : a x = 0 := norm_eq_zero.mp (by linarith only [hx, norm_nonneg (a x + t • b x), norm_nonneg (a x)])
    have hab : a x + t • b x = 0 := norm_eq_zero.mp (by linarith only [hx, norm_nonneg (a x), norm_nonneg (a x + t • b x)])
    rw [ha, zero_add] at hab
    rw [(smul_eq_zero_iff_right ht).mp hab, norm_zero]
  obtain ⟨_, hi⟩ := integral_rpow_le_weighted_interpolation (zero_lt_one.trans hpR) hp₂R
    (Eventually.of_forall hDn) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall hzero) hDint' hWint
  have hWnonneg : 0 ≤ ∫ x, W x ∂μ := integral_nonneg (f := W) hWn
  have hDnonneg : 0 ≤ ∫ x, D x ^ p.toReal ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (hDn x) _
  refine ⟨hDint', hWint, hI, ?_⟩
  rw [norm_Lp_rpow_eq_integral b hp0 hpTop]
  exact hi.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hWnonneg hI (by linarith))
    (Real.rpow_nonneg hDnonneg _))

/-- The endpoint weights admit a uniform bound from the two Lp norms. -/
theorem integral_endpoint_norm_sum_rpow_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ 0) (hpTop : p ≠ ⊤)
    (a b : Lp Plane p μ) (t : ℝ) :
    (∫ x, (‖a x‖ + ‖a x + t • b x‖) ^ p.toReal ∂μ) ≤
      (‖a‖ + ‖a + t • b‖) ^ p.toReal := by
  let w := a + t • b
  let f (v : Lp Plane p μ) : Lp ℝ p μ := (Lp.memLp v).norm.toLp _
  have hf (v : Lp Plane p μ) : ‖f v‖ = ‖v‖ := by
    dsimp only [f]
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable v), Lp.norm_def]
  have hnorm : (∫ x, (‖a x‖ + ‖a x + t • b x‖) ^ p.toReal ∂μ) =
      ‖f a + f w‖ ^ p.toReal := by
    symm
    rw [norm_Lp_rpow_eq_integral _ hp hpTop]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (f a) (f w), (Lp.memLp a).norm.coeFn_toLp,
      (Lp.memLp w).norm.coeFn_toLp, Lp.coeFn_add a (t • b), Lp.coeFn_smul t b] with x hx ha hw hwa hb
    change f a x = ‖a x‖ at ha
    change f w x = ‖w x‖ at hw
    have hwa' : w x = a x + t • b x := by
      simpa only [Pi.add_apply, hb, Pi.smul_apply] using hwa
    rw [hx, Pi.add_apply, ha, hw, hwa', Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [hnorm, ← hf a, ← hf w]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) ENNReal.toReal_nonneg

/-- At a zero background the scaled flat remainder is an exact power
of the variation, with the singular factor |t|^(p−2). -/
theorem scaledBregman_flat_zero_background {p : ℝ} (hp : 0 < p)
    (b : Plane) {t : ℝ} (ht : t ≠ 0) :
    scaledBregman p 1 0 (WithLp.ofLp b) t = (2 / p) * |t| ^ (p - 2) * ‖b‖ ^ p := by
  have hscale : energyDensity p 1 (t • WithLp.ofLp b) = |t| ^ p * ‖b‖ ^ p := by
    rw [← WithLp.ofLp_smul, energyDensity_one_eq_norm_rpow, norm_smul, Real.norm_eq_abs,
      Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
  have hz : energyDensity p 1 0 = 0 := by
    have h := energyDensity_one_eq_norm_rpow p (0 : Plane)
    simpa [Real.zero_rpow hp.ne'] using h
  have hf : fluxPair p 1 0 (WithLp.ofLp b) = 0 := by simp [fluxPair]
  have hpow : |t| ^ p = |t| ^ (p - 2) * t ^ (2 : ℕ) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr ht)]
    congr 1
    ring
  unfold scaledBregman
  rw [zero_add, hscale, hz, hf, hpow]
  field_simp [ht, hp.ne']
  ring

/-- Restricted to the zero set of the background, the variation vanishes
in Lp at the rate forced by the subquadratic singularity. -/
theorem integral_on_zero_background_rpow_le_scaledBregman
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp₂ : p < 2) (a b : Lp Plane p μ) {t : ℝ} (ht : t ≠ 0) :
    (∫ x in {x | a x = 0}, ‖b x‖ ^ p.toReal ∂μ) ≤
      (p.toReal / 2) * |t| ^ (2 - p.toReal) *
        (∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t ∂μ) := by
  have hpTop : p ≠ ⊤ := ne_of_lt (hp₂.trans ENNReal.ofNat_lt_top)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  have hpR0 := zero_lt_one.trans hpR
  let Z := {x | a x = (0 : Plane)}
  let s := (p.toReal / 2) * |t| ^ (2 - p.toReal)
  let F (x : X) := scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b x)) t
  have hs : 0 ≤ s := mul_nonneg (by positivity) (Real.rpow_nonneg (abs_nonneg _) _)
  have hZ : MeasurableSet Z := by
    have hm := (Lp.stronglyMeasurable a).norm.measurable (measurableSet_singleton (0 : ℝ))
    simpa [Z, Set.preimage] using hm
  have hF : Integrable F μ := integrable_scaledBregman_flat hp hpTop a b t
  have hF0 (x : X) : 0 ≤ F x := by
    obtain ⟨C, hC, hlo⟩ := exists_scaledBregman_endpoint_weight_bound_flat hpR
    have hnonneg : 0 ≤ (‖a x‖ + ‖a x + t • b x‖) ^ (p.toReal - 2) * ‖b x‖ ^ (2 : ℕ) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right (hnonneg.trans (hlo (a x) (b x) t ht)) hC
  have hpoint (x : X) (hx : x ∈ Z) : ‖b x‖ ^ p.toReal = s * F x := by
    change a x = 0 at hx
    have hZx : WithLp.ofLp (a x) = 0 := by rw [hx]; rfl
    dsimp only [F, s]
    rw [hZx, scaledBregman_flat_zero_background hpR0 _ ht]
    have hfactor : |t| ^ (2 - p.toReal) * |t| ^ (p.toReal - 2) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr ht), show 2 - p.toReal + (p.toReal - 2) = 0 by ring, Real.rpow_zero]
    calc
      _ = 1 * 1 * ‖b x‖ ^ p.toReal := by ring
      _ = ((p.toReal / 2) * (2 / p.toReal)) *
          (|t| ^ (2 - p.toReal) * |t| ^ (p.toReal - 2)) * ‖b x‖ ^ p.toReal := by
        rw [hfactor]
        field_simp [hpR0.ne']
      _ = _ := by ring
  change (∫ x in Z, ‖b x‖ ^ p.toReal ∂μ) ≤ s * (∫ x, F x ∂μ)
  rw [← integral_indicator hZ, ← integral_const_mul]
  refine integral_mono ((Lp.memLp b).integrable_norm_rpow hp0 hpTop |>.indicator hZ) (hF.const_mul s) ?_
  intro x
  by_cases hx : x ∈ Z
  · rw [indicator_of_mem hx, hpoint x hx]
  · rw [indicator_of_notMem hx]
    exact mul_nonneg hs (hF0 x)

#print axioms PLaplaceGenus.integral_rpow_mul_rpow_le_interpolate
#print axioms PLaplaceGenus.integral_rpow_le_weighted_interpolation
#print axioms PLaplaceGenus.exists_scaledBregman_endpoint_weight_bound_flat
#print axioms PLaplaceGenus.exists_subquadratic_scaledBregmanLp_coercivity
#print axioms PLaplaceGenus.integral_endpoint_norm_sum_rpow_le
#print axioms PLaplaceGenus.scaledBregman_flat_zero_background
#print axioms PLaplaceGenus.integral_on_zero_background_rpow_le_scaledBregman

end PLaplaceGenus
