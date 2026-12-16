import CauchyOperatorIntegralCurve

/-!
# Compactness of the curve restriction `L^{3/2} → L¹(Γ)` (planar, straightened curve)

For the segment `Γ = [-A, A] ⊂ ℝ ⊂ ℂ` inside the closed ball `B = closedBall 0 R`:

* `enorm_singKernel_le_omitKernel` : the singular part of the split Cauchy kernel is dominated by
  the omitted kernel `|z - w|⁻¹ 1_{|z - w| < ε}`;
* `ae_integrable_cauchyKernel_segment` : for `f ∈ L^{3/2}` supported in `B`, the integral
  `∫ (t - w)⁻¹ f(w) dA(w)` converges absolutely for almost every `t ∈ Γ` (so the restriction of the
  integral output is defined);
* `lintegral_cauchyOp_sub_truncOp_segment_le` : `‖(L - L_ε) f‖_{L¹(Γ)} ≤ (21952 (A+ε) ε)^{1/3} ‖f‖_{3/2}`;
* `exists_segment_restriction_net` : **compactness**: for every `M, δ` there are finitely many
  functions `g` such that every `f` supported in `B` with `‖f‖_{3/2} ≤ M` has
  `‖cauchyOp f - g‖_{L¹(Γ)} ≤ δ`.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

theorem enorm_singKernel_le_omitKernel {ε : ℝ} (hε : 0 < ε) (z w : ℂ) :
    ‖singKernel ε z w‖ₑ ≤ omitKernel ε z w := by
  unfold omitKernel
  split_ifs with hd
  · rw [← ofReal_norm, dist_eq_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold singKernel
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (cutoff_nonneg _)]
    calc cutoff (‖z - w‖ / ε) * ‖z - w‖⁻¹ ≤ 1 * ‖z - w‖⁻¹ := by
          gcongr
          exact cutoff_le_one _
      _ = ‖z - w‖⁻¹ := one_mul _
  · have h0 : cutoff (‖z - w‖ / ε) = 0 := by
      refine cutoff_of_ge ?_
      rw [le_div_iff₀ hε, one_mul, ← dist_eq_norm]
      exact not_lt.1 hd
    simp [singKernel, h0]

theorem enorm_cauchyKernel_le (z w : ℂ) : ‖(z - w)⁻¹‖ₑ ≤ omitKernel 1 z w + 1 := by
  unfold omitKernel
  split_ifs with hd
  · rw [← ofReal_norm, norm_inv, ← dist_eq_norm]
    exact le_self_add
  · rw [zero_add, ← ofReal_norm, norm_inv, ← dist_eq_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (not_lt.1 hd))

/-- `∫_Γ ∫ |t - w|⁻¹ |f(w)| < ∞` for `f ∈ L^{3/2} ∩ L¹`. -/
theorem lintegral_cauchyKernel_segment_le {A : ℝ} (hA : 0 ≤ A) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) :
    ∫⁻ t in Icc (-A) A, ∫⁻ w, ‖((t : ℂ) - w)⁻¹‖ₑ * ‖f w‖ₑ ≤
      ENNReal.ofReal ((21952 * (A + 1) * 1) ^ (1 / 3 : ℝ)) * eLpNorm f (3 / 2) volume +
        ENNReal.ofReal (2 * A) * ∫⁻ w, ‖f w‖ₑ := by
  calc ∫⁻ t in Icc (-A) A, ∫⁻ w, ‖((t : ℂ) - w)⁻¹‖ₑ * ‖f w‖ₑ
      ≤ ∫⁻ t in Icc (-A) A, ((∫⁻ w, omitKernel 1 t w * ‖f w‖ₑ) + ∫⁻ w, ‖f w‖ₑ) := by
        refine lintegral_mono fun t => ?_
        calc ∫⁻ w, ‖((t : ℂ) - w)⁻¹‖ₑ * ‖f w‖ₑ
            ≤ ∫⁻ w, (omitKernel 1 t w * ‖f w‖ₑ + ‖f w‖ₑ) :=
              lintegral_mono fun w => by
                have h := enorm_cauchyKernel_le (t : ℂ) w
                calc ‖((t : ℂ) - w)⁻¹‖ₑ * ‖f w‖ₑ ≤ (omitKernel 1 t w + 1) * ‖f w‖ₑ := by gcongr
                  _ = _ := by ring
          _ = (∫⁻ w, omitKernel 1 t w * ‖f w‖ₑ) + ∫⁻ w, ‖f w‖ₑ := by
              have hkw : Measurable fun w : ℂ => omitKernel 1 (t : ℂ) w :=
                (measurable_omitKernel 1).comp (f := fun w : ℂ => ((t : ℂ), w)) (by fun_prop)
              exact lintegral_add_left' (hkw.aemeasurable.mul hf.eNorm) _
    _ ≤ (∫⁻ t in Icc (-A) A, ∫⁻ w, omitKernel 1 t w * ‖f w‖ₑ) +
          ∫⁻ t in Icc (-A) A, ∫⁻ w, ‖f w‖ₑ := (lintegral_add_right' _ aemeasurable_const).le
    _ ≤ ENNReal.ofReal ((21952 * (A + 1) * 1) ^ (1 / 3 : ℝ)) * eLpNorm f (3 / 2) volume +
          ENNReal.ofReal (2 * A) * ∫⁻ w, ‖f w‖ₑ := by
        gcongr
        · exact lintegral_segment_omit_mul_le one_pos hA hf
        · rw [setLIntegral_const, Real.volume_Icc, mul_comm]
          exact le_of_eq (by congr 2; ring)

theorem lintegral_enorm_le_of_support (R : ℝ) {f : ℂ → ℂ} (hf : AEStronglyMeasurable f volume)
    (hs : ∀ w ∉ closedBall (0 : ℂ) R, f w = 0) :
    ∫⁻ w, ‖f w‖ₑ ≤ eLpNorm f (3 / 2) volume * volume (closedBall (0 : ℂ) R) ^ (1 / 3 : ℝ) := by
  have h1 : ∫⁻ w, ‖f w‖ₑ = eLpNorm f 1 (volume.restrict (closedBall (0 : ℂ) R)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.restrict, setLIntegral_eq_of_support_subset]
    intro w hw
    by_contra h
    exact hw (by simp [hs w h])
  rw [h1]
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_three_halves hf.restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  have ht : (1 / (1 : ℝ≥0∞).toReal - 1 / ((3 : ℝ≥0∞) / 2).toReal) = 1 / 3 := by
    rw [ENNReal.toReal_div]
    norm_num
  rw [ht]
  gcongr
  exact Measure.restrict_le_self

theorem lintegral_enorm_ne_top_of_support (R : ℝ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) (hs : ∀ w ∉ closedBall (0 : ℂ) R, f w = 0)
    (hfin : eLpNorm f (3 / 2) volume ≠ ⊤) : ∫⁻ w, ‖f w‖ₑ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    measure_closedBall_lt_top.ne)) (lintegral_enorm_le_of_support R hf hs)

/-- The restriction of the integral output is defined: `∫ (t - w)⁻¹ f(w) dA(w)` converges
absolutely for almost every `t ∈ Γ`. -/
theorem ae_integrable_cauchyKernel_segment {A R : ℝ} (hA : 0 ≤ A) {f : ℂ → ℂ}
    (hf : Measurable f) (hs : ∀ w ∉ closedBall (0 : ℂ) R, f w = 0)
    (hfin : eLpNorm f (3 / 2) volume ≠ ⊤) :
    ∀ᵐ t : ℝ ∂(volume.restrict (Icc (-A) A)), Integrable fun w => ((t : ℂ) - w)⁻¹ * f w := by
  have hL1 := lintegral_enorm_ne_top_of_support R hf.aestronglyMeasurable hs hfin
  have hne : ∫⁻ t : ℝ in Icc (-A) A, ∫⁻ w, ‖((t : ℂ) - w)⁻¹‖ₑ * ‖f w‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL1⟩)
      (lintegral_cauchyKernel_segment_le hA hf.aestronglyMeasurable)
  have hmeas : Measurable fun t : ℝ => ∫⁻ w, ‖((t : ℂ) - w)⁻¹‖ₑ * ‖f w‖ₑ :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℂ => ‖((p.1 : ℂ) - p.2)⁻¹‖ₑ * ‖f p.2‖ₑ)
      (by fun_prop)
  filter_upwards [ae_lt_top hmeas hne] with t ht
  refine ⟨(by fun_prop : Measurable fun w => ((t : ℂ) - w)⁻¹ * f w).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, eNorm_mul] using ht

/-- **The omitted part on the curve**: `‖(L - L_ε) f‖_{L¹(Γ)} ≤ (21952 (A+ε) ε)^{1/3} ‖f‖_{3/2}`. -/
theorem lintegral_cauchyOp_sub_truncOp_segment_le {A R ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε)
    {f : ℂ → ℂ} (hf : Measurable f) (hs : ∀ w ∉ closedBall (0 : ℂ) R, f w = 0)
    (hfin : eLpNorm f (3 / 2) volume ≠ ⊤) :
    ∫⁻ t in Icc (-A) A, ‖cauchyOp f t - truncOp ε f t‖ₑ ≤
      ENNReal.ofReal ((21952 * (A + ε) * ε) ^ (1 / 3 : ℝ)) * eLpNorm f (3 / 2) volume := by
  have hfi : Integrable f := ⟨hf.aestronglyMeasurable,
    (lintegral_enorm_ne_top_of_support R hf.aestronglyMeasurable hs hfin).lt_top⟩
  refine le_trans ?_ (lintegral_segment_omit_mul_le hε hA hf.aestronglyMeasurable)
  refine lintegral_mono_ae ?_
  filter_upwards [ae_integrable_cauchyKernel_segment hA hf hs hfin] with t ht
  have hdiff : cauchyOp f t - truncOp ε f t = ∫ w, singKernel ε t w * f w := by
    rw [cauchyOp, truncOp, ← integral_sub ht (truncOp_integrable hε hfi t)]
    congr 1
    funext w
    rw [← sub_mul, ← trunc_add_sing ε t w]
    ring
  rw [hdiff]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
  rw [eNorm_mul]
  gcongr
  exact enorm_singKernel_le_omitKernel hε _ _

theorem truncOp_const_mul (ε : ℝ) (a : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    truncOp ε (fun w => a * f w) z = a * truncOp ε f z := by
  simp only [truncOp]
  rw [← integral_const_mul]
  congr 1
  funext w
  ring

/-- **Compactness of the curve restriction** `L^{3/2}(B) → L¹(Γ)` of the Cauchy operator: for
every `M, δ` there are finitely many functions `g` such that every `f` supported in `B` with
`‖f‖_{3/2} ≤ M` satisfies `‖cauchyOp f - g‖_{L¹(Γ)} ≤ δ`. -/
theorem exists_segment_restriction_net {A R : ℝ} (hA : 0 ≤ A) (hAR : A ≤ R) (M : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ N : Finset (ℂ → ℂ), ∀ f : ℂ → ℂ, Measurable f → (∀ w ∉ closedBall (0 : ℂ) R, f w = 0) →
      eLpNorm f (3 / 2) volume ≤ ENNReal.ofReal M →
        ∃ g ∈ N, ∫⁻ t in Icc (-A) A, ‖cauchyOp f t - g t‖ₑ ≤ ENNReal.ofReal δ := by
  classical
  set M' : ℝ := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set V : ℝ≥0∞ := volume (closedBall (0 : ℂ) R) ^ (1 / 3 : ℝ)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  set L : ℝ := (ENNReal.ofReal M' * V).toReal + 1 with hL
  have hL0 : 0 < L := by positivity
  -- the cutoff radius
  set ε : ℝ := min 1 ((δ / (2 * M')) ^ 3 / (21952 * (A + 1))) with hεdef
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεb : (21952 * (A + ε) * ε) ^ (1 / 3 : ℝ) ≤ δ / (2 * M') := by
    have h1 : 21952 * (A + ε) * ε ≤ (δ / (2 * M')) ^ 3 := by
      have h2 : ε ≤ (δ / (2 * M')) ^ 3 / (21952 * (A + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      calc 21952 * (A + ε) * ε ≤ 21952 * (A + 1) * ε := by gcongr
        _ = ε * (21952 * (A + 1)) := by ring
        _ ≤ _ := h2
    calc (21952 * (A + ε) * ε) ^ (1 / 3 : ℝ) ≤ ((δ / (2 * M')) ^ 3) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ = δ / (2 * M') := by
          rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  -- the net for the truncated operator
  set η : ℝ := δ / (2 * ((2 * A + 1) * L)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, -, hN0⟩ := exists_truncOp_net hε 0 R hη0
  refine ⟨N0.image fun g z => (L : ℂ) * g z, fun f hf hs hfM => ?_⟩
  have hfin : eLpNorm f (3 / 2) volume ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfM
  have hL1 := lintegral_enorm_ne_top_of_support R hf.aestronglyMeasurable hs hfin
  have hfi : Integrable f := ⟨hf.aestronglyMeasurable, hL1.lt_top⟩
  have hint : ∫ w, ‖f w‖ ≤ L := by
    rw [integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable]
    have h := lintegral_enorm_le_of_support R hf.aestronglyMeasurable hs
    have h2 : ∫⁻ w, ‖f w‖ₑ ≤ ENNReal.ofReal M' * V :=
      h.trans (by gcongr; exact hfM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    rw [hL]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) h2).trans
      (le_add_of_nonneg_right zero_le_one)
  -- the normalized density
  set fu : unitSupportedFamily 0 R := ⟨fun w => (L : ℂ)⁻¹ * f w, hfi.const_mul _,
    fun w hw => by simp [hs w hw], by
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL0.le]
      rw [integral_const_mul, inv_mul_le_iff₀ hL0, mul_one]
      exact hint⟩
  obtain ⟨g, hgN, hg⟩ := hN0 fu
  refine ⟨fun z => (L : ℂ) * g z, Finset.mem_image.2 ⟨g, hgN, rfl⟩, ?_⟩
  have htr : ∀ t ∈ Icc (-A) A, ‖truncOp ε f t - (L : ℂ) * g t‖ₑ ≤ ENNReal.ofReal (L * η) := by
    intro t ht
    have htB : (t : ℂ) ∈ closedBall (0 : ℂ) R := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_le.2 ⟨ht.1, ht.2⟩).trans hAR
    have h := hg t htB
    have hfu : truncOp ε fu.1 t = (L : ℂ)⁻¹ * truncOp ε f t := truncOp_const_mul ε _ f t
    rw [hfu] at h
    have heq : truncOp ε f t - (L : ℂ) * g t = (L : ℂ) * ((L : ℂ)⁻¹ * truncOp ε f t - g t) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL0.ne'), one_mul]
    rw [heq, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.le hL0.le)
  have hsplit : ∀ t, ‖cauchyOp f t - (L : ℂ) * g t‖ₑ ≤
      ‖cauchyOp f t - truncOp ε f t‖ₑ + ‖truncOp ε f t - (L : ℂ) * g t‖ₑ := fun t => by
    rw [show cauchyOp f t - (L : ℂ) * g t =
      (cauchyOp f t - truncOp ε f t) + (truncOp ε f t - (L : ℂ) * g t) by ring]
    exact eNorm_add_le _ _
  have hm1 : Measurable fun t : ℝ => ‖cauchyOp f t - truncOp ε f t‖ₑ :=
    (((measurable_cauchyOp hf).sub (measurable_truncOp ε hf)).comp
      Complex.measurable_ofReal).eNorm
  calc ∫⁻ t in Icc (-A) A, ‖cauchyOp f t - (L : ℂ) * g t‖ₑ
      ≤ ∫⁻ t in Icc (-A) A, (‖cauchyOp f t - truncOp ε f t‖ₑ +
          ‖truncOp ε f t - (L : ℂ) * g t‖ₑ) := lintegral_mono fun t => hsplit t
    _ = (∫⁻ t in Icc (-A) A, ‖cauchyOp f t - truncOp ε f t‖ₑ) +
          ∫⁻ t in Icc (-A) A, ‖truncOp ε f t - (L : ℂ) * g t‖ₑ := lintegral_add_left hm1 _
    _ ≤ ENNReal.ofReal ((21952 * (A + ε) * ε) ^ (1 / 3 : ℝ)) * ENNReal.ofReal M' +
          ∫⁻ _ in Icc (-A) A, ENNReal.ofReal (L * η) := by
        refine add_le_add ((lintegral_cauchyOp_sub_truncOp_segment_le hA hε hf hs hfin).trans
            (by gcongr; exact hfM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))) ?_
        exact setLIntegral_mono measurable_const htr
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        gcongr
        · rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc (21952 * (A + ε) * ε) ^ (1 / 3 : ℝ) * M' ≤ δ / (2 * M') * M' := by gcongr
            _ = δ / 2 := by field_simp
        · rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hη]
          have h2A : A - -A ≤ 2 * A + 1 := by linarith
          calc L * (δ / (2 * ((2 * A + 1) * L))) * (A - -A)
              ≤ L * (δ / (2 * ((2 * A + 1) * L))) * (2 * A + 1) := by gcongr
            _ = δ / 2 := by field_simp
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_integrable_cauchyKernel_segment
#print axioms PLaplaceGenus.lintegral_cauchyOp_sub_truncOp_segment_le
#print axioms PLaplaceGenus.exists_segment_restriction_net
