import CauchyOperatorCurveGeometry
import CauchyOperatorIntegralCurveCompact
import CauchyOperatorIntegralNorm

/-!
# Compactness of the restriction `L^{3/2} → L¹(Γ)` along chord-arc curves (planar)

For a curve `c` on a bounded parameter set `E` which is chord-arc and Lipschitz on `E`
(`GoodCurve c E`), and densities `f` supported in a closed ball:

* `GoodCurve.exists_lintegral_cauchyKernel_le` : `∫_E ∫ |c t - w|⁻¹ |f(w)| < ∞`;
* `GoodCurve.ae_integrable_cauchyKernel` : the restriction of `cauchyOp f` to the curve is
  defined by an absolutely convergent integral for almost every parameter;
* `GoodCurve.exists_lintegral_cauchyOp_sub_truncOp_le` : `‖(L - L_ε) f‖_{L¹(E)} ≤ K ε^{1/3} ‖f‖_{3/2}`;
* `GoodCurve.exists_lintegral_cauchyOp_le` : boundedness `L^{3/2}(B) → L¹(E)`;
* `GoodCurve.exists_cauchyOp_net` : **compactness**: finite nets in `L¹(E)` for the images of
  `L^{3/2}`-balls.

`PlanarCurveCompact Φ` packages these properties for a planar operator; the Cauchy operator, its
constant multiples (in particular the Cauchy transform `L`) and its conjugate `L̄` qualify.
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped ENNReal Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- A curve on a bounded parameter set which is chord-arc and Lipschitz there, measurable and
bounded. -/
structure GoodCurve (c : ℝ → ℂ) (E : Set ℝ) : Prop where
  measurable : Measurable c
  measurableSet : MeasurableSet E
  chordArc : ∃ κ Λ : ℝ, ChordArcOn c E κ Λ
  bdd : ∃ a b : ℝ, a ≤ b ∧ E ⊆ Icc a b
  bddc : ∃ Rc : ℝ, ∀ t ∈ E, ‖c t‖ ≤ Rc

theorem enorm_cauchyKernel_le_omit {ε : ℝ} (hε : 0 < ε) (z w : ℂ) :
    ‖(z - w)⁻¹‖ₑ ≤ omitKernel ε z w + ENNReal.ofReal ε⁻¹ := by
  unfold omitKernel
  split_ifs with hd
  · rw [← ofReal_norm, norm_inv, ← dist_eq_norm]
    exact le_self_add
  · rw [zero_add, ← ofReal_norm, norm_inv, ← dist_eq_norm]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ hε (not_lt.1 hd))

namespace GoodCurve

variable {c : ℝ → ℂ} {E : Set ℝ}

theorem volume_ne_top (hc : GoodCurve c E) : volume E ≠ ⊤ := by
  obtain ⟨a, b, -, hE⟩ := hc.bdd
  exact ne_top_of_le_ne_top (by simp [Real.volume_Icc]) (measure_mono hE)

/-- The Hölder bound for the omitted kernel along the curve. -/
theorem exists_lintegral_omit_mul_le (hc : GoodCurve c E) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ f : ℂ → ℂ, Measurable f →
      ∫⁻ t in E, ∫⁻ w, omitKernel ε (c t) w * ‖f w‖ₑ ≤
        K * ENNReal.ofReal ε ^ (1 / 3 : ℝ) * eLpNorm f (3 / 2) volume := by
  obtain ⟨κ, Λ, hca⟩ := hc.chordArc
  obtain ⟨a, b, hab, hE⟩ := hc.bdd
  exact hca.exists_lintegral_omit_mul_le hc.measurable hab hE

/-- `∫_E ∫ |c t - w|⁻¹ |f(w)| ≤ K ‖f‖_{3/2} + 2 |E| ‖f‖_1`. -/
theorem exists_lintegral_cauchyKernel_le (hc : GoodCurve c E) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : ℂ → ℂ, Measurable f →
      ∫⁻ t in E, ∫⁻ w, ‖(c t - w)⁻¹‖ₑ * ‖f w‖ₑ ≤
        K * eLpNorm f (3 / 2) volume + ENNReal.ofReal 2 * volume E * ∫⁻ w, ‖f w‖ₑ := by
  obtain ⟨K, hK, hb⟩ := hc.exists_lintegral_omit_mul_le
  refine ⟨K * ENNReal.ofReal (1 / 2) ^ (1 / 3 : ℝ),
    ENNReal.mul_ne_top hK (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
    fun f hf => ?_⟩
  have hk : ∀ t, Measurable fun w : ℂ => omitKernel (1 / 2) (c t) w := fun t =>
    (measurable_omitKernel (1 / 2)).comp (f := fun w : ℂ => (c t, w)) (by fun_prop)
  calc ∫⁻ t in E, ∫⁻ w, ‖(c t - w)⁻¹‖ₑ * ‖f w‖ₑ
      ≤ ∫⁻ t in E, ((∫⁻ w, omitKernel (1 / 2) (c t) w * ‖f w‖ₑ) +
          ENNReal.ofReal 2 * ∫⁻ w, ‖f w‖ₑ) := by
        refine lintegral_mono fun t => ?_
        calc ∫⁻ w, ‖(c t - w)⁻¹‖ₑ * ‖f w‖ₑ
            ≤ ∫⁻ w, (omitKernel (1 / 2) (c t) w * ‖f w‖ₑ + ENNReal.ofReal 2 * ‖f w‖ₑ) :=
              lintegral_mono fun w => by
                have h := enorm_cauchyKernel_le_omit (by norm_num : (0 : ℝ) < 1 / 2) (c t) w
                rw [show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h
                calc ‖(c t - w)⁻¹‖ₑ * ‖f w‖ₑ
                    ≤ (omitKernel (1 / 2) (c t) w + ENNReal.ofReal 2) * ‖f w‖ₑ := by gcongr
                  _ = _ := by ring
          _ = (∫⁻ w, omitKernel (1 / 2) (c t) w * ‖f w‖ₑ) + ENNReal.ofReal 2 * ∫⁻ w, ‖f w‖ₑ := by
              rw [lintegral_add_left' (f := fun w => omitKernel (1 / 2) (c t) w * ‖f w‖ₑ)
                  ((hk t).mul hf.eNorm).aemeasurable,
                lintegral_const_mul _ hf.eNorm]
    _ = (∫⁻ t in E, ∫⁻ w, omitKernel (1 / 2) (c t) w * ‖f w‖ₑ) +
          ∫⁻ _ in E, ENNReal.ofReal 2 * ∫⁻ w, ‖f w‖ₑ :=
        lintegral_add_right' _ aemeasurable_const
    _ ≤ K * ENNReal.ofReal (1 / 2) ^ (1 / 3 : ℝ) * eLpNorm f (3 / 2) volume +
          ENNReal.ofReal 2 * volume E * ∫⁻ w, ‖f w‖ₑ := by
        gcongr
        · exact hb (1 / 2) (by norm_num) le_rfl f hf
        · rw [setLIntegral_const]
          exact le_of_eq (by ring)

/-- The restriction of the integral output is defined: `∫ (c t - w)⁻¹ f(w) dA(w)` converges
absolutely for almost every `t ∈ E`. -/
theorem ae_integrable_cauchyKernel (hc : GoodCurve c E) {R : ℝ} {f : ℂ → ℂ}
    (hf : Measurable f) (hs : ∀ w ∉ closedBall (0 : ℂ) R, f w = 0)
    (hfin : eLpNorm f (3 / 2) volume ≠ ⊤) :
    ∀ᵐ t : ℝ ∂(volume.restrict E), Integrable fun w => (c t - w)⁻¹ * f w := by
  obtain ⟨K, hK, hb⟩ := hc.exists_lintegral_cauchyKernel_le
  have hL1 := lintegral_enorm_ne_top_of_support R hf.aestronglyMeasurable hs hfin
  have hne : ∫⁻ t in E, ∫⁻ w, ‖(c t - w)⁻¹‖ₑ * ‖f w‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hK hfin,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc.volume_ne_top) hL1⟩)
      (hb f hf)
  have hcm := hc.measurable
  have hmeas : Measurable fun t : ℝ => ∫⁻ w, ‖(c t - w)⁻¹‖ₑ * ‖f w‖ₑ :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℂ => ‖(c p.1 - p.2)⁻¹‖ₑ * ‖f p.2‖ₑ)
      (by fun_prop)
  filter_upwards [ae_lt_top hmeas hne] with t ht
  refine ⟨(by fun_prop : Measurable fun w => (c t - w)⁻¹ * f w).aestronglyMeasurable, ?_⟩
  simpa [HasFiniteIntegral, eNorm_mul] using ht

/-- **The omitted part on the curve**: `‖(L - L_ε) f‖_{L¹(E)} ≤ K ε^{1/3} ‖f‖_{3/2}`. -/
theorem exists_lintegral_cauchyOp_sub_truncOp_le (hc : GoodCurve c E) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ R : ℝ, ∀ f : ℂ → ℂ, Measurable f →
      (∀ w ∉ closedBall (0 : ℂ) R, f w = 0) → eLpNorm f (3 / 2) volume ≠ ⊤ →
        ∫⁻ t in E, ‖cauchyOp f (c t) - truncOp ε f (c t)‖ₑ ≤
          K * ENNReal.ofReal ε ^ (1 / 3 : ℝ) * eLpNorm f (3 / 2) volume := by
  obtain ⟨K, hK, hb⟩ := hc.exists_lintegral_omit_mul_le
  refine ⟨K, hK, fun ε hε hε1 R f hf hs hfin => ?_⟩
  have hfi : Integrable f := ⟨hf.aestronglyMeasurable,
    (lintegral_enorm_ne_top_of_support R hf.aestronglyMeasurable hs hfin).lt_top⟩
  refine le_trans ?_ (hb ε hε hε1 f hf)
  refine lintegral_mono_ae ?_
  filter_upwards [hc.ae_integrable_cauchyKernel hf hs hfin] with t ht
  have hdiff : cauchyOp f (c t) - truncOp ε f (c t) = ∫ w, singKernel ε (c t) w * f w := by
    rw [cauchyOp, truncOp, ← integral_sub ht (truncOp_integrable hε hfi (c t))]
    congr 1
    funext w
    rw [← sub_mul, ← trunc_add_sing ε (c t) w]
    ring
  rw [hdiff]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun w => ?_)
  rw [eNorm_mul]
  gcongr
  exact enorm_singKernel_le_omitKernel hε _ _

/-- **Boundedness** of the curve restriction `L^{3/2}(B) → L¹(E)` of the Cauchy operator. -/
theorem exists_lintegral_cauchyOp_le (hc : GoodCurve c E) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : ℂ → ℂ, Measurable f → (∀ w ∉ closedBall (0 : ℂ) R, f w = 0) →
      ∫⁻ t in E, ‖cauchyOp f (c t)‖ₑ ≤ C * eLpNorm f (3 / 2) volume := by
  obtain ⟨K, hK, hb⟩ := hc.exists_lintegral_cauchyKernel_le
  set V : ℝ≥0∞ := volume (closedBall (0 : ℂ) R) ^ (1 / 3 : ℝ)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  refine ⟨K + ENNReal.ofReal 2 * volume E * V, ENNReal.add_ne_top.2 ⟨hK,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc.volume_ne_top) hV⟩,
    fun f hf hs => ?_⟩
  calc ∫⁻ t in E, ‖cauchyOp f (c t)‖ₑ
      ≤ ∫⁻ t in E, ∫⁻ w, ‖(c t - w)⁻¹‖ₑ * ‖f w‖ₑ := by
        refine lintegral_mono fun t => ?_
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        simp only [eNorm_mul]
    _ ≤ K * eLpNorm f (3 / 2) volume + ENNReal.ofReal 2 * volume E * ∫⁻ w, ‖f w‖ₑ := hb f hf
    _ ≤ K * eLpNorm f (3 / 2) volume +
          ENNReal.ofReal 2 * volume E * (eLpNorm f (3 / 2) volume * V) := by
        gcongr
        exact lintegral_enorm_le_of_support R hf.aestronglyMeasurable hs
    _ = (K + ENNReal.ofReal 2 * volume E * V) * eLpNorm f (3 / 2) volume := by ring

/-- **Compactness of the curve restriction** `L^{3/2}(B) → L¹(E)` of the Cauchy operator: for every
`M, δ` there are finitely many measurable `g` such that every `f` supported in `B` with
`‖f‖_{3/2} ≤ M` satisfies `∫_E |cauchyOp f (c t) - g (c t)| dt ≤ δ`. -/
theorem exists_cauchyOp_net (hc : GoodCurve c E) (R M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : Finset (ℂ → ℂ), (∀ g ∈ N, Measurable g) ∧ ∀ f : ℂ → ℂ, Measurable f →
      (∀ w ∉ closedBall (0 : ℂ) R, f w = 0) → eLpNorm f (3 / 2) volume ≤ ENNReal.ofReal M →
        ∃ g ∈ N, ∫⁻ t in E, ‖cauchyOp f (c t) - g (c t)‖ₑ ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨K, hK, hb⟩ := hc.exists_lintegral_cauchyOp_sub_truncOp_le
  obtain ⟨Rc, hRc⟩ := hc.bddc
  obtain ⟨a, b, hab, hE⟩ := hc.bdd
  have hcm := hc.measurable
  set R' : ℝ := max R Rc with hR'
  set M' : ℝ := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set V : ℝ≥0∞ := volume (closedBall (0 : ℂ) R) ^ (1 / 3 : ℝ)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne
  set L : ℝ := (ENNReal.ofReal M' * V).toReal + 1 with hL
  have hL0 : 0 < L := by positivity
  -- the cutoff radius
  set k : ℝ := K.toReal with hk
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  set ε : ℝ := min (1 / 2) ((δ / (2 * M' * (k + 1))) ^ 3) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hεb : K * ENNReal.ofReal ε ^ (1 / 3 : ℝ) * ENNReal.ofReal M' ≤ ENNReal.ofReal (δ / 2) := by
    have h1 : ε ^ (1 / 3 : ℝ) ≤ δ / (2 * M' * (k + 1)) := by
      calc ε ^ (1 / 3 : ℝ) ≤ ((δ / (2 * M' * (k + 1))) ^ 3) ^ (1 / 3 : ℝ) :=
            Real.rpow_le_rpow hε.le (min_le_right _ _) (by norm_num)
        _ = δ / (2 * M' * (k + 1)) := by
            rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
            exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [← ENNReal.ofReal_toReal hK, ENNReal.ofReal_rpow_of_nonneg hε.le (by norm_num),
      ← ENNReal.ofReal_mul hk0, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc k * ε ^ (1 / 3 : ℝ) * M' ≤ k * (δ / (2 * M' * (k + 1))) * M' := by gcongr
      _ = δ / 2 * (k / (k + 1)) := by field_simp
      _ ≤ δ / 2 * 1 := by
          gcongr
          exact (div_le_one (by positivity)).2 (by linarith)
      _ = δ / 2 := mul_one _
  -- the net for the truncated operator
  set η : ℝ := δ / (2 * ((b - a + 1) * L)) with hη
  have hη0 : 0 < η := by have : 0 < b - a + 1 := by linarith
                         positivity
  obtain ⟨N0, hN0m, hN0⟩ := exists_truncOp_net hε 0 R' hη0
  refine ⟨N0.image fun g z => (L : ℂ) * g z, ?_, fun f hf hs hfM => ?_⟩
  · intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
    exact measurable_const.mul (hN0m g' hg').1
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
  set fu : unitSupportedFamily 0 R' := ⟨fun w => (L : ℂ)⁻¹ * f w, hfi.const_mul _,
    fun w hw => by
      have : w ∉ closedBall (0 : ℂ) R := fun h' => hw (closedBall_subset_closedBall
        (le_max_left _ _) h')
      simp [hs w this], by
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hL0.le]
      rw [integral_const_mul, inv_mul_le_iff₀ hL0, mul_one]
      exact hint⟩
  obtain ⟨g, hgN, hg⟩ := hN0 fu
  refine ⟨fun z => (L : ℂ) * g z, Finset.mem_image.2 ⟨g, hgN, rfl⟩, ?_⟩
  have htr : ∀ t ∈ E, ‖truncOp ε f (c t) - (L : ℂ) * g (c t)‖ₑ ≤ ENNReal.ofReal (L * η) := by
    intro t ht
    have htB : c t ∈ closedBall (0 : ℂ) R' := by
      rw [mem_closedBall, dist_zero_right]
      exact (hRc t ht).trans (le_max_right _ _)
    have h := hg (c t) htB
    have hfu : truncOp ε fu.1 (c t) = (L : ℂ)⁻¹ * truncOp ε f (c t) :=
      truncOp_const_mul ε _ f (c t)
    rw [hfu] at h
    have heq : truncOp ε f (c t) - (L : ℂ) * g (c t) =
        (L : ℂ) * ((L : ℂ)⁻¹ * truncOp ε f (c t) - g (c t)) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hL0.ne'), one_mul]
    rw [heq, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hL0.le]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h.le hL0.le)
  have hsplit : ∀ t, ‖cauchyOp f (c t) - (L : ℂ) * g (c t)‖ₑ ≤
      ‖cauchyOp f (c t) - truncOp ε f (c t)‖ₑ + ‖truncOp ε f (c t) - (L : ℂ) * g (c t)‖ₑ :=
    fun t => by
      rw [show cauchyOp f (c t) - (L : ℂ) * g (c t) =
        (cauchyOp f (c t) - truncOp ε f (c t)) + (truncOp ε f (c t) - (L : ℂ) * g (c t)) by ring]
      exact eNorm_add_le _ _
  have hm1 : Measurable fun t : ℝ => ‖cauchyOp f (c t) - truncOp ε f (c t)‖ₑ :=
    (((measurable_cauchyOp hf).sub (measurable_truncOp ε hf)).comp hcm).eNorm
  calc ∫⁻ t in E, ‖cauchyOp f (c t) - (L : ℂ) * g (c t)‖ₑ
      ≤ ∫⁻ t in E, (‖cauchyOp f (c t) - truncOp ε f (c t)‖ₑ +
          ‖truncOp ε f (c t) - (L : ℂ) * g (c t)‖ₑ) := lintegral_mono fun t => hsplit t
    _ = (∫⁻ t in E, ‖cauchyOp f (c t) - truncOp ε f (c t)‖ₑ) +
          ∫⁻ t in E, ‖truncOp ε f (c t) - (L : ℂ) * g (c t)‖ₑ := lintegral_add_left hm1 _
    _ ≤ K * ENNReal.ofReal ε ^ (1 / 3 : ℝ) * ENNReal.ofReal M' +
          ∫⁻ _ in E, ENNReal.ofReal (L * η) := by
        refine add_le_add ((hb ε hε hε1 R f hf hs hfin).trans
            (by gcongr; exact hfM.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))) ?_
        exact setLIntegral_mono' hc.measurableSet htr
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        gcongr
        rw [setLIntegral_const]
        calc ENNReal.ofReal (L * η) * volume E ≤ ENNReal.ofReal (L * η) * volume (Icc a b) := by
              gcongr
          _ ≤ ENNReal.ofReal (δ / 2) := by
              rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [hη]
              have h2A : b - a ≤ b - a + 1 := by linarith
              have h0 : 0 < b - a + 1 := by linarith
              calc L * (δ / (2 * ((b - a + 1) * L))) * (b - a)
                  ≤ L * (δ / (2 * ((b - a + 1) * L))) * (b - a + 1) := by gcongr
                _ = δ / 2 := by field_simp
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end GoodCurve

/-! ### Planar operators that are compact `L^{3/2} → L¹` along good curves -/

/-- A planar operator which is measurable and, along every good curve, bounded and compact from
`L^{3/2}` data supported in a centred closed ball to `L¹` of the curve parameter. -/
structure PlanarCurveCompact (Φ : (ℂ → ℂ) → ℂ → ℂ) : Prop where
  measurable : ∀ h, Measurable h → Measurable (Φ h)
  bound : ∀ (c : ℝ → ℂ) (E : Set ℝ), GoodCurve c E → ∀ R : ℝ, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ h, Measurable h → (∀ w ∉ closedBall (0 : ℂ) R, h w = 0) →
      ∫⁻ t in E, ‖Φ h (c t)‖ₑ ≤ C * eLpNorm h (3 / 2) volume
  net : ∀ (c : ℝ → ℂ) (E : Set ℝ), GoodCurve c E → ∀ R M δ : ℝ, 0 < δ →
    ∃ N : Finset (ℂ → ℂ), (∀ g ∈ N, Measurable g) ∧ ∀ h, Measurable h →
      (∀ w ∉ closedBall (0 : ℂ) R, h w = 0) → eLpNorm h (3 / 2) volume ≤ ENNReal.ofReal M →
        ∃ g ∈ N, ∫⁻ t in E, ‖Φ h (c t) - g (c t)‖ₑ ≤ ENNReal.ofReal δ

theorem planarCurveCompact_cauchyOp : PlanarCurveCompact cauchyOp where
  measurable _ hh := measurable_cauchyOp hh
  bound _ _ hc R := hc.exists_lintegral_cauchyOp_le R
  net _ _ hc R M _ hδ := hc.exists_cauchyOp_net R M hδ

theorem PlanarCurveCompact.const_mul {Φ : (ℂ → ℂ) → ℂ → ℂ} (hΦ : PlanarCurveCompact Φ) (a : ℂ) :
    PlanarCurveCompact fun h z => a * Φ h z where
  measurable h hh := measurable_const.mul (hΦ.measurable h hh)
  bound c E hc R := by
    obtain ⟨C, hC, hb⟩ := hΦ.bound c E hc R
    refine ⟨‖a‖ₑ * C, ENNReal.mul_ne_top eNorm_ne_top hC, fun h hh hs => ?_⟩
    simp_rw [eNorm_mul]
    rw [lintegral_const_mul' _ _ eNorm_ne_top, mul_assoc]
    gcongr
    exact hb h hh hs
  net c E hc R M δ hδ := by
    obtain ⟨N, hNm, hN⟩ := hΦ.net c E hc R M (δ / (‖a‖ + 1)) (by positivity)
    classical
    refine ⟨N.image fun g z => a * g z, ?_, fun h hh hs hM => ?_⟩
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
      exact measurable_const.mul (hNm g' hg')
    · obtain ⟨g, hgN, hg⟩ := hN h hh hs hM
      refine ⟨fun z => a * g z, Finset.mem_image.2 ⟨g, hgN, rfl⟩, ?_⟩
      have h1 : ∀ t, ‖a * Φ h (c t) - a * g (c t)‖ₑ = ‖a‖ₑ * ‖Φ h (c t) - g (c t)‖ₑ := fun t => by
        rw [← mul_sub, eNorm_mul]
      simp_rw [h1]
      rw [lintegral_const_mul' _ _ eNorm_ne_top]
      calc ‖a‖ₑ * ∫⁻ t in E, ‖Φ h (c t) - g (c t)‖ₑ
          ≤ ENNReal.ofReal ‖a‖ * ENNReal.ofReal (δ / (‖a‖ + 1)) := by
            rw [ofReal_norm]; gcongr
        _ ≤ ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [norm_nonneg a]

theorem PlanarCurveCompact.conj {Φ : (ℂ → ℂ) → ℂ → ℂ} (hΦ : PlanarCurveCompact Φ) :
    PlanarCurveCompact fun h z => conj (Φ (fun w => conj (h w)) z) where
  measurable h hh := Complex.continuous_conj.measurable.comp
    (hΦ.measurable _ (Complex.continuous_conj.measurable.comp hh))
  bound c E hc R := by
    obtain ⟨C, hC, hb⟩ := hΦ.bound c E hc R
    refine ⟨C, hC, fun h hh hs => ?_⟩
    have h1 := hb (fun w => conj (h w)) (Complex.continuous_conj.measurable.comp hh)
      (fun w hw => by simp [hs w hw])
    rw [eLpNorm_conj_eq hh.aestronglyMeasurable] at h1
    refine le_trans (le_of_eq ?_) h1
    refine lintegral_congr fun t => ?_
    rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
  net c E hc R M δ hδ := by
    obtain ⟨N, hNm, hN⟩ := hΦ.net c E hc R M δ hδ
    classical
    refine ⟨N.image fun g z => conj (g z), ?_, fun h hh hs hM => ?_⟩
    · intro g hg
      obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 hg
      exact Complex.continuous_conj.measurable.comp (hNm g' hg')
    · obtain ⟨g, hgN, hg⟩ := hN (fun w => conj (h w)) (Complex.continuous_conj.measurable.comp hh)
        (fun w hw => by simp [hs w hw])
        (by rwa [eLpNorm_conj_eq hh.aestronglyMeasurable])
      refine ⟨fun z => conj (g z), Finset.mem_image.2 ⟨g, hgN, rfl⟩, ?_⟩
      refine le_trans (le_of_eq ?_) hg
      refine lintegral_congr fun t => ?_
      rw [← map_sub, ← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]

theorem planarCurveCompact_cauchyTransform :
    PlanarCurveCompact (TauCeti.cauchyTransform : (ℂ → ℂ) → ℂ → ℂ) := by
  rw [cauchyTransform_eq_mul_cauchyOp]
  exact planarCurveCompact_cauchyOp.const_mul _

theorem planarCurveCompact_cauchyTransformConj : PlanarCurveCompact cauchyTransformConj :=
  planarCurveCompact_cauchyTransform.conj

end PLaplaceGenus

#print axioms PLaplaceGenus.GoodCurve.exists_lintegral_cauchyOp_sub_truncOp_le
#print axioms PLaplaceGenus.GoodCurve.exists_lintegral_cauchyOp_le
#print axioms PLaplaceGenus.GoodCurve.exists_cauchyOp_net
#print axioms PLaplaceGenus.planarCurveCompact_cauchyTransform
#print axioms PLaplaceGenus.planarCurveCompact_cauchyTransformConj
