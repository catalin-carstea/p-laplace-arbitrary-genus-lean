import FractionalTraceGraph
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
namespace PLaplaceGenus

/-- Product rule in positive-increment coordinates, including at zero. -/
theorem boundaryIncrement_mul (η f : ℝ → ℝ) (z : ℝ × ℝ) :
    boundaryIncrement (fun x => η x * f x) z =
      η (z.2 + z.1) * boundaryIncrement f z +
        f z.2 * boundaryIncrement η z := by
  simp only [boundaryIncrement, div_eq_mul_inv]
  ring

private theorem boundaryDifferenceIntegral_mul_of_cross_memLp
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpTop : p ≠ ∞)
    {f η : ℝ → ℝ} (hf : Measurable f) (hη : Measurable η)
    (hfin : boundaryDifferenceIntegral p.toReal f < ∞)
    {M : ℝ} (hM : ∀ x, ‖η x‖ ≤ M)
    (hcross : MemLp (fun z : ℝ × ℝ => f z.2 * boundaryIncrement η z) p
      boundaryIncrementMeasure) :
    boundaryDifferenceIntegral p.toReal (fun x => η x * f x) < ∞ := by
  have hinc : MemLp (boundaryIncrement f) p boundaryIncrementMeasure :=
    (boundaryDifferenceIntegral_lt_top_iff_memLp p f hf hp0 hpTop).1 hfin
  have hmeas : Measurable (boundaryIncrement f) :=
    ((hf.comp (measurable_snd.add measurable_fst)).sub (hf.comp measurable_snd)).div measurable_fst
  have hfirst : MemLp (fun z : ℝ × ℝ => η (z.2 + z.1) * boundaryIncrement f z) p
      boundaryIncrementMeasure := by
    apply hinc.of_le_mul (c := M)
      (((hη.comp (measurable_snd.add measurable_fst)).mul hmeas).aestronglyMeasurable)
    filter_upwards with z
    change ‖η (z.2 + z.1) * boundaryIncrement f z‖ ≤ M * ‖boundaryIncrement f z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hmul : MemLp (boundaryIncrement (fun x => η x * f x)) p boundaryIncrementMeasure := by
    have heq : boundaryIncrement (fun x => η x * f x) =
        (fun z => η (z.2 + z.1) * boundaryIncrement f z) +
          (fun z => f z.2 * boundaryIncrement η z) :=
      funext (boundaryIncrement_mul η f)
    rw [heq]
    exact hfirst.add hcross
  exact (boundaryDifferenceIntegral_lt_top_iff_memLp p _ (hη.mul hf) hp0 hpTop).2 hmul
/-- Pointwise control of the cutoff increment for positive heights. -/
theorem boundaryIncrement_norm_le (η : ℝ → ℝ) (L M : ℝ)
    (hLip : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖)
    (hM : ∀ x, ‖η x‖ ≤ M) (z : ℝ × ℝ) (hz : 0 < z.1) :
    ‖boundaryIncrement η z‖ ≤ min L (2 * M / z.1) := by
  apply le_min
  · simp only [boundaryIncrement, norm_div, Real.norm_eq_abs, abs_of_pos hz]
    have h := hLip (z.2 + z.1) z.2
    simp only [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hz] at h
    exact (div_le_iff₀ hz).2 (by nlinarith)
  · simp only [boundaryIncrement, norm_div, Real.norm_eq_abs, abs_of_pos hz]
    apply (div_le_div_iff_of_pos_right hz).2
    calc
      |η (z.2 + z.1) - η z.2| ≤ |η (z.2 + z.1)| + |η z.2| := abs_sub _ _
      _ ≤ 2 * M := by
        have h₁ := hM (z.2 + z.1)
        have h₂ := hM z.2
        simp only [Real.norm_eq_abs] at h₁ h₂
        linarith

private theorem cutoff_cross_memLp {p : ℝ≥0∞} (hp : 1 < p.toReal) (hpTop : p ≠ ∞)
    {f η : ℝ → ℝ} (hmf : Measurable f) (hf : MemLp f p volume) (hmη : Measurable η)
    {L M : ℝ} (hLip : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖)
    (hM : ∀ x, ‖η x‖ ≤ M) :
    MemLp (fun z : ℝ × ℝ => f z.2 * boundaryIncrement η z) p boundaryIncrementMeasure := by
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp; linarith
  have hpos := (zero_lt_one.trans hp).le
  let C := max L (2 * M)
  have hC : 0 ≤ C :=
    le_trans (mul_nonneg zero_le_two ((norm_nonneg (η 0)).trans (hM 0))) (le_max_right L (2 * M))
  let A : ℝ → ℝ := fun t => if t ≤ 1 then C else C / t
  have hmA : Measurable A :=
    measurable_const.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.div measurable_id)
  have hA (t : ℝ) (ht : 0 < t) : 0 ≤ A t := by
    by_cases h : t ≤ 1 <;> simp [A, h, hC, div_nonneg hC ht.le]
  have hAi : IntegrableOn (fun t => A t ^ p.toReal) (Ioi (0 : ℝ)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    constructor
    · apply (integrableOn_const (C := C ^ p.toReal) (by simp [Real.volume_Ioc] :
        (volume : Measure ℝ) (Ioc 0 1) ≠ ∞)).congr_fun _ measurableSet_Ioc
      intro t ht
      simp [A, ht.2]
    · have htail : IntegrableOn (fun t : ℝ => C ^ p.toReal * t ^ (-p.toReal)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : -p.toReal < -1)
        (zero_lt_one : (0 : ℝ) < 1)).const_mul (C ^ p.toReal)
      apply htail.congr_fun _ measurableSet_Ioi
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      change C ^ p.toReal * t ^ (-p.toReal) = A t ^ p.toReal
      rw [show A t = C / t from ite_eq_right (not_le.2 ht), Real.div_rpow hC ht0.le,
        Real.rpow_neg ht0.le, div_eq_mul_inv]
  have hAfinite : (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (A t) ^ p.toReal) < ∞ := by
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun t => A t ^ p.toReal) :=
      (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))).mono
        (fun t ht => Real.rpow_nonneg (hA t ht) _)
    have h := (hasFiniteIntegral_iff_ofReal hnonneg).1 hAi.hasFiniteIntegral
    refine lt_of_eq_of_lt ?_ h
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    exact ENNReal.ofReal_rpow_of_nonneg (hA t ht) hpos
  have hfFinite : (∫⁻ y : ℝ, ‖f y‖ₑ ^ p.toReal) < ∞ :=
    lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hpTop hf.eLpNorm_lt_top
  let Q : ℝ × ℝ → ℝ := fun z => A z.1 * f z.2
  have hmQ : Measurable Q := (hmA.comp measurable_fst).mul (hmf.comp measurable_snd)
  have hQ : (∫⁻ z, ‖Q z‖ₑ ^ p.toReal ∂boundaryIncrementMeasure) < ∞ := by
    have hmeas : Measurable (fun z => ‖Q z‖ₑ ^ p.toReal) :=
      ENNReal.continuous_rpow_const.measurable.comp hmQ.eNorm
    unfold boundaryIncrementMeasure
    rw [lintegral_prod _ hmeas.aemeasurable]
    refine lt_of_eq_of_lt ?_ (ENNReal.mul_lt_top hAfinite hfFinite)
    calc
      _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (A t) ^ p.toReal *
          (∫⁻ y : ℝ, ‖f y‖ₑ ^ p.toReal) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        have hmf' : Measurable (fun y => ‖f y‖ₑ ^ p.toReal) :=
          ENNReal.continuous_rpow_const.measurable.comp hmf.eNorm
        change (∫⁻ y : ℝ, ‖Q (t, y)‖ₑ ^ p.toReal) =
          ENNReal.ofReal (A t) ^ p.toReal * (∫⁻ y : ℝ, ‖f y‖ₑ ^ p.toReal)
        rw [← lintegral_const_mul _ hmf']
        apply lintegral_congr
        intro y
        rw [show Q (t, y) = A t * f y from rfl, Real.eNorm_eq_ofReal_abs,
          abs_mul, abs_of_nonneg (hA t ht), ENNReal.ofReal_mul (hA t ht),
          ENNReal.mul_rpow_of_nonneg _ _ hpos, ← Real.eNorm_eq_ofReal_abs]
      _ = _ := lintegral_mul_const _ (ENNReal.continuous_rpow_const.measurable.comp hmA.ennreal_ofReal)
  have hQmem : MemLp Q p boundaryIncrementMeasure := by
    have hs : AEStronglyMeasurable Q boundaryIncrementMeasure := hmQ.aestronglyMeasurable
    simpa [MemLp, hs, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp₀ hpTop] using hQ
  have hinc : Measurable (boundaryIncrement η) :=
    ((hmη.comp (measurable_snd.add measurable_fst)).sub (hmη.comp measurable_snd)).div measurable_fst
  refine hQmem.of_le ((hmf.comp measurable_snd).mul hinc).aestronglyMeasurable ?_
  have ht : ∀ᵐ z ∂boundaryIncrementMeasure, 0 < z.1 := by
    unfold boundaryIncrementMeasure
    rw [Measure.restrict_prod_eq_prod_univ]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      ((measurableSet_Ioi (a := (0 : ℝ))).prod (MeasurableSet.univ (α := ℝ)))] with z hz
    exact hz.1
  filter_upwards [ht] with z hz
  have hbound := boundaryIncrement_norm_le η L M hLip hM z hz
  have hbound' : ‖boundaryIncrement η z‖ ≤ A z.1 := by
    by_cases h : z.1 ≤ 1
    · exact (hbound.trans ((min_le_left _ _).trans (le_max_left L (2 * M)))).trans_eq (ite_eq_left h).symm
    · rw [show A z.1 = C / z.1 from ite_eq_right h]
      exact hbound.trans ((min_le_right _ _).trans (div_le_div_of_nonneg_right (le_max_right _ _) hz.le))
  change ‖f z.2 * boundaryIncrement η z‖ ≤ ‖A z.1 * f z.2‖
  rw [norm_mul, norm_mul, Real.norm_eq_abs (A z.1), abs_of_nonneg (hA _ hz), mul_comm (A z.1)]
  exact mul_le_mul_of_nonneg_left hbound' (norm_nonneg _)

/-- A bounded Lipschitz cutoff preserves the fractional boundary space. -/
theorem boundaryDifferenceIntegral_mul_cutoff_lt_top {p : ℝ≥0∞} (hp : 1 < p.toReal)
    (hpTop : p ≠ ∞) {f η : ℝ → ℝ} (hmf : Measurable f) (hf : MemLp f p volume)
    (hfin : boundaryDifferenceIntegral p.toReal f < ∞) (hmη : Measurable η)
    {L M : ℝ} (hLip : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖) (hM : ∀ x, ‖η x‖ ≤ M) :
    boundaryDifferenceIntegral p.toReal (fun x => η x * f x) < ∞ := by
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp; linarith
  exact boundaryDifferenceIntegral_mul_of_cross_memLp hp₀ hpTop hmf hmη hfin hM
    (cutoff_cross_memLp hp hpTop hmf hf hmη hLip hM)

private theorem memLp_cutoff_mul {p : ℝ≥0∞} {η : ℝ → ℝ} (hmη : Measurable η)
    {M : ℝ} (hM : ∀ x, ‖η x‖ ≤ M) (f : Lp ℝ p (volume : Measure ℝ)) :
    MemLp (fun x => η x * f x) p volume := by
  refine (Lp.memLp f).of_le_mul (c := M)
    (hmη.mul (Lp.stronglyMeasurable f).measurable).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _)

private noncomputable def cutoffGraphPoint {p : ℝ≥0∞} (hp : 1 < p.toReal) (hpTop : p ≠ ∞)
    {η : ℝ → ℝ} (hmη : Measurable η) {L M : ℝ}
    (hLip : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖) (hM : ∀ x, ‖η x‖ ≤ M)
    (v : fractionalTraceGraph p) : fractionalTraceGraph p := by
  let f := v.1.1
  have hp₀ : p ≠ 0 := by intro h; simp [h] at hp; linarith
  have hprod := memLp_cutoff_mul hmη hM f
  let u := hprod.toLp _
  have hfinite : boundaryDifferenceIntegral p.toReal (u : ℝ → ℝ) < ∞ := by
    rw [boundaryDifferenceIntegral_congr_ae p.toReal hprod.coeFn_toLp]
    exact boundaryDifferenceIntegral_mul_cutoff_lt_top hp hpTop
      (Lp.stronglyMeasurable f).measurable (Lp.memLp f)
      (fractionalTraceGraph_boundaryDifferenceIntegral_lt_top hp₀ hpTop v) hmη hLip hM
  exact fractionalTraceGraphOfLp hp₀ hpTop u hfinite

private theorem cutoffGraphPoint_first_ae {p : ℝ≥0∞} (hp : 1 < p.toReal) (hpTop : p ≠ ∞)
    {η : ℝ → ℝ} (hmη : Measurable η) {L M : ℝ}
    (hLip : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖) (hM : ∀ x, ‖η x‖ ≤ M)
    (v : fractionalTraceGraph p) :
    ((cutoffGraphPoint hp hpTop hmη hLip hM v).1.1 : ℝ → ℝ) =ᵐ[volume]
      fun x => η x * v.1.1 x :=
  (memLp_cutoff_mul hmη hM v.1.1).coeFn_toLp

/-- Multiplication by a bounded Lipschitz function is continuous in the
fractional trace graph norm. -/
noncomputable def fractionalTraceCutoffL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hpTop : p ≠ ∞) {η : ℝ → ℝ} (hmη : Measurable η)
    {L M : ℝ} (hLip : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖) (hM : ∀ x, ‖η x‖ ≤ M) :
    fractionalTraceGraph p →L[ℝ] fractionalTraceGraph p := by
  let A := cutoffGraphPoint hp hpTop hmη hLip hM
  have hA (v : fractionalTraceGraph p) :
      ((A v).1.1 : ℝ → ℝ) =ᵐ[volume] fun x => η x * v.1.1 x :=
    cutoffGraphPoint_first_ae hp hpTop hmη hLip hM v
  let P : fractionalTraceGraph p →ₗ[ℝ] fractionalTraceGraph p :=
    { toFun := A
      map_add' := by
        intro v w
        apply fractionalTraceGraph_ext_first
        apply Lp.ext
        have huv : ((v + w).1.1 : ℝ → ℝ) =ᵐ[volume] (v.1.1 : ℝ → ℝ) + (w.1.1 : ℝ → ℝ) :=
          Lp.coeFn_add _ _
        have hOut : ((A v + A w).1.1 : ℝ → ℝ) =ᵐ[volume]
            ((A v).1.1 : ℝ → ℝ) + ((A w).1.1 : ℝ → ℝ) := Lp.coeFn_add _ _
        filter_upwards [hA (v + w), hA v, hA w, huv, hOut] with x hx hv hw hvw hsum
        change (A (v + w)).1.1 x = (A v + A w).1.1 x
        rw [hx, hsum, hvw, Pi.add_apply, Pi.add_apply, hv, hw, mul_add]
      map_smul' := by
        intro c v
        apply fractionalTraceGraph_ext_first
        apply Lp.ext
        have hIn : ((c • v).1.1 : ℝ → ℝ) =ᵐ[volume] c • (v.1.1 : ℝ → ℝ) := Lp.coeFn_smul _ _
        have hOut : ((c • A v).1.1 : ℝ → ℝ) =ᵐ[volume] c • ((A v).1.1 : ℝ → ℝ) := Lp.coeFn_smul _ _
        filter_upwards [hA (c • v), hA v, hIn, hOut] with x hx hv hi ho
        change (A (c • v)).1.1 x = (c • A v).1.1 x
        rw [hx, ho, hi, Pi.smul_apply, Pi.smul_apply, hv, smul_eq_mul, smul_eq_mul]
        ring }
  have hnorm (v : fractionalTraceGraph p) : ‖(P v).1.1‖ ≤ M * ‖v.1.1‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hA v] with x hx
    change ‖(A v).1.1 x‖ ≤ M * ‖v.1.1 x‖
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  refine ⟨P, P.continuous_of_seq_closed_graph ?_⟩
  intro w v u hw hu
  apply fractionalTraceGraph_ext_first
  have hfirst : Tendsto (fun n => (w n).1.1) atTop (𝓝 v.1.1) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto v).comp hw
  have hvalue : Tendsto (fun n => (P (w n)).1.1) atTop (𝓝 u.1.1) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto u).comp hu
  apply tendsto_nhds_unique hvalue
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (g := fun n => M * ‖(w n).1.1 - v.1.1‖) (fun n => norm_nonneg _)
    (fun n => ?_) ?_
  · simpa only [map_sub, Submodule.coe_sub, Prod.fst_sub] using hnorm (w n - v)
  · simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_norm_sub_tendsto_zero.1 hfirst)

theorem fractionalTraceCutoffL_first_ae {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hpTop : p ≠ ∞) {η : ℝ → ℝ} (hmη : Measurable η)
    {L M : ℝ} (hLip : ∀ x y, ‖η x - η y‖ ≤ L * ‖x - y‖) (hM : ∀ x, ‖η x‖ ≤ M)
    (v : fractionalTraceGraph p) :
    ((fractionalTraceCutoffL hp hpTop hmη hLip hM v).1.1 : ℝ → ℝ) =ᵐ[volume]
      fun x => η x * v.1.1 x :=
  cutoffGraphPoint_first_ae hp hpTop hmη hLip hM v

/-- Smooth compactly supported cutoffs act as bounded linear multipliers
on the fractional boundary graph. -/
theorem exists_fractionalTraceSmoothCutoffL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) (hpTop : p ≠ ∞)
    {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) (hcomp : HasCompactSupport η) :
    ∃ T : fractionalTraceGraph p →L[ℝ] fractionalTraceGraph p,
      ∀ v, ((T v).1.1 : ℝ → ℝ) =ᵐ[volume] fun x => η x * v.1.1 x := by
  obtain ⟨L, hL⟩ := hcomp.deriv.exists_bound_of_continuous hη.continuous_deriv_one
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuous hη.continuous
  let C : ℝ≥0 := ⟨L, (norm_nonneg (deriv η 0)).trans (hL 0)⟩
  have hLip : LipschitzWith C η :=
    lipschitzWith_of_nnNorm_deriv_le (hη.differentiable one_ne_zero)
      (fun x => NNReal.coe_le_coe.1 (hL x))
  have hLip' (x y : ℝ) : ‖η x - η y‖ ≤ L * ‖x - y‖ := by
    change ‖η x - η y‖ ≤ (C : ℝ) * ‖x - y‖
    simpa only [dist_eq_norm] using hLip.dist_le_mul x y
  exact ⟨fractionalTraceCutoffL hp hpTop hη.continuous.measurable hLip' hM,
    fractionalTraceCutoffL_first_ae hp hpTop hη.continuous.measurable hLip' hM⟩

end PLaplaceGenus
