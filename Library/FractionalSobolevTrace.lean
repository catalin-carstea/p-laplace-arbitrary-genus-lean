import FractionalTraceEstimate
import FractionalBoundary
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Extension
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter Topology TopologicalSpace TauCeti
open scoped ENNReal ContDiff Distributions Gradient

namespace PLaplaceGenus

abbrev FractionalTracePlane := WithLp 2 (ℝ × ℝ)

/-- The trace estimate constant from the two normal segments and one tangential segment. -/
noncomputable def fractionalTraceConstant (p : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (p / (p - 1)) + 1 + ENNReal.ofReal (p / (p - 1))

private theorem lintegral_positive_comp_toLp_le {f : FractionalTracePlane → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, f (WithLp.toLp 2 (t, y))) ≤ ∫⁻ q, f q ∂volume := by
  have hcom : Measurable (fun q : ℝ × ℝ => f (WithLp.toLp 2 q)) :=
    hf.comp (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable
  calc
    _ ≤ ∫⁻ t : ℝ, ∫⁻ y : ℝ, f (WithLp.toLp 2 (t, y)) :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ q : ℝ × ℝ, f (WithLp.toLp 2 q) ∂volume := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hcom.aemeasurable]
    _ = _ := (WithLp.volume_preserving_toLp ℝ ℝ).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding f

set_option maxHeartbeats 1100000 in
private theorem smooth_boundaryDifference_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (φ : 𝓓((⊤ : Opens FractionalTracePlane), ℝ)) :
    boundaryDifferenceIntegral p.toReal (fun y => φ (WithLp.toLp 2 (0, y))) ^ (1 / p.toReal) ≤
      fractionalTraceConstant p.toReal * ‖W1p.ofTestFunctionₗ volume ⊤ p φ‖ₑ := by
  have hp_real : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  have hp₀ : 0 < p.toReal := zero_lt_one.trans hp_real
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let u : ℝ × ℝ → ℝ := fun q => φ (e q)
  let w := W1p.ofTestFunctionₗ volume ⊤ p φ
  have hφ : ContDiff ℝ 1 (φ : FractionalTracePlane → ℝ) := φ.contDiff.of_le (by simp)
  have hu : ContDiff ℝ 1 u := hφ.comp e.contDiff
  let F : FractionalTracePlane → ℝ≥0∞ := fun x => ENNReal.ofReal ‖∇ (φ : FractionalTracePlane → ℝ) x‖
  have hF : Measurable F := ((hφ.continuous_gradient one_ne_zero).norm).measurable.ennreal_ofReal
  have hpartial (v : ℝ × ℝ) (hv : ‖e v‖ = 1) (q : ℝ × ℝ) :
      ENNReal.ofReal |fderiv ℝ u q v| ≤ F (e q) := by
    have hcomp : HasFDerivAt u ((fderiv ℝ (φ : FractionalTracePlane → ℝ) (e q)).comp
        e.toContinuousLinearMap) q :=
      ((hφ.differentiable one_ne_zero _).hasFDerivAt).comp q e.toContinuousLinearMap.hasFDerivAt
    apply ENNReal.ofReal_le_ofReal
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
    calc
      _ ≤ ‖fderiv ℝ (φ : FractionalTracePlane → ℝ) (e q)‖ * ‖e v‖ :=
        (fderiv ℝ (φ : FractionalTracePlane → ℝ) (e q)).le_opNorm (e v)
      _ = _ := by rw [hv, mul_one, norm_gradient_eq_norm_fderiv]
  have hbad (v : ℝ × ℝ) (hv : ‖e v‖ = 1) :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal |fderiv ℝ u (t, y) v| ^ p.toReal) ≤
        ∫⁻ q, F q ^ p.toReal ∂volume := by
    calc
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, F (WithLp.toLp 2 (t, y)) ^ p.toReal :=
        lintegral_mono fun t => lintegral_mono fun y =>
          ENNReal.rpow_le_rpow (hpartial v hv (t, y)) hp₀.le
      _ ≤ _ := lintegral_positive_comp_toLp_le (f := fun q => F q ^ p.toReal) (hF.pow_const p.toReal)
  have hFgrad : (∫⁻ q, F q ^ p.toReal ∂volume) ^ (1 / p.toReal) = ‖W1p.gradient w‖ₑ := by
    have hae := W1p.gradient_ofTestFunctionₗ_top_ae (mu := (volume : Measure FractionalTracePlane)) (p := p) φ
    have hi : (∫⁻ q, F q ^ p.toReal ∂volume) =
        ∫⁻ q, ‖W1p.gradient w q‖ₑ ^ p.toReal ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [hae] with q hq
      rw [hq]
      exact congrArg (fun a : ℝ≥0∞ => a ^ p.toReal) (ofReal_norm _)
    rw [hi, Lp.eNorm_def]
    have hm := eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top
      (Lp.aestronglyMeasurable (W1p.gradient w))
    simpa only [Opens.coe_top, Measure.restrict_univ] using hm.symm
  have hNorm (v : ℝ × ℝ) (hv : ‖e v‖ = 1) :
      (∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal |fderiv ℝ u (t, y) v| ^ p.toReal) ^ (1 / p.toReal) ≤
        ‖w‖ₑ :=
    (ENNReal.rpow_le_rpow (hbad v hv) (one_div_nonneg.mpr hp₀.le)).trans <| hFgrad.le.trans <| by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (W1p.norm_gradient_le w)
  have hn : ‖e (1, 0)‖ = 1 := by
    change ‖WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))‖ = 1
    simp
  have ht : ‖e (0, 1)‖ = 1 := by
    change ‖WithLp.toLp 2 ((0 : ℝ), (1 : ℝ))‖ = 1
    simp
  unfold boundaryDifferenceIntegral
  refine (smoothTrace_fractionalDifference_le hu hp_real).trans ?_
  rw [fractionalTraceConstant, add_mul, add_mul, one_mul]
  have hn' := hNorm (1, 0) hn
  have ht' := hNorm (0, 1) ht
  gcongr

set_option maxHeartbeats 1200000 in
/-- The whole-space Sobolev trace on the reference line has a bounded
fractional difference seminorm. -/
theorem hyperplaneTrace_fractionalDifference_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (u : W1p (volume : Measure FractionalTracePlane) ⊤ p) :
    boundaryDifferenceIntegral p.toReal (W1p.hyperplaneTrace hp_top 0 u) ^ (1 / p.toReal) ≤
      fractionalTraceConstant p.toReal * ‖u‖ₑ := by
  have hp_real : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  let Tr : W1p (volume : Measure FractionalTracePlane) ⊤ p →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
    W1p.hyperplaneTrace hp_top 0
  let C := fractionalTraceConstant p.toReal
  let I : Lp ℝ p (volume : Measure ℝ) → ℝ≥0∞ :=
    fun f => boundaryDifferenceIntegral p.toReal f
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.1
    (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure FractionalTracePlane)) (p := p)
      hp_top u)
  choose φ hφ using hv
  have htest (n : ℕ) : I (Tr (v n)) ^ (1 / p.toReal) ≤ C * ‖v n‖ₑ := by
    have htrace : Tr (v n) =ᵐ[volume] fun y => φ n (WithLp.toLp 2 (0, y)) := by
      rw [← hφ n]
      exact W1p.hyperplaneTrace_ofTestFunction_apply_ae hp_top 0 (φ n)
    change boundaryDifferenceIntegral p.toReal (Tr (v n)) ^ (1 / p.toReal) ≤ _
    rw [boundaryDifferenceIntegral_congr_ae _ htrace, ← hφ n]
    exact smooth_boundaryDifference_norm_le hp hp_top (φ n)
  have hseq : Tendsto (fun n => Tr (v n)) atTop (𝓝 (Tr u)) :=
    (Tr.continuous.tendsto u).comp hvlim
  obtain ⟨k, hk, hkae⟩ := (tendstoInMeasure_of_tendsto_Lp hseq).exists_seq_tendsto_ae
  have hfatou : I (Tr u) ≤ liminf (fun n => I (Tr (v (k n)))) atTop :=
    boundaryDifferenceIntegral_le_liminf _ _ _
      (Lp.stronglyMeasurable (Tr u)).measurable
      (fun n => (Lp.stronglyMeasurable (Tr (v (k n)))).measurable) hkae
  have hpower (n : ℕ) : I (Tr (v (k n))) ≤ (C * ‖v (k n)‖ₑ) ^ p.toReal := by
    have h := ENNReal.rpow_le_rpow (htest (k n)) hp_real.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_real.ne', ENNReal.rpow_one] at h
  have hC : C ≠ ⊤ := by simp [C, fractionalTraceConstant]
  have hcont : Continuous (fun w : W1p (volume : Measure FractionalTracePlane) ⊤ p =>
      (C * ‖w‖ₑ) ^ p.toReal) :=
    ENNReal.continuous_rpow_const.comp ((ENNReal.continuous_const_mul hC).comp continuous_eNorm)
  have hlim : Tendsto (fun n => (C * ‖v (k n)‖ₑ) ^ p.toReal) atTop (𝓝 ((C * ‖u‖ₑ) ^ p.toReal)) :=
    (hcont.tendsto u).comp (hvlim.comp hk.tendsto_atTop)
  have hbound : I (Tr u) ≤ (C * ‖u‖ₑ) ^ p.toReal :=
    hfatou.trans ((liminf_le_liminf (Filter.Eventually.of_forall hpower)).trans hlim.liminf_eq.le)
  have h := ENNReal.rpow_le_rpow hbound (one_div_nonneg.mpr hp_real.le)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_real.ne', ENNReal.rpow_one] at h

/-- The half-space trace has the fractional difference bound for every
Sobolev function with $1 < p < \infty$. -/
theorem halfSpaceTrace_fractionalDifference_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (u : W1p (volume : Measure FractionalTracePlane) (normalHalfSpace (E := ℝ) 0) p) :
    boundaryDifferenceIntegral p.toReal (W1p.halfSpaceTrace hp_top 0 u) ^ (1 / p.toReal) ≤
      fractionalTraceConstant p.toReal * (2 * ‖u‖ₑ) := by
  have hext : ‖W1p.extendByReflectionL 0 u‖ₑ ≤ 2 * ‖u‖ₑ := by
    simpa only [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
      ENNReal.ofReal_ofNat, ofReal_norm] using
      ENNReal.ofReal_le_ofReal (W1p.norm_extendByReflectionL_le 0 u)
  rw [W1p.halfSpaceTrace_apply]
  refine (hyperplaneTrace_fractionalDifference_le hp hp_top (W1p.extendByReflectionL 0 u)).trans ?_
  gcongr

/-- The full Gagliardo integral of the half-space Sobolev trace is bounded
by the bulk Sobolev norm to power $p$. -/
theorem halfSpaceTrace_fullFractionalDifference_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (u : W1p (volume : Measure FractionalTracePlane) (normalHalfSpace (E := ℝ) 0) p) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ,
      ENNReal.ofReal (|W1p.halfSpaceTrace hp_top 0 u z - W1p.halfSpaceTrace hp_top 0 u y| /
        |z - y|) ^ p.toReal) ≤
      2 * (fractionalTraceConstant p.toReal * (2 * ‖u‖ₑ)) ^ p.toReal := by
  let f := W1p.halfSpaceTrace hp_top 0 u
  have hfp : Measurable f := (Lp.stronglyMeasurable f).measurable
  change (∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (|f z - f y| / |z - y|) ^ p.toReal) ≤ _
  rw [full_boundaryDifferenceIntegral_eq p.toReal hfp]
  have hpos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  have h := ENNReal.rpow_le_rpow (halfSpaceTrace_fractionalDifference_le hp hp_top u) hpos.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hpos.ne', ENNReal.rpow_one] at h
  gcongr

end PLaplaceGenus

#print axioms PLaplaceGenus.hyperplaneTrace_fractionalDifference_le
#print axioms PLaplaceGenus.halfSpaceTrace_fractionalDifference_le

#print axioms PLaplaceGenus.halfSpaceTrace_fullFractionalDifference_le
