import FractionalTraceGraph
import HalfSpaceTracePairing
import FractionalSobolevTrace
import ExtensionValue
import ExtensionDifferentiation
import Mathlib.Analysis.Normed.Operator.Banach
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Function MeasureTheory Set Filter Topology TopologicalSpace TauCeti
open scoped ENNReal

namespace PLaplaceGenus

private abbrev Plane := WithLp 2 (ℝ × ℝ)
private abbrev HalfPlane := normalHalfSpace (E := ℝ) 0
private noncomputable abbrev halfPlaneMeasure : Measure Plane := volume.restrict HalfPlane

private noncomputable def fractionalLift {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) (v : fractionalTraceGraph p) :
    W1p (volume : Measure Plane) HalfPlane p :=
  (exists_halfSpace_fractional_lift_with_trace hp hpTop (Lp.stronglyMeasurable v.1.1).measurable
    (Lp.memLp v.1.1) (fractionalTraceGraph_boundaryDifferenceIntegral_lt_top
      (zero_lt_one.trans hp).ne' hpTop v)).choose

private theorem fractionalLift_spec {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) (v : fractionalTraceGraph p) :
    (W1p.value (fractionalLift hp hpTop v) =ᵐ[halfPlaneMeasure]
      fun x => boundaryLiftCutoff x.fst * boundaryMollify (v.1.1 : ℝ → ℝ) x.fst x.snd) ∧
    (W1p.halfSpaceTrace hpTop 0 (fractionalLift hp hpTop v) =ᵐ[volume] v.1.1) :=
  (exists_halfSpace_fractional_lift_with_trace hp hpTop (Lp.stronglyMeasurable v.1.1).measurable
    (Lp.memLp v.1.1) (fractionalTraceGraph_boundaryDifferenceIntegral_lt_top
      (zero_lt_one.trans hp).ne' hpTop v)).choose_spec

private theorem ae_pos_halfPlane : ∀ᵐ x ∂halfPlaneMeasure, 0 < x.fst := by
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) HalfPlane.isOpen.measurableSet]
    with x hx
  exact (mem_normalHalfSpace 0 x).1 hx

/-- The cutoff mollifier, viewed as a linear map on the fractional graph. -/
noncomputable def halfSpaceFractionalLiftLinear {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) :
    fractionalTraceGraph p →ₗ[ℝ] W1p (volume : Measure Plane) HalfPlane p where
  toFun := fractionalLift hp hpTop
  map_add' v w := by
    let l := fractionalLift hp hpTop
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [ae_pos_halfPlane, (fractionalLift_spec hp hpTop (v + w)).1,
      (fractionalLift_spec hp hpTop v).1, (fractionalLift_spec hp hpTop w).1,
      W1p.value_add_ae (l v) (l w)] with x hx hs hv hw hsum
    have hsum' : ((v + w).1.1 : ℝ → ℝ) =ᵐ[volume]
        (v.1.1 : ℝ → ℝ) + (w.1.1 : ℝ → ℝ) := Lp.coeFn_add _ _
    have hiV := (Lp.memLp v.1.1).locallyIntegrable (Fact.out : 1 ≤ p)
    have hiW := (Lp.memLp w.1.1).locallyIntegrable (Fact.out : 1 ≤ p)
    change W1p.value (l (v + w)) x = W1p.value (l v + l w) x
    rw [hs, hsum, Pi.add_apply, hv, hw, boundaryMollify_congr_ae hsum' hx,
      boundaryMollify_add hiV hiW hx, mul_add]
  map_smul' c v := by
    let l := fractionalLift hp hpTop
    apply W1p.ext_value
    apply Lp.ext
    filter_upwards [ae_pos_halfPlane, (fractionalLift_spec hp hpTop (c • v)).1,
      (fractionalLift_spec hp hpTop v).1, W1p.value_smul_ae c (l v)] with x hx hs hv hsmul
    have hsmul' : ((c • v).1.1 : ℝ → ℝ) =ᵐ[volume] c • (v.1.1 : ℝ → ℝ) :=
      Lp.coeFn_smul _ _
    change W1p.value (l (c • v)) x = W1p.value (c • l v) x
    rw [hs, hsmul, Pi.smul_apply, smul_eq_mul, hv, boundaryMollify_congr_ae hsmul' hx,
      boundaryMollify_smul]
    ring

private theorem lintegral_eNorm_pow_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤) (hp : 0 < p.toReal)
    (f : Lp ℝ p μ) : (∫⁻ x, ENNReal.ofReal |f x| ^ p.toReal ∂μ) = ‖f‖ₑ ^ p.toReal := by
  rw [Lp.eNorm_def, eLpNorm_eq_eLpNorm' hp₀ hpTop (Lp.aestronglyMeasurable f)]
  simpa only [Real.eNorm_eq_ofReal_abs] using
    (lintegral_rpow_eNorm_eq_rpow_eLpNorm' (f := (f : X → ℝ)) hp)

/-- The Lp value of the lift is bounded just by the Lp part of its boundary data. -/
theorem halfSpaceFractionalLift_value_norm_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) :
    ∃ C : ℝ, ∀ v : fractionalTraceGraph p,
      ‖W1p.value (halfSpaceFractionalLiftLinear hp hpTop v)‖ ≤ C * ‖v.1.1‖ := by
  have hp₀ := (zero_lt_one.trans hp).ne'
  have hpr : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  have hpos := zero_lt_one.trans hpr
  obtain ⟨M, hM⟩ := lintegral_weighted_boundaryMollify_value_le hpr
  let η : ℝ → ℝ := boundaryLiftCutoff
  let μ : Measure (ℝ × ℝ) := boundaryIncrementMeasure
  let ν : Measure Plane := halfPlaneMeasure
  let e := MeasurableEquiv.toLp 2 (ℝ × ℝ)
  have hm : MeasurePreserving e μ ν := volume_preserving_normalHalfSpace
  let Z := ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal |η t| ^ p.toReal
  have hη : MemLp η p (volume.restrict (Ioi (0 : ℝ))) :=
    boundaryLiftCutoff.continuous.memLp_of_hasCompactSupport boundaryLiftCutoff.hasCompactSupport
  have hZ : Z < ∞ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hpTop hη.eLpNorm_lt_top
    simpa only [Z, Real.eNorm_eq_ofReal_abs] using this
  let K := (Z * ENNReal.ofReal M ^ p.toReal) ^ (1 / p.toReal)
  have hK : K ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpos.le)
    (ENNReal.mul_lt_top hZ (ENNReal.rpow_lt_top_of_nonneg hpos.le ENNReal.ofReal_ne_top)).ne
  refine ⟨K.toReal, fun v => ?_⟩
  let U := W1p.value (halfSpaceFractionalLiftLinear hp hpTop v)
  let f := v.1.1
  let Q : ℝ × ℝ → ℝ := fun z => η z.1 * boundaryMollify f z.1 z.2
  have hQ : Measurable Q := (boundaryLiftCutoff.continuous.measurable.comp measurable_fst).mul
    (measurable_boundaryMollify (Lp.stronglyMeasurable f).measurable)
  have hU : (U ∘ e : ℝ × ℝ → ℝ) =ᵐ[μ] Q :=
    hm.quasiMeasurePreserving.ae (fractionalLift_spec hp hpTop v).1
  have hpowers : ‖U‖ₑ ^ p.toReal ≤ (Z * ENNReal.ofReal M ^ p.toReal) * ‖f‖ₑ ^ p.toReal := by
    rw [← lintegral_eNorm_pow_eq hp₀ hpTop hpos U, ← lintegral_eNorm_pow_eq hp₀ hpTop hpos f]
    calc
      _ = ∫⁻ z, ENNReal.ofReal |U (e z)| ^ p.toReal ∂μ :=
        (hm.lintegral_comp_emb e.measurableEmbedding _).symm
      _ = ∫⁻ z, ENNReal.ofReal |Q z| ^ p.toReal ∂μ :=
        lintegral_congr_ae (hU.mono fun z hz => congrArg (fun v : ℝ => ENNReal.ofReal |v| ^ p.toReal) hz)
      _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ENNReal.ofReal |Q (t, y)| ^ p.toReal :=
        lintegral_prod _ (ENNReal.continuous_rpow_const.measurable.comp
          ((continuous_abs.measurable.comp hQ).ennreal_ofReal)).aemeasurable
      _ ≤ _ := by
        rw [mul_assoc]
        exact hM (Lp.stronglyMeasurable f).measurable boundaryLiftCutoff.continuous.measurable
  have hu : ‖U‖ₑ ≤ K * ‖f‖ₑ := by
    have h := ENNReal.rpow_le_rpow hpowers (one_div_nonneg.mpr hpos.le)
    rwa [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hpos.le), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at h
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hK (by finiteness)) hu
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using h

/-- The explicit half-space fractional lifting is bounded in the graph norm. -/
noncomputable def halfSpaceFractionalLiftL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) :
    fractionalTraceGraph p →L[ℝ] W1p (volume : Measure Plane) HalfPlane p := by
  let L := halfSpaceFractionalLiftLinear hp hpTop
  refine ⟨L, L.continuous_of_seq_closed_graph ?_⟩
  intro w v u hw hu
  apply W1p.ext_value
  have hvalue : Tendsto (fun n => W1p.value (L (w n))) atTop (𝓝 (W1p.value u)) :=
    ((W1p.valueL (mu := (volume : Measure Plane)) (Omega := HalfPlane) (p := p)).continuous.tendsto u).comp hu
  apply tendsto_nhds_unique hvalue
  have hfirst : Tendsto (fun n => (w n).1.1) atTop (𝓝 v.1.1) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto v).comp hw
  obtain ⟨C, hC⟩ := halfSpaceFractionalLift_value_norm_le hp hpTop
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero (g := fun n => C * ‖(w n).1.1 - v.1.1‖) (fun n => norm_nonneg _) (fun n => ?_) ?_
  · simpa only [L, map_sub, ← W1p.valueL_apply, Submodule.coe_sub, Prod.fst_sub] using hC (w n - v)
  · have h := tendsto_iff_norm_sub_tendsto_zero.1 hfirst
    simpa only [mul_zero] using tendsto_const_nhds.mul h

/-- The bounded lift recovers the Lp part of its boundary datum under the trace. -/
theorem halfSpaceTrace_fractionalLiftL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) (v : fractionalTraceGraph p) :
    W1p.halfSpaceTrace hpTop 0 (halfSpaceFractionalLiftL hp hpTop v) = v.1.1 :=
  Lp.ext (fractionalLift_spec hp hpTop v).2

private noncomputable def halfSpaceTraceGraphPoint {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) (u : W1p (volume : Measure Plane) HalfPlane p) :
    fractionalTraceGraph p := by
  have hp₀ := (zero_lt_one.trans hp).ne'
  have hpos := ENNReal.toReal_pos hp₀ hpTop
  have hfinite : boundaryDifferenceIntegral p.toReal (W1p.halfSpaceTrace hpTop 0 u) < ⊤ := by
    apply (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hpos)).1
    refine (halfSpaceTrace_fractionalDifference_le hp hpTop u).trans_lt ?_
    unfold fractionalTraceConstant
    finiteness
  exact fractionalTraceGraphOfLp hp₀ hpTop (W1p.halfSpaceTrace hpTop 0 u) hfinite

/-- The half-space trace as a bounded linear map with the fractional graph as codomain. -/
noncomputable def halfSpaceTraceGraphL {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) :
    W1p (volume : Measure Plane) HalfPlane p →L[ℝ] fractionalTraceGraph p := by
  let L : W1p (volume : Measure Plane) HalfPlane p →ₗ[ℝ] fractionalTraceGraph p :=
    { toFun := halfSpaceTraceGraphPoint hp hpTop
      map_add' := fun u v => fractionalTraceGraph_ext_first ((W1p.halfSpaceTrace hpTop 0).map_add u v)
      map_smul' := fun c u => fractionalTraceGraph_ext_first ((W1p.halfSpaceTrace hpTop 0).map_smul c u) }
  refine ⟨L, L.continuous_of_seq_closed_graph ?_⟩
  intro w u v hw hv
  apply fractionalTraceGraph_ext_first
  have h₁ : Tendsto (fun n => (W1p.halfSpaceTrace hpTop 0 (w n))) atTop (𝓝 v.1.1) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto v).comp hv
  have h₂ : Tendsto (fun n => (W1p.halfSpaceTrace hpTop 0 (w n))) atTop
      (𝓝 (W1p.halfSpaceTrace hpTop 0 u)) :=
    ((W1p.halfSpaceTrace hpTop 0).continuous.tendsto u).comp hw
  exact tendsto_nhds_unique h₁ h₂

/-- The cutoff extension is a bounded linear right inverse on the half-space fractional graph. -/
theorem halfSpaceTraceGraphL_rightInverse {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hpTop : p ≠ ⊤) :
    RightInverse (halfSpaceFractionalLiftL hp hpTop) (halfSpaceTraceGraphL hp hpTop) :=
  fun v => fractionalTraceGraph_ext_first (halfSpaceTrace_fractionalLiftL hp hpTop v)

#print axioms PLaplaceGenus.halfSpaceTraceGraphL_rightInverse

end PLaplaceGenus
