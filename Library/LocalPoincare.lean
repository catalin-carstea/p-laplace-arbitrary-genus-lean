import SobolevOverlap
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal

namespace PLaplaceGenus

section Local

variable {U V : Opens ChartPlane} {p : ℝ≥0∞} [Fact (1 ≤ p)]
variable [IsFiniteMeasure ((volume : Measure ChartPlane).restrict (U : Set ChartPlane))]
variable [IsFiniteMeasure ((volume : Measure ChartPlane).restrict (V : Set ChartPlane))]

theorem value_const_ae (c : ℝ) :
    W1p.value (W1p.const c : W1p volume U p) =ᵐ[volume.restrict (U : Set ChartPlane)]
      fun _ => c := by
  rw [W1p.value_const]
  exact Lp.coeFn_const p _ c

theorem restrictL_const (hUV : U ≤ V) (c : ℝ) :
    W1p.restrictL hUV (W1p.const c : W1p volume V p) = (W1p.const c : W1p volume U p) := by
  apply W1p.ext_value
  apply Lp.ext
  have h := W1p.value_restrictL_ae hUV (W1p.const c : W1p volume V p)
  have hv := ae_mono (Measure.restrict_mono_set _ hUV) (value_const_ae (U := V) (p := p) c)
  filter_upwards [h, hv, value_const_ae (U := U) (p := p) c] with x hx hvx hux
  exact hx.trans (hvx.trans hux.symm)

theorem OrientedChartOverlap.pullback_const (φ : OrientedChartOverlap U V) (hp_top : p ≠ ∞)
    (c : ℝ) :
    φ.pullback hp_top (W1p.const c : W1p volume V p) = (W1p.const c : W1p volume U p) := by
  have hdet (x : ChartPlane) (hx : x ∈ (U : Set ChartPlane)) :
      φ.jacobianLower ≤ |(fderiv ℝ φ.toFun x).det| :=
    (φ.jacobian_bound x hx).trans (le_abs_self _)
  have hac := Measure.absolutelyContinuous_of_le_smul
    (map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen φ.differentiableOn
      φ.injectiveOn φ.mapsTo φ.jacobianLower_pos hdet)
  apply W1p.ext_value
  apply Lp.ext
  have h := W1p.value_compL_ae φ.toFun hp_top φ.differentiableOn φ.injectiveOn φ.mapsTo
    φ.derivative_bound φ.jacobianLower_pos hdet (W1p.const c : W1p volume V p)
  have hv := ae_comp_of_map_absolutelyContinuous
      (φ.differentiableOn.continuousOn.aemeasurable U.isOpen.measurableSet) hac
      (value_const_ae (U := V) (p := p) c)
  filter_upwards [h, hv, value_const_ae (U := U) (p := p) c] with x hx hvx hux
  exact hx.trans (hvx.trans hux.symm)

theorem W1p_const_one_ne_zero (hU : (volume : Measure ChartPlane) (U : Set ChartPlane) ≠ 0) :
    (W1p.const 1 : W1p volume U p) ≠ 0 := by
  intro h
  have hconst := value_const_ae (U := U) (p := p) 1
  rw [h, ← W1p.valueL_apply, map_zero] at hconst
  have hbad : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane), False := by
    filter_upwards [hconst, Lp.coeFn_zero ℝ p (volume.restrict (U : Set ChartPlane))]
      with x hx hz
    exact zero_ne_one (hz.symm.trans hx)
  rw [ae_iff] at hbad
  apply hU
  simpa [Measure.restrict_apply_univ] using hbad

theorem W1p_smul_const_one (a : ℝ) :
    a • (W1p.const 1 : W1p volume U p) = (W1p.const a : W1p volume U p) := by
  apply W1p.ext_value
  apply Lp.ext
  rw [← W1p.valueL_apply, map_smul, W1p.valueL_apply]
  filter_upwards [Lp.coeFn_smul a (W1p.value (W1p.const 1 : W1p volume U p)),
    value_const_ae (U := U) (p := p) 1, value_const_ae (U := U) (p := p) a] with x hs h1 ha
  simp only [hs, Pi.smul_apply, h1, ha, smul_eq_mul, mul_one]

/-- Poincaré–Wirtinger in the full chart Sobolev norm, modulo the local
constant one. -/
theorem exists_W1p_local_remainder (_hp_top : p ≠ ∞)
    (hconv : Convex ℝ (U : Set ChartPlane))
    (hb : Bornology.IsBounded (U : Set ChartPlane))
    (hU : (volume : Measure ChartPlane) (U : Set ChartPlane) ≠ 0) :
    ∃ K : ℝ≥0, ∀ u : W1p volume U p, ∃ m : ℝ,
      ‖u - m • W1p.const 1‖ ≤ (K : ℝ) * ‖W1p.gradient u‖ := by
  let μ := (volume : Measure ChartPlane)
  let K := μ.real (Metric.ball (0 : ChartPlane) 1) *
    Metric.diam (U : Set ChartPlane) ^ (Module.finrank ℝ ChartPlane + 1) / μ.real (U : Set ChartPlane)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨(K + 1).toNNReal, fun u => ?_⟩
  let m := ⨍ y in (U : Set ChartPlane), W1p.value u y ∂μ
  refine ⟨m, ?_⟩
  rw [W1p_smul_const_one]
  let w := u - (W1p.const m : W1p volume U p)
  have hgradient : W1p.gradient w = W1p.gradient u := by
    change W1p.gradient (u - W1p.const m) = _
    rw [map_sub, W1p.gradient_const, sub_zero]
  have hvae : W1p.value w =ᵐ[μ.restrict (U : Set ChartPlane)] fun x => W1p.value u x - m := by
    change W1p.value (u - W1p.const m) =ᵐ[_] _
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (W1p.value u) (W1p.value (W1p.const m : W1p volume U p)),
      value_const_ae (U := U) (p := p) m] with x hx hm
    simp only [hx, Pi.sub_apply, hm]
  have hbase := W1p.eLpNorm_value_sub_setAverage_le_of_convex (S := (U : Set ChartPlane))
    hconv hb subset_rfl hU u
  have hbound : eLpNorm (W1p.value w) p (μ.restrict (U : Set ChartPlane)) ≤
      ENNReal.ofReal K * ‖W1p.gradient u‖ₑ := by
    exact (eLpNorm_congr_ae hvae).trans_le hbase
  have hreal : ‖W1p.value w‖ ≤ K * ‖W1p.gradient u‖ := by
    have hne : ‖W1p.gradient u‖ₑ ≠ ⊤ := eNorm_ne_top
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne) hbound
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK, toReal_eNorm] at ht
    exact (Lp.norm_def _).trans_le ht
  calc
    ‖w‖ ≤ ‖W1p.value w‖ + ‖W1p.gradient w‖ := W1p.norm_le_norm_value_add_norm_gradient w
    _ ≤ K * ‖W1p.gradient u‖ + ‖W1p.gradient u‖ := by
      exact (congrArg (fun v => ‖W1p.value w‖ + ‖v‖) hgradient).trans_le (add_le_add_left hreal _)
    _ = _ := by rw [Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ K + 1)]; ring

end Local

end PLaplaceGenus
