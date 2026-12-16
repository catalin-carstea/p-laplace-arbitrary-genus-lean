import AtlasSubquadraticAdmissibility
import UnboundedFieldGraph
import SingularConductivityFactor
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Matrix MeasureTheory Set TauCeti
open scoped ENNReal NNReal

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

namespace PLaplaceGenus.SobolevChartFamily

attribute [local instance] sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top

variable {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "V₂" => a.compatibleSubmodule (p := 2) two_ne_top
local notation "Vp" => a.compatibleSubmodule (p := p) hpTop
local notation "H" => PiLp 2 (fun i => a.ChartLp 2 i)

/-- The quadratic weak gradient on each chart of a compatible section. -/
def chartGradientTwo (i : ι) : V₂ →L[ℝ] a.ChartLp 2 i :=
  W1p.gradientL.comp ((ContinuousLinearMap.proj i).comp (V₂).subtypeL)

omit [Fintype ι] in
@[simp] theorem chartGradientTwo_apply (z : V₂) (i : ι) :
    a.chartGradientTwo i z = W1p.gradient (z.1 i) := rfl

private def criticalSet (u : Vp) (i : ι) : Set ChartPlane :=
  {x | W1p.gradient (u.1 i) x = 0}

omit [Fintype ι] in
private theorem measurableSet_criticalSet (u : Vp) (i : ι) : MeasurableSet (a.criticalSet hpTop u i) :=
  (Lp.stronglyMeasurable (W1p.gradient (u.1 i))).measurable (measurableSet_singleton 0)

/-- Raw weak gradients vanish on the critical sets as a closed linear condition. -/
def criticalVanishing (u : Vp) : Submodule ℝ V₂ :=
  ⨅ i, ((lpMaskL (a.measurableSet_criticalSet hpTop u i)).comp (a.chartGradientTwo i)).ker

omit [Fintype ι] in
@[simp] theorem mem_criticalVanishing (u : Vp) (z : V₂) :
    z ∈ a.criticalVanishing hpTop u ↔ ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0 := by
  simp only [criticalVanishing, Submodule.mem_iInf, LinearMap.mem_ker]
  change (∀ i, lpMaskL (a.measurableSet_criticalSet hpTop u i) (a.chartGradientTwo i z) = 0) ↔ _
  simp only [lpMaskL_eq_zero_iff, chartGradientTwo_apply, criticalSet, Set.mem_ofPred_eq]

omit [Fintype ι] in
theorem isClosed_criticalVanishing (u : Vp) : IsClosed (a.criticalVanishing hpTop u : Set V₂) := by
  convert isClosed_iInter (fun i =>
    ((lpMaskL (a.measurableSet_criticalSet hpTop u i)).comp (a.chartGradientTwo i)).isClosed_ker) using 1
  ext z
  simp only [SetLike.mem_coe, criticalVanishing, Submodule.mem_iInf, Set.mem_iInter]

/-- The factor uses the same raw covectors, metric and chart weights as the
singular quadratic energy in the subquadratic trace response. -/
def singularChartFactor (part : a.WeightedPartition) (u : Vp)
    (i : ι) (x : ChartPlane) : ChartPlane →L[ℝ] ChartPlane :=
  singularConductivityFactor p.toReal (part.weighted i x) (part.metric i x)
    (WithLp.ofLp (W1p.gradient (u.1 i) x))

theorem aestronglyMeasurable_singularChartFactor (part : a.WeightedPartition) (u : Vp)
    (hw : ∀ i, AEStronglyMeasurable (part.weighted i) (a.chartMeasure i))
    (hG : ∀ i, AEStronglyMeasurable (part.metric i) (a.chartMeasure i))
    (i : ι) : AEStronglyMeasurable (a.singularChartFactor hpTop part u i) (a.chartMeasure i) :=
  aestronglyMeasurable_singularConductivityFactor p.toReal (hw i) (hG i)
    ((PiLp.continuous_ofLp 2 _).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient (u.1 i))))

/-- The quadratic conductivity integrand for a raw W¹² variation. -/
def singularChartDensity (part : a.WeightedPartition) (u : Vp)
    (z : V₂) (i : ι) (x : ChartPlane) : ℝ :=
  part.weighted i x * (WithLp.ofLp (W1p.gradient (z.1 i) x) ⬝ᵥ
    conductivity p.toReal (part.metric i x) (WithLp.ofLp (W1p.gradient (u.1 i) x)) *ᵥ
      WithLp.ofLp (W1p.gradient (z.1 i) x))

theorem norm_singularChartFactor_sq_ae (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (part : a.WeightedPartition) (u : Vp) (z : V₂)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.metric i x).PosDef)
    (i : ι) : (fun x => ‖a.singularChartFactor hpTop part u i x (a.chartGradientTwo i z x)‖ ^ (2 : ℕ))
      =ᵐ[a.chartMeasure i] a.singularChartDensity hpTop part u z i := by
  filter_upwards [hG i, hw i] with x hGx hwx
  exact norm_singularConductivityFactor_sq hp hp₂ hwx hGx _ _

/-- The weighted graph of the critical-vanishing quadratic variations. -/
def singularVariationGraph (part : a.WeightedPartition) (u : Vp) : Submodule ℝ (V₂ × H) :=
  ((a.criticalVanishing hpTop u).comap (LinearMap.fst ℝ V₂ H)) ⊓
    lpFieldFamilyGraph a.chartMeasure a.chartGradientTwo
      (PiLp.proj 2 (fun i => a.ChartLp 2 i)) (a.singularChartFactor hpTop part u)

@[simp] theorem mem_singularVariationGraph (part : a.WeightedPartition) (u : Vp) (z : V₂ × H) :
    z ∈ a.singularVariationGraph hpTop part u ↔ z.1 ∈ a.criticalVanishing hpTop u ∧
      ∀ i, ∀ᵐ x ∂a.chartMeasure i, a.singularChartFactor hpTop part u i x (a.chartGradientTwo i z.1 x) =
        z.2 i x := by
  simp only [singularVariationGraph, Submodule.mem_inf, Submodule.mem_comap, LinearMap.fst_apply,
    mem_lpFieldFamilyGraph, PiLp.proj_apply]

theorem isClosed_singularVariationGraph (part : a.WeightedPartition) (u : Vp)
    (hw : ∀ i, AEStronglyMeasurable (part.weighted i) (a.chartMeasure i))
    (hG : ∀ i, AEStronglyMeasurable (part.metric i) (a.chartMeasure i)) :
    IsClosed (a.singularVariationGraph hpTop part u : Set (V₂ × H)) := by
  have hc := (a.isClosed_criticalVanishing hpTop u).preimage (continuous_fst (X := V₂) (Y := H))
  have hg := isClosed_lpFieldFamilyGraph a.chartMeasure a.chartGradientTwo
    (PiLp.proj 2 (fun i => a.ChartLp 2 i)) (a.singularChartFactor hpTop part u)
    (a.aestronglyMeasurable_singularChartFactor hpTop part u hw hG)
  convert hc.inter hg using 1
  ext z
  simp only [singularVariationGraph, SetLike.mem_coe, Submodule.mem_inf, mem_inter_iff,
    Submodule.mem_comap, LinearMap.fst_apply, mem_preimage]

theorem existsUnique_singularVariationGraph_iff (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (part : a.WeightedPartition) (u : Vp) (z : V₂)
    (hwm : ∀ i, AEStronglyMeasurable (part.weighted i) (a.chartMeasure i))
    (hGm : ∀ i, AEStronglyMeasurable (part.metric i) (a.chartMeasure i))
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.metric i x).PosDef) :
    (∃! y : H, (z, y) ∈ a.singularVariationGraph hpTop part u) ↔
      z ∈ a.criticalVanishing hpTop u ∧
        ∀ i, Integrable (a.singularChartDensity hpTop part u z i) (a.chartMeasure i) := by
  have h (i : ι) : MemLp (fun x => a.singularChartFactor hpTop part u i x (a.chartGradientTwo i z x))
      2 (a.chartMeasure i) ↔ Integrable (a.singularChartDensity hpTop part u z i) (a.chartMeasure i) := by
    rw [memLp_two_iff_integrable_sq_norm]
    · exact integrable_congr (a.norm_singularChartFactor_sq_ae hpTop hp hp₂ part u z hw hG i)
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((a.aestronglyMeasurable_singularChartFactor hpTop part u hwm hGm i).prodMk
          (Lp.aestronglyMeasurable (a.chartGradientTwo i z)))
  have hy := existsUnique_lpFieldFamilyGraph_iff_memLp a.chartMeasure a.chartGradientTwo
    (a.singularChartFactor hpTop part u) z
  simp_rw [h] at hy
  constructor
  · rintro ⟨y, hy', _⟩
    have hy₁ := (a.mem_singularVariationGraph hpTop part u (z, y)).mp hy'
    refine ⟨hy₁.1, fun i => (h i).mp ?_⟩
    have heq : (fun x => a.singularChartFactor hpTop part u i x (a.chartGradientTwo i z x))
        =ᵐ[a.chartMeasure i] y i := hy₁.2 i
    exact (memLp_congr_ae heq.symm).mp (Lp.memLp (y i))
  · rintro ⟨hz, hfin⟩
    obtain ⟨y, hy', hu'⟩ := hy.mpr hfin
    let P (i : ι) : H →L[ℝ] a.ChartLp 2 i := PiLp.proj 2 (fun i => a.ChartLp 2 i) i
    let F := a.singularChartFactor hpTop part u
    have hpoint := (mem_lpFieldFamilyGraph a.chartMeasure a.chartGradientTwo P F (z, y)).mp hy'
    have hy'' : (z, y) ∈ a.singularVariationGraph hpTop part u :=
      (a.mem_singularVariationGraph hpTop part u (z, y)).mpr ⟨hz, hpoint⟩
    refine ⟨y, hy'', fun w hw' => ?_⟩
    have hwpoint := ((a.mem_singularVariationGraph hpTop part u (z, w)).mp hw').2
    exact hu' w ((mem_lpFieldFamilyGraph a.chartMeasure a.chartGradientTwo P F (z, w)).mpr hwpoint)

theorem singularVariationGraph_norm_sq (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (part : a.WeightedPartition) (u : Vp) (z : a.singularVariationGraph hpTop part u)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.metric i x).PosDef) :
    ‖z.val.2‖ ^ (2 : ℕ) = ∑ i, ∫ x, a.singularChartDensity hpTop part u z.val.1 i x ∂a.chartMeasure i := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnorm := norm_Lp_rpow_eq_integral (z.val.2 i)
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) two_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
  refine hnorm.trans (integral_congr_ae ?_)
  filter_upwards [(mem_singularVariationGraph _ _ _ _ _).mp z.property |>.2 i,
    a.norm_singularChartFactor_sq_ae hpTop hp hp₂ part u z.val.1 hw hG i] with x hz hx
  exact (congrArg (fun y : ChartPlane => ‖y‖ ^ (2 : ℕ)) hz.symm).trans hx

theorem integrable_singularChartDensity_of_mem_graph (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (part : a.WeightedPartition) (u : Vp) (z : a.singularVariationGraph hpTop part u)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x)
    (hG : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.metric i x).PosDef)
    (i : ι) : Integrable (a.singularChartDensity hpTop part u z.val.1 i) (a.chartMeasure i) := by
  have h := (Lp.memLp (z.val.2 i)).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) two_ne_top
  rw [ENNReal.toReal_ofNat] at h
  simp only [Real.rpow_two] at h
  apply h.congr
  filter_upwards [(a.mem_singularVariationGraph hpTop part u _).mp z.property |>.2 i,
    a.norm_singularChartFactor_sq_ae hpTop hp hp₂ part u z.val.1 hw hG i] with x hz hx
  exact (congrArg (fun y : ChartPlane => ‖y‖ ^ (2 : ℕ)) hz.symm).trans hx

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Bounded background and partition coercivity give an ordinary L²
gradient estimate on the singular graph. -/
theorem exists_raw_gradient_le_singularVariationGraph (hp : 1 < p.toReal) (hp₂ : p.toReal < 2)
    (part : a.WeightedPartition) (u : Vp) (quadraticFields : a.GradientFields)
    {K : Set (ℝ × Mat₂)} (hK : IsCompact K)
    (hpositive : ∀ z ∈ K, 0 < z.1 ∧ z.2.PosDef)
    (hcoeff : ∀ i, ∀ᵐ x ∂a.chartMeasure i, (part.original i x, part.metric i x) ∈ K)
    (hw : ∀ i, ∀ᵐ x ∂a.chartMeasure i, 0 ≤ part.weighted i x)
    (hquad : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      quadraticFields.field i x = energyFactorCLM 2 (part.weighted i x) (part.metric i x))
    {R : ℝ} (hR : 0 < R)
    (hbound : ∀ i, ∀ᵐ x ∂a.chartMeasure i,
      Real.sqrt (lengthSq (part.metric i x) (WithLp.ofLp (W1p.gradient (u.1 i) x))) ≤ R) :
    ∃ B : ℝ≥0, ∀ z : a.singularVariationGraph hpTop part u,
      ‖(fun i => W1p.gradient (z.val.1.1 i) : ∀ i, a.ChartLp 2 i)‖ ≤ (B : ℝ) * ‖z.val.2‖ := by
  let C := R ^ (p.toReal - 2) * min 1 (p.toReal - 1)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos hR _) (lt_min zero_lt_one (sub_pos.mpr hp))
  have hG (i : ι) := (hcoeff i).mono fun _ hx => (hpositive _ hx).2
  obtain ⟨L, hL⟩ := a.exists_partition_coercivity_at_exponent (by norm_num : (0 : ℝ) < 2)
    part hK hpositive hcoeff
  let B : ℝ := (L : ℝ) / (2 * C)
  have hB : 0 ≤ B := div_nonneg L.coe_nonneg (by positivity)
  refine ⟨(Real.sqrt B).toNNReal, fun z => ?_⟩
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  have hcrit := (a.mem_criticalVanishing hpTop u z.val.1).mp
    ((a.mem_singularVariationGraph hpTop part u z.val).mp z.property).1
  let E (i : ι) (x : ChartPlane) := part.weighted i x *
    chartEnergyDensityAtExponent 2 (part.metric i) (z.val.1.1 i) x
  let Q := a.singularChartDensity hpTop part u z.val.1
  let D₂ := a.transformedGradient (p := 2) quadraticFields
  have hEeq (i : ι) : E i =ᵐ[a.chartMeasure i] fun x => ‖D₂ z.val.1.1 i x‖ ^ (2 : ℕ) / 2 := by
    filter_upwards [hG i, hw i, hquad i,
      lpFieldMap_ae (quadraticFields.field i) (quadraticFields.measurable_field i)
        (quadraticFields.upper i) (quadraticFields.bound i) (W1p.gradient (z.val.1.1 i))] with
      x hGx hwx hfx hx
    change D₂ z.val.1.1 i x = _ at hx
    have hnorm := norm_energyFactor_rpow_of_nonneg (by norm_num : (0 : ℝ) < 2) hwx hGx
      (WithLp.ofLp (W1p.gradient (z.val.1.1 i) x))
    change ‖energyFactorCLM 2 (part.weighted i x) (part.metric i x)
      (W1p.gradient (z.val.1.1 i) x)‖ ^ (2 : ℝ) = _ at hnorm
    rw [Real.rpow_two] at hnorm
    rw [hx, hfx, hnorm]
    simp only [E, chartEnergyDensityAtExponent, mul_div_assoc]
  have hE (i : ι) : Integrable (E i) (a.chartMeasure i) := by
    have h := (Lp.memLp (D₂ z.val.1.1 i)).integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) two_ne_top
    rw [ENNReal.toReal_ofNat] at h
    simp only [Real.rpow_two] at h
    exact (h.div_const 2).congr (hEeq i).symm
  have hE₀ (i : ι) : ∀ᵐ x ∂a.chartMeasure i, 0 ≤ E i x :=
    (hEeq i).mono fun _ hx => by rw [hx]; positivity
  have hEQ (i : ι) : ∀ᵐ x ∂a.chartMeasure i, E i x ≤ Q i x / (2 * C) := by
    filter_upwards [hG i, hw i, hbound i, hcrit i] with x hGx hwx hBx hzx
    let α := WithLp.ofLp (W1p.gradient (u.1 i) x)
    let β := WithLp.ofLp (W1p.gradient (z.val.1.1 i) x)
    have hzero : α = 0 → β = 0 := by
      intro h
      have hz₀ : WithLp.ofLp (W1p.gradient (u.1 i) x) = WithLp.ofLp (0 : ChartPlane) := h
      have hz := hzx (WithLp.ofLp_injective 2 hz₀)
      simp [β, hz]
    have hle := energyDensity_two_le_conductivity_of_bounded_background hp hp₂ hGx α β hBx hzero
    have hweighted := mul_le_mul_of_nonneg_left hle hwx
    apply (le_div_iff₀ (mul_pos zero_lt_two hC)).mpr
    change part.weighted i x * (energyDensity 2 (part.metric i x) β / 2) * (2 * C) ≤
      part.weighted i x * (β ⬝ᵥ conductivity p.toReal (part.metric i x) α *ᵥ β)
    convert hweighted using 1
    ring
  have hint (i : ι) : Integrable (Q i) (a.chartMeasure i) :=
    a.integrable_singularChartDensity_of_mem_graph hpTop hp hp₂ part u z hw hG i
  have htotal : (∑ i, ∫ x, E i x ∂a.chartMeasure i) ≤ ‖z.val.2‖ ^ (2 : ℕ) / (2 * C) := by
    rw [a.singularVariationGraph_norm_sq hpTop hp hp₂ part u z hw hG, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [← integral_div]
    exact integral_mono_ae (hE i) ((hint i).div_const _) (hEQ i)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mpr
  intro i
  have hpart := a.chart_energy_le_sum_weighted_at_exponent two_ne_top 2 part
    z.val.1.1 z.val.1.2 hE hE₀ i
  have hn := norm_Lp_rpow_eq_integral (W1p.gradient (z.val.1.1 i))
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) two_ne_top
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
  have hpower : ‖W1p.gradient (z.val.1.1 i)‖ ^ (2 : ℕ) ≤ B * ‖z.val.2‖ ^ (2 : ℕ) := by
    rw [hn]
    calc
      _ ≤ ∫ x, (L : ℝ) * (part.original i x *
          chartEnergyDensityAtExponent 2 (part.metric i) (z.val.1.1 i) x) ∂a.chartMeasure i := by
        have hmem := (Lp.memLp (W1p.gradient (z.val.1.1 i))).integrable_norm_rpow
          (by norm_num : (2 : ℝ≥0∞) ≠ 0) two_ne_top
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hmem
        refine integral_mono_ae hmem (hpart.1.const_mul _) ?_
        filter_upwards [hL i] with x hx
        simpa only [Real.rpow_two, chartEnergyDensityAtExponent] using hx (W1p.gradient (z.val.1.1 i) x)
      _ ≤ (L : ℝ) * ∑ j, ∫ x, E j x ∂a.chartMeasure j := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hpart.2 L.coe_nonneg
      _ ≤ (L : ℝ) * (‖z.val.2‖ ^ (2 : ℕ) / (2 * C)) :=
        mul_le_mul_of_nonneg_left htotal L.coe_nonneg
      _ = _ := by dsimp [B]; ring
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rwa [mul_pow, Real.sq_sqrt hB]

end PLaplaceGenus.SobolevChartFamily

#print axioms PLaplaceGenus.SobolevChartFamily.isClosed_singularVariationGraph
#print axioms PLaplaceGenus.SobolevChartFamily.existsUnique_singularVariationGraph_iff
#print axioms PLaplaceGenus.SobolevChartFamily.singularVariationGraph_norm_sq
#print axioms PLaplaceGenus.SobolevChartFamily.exists_raw_gradient_le_singularVariationGraph
