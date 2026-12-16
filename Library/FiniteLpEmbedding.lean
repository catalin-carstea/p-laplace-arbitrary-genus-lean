module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.Analysis.Normed.Operator.Basic

open MeasureTheory Filter
open scoped ENNReal

namespace FiniteLpEmbedding

variable {ι α E : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The chart measures on disjoint slices of the product. -/
@[expose] public noncomputable def chartSum (μ : ι → Measure α) : Measure (ι × α) :=
  Measure.sum fun i => Measure.map (Prod.mk i) (μ i)

private lemma ae_chartSum {μ : ι → Measure α} {P : ι × α → Prop}
    (h : ∀ i, ∀ᵐ x ∂μ i, P (i, x)) : ∀ᵐ z ∂chartSum μ, P z :=
  Measure.ae_sum_iff.mpr fun i => (measurableEmbedding_prodMk_left i).ae_map_iff.mpr (h i)

private lemma lintegral_chartSum (μ : ι → Measure α) (f : ι × α → ℝ≥0∞) :
    ∫⁻ z, f z ∂chartSum μ = ∑ i, ∫⁻ x, f (i, x) ∂μ i := by
  rw [chartSum, lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => (measurableEmbedding_prodMk_left i).lintegral_map f

private noncomputable def glue {μ : ι → Measure α} (v : ∀ i, Lp E p (μ i)) (z : ι × α) : E :=
  v z.1 z.2

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private lemma aestronglyMeasurable_glue {μ : ι → Measure α} (v : ∀ i, Lp E p (μ i)) :
    AEStronglyMeasurable (glue v) (chartSum μ) := by
  classical
  let h (i : ι) := Lp.aestronglyMeasurable (v i)
  let f : ι × α → E := ∑ i, (Prod.fst ⁻¹' {i}).indicator ((h i).mk (v i) ∘ Prod.snd)
  have hf (i : ι) (x : α) : f (i, x) = (h i).mk (v i) x := by
    simp [f, Set.indicator, Finset.sum_apply]
  refine ⟨f, Finset.stronglyMeasurable_sum _ (fun i _ => ?_), ae_chartSum fun i => ?_⟩
  · exact ((h i).stronglyMeasurable_mk.comp_measurable measurable_snd).indicator
      ((measurableSet_singleton i).preimage measurable_fst)
  · filter_upwards [(h i).ae_eq_mk] with x hx
    exact hx.trans (hf i x).symm

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private lemma eLpNorm_eq_integral_rpow {f : α → E} {ν : Measure α}
    (hp : 0 < p.toReal) (_hf : AEStronglyMeasurable f ν) :
    eLpNorm f p ν = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
  have hp0 : p ≠ 0 := by intro h; simp [h] at hp
  have hpt : p ≠ ∞ := by intro h; simp [h] at hp
  simp [eLpNorm, eLpNorm', *]

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private lemma integral_rpow_lt_top {ν : Measure α} (hp : 0 < p.toReal) (v : Lp E p ν) :
    (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂ν) < ∞ := by
  apply (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)).mp
  rw [← eLpNorm_eq_integral_rpow hp (Lp.aestronglyMeasurable v)]
  exact Lp.eLpNorm_lt_top v

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private lemma memLp_glue {μ : ι → Measure α} (hp : 0 < p.toReal)
    (v : ∀ i, Lp E p (μ i)) : MemLp (glue v) p (chartSum μ) := by
  have hf := aestronglyMeasurable_glue v
  have h : eLpNorm (glue v) p (chartSum μ) < ∞ := by
    rw [eLpNorm_eq_integral_rpow hp hf, lintegral_chartSum]
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)).mpr
      (ENNReal.sum_lt_top.mpr fun i _ => integral_rpow_lt_top hp (v i))
  unfold MemLp
  tauto

private noncomputable def assembleLinear (μ : ι → Measure α) (hp : 0 < p.toReal) :
    (∀ i, Lp E p (μ i)) →ₗ[ℝ] Lp E p (chartSum μ) where
  toFun v := (memLp_glue hp v).toLp (glue v)
  map_add' v w := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_add, MemLp.coeFn_toLp, MemLp.coeFn_toLp]
    exact ae_chartSum fun i => Lp.coeFn_add (v i) (w i)
  map_smul' c v := by
    apply Lp.ext
    grw [MemLp.coeFn_toLp, Lp.coeFn_smul, MemLp.coeFn_toLp]
    exact ae_chartSum fun i => Lp.coeFn_smul c (v i)

omit [NormedSpace ℝ E] [Fact (1 ≤ p)] in
private lemma norm_rpow_eq_lintegral {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (hp : 0 < p.toReal) (v : Lp E p ν) :
    ‖v‖ ^ p.toReal = (∫⁻ x, ‖v x‖ₑ ^ p.toReal ∂ν).toReal := by
  rw [Lp.norm_def, ENNReal.toReal_rpow, eLpNorm_eq_integral_rpow hp (Lp.aestronglyMeasurable v),
    ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

omit [Fact (1 ≤ p)] in
private lemma assembleLinear_norm_rpow {μ : ι → Measure α} (hp : 0 < p.toReal)
    (v : ∀ i, Lp E p (μ i)) :
    ‖assembleLinear μ hp v‖ ^ p.toReal = ∑ i, ‖v i‖ ^ p.toReal := by
  have h := (memLp_glue hp v).coeFn_toLp
  have heq := lintegral_congr_ae (h.fun_comp fun y => ‖y‖ₑ ^ p.toReal)
  simp only [Function.comp_apply] at heq
  simp_rw [norm_rpow_eq_lintegral hp]
  change (∫⁻ z, ‖((memLp_glue hp v).toLp (glue v)) z‖ₑ ^ p.toReal ∂chartSum μ).toReal = _
  rw [heq, lintegral_chartSum, ENNReal.toReal_sum]
  · rfl
  · exact fun i _ => (integral_rpow_lt_top hp (v i)).ne

/-- Assemble finitely many chart representatives into a single disjoint-domain
function, bounded for the usual supremum norm of the finite product. -/
public noncomputable def assemble (μ : ι → Measure α) (hp : 0 < p.toReal) :
    (∀ i, Lp E p (μ i)) →L[ℝ] Lp E p (chartSum μ) :=
  (assembleLinear μ hp).mkContinuous ((Fintype.card ι : ℝ) ^ p.toReal⁻¹) fun v => by
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp).mp
    rw [assembleLinear_norm_rpow hp v, Real.mul_rpow (by positivity) (norm_nonneg _),
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp.ne', Real.rpow_one]
    calc
      _ ≤ ∑ _i : ι, ‖v‖ ^ p.toReal :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_le_pi_norm v i) hp.le
      _ = _ := by simp [nsmul_eq_mul]

public theorem assemble_norm_rpow {μ : ι → Measure α} (hp : 0 < p.toReal)
    (v : ∀ i, Lp E p (μ i)) :
    ‖assemble μ hp v‖ ^ p.toReal = ∑ i, ‖v i‖ ^ p.toReal :=
  assembleLinear_norm_rpow hp v

/-- The assembled energy is exactly the sum of the individual chart energies. -/
public theorem assemble_energy {μ : ι → Measure α} (hp : 0 < p.toReal)
    (v : ∀ i, Lp E p (μ i)) :
    ‖assemble μ hp v‖ ^ p.toReal / p.toReal = ∑ i, ‖v i‖ ^ p.toReal / p.toReal := by
  rw [assemble_norm_rpow hp v, Finset.sum_div]

/-- A Poincaré estimate in the product norm transfers to the assembled norm. -/
public theorem norm_le_assemble_norm {μ : ι → Measure α} (hp : 0 < p.toReal)
    (v : ∀ i, Lp E p (μ i)) : ‖v‖ ≤ ‖assemble μ hp v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp
  rw [assemble_norm_rpow hp v]
  exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (v j)) _)
    (Finset.mem_univ i)

end FiniteLpEmbedding

#print axioms FiniteLpEmbedding.assemble
#print axioms FiniteLpEmbedding.assemble_norm_rpow
#print axioms FiniteLpEmbedding.assemble_energy
#print axioms FiniteLpEmbedding.norm_le_assemble_norm
