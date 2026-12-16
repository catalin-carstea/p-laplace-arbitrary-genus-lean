module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory Filter
open scoped ENNReal Topology

namespace PLaplaceGenus

variable {α E F : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {μ : Measure α} {p q : ℝ≥0∞} {C : ℝ} {J : E → F}

public theorem memLp_superposition (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hq0 : q ≠ 0)
    (hqt : q ≠ ∞) (_hC : 0 ≤ C) (hJ : Continuous J)
    (hg : ∀ x, ‖J x‖ ^ q.toReal ≤ C * ‖x‖ ^ p.toReal)
    {u : α → E} (hu : MemLp u p μ) : MemLp (J ∘ u) q μ := by
  have hm : AEStronglyMeasurable (J ∘ u) μ := hJ.comp_aestronglyMeasurable hu.aestronglyMeasurable
  apply (integrable_norm_rpow_iff hm hq0 hqt).mp
  apply (hu.integrable_norm_rpow hp0 hpt).const_mul C |>.mono' ?_ ?_
  · exact (Real.continuous_rpow_const (ENNReal.toReal_pos hq0 hqt).le).comp_aestronglyMeasurable hm.norm
  · filter_upwards with x
    simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact hg (u x)

/-- Vitali step for a continuous superposition after an a.e.-convergent subsequence. -/
private theorem superposition_tendsto_of_ae_of_unifIntegrable [IsFiniteMeasure μ]
    (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hq : 1 ≤ q) (hqt : q ≠ ∞)
    (hC : 0 ≤ C) (hJ : Continuous J)
    (hg : ∀ x, ‖J x‖ ^ q.toReal ≤ C * ‖x‖ ^ p.toReal)
    {u : ℕ → α → E} {v : α → E}
    (hu : ∀ n, MemLp (u n) p μ) (hv : MemLp v p μ)
    (hui : UnifIntegrable (fun n => J ∘ u n) q μ)
    (hae : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    Tendsto (fun n => eLpNorm ((J ∘ u n) - (J ∘ v)) q μ) atTop (𝓝 0) := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  apply tendsto_Lp_finite_of_tendsto_ae hq hqt
    (fun n => (memLp_superposition hp0 hpt hq0 hqt hC hJ hg (hu n)).aestronglyMeasurable)
    (memLp_superposition hp0 hpt hq0 hqt hC hJ hg hv) hui
  filter_upwards [hae] with x hx
  exact hJ.continuousAt.tendsto.comp hx

/-- Sequential continuity, conditional only on the uniform-integrability transfer. -/
private theorem superposition_tendsto_of_unifIntegrable [IsFiniteMeasure μ]
    (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hq : 1 ≤ q) (hqt : q ≠ ∞)
    (hC : 0 ≤ C) (hJ : Continuous J)
    (hg : ∀ x, ‖J x‖ ^ q.toReal ≤ C * ‖x‖ ^ p.toReal)
    {u : ℕ → α → E} {v : α → E}
    (hu : ∀ n, MemLp (u n) p μ) (hv : MemLp v p μ)
    (hui : UnifIntegrable (fun n => J ∘ u n) q μ)
    (ht : Tendsto (fun n => eLpNorm (u n - v) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((J ∘ u n) - (J ∘ v)) q μ) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hm := tendstoInMeasure_of_tendsto_eLpNorm hp0 ht
  obtain ⟨ms, _, hae⟩ := TendstoInMeasure.exists_seq_tendsto_ae
    (fun ε hε => (hm ε hε).comp hns)
  refine ⟨ms, ?_⟩
  apply superposition_tendsto_of_ae_of_unifIntegrable hp0 hpt hq hqt hC hJ hg
    (fun n => hu (ns (ms n))) hv ?_ hae
  exact hui.comp (ns ∘ ms)

private theorem unifIntegrable_superposition {ι : Type*} {u : ι → α → E}
    (hp0 : p ≠ 0) (hpt : p ≠ ∞) (hq0 : q ≠ 0) (hqt : q ≠ ∞)
    (hC : 0 ≤ C) (hJ : Continuous J) (hg : ∀ x, ‖J x‖ ^ q.toReal ≤ C * ‖x‖ ^ p.toReal)
    (hu : UnifIntegrable u p μ) : UnifIntegrable (fun i => J ∘ u i) q μ := by
  have hp := ENNReal.toReal_pos hp0 hpt
  have hq := ENNReal.toReal_pos hq0 hqt
  apply unifIntegrable_iff'.2
  intro ε hε
  by_cases hε_top : ε = ∞
  · exact ⟨1, zero_lt_one, fun i s hs hμs => hε_top ▸ le_top⟩
  rw [← ENNReal.ofReal_toReal hε_top]
  have hε_real := ENNReal.toReal_pos hε.ne' hε_top
  let η := (ε.toReal ^ q.toReal / (C + 1)) ^ (1 / p.toReal)
  have hCp : 0 < C + 1 := by linarith
  have hη : 0 < η := Real.rpow_pos_of_pos (div_pos (Real.rpow_pos_of_pos hε_real _) hCp) _
  have hηpow : η ^ p.toReal = ε.toReal ^ q.toReal / (C + 1) := by
    dsimp [η]
    rw [← Real.rpow_mul (div_nonneg (Real.rpow_nonneg hε_real.le _) hCp.le),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff'.1 hu (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  refine ⟨δ, hδ, fun i s hs hμs => ?_⟩
  have hsource := hbound i s hs hμs
  have hmem : MemLp (u i) p (μ.restrict s) := hsource.trans_lt ENNReal.ofReal_lt_top
  have hmeas := hmem.aestronglyMeasurable
  have hsrc := (ENNReal.rpow_le_rpow_iff hp).2 hsource
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hmeas, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one] at hsrc
  apply (ENNReal.rpow_le_rpow_iff hq).1
  have hmeasJ : AEStronglyMeasurable (J ∘ u i) (μ.restrict s) :=
    hJ.comp_aestronglyMeasurable hmeas
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqt hmeasJ, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal C * ‖u i x‖ₑ ^ p.toReal ∂μ.restrict s := by
      apply lintegral_mono
      intro x
      simp only [Function.comp_apply]
      rw [← ofReal_norm, ← ofReal_norm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq.le, ← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (hg (u i x))
    _ = ENNReal.ofReal C * (∫⁻ x, ‖u i x‖ₑ ^ p.toReal ∂μ.restrict s) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal η ^ p.toReal := by gcongr
    _ ≤ ENNReal.ofReal ε.toReal ^ q.toReal := by
      rw [ENNReal.ofReal_rpow_of_nonneg hη.le hp.le, ENNReal.ofReal_rpow_of_nonneg hε_real.le hq.le,
        ← ENNReal.ofReal_mul hC, hηpow]
      apply ENNReal.ofReal_le_ofReal
      calc
        C * (ε.toReal ^ q.toReal / (C + 1)) ≤ (C + 1) * (ε.toReal ^ q.toReal / (C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (Real.rpow_nonneg hε_real.le _) hCp.le)
        _ = ε.toReal ^ q.toReal := mul_div_cancel₀ _ hCp.ne'

private theorem superposition_tendsto [IsFiniteMeasure μ] (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hq : 1 ≤ q) (hqt : q ≠ ∞) (hC : 0 ≤ C) (hJ : Continuous J)
    (hg : ∀ x, ‖J x‖ ^ q.toReal ≤ C * ‖x‖ ^ p.toReal)
    {u : ℕ → α → E} {v : α → E}
    (hu : ∀ n, MemLp (u n) p μ) (hv : MemLp v p μ)
    (ht : Tendsto (fun n => eLpNorm (u n - v) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((J ∘ u n) - (J ∘ v)) q μ) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp).ne'
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  exact superposition_tendsto_of_unifIntegrable hp0 hpt hq hqt hC hJ hg hu hv
    (unifIntegrable_superposition hp0 hpt hq0 hqt hC hJ hg
      (unifIntegrable_of_tendsto_Lp hp hpt hu hv ht)) ht

/-- Continuous superposition between finite-exponent Lebesgue spaces. -/
public theorem continuous_toLp_superposition [IsFiniteMeasure μ] [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpt : p ≠ ∞) (hqt : q ≠ ∞) (hC : 0 ≤ C) (hJ : Continuous J)
    (hg : ∀ x, ‖J x‖ ^ q.toReal ≤ C * ‖x‖ ^ p.toReal) :
    Continuous (fun u : Lp E p μ =>
      (memLp_superposition (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne' hpt
        (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q)).ne' hqt hC hJ hg (Lp.memLp u)).toLp (J ∘ u)) := by
  let hmem (u : Lp E p μ) := memLp_superposition
    (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ p)).ne' hpt
    (lt_of_lt_of_le zero_lt_one (Fact.out : 1 ≤ q)).ne' hqt hC hJ hg (Lp.memLp u)
  change Continuous (fun u => (hmem u).toLp (J ∘ u))
  apply continuous_iff_seqContinuous.mpr
  intro u v ht
  apply tendsto_iff_edist_tendsto_0.mpr
  have ht' := tendsto_iff_edist_tendsto_0.mp ht
  simp only [Lp.edist_def] at ht' ⊢
  have hEq (n : ℕ) :
      eLpNorm (⇑((hmem (u n)).toLp (J ∘ u n)) - ⇑((hmem v).toLp (J ∘ v))) q μ =
        eLpNorm ((J ∘ u n) - (J ∘ v)) q μ := by
    apply eLpNorm_congr_ae
    filter_upwards [(hmem (u n)).coeFn_toLp, (hmem v).coeFn_toLp] with x h₁ h₂
    simp only [Pi.sub_apply, h₁, h₂]
  simp only [Function.comp_apply, hEq]
  exact superposition_tendsto Fact.out hpt Fact.out hqt hC hJ hg
    (fun n => (Lp.memLp (u n))) (Lp.memLp v) ht'

#print axioms unifIntegrable_superposition
#print axioms continuous_toLp_superposition

end PLaplaceGenus
