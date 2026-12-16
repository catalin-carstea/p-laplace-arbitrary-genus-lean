module

public import BeltramiRectificationError
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)

/-- Strong supercritical convergence of a gradient minus an identity
part supplies uniform local (L^2) bounds for the full gradients. -/
theorem exists_eventually_eLpNorm_two_le_of_tendsto_supercritical
    {p : ℝ≥0∞} (hp : 2 < p) (hpt : p ≠ (∞ : ℝ≥0∞))
    {A : ℕ → ℂ → ℂ} {A₀ : ℂ → ℂ} (hA : ∀ n, Continuous (A n))
    (hA₀ : MemLp (fun z => A₀ z - 1) p CMeasure)
    (ht : Tendsto (fun n => eLpNorm (fun z => A n z - A₀ z) p CMeasure) atTop (𝓝 0))
    {S : Set ℂ} (hS : IsCompact S) :
    ∃ C : ℝ≥0∞, C ≠ (∞ : ℝ≥0∞) ∧ ∀ᶠ n in atTop, eLpNorm (A n) 2 ((CMeasure).restrict S) ≤ C := by
  let M := (CMeasure).restrict S
  have : IsFiniteMeasure M := isFiniteMeasure_restrict.2 hS.measure_lt_top.ne
  have hA₀p : MemLp A₀ p M := by
    have h : MemLp ((fun z => A₀ z - 1) + fun _ => (1 : ℂ)) p M :=
      (hA₀.restrict S).add (memLp_const (1 : ℂ))
    refine h.ae_eq (Eventually.of_forall fun z => ?_)
    change A₀ z - 1 + 1 = A₀ z
    ring
  let ρ : ℝ := 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal
  have hρ : 0 ≤ ρ := by
    apply sub_nonneg.2
    exact one_div_le_one_div_of_le (by norm_num) (ENNReal.toReal_mono hpt hp.le)
  let C := (1 + eLpNorm A₀ p M) * M univ ^ ρ
  have hC : C ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hA₀p.eLpNorm_ne_top⟩)
      (ENNReal.rpow_ne_top_of_nonneg hρ (measure_ne_top M univ))
  refine ⟨C, hC, ?_⟩
  have hsmall : ∀ᶠ n in atTop, eLpNorm (fun z => A n z - A₀ z) p CMeasure < 1 :=
    ht (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1) : Iio (1 : ℝ≥0∞) ∈ 𝓝 0)
  filter_upwards [hsmall] with n hn
  have hAdd := eLpNorm_add_le (f := fun z => A n z - A₀ z) (g := A₀) (μ := M)
    (p := p) (one_le_two.trans hp.le)
  have heq : (fun z => A n z - A₀ z) + A₀ = A n := by ext z; exact sub_add_cancel _ _
  rw [heq] at hAdd
  have hd : eLpNorm (A n) p M ≤ 1 + eLpNorm A₀ p M :=
    hAdd.trans (add_le_add_left ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hn.le) _)
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le
    (hA n).aestronglyMeasurable).trans ?_
  exact mul_le_mul' hd le_rfl

/-- The (L^1) size of the transported antiholomorphic error vanishes
when the approximating coefficients converge a.e. with a common
ellipticity bound. The only gradient bound is local (L^2). -/
theorem tendsto_lintegral_eNorm_beltramiRectificationError
    {U : Opens ℂ} {T S : Set ℂ} (hT : MeasurableSet T) (hSU : S ⊆ U)
    (e : ℕ → ℂ ≃ₜ ℂ) {A μ : ℕ → ℂ → ℂ} {a b : ℂ → ℂ}
    (hA : ∀ n, Continuous (A n)) (hA0 : ∀ n z, A n z ≠ 0)
    (hμ : ∀ n, Measurable (μ n)) {K : ℝ≥0} (hK : K < 1)
    (hμK : ∀ n z, ‖μ n z‖ ≤ (K : ℝ))
    (hD : ∀ n z, HasFDerivAt (e n) (wirtingerPartsCLM (A n z) (μ n z * A n z)) z)
    (hMaps : ∀ᶠ n in atTop, (e n) ⁻¹' T ⊆ S)
    (ha : MemLp a 2 ((CMeasure).restrict S))
    {C : ℝ≥0∞} (hC : C ≠ (∞ : ℝ≥0∞))
    (hAL : ∀ᶠ n in atTop, eLpNorm (A n) 2 ((CMeasure).restrict S) ≤ C)
    (m : Lp ℂ ∞ CMeasure) (hm : ‖m‖ ≤ (K : ℝ))
    (hb : ∀ᵐ z ∂(CMeasure).restrict (U : Set ℂ), b z = m z * a z)
    (hμt : ∀ᵐ z ∂CMeasure, Tendsto (fun n => μ n z) atTop (𝓝 (m z))) :
    Tendsto (fun n => ∫⁻ y in T, ‖beltramiRectificationError (e n) (A n) (μ n) a b y‖ₑ ∂CMeasure)
      atTop (𝓝 0) := by
  let M := (CMeasure).restrict S
  let F := fun n z => (m z - μ n z) * a z
  have hM : M ≤ CMeasure := Measure.restrict_le_self
  have hmK : ∀ᵐ z ∂M, ‖m z‖ ≤ (K : ℝ) :=
    ae_mono hM ((Lp.ae_norm_le_norm_top m).mono fun _ hz => hz.trans hm)
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) M :=
    (((Lp.aestronglyMeasurable m).mono_measure hM).sub (hμ n).aestronglyMeasurable).mul ha.aestronglyMeasurable
  have hFbound (n : ℕ) : ∀ᵐ z ∂M, ‖F n z - (0 : ℂ)‖ₑ ≤ ↑(2 * K) * ‖a z‖ₑ := by
    filter_upwards [hmK] with z hz
    rw [sub_zero]
    change (↑‖(m z - μ n z) * a z‖₊ : ℝ≥0∞) ≤ ↑(2 * K) * ↑‖a z‖₊
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
    change ‖(m z - μ n z) * a z‖ ≤ ((2 : ℝ) * K) * ‖a z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [hμK n z])) (norm_nonneg _)
  have hFL : ∀ᵐ z ∂M, Tendsto (fun n => F n z) atTop (𝓝 ((0 : ℂ → ℂ) z)) := by
    filter_upwards [ae_mono hM hμt] with z hz
    simpa only [F, Pi.zero_apply, sub_self, zero_mul] using
      ((tendsto_const_nhds (x := m z)).sub hz).mul_const (a z)
  have hF2 : Tendsto (fun n => eLpNorm (F n) 2 M) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendsto_eLpNorm_sub_of_ae_tendsto (g := (0 : ℂ → ℂ)) ENNReal.ofNat_ne_top
      (Eventually.of_forall hFmeas) ha (Eventually.of_forall hFbound) hFL
  have hLimit : Tendsto (fun n => C * eLpNorm (F n) 2 M) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hF2 (Or.inr hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ => (0 : ℝ≥0∞))
    tendsto_const_nhds hLimit (Eventually.of_forall fun _ => zero_le) 
  filter_upwards [hMaps, hAL] with n hMapsN hALN
  have hμlt (z : ℂ) : ‖μ n z‖ < 1 := (hμK n z).trans_lt (by exact_mod_cast hK)
  have hb' : ∀ᵐ z ∂M, b z = m z * a z := ae_mono (Measure.restrict_mono_set _ hSU) hb
  have hHolder : eLpNorm (fun z => A n z * F n z) 1 M ≤ eLpNorm (A n) 2 M * eLpNorm (F n) 2 M :=
    eLpNorm_smul_le_mul_eLpNorm (hA n).aestronglyMeasurable (hFmeas n)
  calc
    _ = ∫⁻ z in (e n) ⁻¹' T, ‖A n z * (b z - μ n z * a z)‖ₑ ∂CMeasure :=
      lintegral_eNorm_beltramiRectificationError hT (e n) (hD n) (hA0 n) hμlt
    _ ≤ ∫⁻ z, ‖A n z * (b z - μ n z * a z)‖ₑ ∂M :=
      lintegral_mono_set hMapsN
    _ = ∫⁻ z, ‖A n z * F n z‖ₑ ∂M := by
      apply lintegral_congr_ae
      filter_upwards [hb'] with z hz
      rw [hz, show F n z = (m z - μ n z) * a z from rfl, sub_mul]
    _ = eLpNorm (fun z => A n z * F n z) 1 M :=
      (eLpNorm_one_eq_lintegral_eNorm ((hA n).aestronglyMeasurable.mul (hFmeas n))).symm
    _ ≤ C * eLpNorm (F n) 2 M := hHolder.trans (mul_le_mul' hALN le_rfl)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_eventually_eLpNorm_two_le_of_tendsto_supercritical
#print axioms PLaplaceGenus.tendsto_lintegral_eNorm_beltramiRectificationError
