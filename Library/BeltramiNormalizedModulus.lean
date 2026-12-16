module

public import CauchyQuantitative
public import BeltramiDiskLp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Backport.DLpMisc
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "Whole" => (⊤ : Opens ℂ)

theorem hasWeakFDerivOn_of_classical_Wirtinger_parts {χ A B : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hD : ∀ z, HasFDerivAt χ (wirtingerPartsCLM (A z) (B z)) z) :
    HasWeakFDerivOn CMeasure Whole χ (fun z => wirtingerPartsCLM (A z) (B z)) :=
  (hχ.contDiffOn.hasWeakFDerivOn_fderiv (μ := CMeasure) (Ω := Whole)).congr_ae_deriv
    (Eventually.of_forall fun z => (hD z).fderiv)

theorem norm_continuous_Linfty_class_le {f : ℂ → ℂ} (K : ℝ≥0)
    (hfm : MemLp f (∞ : ℝ≥0∞) CMeasure) (hK : ∀ z, ‖f z‖ ≤ (K : ℝ)) :
    ‖hfm.toLp f‖ ≤ (K : ℝ) := by
  -- A.1 `Lp.norm_top_le_of_ae_bound` is `Lp.norm_le_of_ae_bound_top` in the 66dd4d8 backport.
  apply Lp.norm_le_of_ae_bound_top K.coe_nonneg
  filter_upwards [hfm.coeFn_toLp] with z hz
  rw [hz]
  exact hK z

private theorem real_alpha_pos {p : ℝ≥0∞} (hp : 2 < p) (hpt : p ≠ (∞ : ℝ≥0∞)) :
    0 < (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ) := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp).ne'
  have hdiv : (2 : ℝ≥0∞) / p < 1 :=
    (ENNReal.div_lt_iff (Or.inl hp0) (Or.inl hpt)).2 (by simpa only [one_mul] using hp)
  have h1 : (1 : ℝ≥0∞) - 2 / p < (∞ : ℝ≥0∞) := (tsub_le_self).trans_lt ENNReal.one_lt_top
  exact ENNReal.toNNReal_pos_iff.2 ⟨tsub_pos_of_lt hdiv, h1⟩

/-- A uniform continuous modulus for all normalized (C^1) Beltrami
solutions with one ellipticity bound and one support disk. It depends on
neither the derivatives of the coefficient nor the chosen solution. -/
theorem exists_normalized_Beltrami_modulus_of_disk
    {p : ℝ≥0∞} (hp : 2 < p) (hpt : p ≠ (∞ : ℝ≥0∞)) [Fact (1 ≤ p)]
    (K : ℝ≥0)
    (hK : K * ‖beurlingLp (F := ℂ) p ((show (1 : ℝ≥0∞) < 2 by norm_num).trans hp) hpt‖ < 1)
    (c : ℂ) (r : ℝ) :
    ∃ modulus : ℝ → ℝ, Continuous modulus ∧ modulus 0 = 0 ∧
      ∀ {μ χ A : ℂ → ℂ}, Continuous μ → Continuous A → ContDiff ℝ 1 χ →
        (∀ z, ‖μ z‖ ≤ (K : ℝ)) → support μ ⊆ closedBall c r →
        Tendsto (fun z => χ z - z) (Bornology.cobounded ℂ) (𝓝 0) →
        (∀ z, HasFDerivAt χ (wirtingerPartsCLM (A z) (μ z * A z)) z) →
        ∀ z w, dist (χ z) (χ w) ≤ modulus (dist z w) := by
  have hp1 : 1 < p := (show (1 : ℝ≥0∞) < 2 by norm_num).trans hp
  let Be := beurlingLp (F := ℂ) p hp1 hpt
  obtain ⟨C, hC, hMorrey⟩ := exists_Cauchy_rep_dist_bound hp hpt
  obtain ⟨D, hD, hBound⟩ := exists_disk_Lp_bound c r K p
  let α := (((1 : ℝ≥0∞) - 2 / p).toNNReal : ℝ)
  have hα : 0 < α := real_alpha_pos hp hpt
  let Q := D / (1 - (K : ℝ) * ‖Be‖)
  let modulus := fun d : ℝ => d + C * Q * d ^ α
  have hQ : 0 ≤ Q := div_nonneg hD (sub_pos.mpr hK).le
  refine ⟨modulus, continuous_id.add ((Real.continuous_rpow_const hα.le).const_mul (C * Q)),
    by simp [modulus, Real.zero_rpow hα.ne'], ?_⟩
  intro μ χ A hμ hA hχ hmK hmS hInf hχD z w
  have hμ0 : ∀ᵐ z ∂CMeasure, z ∉ closedBall c r → μ z = 0 :=
    Eventually.of_forall fun z hz => Function.notMem_support.1 (fun h => hz (hmS h))
  have hμTop : MemLp μ (∞ : ℝ≥0∞) CMeasure :=
    memLp_top_of_bound hμ.aestronglyMeasurable K (Eventually.of_forall hmK)
  obtain ⟨hμp, hμN⟩ := hBound hμ.aestronglyMeasurable (Eventually.of_forall hmK) hμ0
  let B := fun z => μ z * A z
  let S := fun z => χ z - z
  have hBc : Continuous B := hμ.mul hA
  have hBs : support B ⊆ closedBall c r := by
    intro z hz
    exact hmS (fun h => hz (by simp [B, h]))
  have hBcs : HasCompactSupport B :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure (closure_minimal hBs isClosed_closedBall)
  have hB : MemLp B p CMeasure := hBc.memLp_of_hasCompactSupport hBcs
  let m := hμTop.toLp μ
  have hm : ‖m‖ ≤ (K : ℝ) := norm_continuous_Linfty_class_le K hμTop hmK
  have he : ∀ᵐ z ∂CMeasure, B z = m z * A z := by
    filter_upwards [hμTop.coeFn_toLp] with z hz
    rw [show m z = μ z from hz]
  have hWeak := hasWeakFDerivOn_of_classical_Wirtinger_parts hχ hχD
  obtain ⟨hae, _⟩ := normalized_weakWirtinger_eq_cauchy_and_beurling hχ.continuous hInf hWeak hp hpt hB hBs
  have hSource := normalized_weakBeltrami_source_equation hχ.continuous hInf hWeak hp hpt hB hBs
    m hμp hμTop.coeFn_toLp he
  have hBnorm : ‖hB.toLp B‖ ≤ Q :=
    (norm_Beltrami_source_le hp1 hpt hK hm hSource).trans
      (div_le_div_of_nonneg_right hμN (sub_pos.mpr hK).le)
  have hS : Continuous S := hχ.continuous.sub continuous_id
  have h := hMorrey hB hBs hS hae.symm z w
  have hRep (u : ℂ) : χ u = u + S u := by
    dsimp only [S]
    ring
  calc
    dist (χ z) (χ w) ≤ dist z w + dist (S z) (S w) := by
      rw [hRep z, hRep w, dist_eq_norm, dist_eq_norm, dist_eq_norm,
        show z + S z - (w + S w) = (z - w) + (S z - S w) by ring]
      exact norm_add_le _ _
    _ ≤ modulus (dist z w) := by
      dsimp only [modulus]
      gcongr
      exact h.trans (by gcongr)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_normalized_Beltrami_modulus_of_disk
