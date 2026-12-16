module

public import Proof.FoundationSupplement.TauCeti.Analysis.Complex.Wirtinger.Beurling.Lp
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm

public section

open Filter MeasureTheory TauCeti
open scoped NNReal ENNReal Topology

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "CLp" => fun p : ℝ≥0∞ => Lp ℂ p CMeasure

private theorem tendsto_linfty_smul_Lp_of_ae_tendsto
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ∞)
    {m : ℕ → CLp ∞} {m₀ : CLp ∞} {K : ℝ≥0}
    (hm : ∀ n, ‖m n‖ ≤ K) (hm₀ : ‖m₀‖ ≤ K)
    (hae : ∀ᵐ z ∂CMeasure, Tendsto (fun n => m n z) atTop (𝓝 (m₀ z)))
    (u : CLp p) : Tendsto (fun n => m n • u) atTop (𝓝 (m₀ • u)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2
  have hmBound : ∀ᵐ z ∂CMeasure, ∀ n, ‖m n z‖ ≤ K :=
    ae_all_iff.2 fun n => (Lp.ae_norm_le_norm_top (m n)).mono fun _ hz => hz.trans (hm n)
  have hm₀Bound : ∀ᵐ z ∂CMeasure, ‖m₀ z‖ ≤ K :=
    (Lp.ae_norm_le_norm_top m₀).mono fun _ hz => hz.trans hm₀
  have hRep (n : ℕ) :
      (fun z => (m n • u) z - (m₀ • u) z) =ᵐ[CMeasure]
        (fun z => m n z * u z - m₀ z * u z) := by
    filter_upwards [Lp.coeFn_lpSMul (r := p) (m n) u, Lp.coeFn_lpSMul (r := p) m₀ u] with z h₁ h₂
    rw [h₁, h₂]
    rfl
  have hT := tendsto_eLpNorm_sub_of_ae_tendsto
    (m := CMeasure) (f := fun n z => m n z * u z) (g := fun z => m₀ z * u z)
    (C := 2 * K) hpTop
    (Eventually.of_forall fun n => (Lp.aestronglyMeasurable (m n)).mul (Lp.aestronglyMeasurable u))
    (Lp.memLp u)
    (Eventually.of_forall fun n => by
      filter_upwards [hmBound, hm₀Bound] with z h₁ h₂
      change (↑‖m n z * u z - m₀ z * u z‖₊ : ℝ≥0∞) ≤ ↑(2 * K) * ↑‖u z‖₊
      rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
      change ‖m n z * u z - m₀ z * u z‖ ≤ ((2 : ℝ) * K) * ‖u z‖
      calc
        _ = ‖(m n z - m₀ z) * u z‖ := by rw [sub_mul]
        _ = ‖m n z - m₀ z‖ * ‖u z‖ := norm_mul _ _
        _ ≤ ((2 : ℝ) * K) * ‖u z‖ :=
          mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith [h₁ n, h₂])) (norm_nonneg _))
    (hae.mono fun z hz => hz.mul tendsto_const_nhds)
  refine hT.congr fun n => ?_
  exact eLpNorm_congr_ae (hRep n).symm

/-- The (L^p) source solution is stable under almost-everywhere
bounded approximation of the principal coefficient and strong
(L^p) approximation of the right-hand side. -/
theorem tendsto_Beurling_source_of_ae_coeff
    {p : ℝ≥0∞} (hp : 1 < p) (hpTop : p ≠ ∞) [Fact (1 ≤ p)]
    {m : ℕ → CLp ∞} {m₀ : CLp ∞} {K : ℝ≥0}
    (hK : K * ‖beurlingLp (F := ℂ) p hp hpTop‖ < 1)
    (hm : ∀ n, ‖m n‖ ≤ K) (hm₀ : ‖m₀‖ ≤ K)
    (hae : ∀ᵐ z ∂CMeasure, Tendsto (fun n => m n z) atTop (𝓝 (m₀ z)))
    {s g : ℕ → CLp p} {s₀ g₀ : CLp p}
    (hs : Tendsto s atTop (𝓝 s₀))
    (hg : ∀ n, g n - m n • beurlingLp p hp hpTop (g n) = s n)
    (hg₀ : g₀ - m₀ • beurlingLp p hp hpTop g₀ = s₀) :
    Tendsto g atTop (𝓝 g₀) := by
  let B := beurlingLp (F := ℂ) p hp hpTop
  let contractionBound := (K : ℝ) * ‖B‖
  have hcontractionBound : 0 < 1 - contractionBound := sub_pos.mpr hK
  let V := fun n => (s n - s₀) + (m n • B g₀ - m₀ • B g₀)
  have hV : Tendsto V atTop (𝓝 0) := by
    have h := (hs.sub (tendsto_const_nhds (x := s₀))).add
      ((tendsto_linfty_smul_Lp_of_ae_tendsto hpTop hm hm₀ hae (B g₀)).sub (tendsto_const_nhds (x := m₀ • B g₀)))
    simpa only [V, sub_self, add_zero] using h
  have hineq (n : ℕ) : ‖g n - g₀‖ ≤ ‖V n‖ / (1 - contractionBound) := by
    have hv : g n - g₀ = m n • B (g n - g₀) + V n := by
      dsimp only [V]
      rw [← hg n, ← hg₀, map_sub]
      have hsmul : m n • (B (g n) - B g₀) = m n • B (g n) - m n • B g₀ := by
        rw [sub_eq_add_neg, Lp.add_smul]
        rw [show m n • (- B g₀) = -(m n • B g₀) by
          simpa only [neg_one_smul] using (Lp.smul_comm (-1 : ℂ) (m n) (B g₀)).symm,
          ← sub_eq_add_neg]
      rw [hsmul]
      abel
    have hsum := (congrArg norm hv).le.trans (norm_add_le _ _)
    have hmul : ‖m n • B (g n - g₀)‖ ≤ contractionBound * ‖g n - g₀‖ := by
      calc
        _ ≤ ‖m n‖ * ‖B (g n - g₀)‖ := Lp.norm_smul_le _ _
        _ ≤ K * (‖B‖ * ‖g n - g₀‖) :=
          mul_le_mul (hm n) (B.le_opNorm _) (norm_nonneg _) K.coe_nonneg
        _ = _ := (mul_assoc _ _ _).symm
    apply (le_div_iff₀ hcontractionBound).2
    nlinarith [hsum.trans (add_le_add_left hmul _)]
  apply tendsto_iff_norm_sub_tendsto_zero.2
  have hR : Tendsto (fun n => ‖V n‖ / (1 - contractionBound)) atTop (𝓝 0) := by
    simpa only [norm_zero, zero_div] using hV.norm.div_const (1 - contractionBound)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR (fun _ => norm_nonneg _) hineq

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_Beurling_source_of_ae_coeff
