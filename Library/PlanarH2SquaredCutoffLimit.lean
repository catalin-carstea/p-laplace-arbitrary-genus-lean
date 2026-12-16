import PlanarWeakHessianLowerExponentLimit
import W1pLowerExponentRestriction
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.W1p.Multiplication

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal ContDiff Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 4600000 in
/-- A uniformly bounded H² family of cutoffs upgrades the same lower
Sobolev limit to H² on the patch where the cutoff equals one. It is
enough that the original, uncut family converge strongly there. -/
theorem exists_actual_H2_of_uniform_cutoffs
    {H D U : Opens E} (hDH : D ≤ H) (hUD : U ≤ D)
    [IsFiniteMeasure ((Vol).restrict (D : Set E))] [IsFiniteMeasure ((Vol).restrict (U : Set E))]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpq : p ≤ 2)
    (u : W1p Vol D p) (v : ℕ → W1p Vol H 2) (g : W1p Vol H 2)
    (hlim : Tendsto (fun n => W1p.ofExponentLEL hpq (W1p.restrictL hDH (v n + g))) atTop (𝓝 u))
    (w : ℕ → Wkp Vol H 2 2) {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ n, ‖w n‖ ≤ C)
    {η : E → ℝ} (hOne : EqOn η 1 U)
    (hw : ∀ n, (Wkp.value 2 (w n) : E → ℝ) =ᵐ[(Vol).restrict (H : Set E)]
      fun x => η x ^ 2 * W1p.value (v n) x) :
    ∃ w₀ : Wkp Vol U 2 2, W1p.ofExponentLEL hpq (Wkp.firstOrder 1 w₀) =
      W1p.restrictL hUD (u - W1p.ofExponentLEL hpq (W1p.restrictL hDH g)) := by
  let hUH := hUD.trans hDH
  let a (n : ℕ) := Wkp.restrictL hUH 2 (w n)
  let G := W1p.ofExponentLEL hpq (W1p.restrictL hDH g)
  have hR (n : ℕ) : Wkp.firstOrder 1 (a n) = W1p.restrictL hUH (v n) := by
    apply W1p.ext_value
    apply Lp.ext
    rw [Wkp.value_firstOrder]
    have he := Wkp.value_restrictL_ae hUH 2 (w n)
    have h := ae_restrict_of_ae_restrict_of_subset hUH (hw n)
    filter_upwards [he, h, W1p.value_restrictL_ae hUH (v n),
      ae_restrict_mem (μ := Vol) U.isOpen.measurableSet] with x hx hηx hv hxU
    rw [hx, hηx, hOne hxU, Pi.one_apply, one_pow, one_mul, hv]
  have hvlim : Tendsto (fun n => W1p.ofExponentLEL hpq (W1p.restrictL hDH (v n))) atTop (𝓝 (u - G)) := by
    have h := hlim.sub_const G
    have he : (fun n => W1p.ofExponentLEL hpq (W1p.restrictL hDH (v n + g)) - G) =
        fun n => W1p.ofExponentLEL hpq (W1p.restrictL hDH (v n)) := by
      funext n
      rw [map_add, map_add, show G = _ from rfl, add_sub_cancel_right]
    rwa [he] at h
  have hLimA : Tendsto (fun n => W1p.ofExponentLEL hpq (Wkp.firstOrder 1 (a n))) atTop
      (𝓝 (W1p.restrictL hUD (u - G))) := by
    have h := ((W1p.restrictL (mu := Vol) (p := p) hUD).continuous.continuousAt.tendsto).comp hvlim
    have he : (fun n => W1p.ofExponentLEL hpq (Wkp.firstOrder 1 (a n))) =
        (W1p.restrictL (mu := Vol) (p := p) hUD) ∘ (fun n => W1p.ofExponentLEL hpq (W1p.restrictL hDH (v n))) := by
      funext n
      rw [Function.comp_apply, hR]
      rw [show W1p.restrictL hUH (v n) = W1p.restrictL hUD (W1p.restrictL hDH (v n))
        from (W1p.restrictL_restrictL hDH hUD (v n)).symm]
      rw [W1p.ofExponentLEL_restrictL]
    rwa [he]
  have hNorm (n : ℕ) : ‖a n‖ ≤ C := (Wkp.norm_restrictL_le hUH 2 (w n)).trans (hBound n)
  refine exists_actual_Wkp_two_of_tendsto_lowerExponent hpq _ a hLimA hC
    (fun n => (Wkp.norm_value_le 2 (a n)).trans (hNorm n)) ?_
    (fun n => (Wkp.norm_iteratedGradient_le 1 (a n)).trans (hNorm n))
  intro n
  rw [Wkp.gradient_firstOrder_one]
  exact (Wkp.norm_iteratedGradient_le 0 (Wkp.firstOrder 1 (a n))).trans
    (by rw [Wkp.firstOrder_one]; exact (Wkp.norm_lowerOrder_le 1 (a n)).trans (hNorm n))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_actual_H2_of_uniform_cutoffs
