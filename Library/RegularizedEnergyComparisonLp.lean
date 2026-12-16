import RegularizedFactoredEnergyIntegral
import RegularizedRadialEnergyComparison
import FieldMap
import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal NNReal

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 5000000 in
/-- The regularized minimizing inequality gives a quantitative comparison
of the unregularized p-energies for the lifted recovery field. -/
theorem regularizedFactoredEnergy_weighted_p_comparison
    {Ω : Opens E} [IsFiniteMeasure ((Vol).restrict (Ω : Set E))]
    {p ε δ : ℝ} (hp : 1 < p) (hp₂ : p ≤ 2) (hε : 0 < ε) (hδ : 0 ≤ δ)
    [Fact (1 ≤ ENNReal.ofReal p)]
    (A : E → E →L[ℝ] E) (M : ℝ≥0)
    (hA : AEStronglyMeasurable A ((Vol).restrict (Ω : Set E)))
    (hM : ∀ x, ‖A x‖ ≤ M)
    (v lift : W1p Vol Ω 2)
    (hmin : (∫ x in (Ω : Set E), regularizedFactoredEnergy (p / 2 - 1) ε δ (A x) (W1p.gradient v x)) ≤
      ∫ x in (Ω : Set E), regularizedFactoredEnergy (p / 2 - 1) ε δ (A x) (W1p.gradient lift x)) :
    let P := ENNReal.ofReal p
    let hpq : P ≤ 2 := by
      rw [← ENNReal.ofReal_ofNat 2]
      exact ENNReal.ofReal_le_ofReal hp₂
    let L := lpFieldMap A hA M (Eventually.of_forall hM)
    let g := W1p.gradient (W1p.ofExponentLEL hpq v)
    let h := W1p.gradient (W1p.ofExponentLEL hpq lift)
    ‖L g‖ ^ p ≤ ‖L h‖ ^ p + (volume (Ω : Set E)).toReal * ε ^ (p / 2) +
      (p * δ / 2) * ‖W1p.gradient lift‖ ^ 2 := by
  intro P hpq L g h
  let ν := (Vol).restrict (Ω : Set E)
  let s := p / 2 - 1
  have hp₀ : 0 < p := by linarith
  have hs : -1 < s := by dsimp [s]; linarith
  have hs₁ : s ≤ 0 := by dsimp [s]; linarith
  have hV (t : W1p Vol Ω 2) :
      (fun x => W1p.gradient (W1p.ofExponentLEL hpq t) x) =ᵐ[ν] W1p.gradient t :=
    (Filter.EventuallyEq.of_eq (W1p.coeFn_gradient_ofExponentLE hpq t))
  let M₀ (t : W1p Vol Ω 2) x := ‖A x (W1p.gradient t x)‖ ^ p / p
  have hpR : P.toReal = p := ENNReal.toReal_ofReal hp₀.le
  have hpP : P ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hp₀
  have hNorm (t : W1p Vol Ω 2) :
      (∫ x, M₀ t x ∂ν) = ‖L (W1p.gradient (W1p.ofExponentLEL hpq t))‖ ^ p / p := by
    let b := W1p.gradient (W1p.ofExponentLEL hpq t)
    have he := norm_lpFieldMap_rpow A hA M (Eventually.of_forall hM) b hpP ENNReal.ofReal_ne_top
    rw [hpR] at he
    change (∫ x, ‖A x (W1p.gradient t x)‖ ^ p / p ∂ν) = _
    rw [integral_div, he]
    exact congrArg (· / p) (integral_congr_ae
      ((hV t).symm.mono fun x hx => congrArg (fun y => ‖A x y‖ ^ p) hx))
  have hPint (t : W1p Vol Ω 2) : Integrable (M₀ t) ν := by
    let b := W1p.gradient (W1p.ofExponentLEL hpq t)
    have hB := (Lp.memLp (L b)).ae_eq (lpFieldMap_ae A hA M (Eventually.of_forall hM) b)
    have hB' : MemLp (fun x => A x (W1p.gradient t x)) P ν :=
      hB.ae_eq ((hV t).mono fun x hx => congrArg (A x) hx)
    have hb := hB'.integrable_norm_rpow hpP ENNReal.ofReal_ne_top
    rw [hpR] at hb
    exact hb.div_const p
  let Ψ (t : W1p Vol Ω 2) x := regularizedFactoredEnergy s ε δ (A x) (W1p.gradient t x)
  let d := ε ^ (p / 2) / p
  let Visc x := (δ / 2) * ‖W1p.gradient lift x‖ ^ 2
  have hΨ (t : W1p Vol Ω 2) : Integrable (Ψ t) ν :=
    integrable_regularizedFactoredEnergy hε hs hs₁ hδ M.coe_nonneg hA hM (Lp.memLp (W1p.gradient t))
  have hVisc : Integrable Visc ν := ((Lp.memLp (W1p.gradient lift)).integrable_norm_pow (by simp)).const_mul _
  have hI₁ : (∫ x, M₀ v x ∂ν) ≤ (∫ x, Ψ v x ∂ν) + (ν univ).toReal * d := by
    have h := integral_mono_ae (hPint v) ((hΨ v).add (integrable_const d))
      (Eventually.of_forall fun x => by
        have h := (regularizedRadialEnergy_bounds hε.le hs hs₁ (A x (W1p.gradient v x))).2.2
        have hsp : 2 * (s + 1) = p := by dsimp [s]; ring
        have hsp' : s + 1 = p / 2 := by dsimp [s]; ring
        rw [hsp, hsp'] at h
        change M₀ v x ≤ Ψ v x + d
        dsimp only [M₀, Ψ, d, regularizedFactoredEnergy]
        linarith only [h, show 0 ≤ (δ / 2) * ‖W1p.gradient v x‖ ^ 2 by positivity])
    change (∫ x, M₀ v x ∂ν) ≤ ∫ x, Ψ v x + d ∂ν at h
    rwa [integral_add (hΨ v) (integrable_const d), integral_const, smul_eq_mul] at h
  have hI₂ : (∫ x, Ψ lift x ∂ν) ≤ (∫ x, M₀ lift x ∂ν) + ∫ x, Visc x ∂ν := by
    have h := integral_mono_ae (hΨ lift) ((hPint lift).add hVisc)
      (Eventually.of_forall fun x => by
        have h := (regularizedRadialEnergy_bounds hε.le hs hs₁ (A x (W1p.gradient lift x))).2.1
        have hsp : 2 * (s + 1) = p := by dsimp [s]; ring
        rw [hsp] at h
        exact add_le_add h (le_refl _))
    change (∫ x, Ψ lift x ∂ν) ≤ ∫ x, M₀ lift x + Visc x ∂ν at h
    rwa [integral_add (hPint lift) hVisc] at h
  have hVnorm : (∫ x, Visc x ∂ν) = δ / 2 * ‖W1p.gradient lift‖ ^ 2 := by
    change (∫ x, δ / 2 * ‖W1p.gradient lift x‖ ^ 2 ∂ν) = _
    rw [integral_const_mul]
    have h : ‖W1p.gradient lift‖ ^ 2 = ∫ x, ‖W1p.gradient lift x‖ ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)
    rw [h]
  change (∫ x, Ψ v x ∂ν) ≤ ∫ x, Ψ lift x ∂ν at hmin
  have h := hI₁.trans (add_le_add hmin le_rfl) |>.trans (add_le_add hI₂ le_rfl)
  rw [hNorm v, hNorm lift, hVnorm, Measure.restrict_apply_univ] at h
  have h' := mul_le_mul_of_nonneg_left h hp₀.le
  dsimp only [d] at h'
  field_simp [hp₀.ne'] at h'
  linarith only [h']

end PLaplaceGenus

#print axioms PLaplaceGenus.regularizedFactoredEnergy_weighted_p_comparison
