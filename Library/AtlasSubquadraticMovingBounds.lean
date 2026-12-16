import AtlasBregmanLimit
import FiniteSubquadraticMovingBounds

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Topology BigOperators

namespace PLaplaceGenus.SobolevChartFamily

attribute [local instance] sectionNormedAddCommGroup

variable {ι : Type*} [Fintype ι] (a : SobolevChartFamily ι)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Control of the endpoint energy and the scaled atlas remainder gives a
uniform bound for the transformed moving gradients. Their mass on each
zero-background set tends to zero. -/
theorem fieldEnergy_subquadratic_moving_bounds
    (hp : 1 < p) (hp₂ : p < 2) (fields : a.GradientFields)
    (u : a.Sections (p := p)) (w : ℝ → a.Sections (p := p)) {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbound : let E := a.fieldEnergy (p := p) fields
      let J := a.fieldFluxL hp (ne_of_lt (hp₂.trans ENNReal.ofNat_lt_top)) fields u
      ∀ᶠ t : ℝ in 𝓝[≠] 0, (2 / t ^ 2) * (E (u + t • w t) - E u - t * J (w t)) ≤ M ∧
        E (u + t • w t) ≤ N) :
    let D := a.transformedGradient (p := p) fields
    (∃ K ≥ 0, ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ‖D (w t) i‖ ≤ K) ∧
    ∀ i, Tendsto (fun t : ℝ => ∫ x in {x | D u i x = 0}, ‖D (w t) i x‖ ^ p.toReal ∂a.chartMeasure i)
      (𝓝[≠] 0) (𝓝 0) := by
  intro D
  have hpTop : p ≠ ⊤ := ne_of_lt (hp₂.trans ENNReal.ofNat_lt_top)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpR0 := ENNReal.toReal_pos hp0 hpTop
  let E := a.fieldEnergy (p := p) fields
  let J := a.fieldFluxL hp hpTop fields u
  let L := (∑ i, ‖D u i‖) + (p.toReal * N) ^ p.toReal⁻¹
  have hL : 0 ≤ L := add_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (Real.rpow_nonneg (mul_nonneg hpR0.le hN) _)
  apply finite_subquadratic_moving_bounds a.chartMeasure hp hp₂ (D u) (fun t => D (w t)) hM hL
  filter_upwards [hbound] with t ht
  change (2 / t ^ 2) * (E (u + t • w t) - E u - t * J (w t)) ≤ M ∧
    E (u + t • w t) ≤ N at ht
  refine ⟨?_, ?_⟩
  · rw [a.finiteScaledBregman_eq_fieldEnergy hp hpTop fields u (w t) t]
    exact ht.1
  · intro i
    have hterm : ‖D (u + t • w t) i‖ ^ p.toReal / p.toReal ≤ E (u + t • w t) := by
      change _ ≤ a.fieldEnergy fields (u + t • w t)
      rw [a.fieldEnergy_eq_gradient hp0 hpTop]
      exact Finset.single_le_sum (fun j _ =>
        div_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hpR0.le) (Finset.mem_univ i)
    have hpow : ‖D (u + t • w t) i‖ ^ p.toReal ≤ p.toReal * N :=
      (div_le_iff₀ hpR0).mp (hterm.trans ht.2) |>.trans_eq (mul_comm _ _)
    have hnorm := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow
      (inv_nonneg.mpr hpR0.le)
    rw [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hpR0.ne', Real.rpow_one] at hnorm
    change ‖D u i‖ + ‖D u i + t • D (w t) i‖ ≤ L
    have heq : D (u + t • w t) i = D u i + t • D (w t) i := by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    rw [← heq]
    exact add_le_add (Finset.single_le_sum (fun j _ => norm_nonneg (D u j)) (Finset.mem_univ i)) hnorm

#print axioms PLaplaceGenus.SobolevChartFamily.fieldEnergy_subquadratic_moving_bounds

end PLaplaceGenus.SobolevChartFamily
