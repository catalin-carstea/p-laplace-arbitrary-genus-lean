import WolffFiniteL2Cover

noncomputable section

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

/-- The sum of squared restricted L² norms is controlled by the a.e.
multiplicity of the restriction sets. -/
theorem sum_norm_sq_toLp_restrict_le_of_boundedMultiplicity
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [Fintype ι]
    {μ : Measure X} {U : ι → Set X} (hU : ∀ i, MeasurableSet (U i))
    {g : X → F} (hg : MemLp g 2 μ) (N : ℝ)
    (hN : ∀ᵐ x ∂μ, (∑ i, (U i).indicator (fun _ => (1 : ℝ)) x) ≤ N) :
    (∑ i, ‖(hg.mono_measure Measure.restrict_le_self :
      MemLp g 2 (μ.restrict (U i))).toLp g‖ ^ 2) ≤ N * ‖hg.toLp g‖ ^ 2 := by
  classical
  have hI : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    hg.integrable_norm_pow (by norm_num)
  rw [norm_sq_toLp_eq_integral, ← integral_const_mul]
  simp_rw [norm_sq_toLp_eq_integral, ← integral_indicator (hU _)]
  rw [← integral_finsetSum Finset.univ (fun i _ => hI.indicator (hU i))]
  refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hI.indicator (hU i)))
    (hI.const_mul N) ?_
  filter_upwards [hN] with x hx
  have hRead (i : ι) : (U i).indicator (fun x => ‖g x‖ ^ 2) x =
      (U i).indicator (fun _ => (1 : ℝ)) x * ‖g x‖ ^ 2 := by
    by_cases h : x ∈ U i <;> simp [h]
  change (∑ i, (U i).indicator (fun x => ‖g x‖ ^ 2) x) ≤ N * ‖g x‖ ^ 2
  simp only [hRead, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

open Classical in
/-- Version with multiplicity counted by the number of indices containing
a point, useful for geometric covers. -/
theorem sum_norm_sq_toLp_restrict_le_of_card_le
    {X F ι : Type*} [MeasurableSpace X] [NormedAddCommGroup F] [Fintype ι]
    {μ : Measure X} {U : ι → Set X} (hU : ∀ i, MeasurableSet (U i))
    {g : X → F} (hg : MemLp g 2 μ) (N : ℕ)
    (hN : ∀ᵐ x ∂μ, (Finset.univ.filter (fun i => x ∈ U i)).card ≤ N) :
    (∑ i, ‖(hg.mono_measure Measure.restrict_le_self :
      MemLp g 2 (μ.restrict (U i))).toLp g‖ ^ 2) ≤ (N : ℝ) * ‖hg.toLp g‖ ^ 2 := by
  classical
  refine sum_norm_sq_toLp_restrict_le_of_boundedMultiplicity hU hg N ?_
  filter_upwards [hN] with x hx
  have hEq :
      (∑ i, (U i).indicator (fun _ => (1 : ℝ)) x) =
      ((Finset.univ.filter (fun i => x ∈ U i)).card : ℝ) := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => x ∈ U i), (1 : ℝ) := by
        simp [Set.indicator]
      _ = _ := by simp
  rw [hEq]
  exact_mod_cast hx

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.sum_norm_sq_toLp_restrict_le_of_boundedMultiplicity
#print axioms PLaplaceGenus.Wolff.sum_norm_sq_toLp_restrict_le_of_card_le
