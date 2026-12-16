import WolffBoundedOverlapL2
import WolffFiniteWkpCover

noncomputable section

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 185000
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

open Classical in
private theorem sum_norm_sq_read_restrict_le_of_card_le
    {F ι : Type*} [NormedAddCommGroup F] [Fintype ι]
    {V : Opens E} (U : ι → Opens E) (hU : ∀ i, U i ≤ V)
    (g : Lp F 2 ((volume : Measure E).restrict V))
    (u : ∀ i, Lp F 2 ((volume : Measure E).restrict (U i)))
    (hu : ∀ i, (u i : E → F) =ᵐ[(volume : Measure E).restrict (U i)] g)
    (N : ℕ)
    (hN : ∀ᵐ x ∂(volume : Measure E).restrict V,
      (Finset.univ.filter (fun i => x ∈ U i)).card ≤ N) :
    (∑ i, ‖u i‖ ^ 2) ≤ (N : ℝ) * ‖g‖ ^ 2 := by
  let μ := (volume : Measure E).restrict V
  have hr (i : ι) : μ.restrict (U i) = (volume : Measure E).restrict (U i) := by
    exact Measure.restrict_restrict_of_subset (hU i)
  have hglue (i : ι) : ‖u i‖ ^ 2 =
      ‖((Lp.memLp g).mono_measure Measure.restrict_le_self :
        MemLp (g : E → F) 2 (μ.restrict (U i))).toLp g‖ ^ 2 := by
    rw [norm_sq_toLp_eq_integral, hr i]
    have hg : MemLp (g : E → F) 2 ((volume : Measure E).restrict (U i)) :=
      (Lp.memLp (u i)).ae_eq (hu i)
    have he : u i = hg.toLp g := Lp.ext ((hu i).trans hg.coeFn_toLp.symm)
    rw [he, norm_sq_toLp_eq_integral]
  have h := sum_norm_sq_toLp_restrict_le_of_card_le
    (fun i => (U i).isOpen.measurableSet) (Lp.memLp g) N hN
  rw [Lp.toLp_coeFn] at h
  simpa only [← hglue] using h

open Classical in
/-- Restricting a Sobolev section to a finite bounded-overlap cover
controls the sum of the squared semiclassical norms of the restrictions. -/
theorem sum_semiclassicalWkpNormSq_restrictL_le_of_card_le
    {ι : Type*} [Fintype ι] {V : Opens E} (U : ι → Opens E) (hU : ∀ i, U i ≤ V)
    (N : ℕ)
    (hN : ∀ᵐ x ∂(volume : Measure E).restrict V,
      (Finset.univ.filter (fun i => x ∈ U i)).card ≤ N)
    (h : ℝ) (k : ℕ) (u : AffineSobolevSpace V k) :
    (∑ i, semiclassicalWkpNormSq h k (Wkp.restrictL (hU i) k u)) ≤
      (N : ℝ) * semiclassicalWkpNormSq h k u := by
  induction k with
  | zero =>
    simpa only [semiclassicalWkpNormSq] using sum_norm_sq_read_restrict_le_of_card_le U hU
      (Wkp.value 0 u) (fun i => Wkp.value 0 (Wkp.restrictL (hU i) 0 u))
      (fun i => Wkp.value_restrictL_ae (hU i) 0 u) N hN
  | succ k ih =>
    have hG := sum_norm_sq_read_restrict_le_of_card_le U hU
      (Wkp.iteratedGradient k u)
      (fun i => Wkp.iteratedGradient k (Wkp.restrictL (hU i) (k + 1) u))
      (fun i => Wkp.iteratedGradient_restrictL_ae (hU i) k u) N hN
    change (∑ i, (semiclassicalWkpNormSq h k
      (Wkp.lowerOrder k (Wkp.restrictL (hU i) (k + 1) u)) +
      (h ^ (k + 1) * ‖Wkp.iteratedGradient k (Wkp.restrictL (hU i) (k + 1) u)‖) ^ 2)) ≤
      (N : ℝ) * (semiclassicalWkpNormSq h k (Wkp.lowerOrder k u) +
        (h ^ (k + 1) * ‖Wkp.iteratedGradient k u‖) ^ 2)
    simp only [mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    rw [mul_left_comm (N : ℝ) ((h ^ (k + 1)) ^ 2)]
    refine add_le_add (le_trans ?_ (ih (Wkp.lowerOrder k u)))
      (mul_le_mul_of_nonneg_left hG (sq_nonneg _))
    refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (semiclassicalWkpNormSq h k) (Wkp.lowerOrder_restrictL (hU i) k u)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.sum_semiclassicalWkpNormSq_restrictL_le_of_card_le
