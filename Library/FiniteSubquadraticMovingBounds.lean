import FiniteBregmanSupport
import SubquadraticMovingBounds

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {ι X : Type*} [Fintype ι] [MeasurableSpace X] (μ : ι → Measure X)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- A bound on the sum of the chart remainders controls the Lp norms of all
moving variations in a finite family. On each zero-background set, the
restricted Lp power integral tends to zero. -/
theorem finite_subquadratic_moving_bounds
    (hp : 1 < p) (hp₂ : p < 2) (a : ∀ i, Lp Plane p (μ i))
    (b : ℝ → ∀ i, Lp Plane p (μ i)) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hbound : ∀ᶠ t : ℝ in 𝓝[≠] 0,
      finiteScaledBregman μ a (b t) t ≤ M ∧ ∀ i, ‖a i‖ + ‖a i + t • b t i‖ ≤ L) :
    (∃ K ≥ 0, ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ‖b t i‖ ≤ K) ∧
    ∀ i, Tendsto (fun t : ℝ => ∫ x in {x | a i x = 0}, ‖b t i x‖ ^ p.toReal ∂μ i)
      (𝓝[≠] 0) (𝓝 0) := by
  classical
  have hpTop : p ≠ ⊤ := ne_of_lt (hp₂.trans ENNReal.ofNat_lt_top)
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  obtain ⟨C, hC, hlo⟩ := exists_scaledBregman_endpoint_weight_bound_flat hpR
  let F (t : ℝ) (i : ι) := ∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a i x))
    (WithLp.ofLp (b t i x)) t ∂μ i
  have hnonneg (t : ℝ) (i : ι) (ht : t ≠ 0) : 0 ≤ F t i := by
    apply integral_nonneg
    intro x
    have hweight : 0 ≤ (‖a i x‖ + ‖a i x + t • b t i x‖) ^ (p.toReal - 2) *
        ‖b t i x‖ ^ (2 : ℕ) :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (sq_nonneg _)
    exact nonneg_of_mul_nonneg_right (hweight.trans (hlo (a i x) (b t i x) t ht)) hC
  have hone (i : ι) : ∀ᶠ t : ℝ in 𝓝[≠] 0, F t i ≤ M ∧ ‖a i‖ + ‖a i + t • b t i‖ ≤ L := by
    filter_upwards [hbound, self_mem_nhdsWithin] with t hbt (ht : t ∈ ({0} : Set ℝ)ᶜ)
    refine ⟨?_, hbt.2 i⟩
    have hsum : F t i ≤ ∑ j, F t j := Finset.single_le_sum (fun j _ => hnonneg t j ht)
      (Finset.mem_univ i)
    exact hsum.trans hbt.1
  constructor
  · have hpoint (i : ι) : ∃ K ≥ 0, ∀ᶠ t : ℝ in 𝓝[≠] 0, ‖b t i‖ ≤ K :=
      exists_eventually_norm_le_subquadratic_variations hp hp₂ (a i) (fun t => b t i) hM hL (hone i)
    choose K hK hbounded using hpoint
    have hall : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ‖b t i‖ ≤ K i := eventually_all.mpr hbounded
    refine ⟨∑ i, K i, Finset.sum_nonneg (fun i _ => hK i), ?_⟩
    filter_upwards [hall] with t ht i
    exact (ht i).trans (Finset.single_le_sum (fun j _ => hK j) (Finset.mem_univ i))
  · intro i
    exact tendsto_integral_on_zero_background_of_bounded_scaledBregman hp hp₂ (a i)
      (fun t => b t i) ((hone i).mono fun _ h => h.1)

#print axioms PLaplaceGenus.finite_subquadratic_moving_bounds
end PLaplaceGenus
