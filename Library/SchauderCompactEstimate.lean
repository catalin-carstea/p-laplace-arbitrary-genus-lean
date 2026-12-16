module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

namespace PLaplaceGenus

open Set Filter Metric
open scoped Topology

/-- An a priori estimate with a compact lower-order term is coercive for an
injective operator. Completeness turns the compactness contradiction into a
limit in the original domain. -/
public theorem exists_norm_le_of_injective_compact_estimate {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : X →L[ℝ] Y) (J : X →L[ℝ] Z)
    (hL : Function.Injective L) (hJ : IsCompactOperator J)
    {C : ℝ} (_hC : 0 ≤ C)
    (hest : ∀ x, ‖x‖ ≤ C * (‖L x‖ + ‖J x‖)) :
    ∃ A > 0, ∀ x, ‖x‖ ≤ A * ‖L x‖ := by
  classical
  by_contra! h
  have hf (n : ℕ) : ∃ x : X, ((n : ℝ) + 1) * ‖L x‖ < ‖x‖ :=
    h ((n : ℝ) + 1) (by positivity)
  choose x hx using hf
  have hxpos (n : ℕ) : 0 < ‖x n‖ := by
    exact lt_of_le_of_lt (by positivity) (hx n)
  let u (n : ℕ) := ‖x n‖⁻¹ • x n
  have hu (n : ℕ) : ‖u n‖ = 1 := by
    simp only [u]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hxpos n)),
      inv_mul_cancel₀ (hxpos n).ne']
  have huL (n : ℕ) : ‖L (u n)‖ ≤ 1 / ((n : ℝ) + 1) := by
    simp only [u]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hxpos n))]
    rw [inv_mul_eq_div, div_le_div_iff₀ (hxpos n) (by positivity)]
    simpa only [mul_comm (‖L (x n)‖), one_mul] using (hx n).le
  have hLzero : Tendsto (fun n => L (u n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) huL tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K, hK, hJK⟩ := hJ.image_closedBall_subset_compact 1
  have huK (n : ℕ) : J (u n) ∈ K :=
    hJK ⟨u n, by simp [mem_closedBall, dist_zero_right, hu n], rfl⟩
  obtain ⟨z, _, φ, hφ, hjt⟩ := hK.tendsto_subseq huK
  have hlt := hLzero.comp hφ.tendsto_atTop
  have hdistL := cauchySeq_iff_tendsto_dist_atTop_0.mp hlt.cauchySeq
  have hdistJ := cauchySeq_iff_tendsto_dist_atTop_0.mp hjt.cauchySeq
  have hcu : CauchySeq (u ∘ φ) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hbound := (hdistL.add hdistJ).const_mul C
    simp only [add_zero, mul_zero] at hbound
    apply squeeze_zero (fun _ => dist_nonneg) _ hbound
    intro n
    simpa only [dist_eq_norm, Function.comp_apply, map_sub] using hest (u (φ n.1) - u (φ n.2))
  obtain ⟨v, hvt⟩ := cauchySeq_tendsto_of_complete hcu
  have hvnorm : ‖v‖ = 1 := by
    have hnorm := hvt.norm
    have hconst : (fun n => ‖(u ∘ φ) n‖) = fun _ => (1 : ℝ) :=
      funext fun n => hu (φ n)
    rw [hconst] at hnorm
    exact tendsto_nhds_unique hnorm tendsto_const_nhds
  have hLv : L v = 0 := tendsto_nhds_unique (L.continuous.continuousAt.tendsto.comp hvt) hlt
  have hv : v = 0 := hL (hLv.trans L.map_zero.symm)
  simp [hv] at hvnorm

#print axioms exists_norm_le_of_injective_compact_estimate

end PLaplaceGenus
