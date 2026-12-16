import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith

open Filter Set TopologicalSpace
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- A continuous bounded-below functional with a quadratic midpoint deficit
attains its infimum on a complete feasible set closed under midpoints. -/
theorem exists_minimizer_of_midpoint_deficit
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hne : S.Nonempty) (hS : IsComplete S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, (1 / 2 : ℝ) • (x + y) ∈ S)
    {F : E → ℝ} (hF : ContinuousOn F S) (hB : BddBelow (F '' S))
    {c : ℝ} (hc : 0 < c)
    (hmid : ∀ x ∈ S, ∀ y ∈ S,
      F ((1 / 2 : ℝ) • (x + y)) + c * dist x y ^ 2 ≤ (F x + F y) / 2) :
    ∃ x ∈ S, ∀ y ∈ S, F x ≤ F y := by
  let I := sInf (F '' S)
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hne' : (F '' S).Nonempty := hne.image F
  have hI (x : E) (hx : x ∈ S) : I ≤ F x := csInf_le hB ⟨x, hx, rfl⟩
  have hex (n : ℕ) : ∃ x ∈ S, F x < I + r n := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hIx⟩ :=
      exists_lt_of_csInf_lt hne' (show I < I + r n by linarith only [hr n])
    exact ⟨x, hx, hIx⟩
  choose u hU hNear using hex
  have hC : CauchySeq u := Metric.cauchySeq_iff.2 fun ε hε => by
    have he : 0 < c * ε ^ 2 := mul_pos hc (pow_pos hε _)
    have hSmall := hlim.eventually (gt_mem_nhds he)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hSmall
    refine ⟨N, fun n hn m hmN => ?_⟩
    have hBound := hmid (u n) (hU n) (u m) (hU m)
    have hLow := hI _ (hm (u n) (hU n) (u m) (hU m))
    have hupper : c * dist (u n) (u m) ^ 2 < c * ε ^ 2 := by
      linarith only [hBound, hLow, hNear n, hNear m, hN n hn, hN m hmN]
    exact (sq_lt_sq₀ dist_nonneg hε.le).1 (lt_of_mul_lt_mul_left hupper hc.le)
  have hstay : Filter.map u atTop ≤ 𝓟 S :=
    Filter.le_principal_iff.2 (Filter.eventually_map.2 (Eventually.of_forall hU))
  obtain ⟨x, hx, hux⟩ := hS (Filter.map u atTop) hC hstay
  have hFx := (hF x hx).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hux, Eventually.of_forall hU⟩)
  refine ⟨x, hx, fun y hy => ?_⟩
  have hLimit : F x ≤ I := le_of_tendsto_of_tendsto' hFx
    (by simpa only [add_zero] using (tendsto_const_nhds.add hlim : Tendsto (fun n => I + r n) atTop (𝓝 (I + 0))))
    (fun n => (hNear n).le)
  exact hLimit.trans (hI y hy)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_minimizer_of_midpoint_deficit
