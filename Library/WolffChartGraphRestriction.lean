import WolffChartSobolevGraphNorm
import WolffBoundedOverlapWkp

noncomputable section

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem semiclassicalWkpNormSq_restrict_le (h : ℝ) {Ω U : Opens E}
    (hΩ : Ω ≤ U) (k : ℕ) (u : AffineSobolevSpace U k) :
    semiclassicalWkpNormSq h k (Wkp.restrictL hΩ k u) ≤ semiclassicalWkpNormSq h k u := by
  classical
  have hN : ∀ᵐ x ∂((volume : Measure E).restrict U),
      (Finset.univ.filter (fun _ : Unit => x ∈ Ω)).card ≤ 1 := by
    exact Filter.Eventually.of_forall fun x => (Finset.card_filter_le _ _).trans (by simp)
  simpa using sum_semiclassicalWkpNormSq_restrictL_le_of_card_le
    (fun _ : Unit => Ω) (fun _ => hΩ) 1 hN h k u

variable {ι V W : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Ω U : ι → Opens E} {k : ℕ}
  {J : ∀ i, V →L[ℝ] ChartValue (Ω i)}
  {K : ∀ i, W →L[ℝ] ChartValue (U i)}

/-- Restriction in the compatible atlas graph acts on the physical section
and on each chart. When physical restriction is contractive, the
semiclassical graph energy is contractive as well. -/
theorem exists_chartSobolevGraph_restrict
    (hΩ : ∀ i, Ω i ≤ U i) (pull : W →L[ℝ] V)
    (hpull : ∀ w, ‖pull w‖ ≤ ‖w‖)
    (hcompat : ∀ (w : ChartSobolevGraph U k K) i,
      Wkp.value k (Wkp.restrictL (hΩ i) k (w.val.2 i)) = J i (pull w.val.1)) :
    ∃ R : ChartSobolevGraph U k K →L[ℝ] ChartSobolevGraph Ω k J,
      ∀ w, (R w).val.1 = pull w.val.1 ∧
        ∀ h, chartSobolevGraphNormSq h (R w) ≤ chartSobolevGraphNormSq h w := by
  let X := ChartSobolevGraph U k K
  let S : X →L[ℝ] W × ChartSobolevProduct U k := (ChartSobolevGraph U k K).subtypeL
  let L : X →L[ℝ] V := pull.comp ((ContinuousLinearMap.fst ℝ W _).comp S)
  let A (i : ι) : X →L[ℝ] AffineSobolevSpace (Ω i) k :=
    (Wkp.restrictL (hΩ i) k).comp
      ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℝ W _).comp S))
  let T := L.prod (ContinuousLinearMap.pi A)
  have hT (w : X) : T w ∈ ChartSobolevGraph Ω k J :=
    mem_chartSobolevGraph_iff.mpr (hcompat w)
  refine ⟨T.codRestrict _ hT, fun w => ⟨rfl, fun h => ?_⟩⟩
  change ‖pull w.val.1‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h k (A i w) ≤
    ‖w.val.1‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h k (w.val.2 i)
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hpull w.val.1))
    (Finset.sum_le_sum fun i _ => semiclassicalWkpNormSq_restrict_le h (hΩ i) k (w.val.2 i))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_chartSobolevGraph_restrict
