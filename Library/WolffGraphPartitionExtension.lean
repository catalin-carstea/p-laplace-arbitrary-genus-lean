import WolffChartSobolevGraphRealization
import WolffPlanarSobolev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section

set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

private theorem norm_sum_sq_le_card_sum_norm_sq
    {α Y : Type*} [NormedAddCommGroup Y] (s : Finset α) (f : α → Y) :
    ‖∑ j ∈ s, f j‖ ^ 2 ≤ (s.card : ℝ) * ∑ j ∈ s, ‖f j‖ ^ 2 := by
  calc
    _ ≤ (∑ j ∈ s, ‖f j‖) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
        (norm_sum_le s f)
    _ ≤ _ := by
      simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) fun j => ‖f j‖)

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem semiclassicalWkpNormSq_finsetSum_le
    {α : Type*} (s : Finset α) {Ω : Opens E} {h : ℝ}
    (k : ℕ) (f : α → AffineSobolevSpace Ω k) :
    semiclassicalWkpNormSq h k (∑ j ∈ s, f j) ≤
      (s.card : ℝ) * ∑ j ∈ s, semiclassicalWkpNormSq h k (f j) := by
  induction k with
  | zero =>
    simp only [semiclassicalWkpNormSq, Wkp.value_zero]
    exact norm_sum_sq_le_card_sum_norm_sq s f
  | succ k ih =>
    have hlower : Wkp.lowerOrder k (∑ j ∈ s, f j) = ∑ j ∈ s, Wkp.lowerOrder k (f j) :=
      map_sum (Wkp.lowerOrderL k) f s
    have hgrad : Wkp.iteratedGradient k (∑ j ∈ s, f j) =
        ∑ j ∈ s, Wkp.iteratedGradient k (f j) :=
      map_sum (Wkp.iteratedGradientL k) f s
    simp only [semiclassicalWkpNormSq, hlower, hgrad, mul_pow, Finset.sum_add_distrib,
      mul_add, ← Finset.mul_sum]
    apply add_le_add (ih _)
    rw [← mul_assoc, mul_comm (s.card : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sum_sq_le_card_sum_norm_sq s _) (sq_nonneg _)

variable {ι α V W : Type*} [Fintype ι] [Fintype α]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Ω U : ι → Opens E} {k : ℕ}
  {J : ∀ i, V →L[ℝ] ChartValue (Ω i)}
  {K : ∀ i, W →L[ℝ] ChartValue (U i)}

/-- Sum the fixed local extension maps of a partition, retaining the physical
section and its chart readings. The estimates on individual patches propagate
uniformly to the sum. -/
theorem chartSobolevGraph_partitionExtension
    (pull : W →L[ℝ] V)
    (localExt : α → (ChartSobolevGraph Ω k J →L[ℝ] ChartSobolevGraph U k K))
    (hpart : ∀ f, ∑ j, pull (localExt j f).val.1 = f.val.1)
    {C : ℝ}
    (hpatch : ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ j f,
      chartSobolevGraphNormSq h (localExt j f) ≤ C * chartSobolevGraphNormSq h f) :
    ∃ Ext : ChartSobolevGraph Ω k J →L[ℝ] ChartSobolevGraph U k K,
      (∀ f, pull (Ext f).val.1 = f.val.1) ∧
      ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ f, chartSobolevGraphNormSq h (Ext f) ≤
        ((Fintype.card α : ℝ) ^ 2 * C) * chartSobolevGraphNormSq h f := by
  classical
  let raw (j : α) : ChartSobolevGraph Ω k J →L[ℝ] W × ChartSobolevProduct U k :=
    (ChartSobolevGraph U k K).subtypeL.comp (localExt j)
  let total := ∑ j, raw j
  have htotal (f : ChartSobolevGraph Ω k J) : total f = ∑ j, (localExt j f).val := by
    change (∑ j, raw j) f = _
    rw [sum_apply]
    rfl
  have hGraph (f : ChartSobolevGraph Ω k J) : total f ∈ ChartSobolevGraph U k K := by
    rw [htotal]
    exact (ChartSobolevGraph U k K).sum_mem (fun j _ => (localExt j f).prop)
  let Ext := total.codRestrict (ChartSobolevGraph U k K) hGraph
  have hphys (f : ChartSobolevGraph Ω k J) :
      (Ext f).val.1 = ∑ j, (localExt j f).val.1 := by
    change (total f).1 = _
    rw [htotal]
    exact map_sum (LinearMap.fst ℝ W (ChartSobolevProduct U k)) _ _
  have hchart (f : ChartSobolevGraph Ω k J) (i : ι) :
      (Ext f).val.2 i = ∑ j, (localExt j f).val.2 i := by
    change (total f).2 i = _
    rw [htotal]
    exact map_sum ((LinearMap.proj i).comp (LinearMap.snd ℝ W (ChartSobolevProduct U k))) _ _
  refine ⟨Ext, fun f => by rw [hphys, map_sum, hpart], ?_⟩
  intro h hh h₁ f
  let N : ℝ := Fintype.card α
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hv : ‖(Ext f).val.1‖ ^ 2 ≤ N * ∑ j, ‖(localExt j f).val.1‖ ^ 2 := by
    rw [hphys]
    simpa [N] using norm_sum_sq_le_card_sum_norm_sq Finset.univ fun j => (localExt j f).val.1
  have hV (i : ι) : semiclassicalWkpNormSq h k ((Ext f).val.2 i) ≤
      N * ∑ j, semiclassicalWkpNormSq h k ((localExt j f).val.2 i) := by
    rw [hchart]
    simpa [N] using semiclassicalWkpNormSq_finsetSum_le Finset.univ k
      (fun j => (localExt j f).val.2 i)
  change _ ≤ (N ^ 2 * C) * _
  calc
    chartSobolevGraphNormSq h (Ext f) ≤
        N * ∑ j, ‖(localExt j f).val.1‖ ^ 2 +
          ∑ i, N * ∑ j, semiclassicalWkpNormSq h k ((localExt j f).val.2 i) :=
      add_le_add hv (Finset.sum_le_sum fun i _ => hV i)
    _ = N * ∑ j, chartSobolevGraphNormSq h (localExt j f) := by
      simp only [chartSobolevGraphNormSq, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ (α := ι))]
    _ ≤ N * ∑ _j : α, C * chartSobolevGraphNormSq h f :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hpatch h hh h₁ j f) hN
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, N, pow_two]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.chartSobolevGraph_partitionExtension
