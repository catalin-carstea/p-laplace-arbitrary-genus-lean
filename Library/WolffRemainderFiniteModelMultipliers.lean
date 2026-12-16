import WolffRemainderChartData
import WolffChartCoefficientJets

noncomputable section
set_option maxHeartbeats 700000
open MeasureTheory Filter Function Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A finite family of fixed models has H³ multiplier constants controlled
independently of the number of affine patches using those models. -/
theorem exists_uniform_H3_multipliers_of_finite_models
    {σ κ : Type*} [Fintype σ] (model : σ → Opens E)
    (hcompact : ∀ i, IsCompact (closure (model i : Set E)))
    (hmul : ∀ i, HasH3Mul (model i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ i (f : κ → E → ℝ),
      (∀ a, ContDiff ℝ ∞ (f a)) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ a n, n ≤ 3 → ∀ x ∈ model i, ‖iteratedFDeriv ℝ n (f a) x‖ ≤ C) →
      ∃ M : ChartMultipliers (model i) 3 κ (A * C), M.coefficient = f := by
  have hfinite (i : σ) : IsFiniteMeasure ((volume : Measure E).restrict (model i)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (subset_closure : (model i : Set E) ⊆ closure ↑(model i))).trans_lt
      (hcompact i).measure_lt_top⟩
  have hLocal (i : σ) := by
    let _ := hfinite i
    exact exists_chart_H3_multipliers_of_jets (ι := κ) (hmul i)
  choose B hB hproduce using hLocal
  let a (i : σ) := B i * (4 * lpNorm (1 : E → ℝ) 2 ((volume : Measure E).restrict (model i)))
  have ha (i : σ) : 0 ≤ a i := by
    exact mul_nonneg (hB i) (mul_nonneg (by norm_num) lpNorm_nonneg)
  refine ⟨∑ i, a i, Finset.sum_nonneg (fun i _ => ha i), ?_⟩
  intro i f hf C hC hjet
  obtain ⟨M, hfM⟩ := hproduce i f hf C hC hjet
  have hmono : a i ≤ ∑ j, a j :=
    Finset.single_le_sum (fun j _ => ha j) (Finset.mem_univ i)
  refine ⟨⟨M.coefficient, M.operator, M.value, ?_⟩, hfM⟩
  intro j
  refine (M.norm_le j).trans ?_
  calc
    _ = a i * C := by dsimp [a]; ring
    _ ≤ (∑ j, a j) * C := mul_le_mul_of_nonneg_right hmono hC

/-- An actual coefficient family on an affine cover is admitted by common
rescaled derivative bounds. No norm of the constant function on the
unrescaled global graph is used. -/
structure WolffRescaledCoefficientJets {Ω : Opens E} {h : ℝ}
    {ι : Type*} [Fintype ι] (Q : WolffAffineRemainderCover Ω h ι)
    (c P G : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ) (H : ℝ) : Prop where
  frame_smooth : ∀ i a, ContDiff ℝ ∞ (c a ∘ affineDilation (Q.center i) h)
  transpose_smooth : ∀ i a, ContDiff ℝ ∞ (P a ∘ affineDilation (Q.center i) h)
  weight_smooth : ∀ i a, ContDiff ℝ ∞ (G a ∘ affineDilation (Q.center i) h)
  divide_smooth : ∀ i, ContDiff ℝ ∞ (q ∘ affineDilation (Q.center i) h)
  frame_jet : ∀ i a n, n ≤ 3 → ∀ x ∈ Q.rescaled i,
    ‖iteratedFDeriv ℝ n (c a ∘ affineDilation (Q.center i) h) x‖ ≤ H
  transpose_jet : ∀ i a n, n ≤ 3 → ∀ x ∈ Q.rescaled i,
    ‖iteratedFDeriv ℝ n (P a ∘ affineDilation (Q.center i) h) x‖ ≤ H
  weight_jet : ∀ i a n, n ≤ 3 → ∀ x ∈ Q.rescaled i,
    ‖iteratedFDeriv ℝ n (G a ∘ affineDilation (Q.center i) h) x‖ ≤ H
  divide_jet : ∀ i n, n ≤ 2 → ∀ x ∈ Q.rescaled i,
    ‖iteratedFDeriv ℝ n (q ∘ affineDilation (Q.center i) h) x‖ ≤ H

/-- Coefficient witnesses with constants uniform over all affine covers
whose rescaled domains belong to the fixed model family. -/
theorem exists_chart_coefficients_of_rescaled_jets
    {σ : Type*} [Fintype σ] (model : σ → Opens E)
    (hcompact : ∀ i, IsCompact (closure (model i : Set E)))
    (hmul : ∀ i, HasH3Mul (model i)) (H : ℝ) (hH : 0 ≤ H) :
    ∃ A₃ A₂ : ℝ, 0 ≤ A₃ ∧ 0 ≤ A₂ ∧
      ∀ {ι : Type*} [Fintype ι] {Ω : Opens E} {h : ℝ}
        (Q : WolffAffineRemainderCover Ω h ι) (shape : ι → σ),
        (∀ i, Q.rescaled i = model (shape i)) →
        ∀ (c P G : (Fin 2 × Fin 2) → E → ℝ) (q : E → ℝ),
          WolffRescaledCoefficientJets Q c P G q H →
          Nonempty (WolffRemainderChartCoefficients Q A₃ A₃ A₃ A₂ A₂ c P G q) := by
  obtain ⟨A, hA, hModel⟩ := exists_uniform_H3_multipliers_of_finite_models (κ := Fin 2 × Fin 2) model hcompact hmul
  refine ⟨A * H, 10 * H, mul_nonneg hA hH, by positivity, ?_⟩
  intro ι _ Ω h Q shape hshape c P G q hj
  have hpre (i : ι) (f : (Fin 2 × Fin 2) → E → ℝ) (hf : ∀ a, ContDiff ℝ ∞ (f a))
      (hjet : ∀ a n, n ≤ 3 → ∀ x ∈ Q.rescaled i, ‖iteratedFDeriv ℝ n (f a) x‖ ≤ H) :
      ∃ M : ChartMultipliers (Q.rescaled i) 3 (Fin 2 × Fin 2) (A * H), M.coefficient = f := by
    rw [hshape i]
    apply hModel (shape i) f hf H hH
    simpa only [← hshape i] using hjet
  choose B hB using fun i => hpre i (fun a => c a ∘ affineDilation (Q.center i) h)
    (hj.frame_smooth i) (hj.frame_jet i)
  choose T hT using fun i => hpre i (fun a => P a ∘ affineDilation (Q.center i) h)
    (hj.transpose_smooth i) (hj.transpose_jet i)
  choose W hW using fun i => hpre i (fun a => G a ∘ affineDilation (Q.center i) h)
    (hj.weight_smooth i) (hj.weight_jet i)
  have hComp (i : ι) : IsCompact (closure (Q.rescaled i : Set E)) := by
    rw [hshape i]
    exact hcompact (shape i)
  choose D hD using fun i => exists_chart_H2_multipliers_of_jets (hComp i)
    (fun a => c a ∘ affineDilation (Q.center i) h) (hj.frame_smooth i) hH
    (fun a n hn => hj.frame_jet i a n (hn.trans (by decide)))
  choose M hM using fun i => exists_chart_H2_multipliers_of_jets (ι := Unit) (hComp i)
    (fun _ => q ∘ affineDilation (Q.center i) h)
    (fun _ => hj.divide_smooth i) hH (fun _ => hj.divide_jet i)
  exact ⟨⟨B, T, W, D, M,
    fun i a x => congrFun (congrFun (hB i) a) x,
    fun i a x => congrFun (congrFun (hT i) a) x,
    fun i a x => congrFun (congrFun (hW i) a) x,
    fun i a x => congrFun (congrFun (hD i) a) x,
    fun i x => congrFun (congrFun (hM i) ()) x⟩⟩

#print axioms exists_chart_coefficients_of_rescaled_jets
end PLaplaceGenus.Wolff
