import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- Choose a single sequence of positive regularizations whose viscosity
cost on arbitrary square-integrable recovery fields tends to zero. -/
theorem exists_regularized_recovery_parameters (Q : ℕ → ℝ) (hQ : ∀ n, 0 ≤ Q n) :
    ∃ ε δ : ℕ → ℝ, (∀ n, 0 < ε n ∧ 0 < δ n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧ Tendsto (fun n => δ n * Q n) atTop (𝓝 0) := by
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let δ (n : ℕ) : ℝ := ε n / (1 + Q n)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hδ (n : ℕ) : 0 < δ n := div_pos (hε n) (by linarith [hQ n])
  have hLim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨ε, δ, (fun n => ⟨hε n, hδ n⟩), hLim, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim (fun n => (hδ n).le) ?_
    exact fun n => div_le_self (hε n).le (le_add_of_nonneg_right (hQ n))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLim
      (fun n => mul_nonneg (hδ n).le (hQ n)) ?_
    intro n
    dsimp only [δ]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by linarith [hQ n] : 0 < 1 + Q n)).2
    nlinarith only [(hε n).le]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_regularized_recovery_parameters
