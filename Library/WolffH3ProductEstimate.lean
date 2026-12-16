module

public import SobolevH3Algebra
import Mathlib.Tactic.Ring

public section

noncomputable section

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Opens E}

local notation "V" => Wkp volume Ω 2 3
local notation "ν" => Measure.restrict (volume : Measure E) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

private theorem value_finset_sum_ae {ι : Type*} (s : Finset ι) (u : ι → V) :
    (val (∑ i ∈ s, u i) : E → ℝ) =ᵐ[ν] fun x => ∑ i ∈ s, val (u i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Wkp.value_add 3 (u i) (∑ j ∈ s, u j)]
    filter_upwards [Lp.coeFn_add (val (u i)) (val (∑ j ∈ s, u j)), ih] with x hx hs
    simp only [hx, Pi.add_apply, hs]

/-- Bounded multiplication for the sums of scalar coefficients times the two
displacement factors in the Wolff remainder difference. -/
theorem exists_H3_quadratic_coeff_sum {ι : Type*} [Fintype ι]
    (hΩ : HasH3Mul Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a u d : ι → V) (M U D : ℝ),
      0 ≤ M → 0 ≤ U → 0 ≤ D →
      (∀ i, ‖a i‖ ≤ M) → (∀ i, ‖u i‖ ≤ U) → (∀ i, ‖d i‖ ≤ D) →
      ∃ w : V, (val w : E → ℝ) =ᵐ[ν]
        (fun x => ∑ i, val (a i) x * val (u i) x * val (d i) x) ∧
        ‖w‖ ≤ C * M * U * D := by
  obtain ⟨A, B, hA, hB, hval⟩ := hΩ
  refine ⟨(Fintype.card ι : ℝ) * A ^ 2, by positivity, ?_⟩
  intro a u d M U D hM hU hD ha hu hd
  let f (i : ι) := B (B (a i) (u i)) (d i)
  let z : V := ∑ i, f i
  refine ⟨z, ?_, ?_⟩
  · have hf : ∀ᵐ x ∂ν, ∀ i, val (f i) x = val (a i) x * val (u i) x * val (d i) x := by
      rw [ae_all_iff]
      intro i
      filter_upwards [hval (B (a i) (u i)) (d i), hval (a i) (u i)] with x hx hy
      change val (B (B (a i) (u i)) (d i)) x = _
      rw [hx, hy]
    filter_upwards [value_finset_sum_ae Finset.univ f, hf] with x hz hf
    rw [hz]
    simp only [hf]
  · have hnorm (i : ι) : ‖f i‖ ≤ A ^ 2 * M * U * D := by
      calc
        ‖f i‖ ≤ A * ‖B (a i) (u i)‖ * ‖d i‖ := hB _ _
        _ ≤ A * (A * M * U) * D := by
          gcongr
          · exact (hB _ _).trans (by gcongr; exacts [ha i, hu i])
          · exact hd i
        _ = _ := by ring
    calc
      ‖z‖ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : ι, A ^ 2 * M * U * D := Finset.sum_le_sum fun i _ => hnorm i
      _ = _ := by simp; ring

#print axioms exists_H3_quadratic_coeff_sum

end PLaplaceGenus.Wolff
