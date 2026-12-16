module

public import WolffSobolevComposition
import Mathlib.Tactic.Positivity

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus.Wolff

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem exists_common_contDiff_coeff_bound {ι : Type*} [Fintype ι]
    (G : ι → E → ℝ) (hG : ∀ i, ContDiff ℝ ∞ (G i)) {K : Set E}
    (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i x, x ∈ K → ∀ n ≤ 3, ‖iteratedFDeriv ℝ n (G i) x‖ ≤ M := by
  let f (i : ι × Fin 4) (x : E) := ‖iteratedFDeriv ℝ i.2.val (G i.1) x‖
  have hf (i : ι × Fin 4) : Continuous (f i) :=
    ((hG i.1).continuous_iteratedFDeriv (by simp)).norm
  have hC : IsCompact (⋃ i, f i '' K) := isCompact_iUnion fun i => hK.image (hf i)
  obtain ⟨M, hM⟩ := hC.bddAbove
  refine ⟨max M 0, le_max_right _ _, ?_⟩
  intro i x hx n hn
  have hmem : f (i, ⟨n, by omega⟩) x ∈ ⋃ j, f j '' K :=
    mem_iUnion.mpr ⟨(i, ⟨n, by omega⟩), mem_image_of_mem _ hx⟩
  exact (hM hmem).trans (le_max_left _ _)

/-- The coefficient composition bound is uniform for all components of any
fixed finite smooth coefficient family with compact joint parameter range. -/
theorem exists_H3_composed_coeff_family {ι : Type*} [Fintype ι]
    {Ω : Opens D} [IsFiniteMeasure ((volume : Measure D).restrict Ω)]
    (G : ι → E → ℝ) (hG : ∀ i, ContDiff ℝ ∞ (G i)) {K : Set E}
    (hK : IsCompact K) (B L : ℝ) (hB : 1 ≤ B) (hL : 0 ≤ L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ f : D → E, ContDiffOn ℝ 3 f Ω → MapsTo f Ω K →
      (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B) →
      MemLp (iteratedFDeriv ℝ 2 f) 2 ((volume : Measure D).restrict Ω) →
      MemLp (iteratedFDeriv ℝ 3 f) 2 ((volume : Measure D).restrict Ω) →
      (lpNorm (1 : D → ℝ) 2 ((volume : Measure D).restrict Ω) +
        lpNorm (iteratedFDeriv ℝ 2 f) 2 ((volume : Measure D).restrict Ω) +
        lpNorm (iteratedFDeriv ℝ 3 f) 2 ((volume : Measure D).restrict Ω) ≤ L) →
      ∃ A : ι → Wkp volume Ω 2 3, (∀ i, ‖A i‖ ≤ M) ∧
        ∀ i, (Wkp.value 3 (A i) : D → ℝ) =ᵐ[(volume : Measure D).restrict Ω] G i ∘ f := by
  obtain ⟨M, hM, hbound⟩ := exists_common_contDiff_coeff_bound G hG hK
  refine ⟨4 * (3 * M * B ^ 3) * L, by positivity, ?_⟩
  intro f hf hmap hfB hf₂ hf₃ hfL
  have hA (i : ι) := exists_sobolev_comp_three_of_contDiffOn
    (Ω := Ω) (μ := volume) hf ((hG i).of_le (by simp)).contDiffOn isOpen_univ
    (fun _ _ => mem_univ _) hM hB
    (fun x hx n hn => hbound i (f x) (hmap hx) n hn) hfB hf₂ hf₃
  choose A hAval hAnorm using hA
  refine ⟨A, ?_, hAval⟩
  intro i
  exact (hAnorm i).trans (mul_le_mul_of_nonneg_left hfL (by positivity))

#print axioms exists_H3_composed_coeff_family
end PLaplaceGenus.Wolff
