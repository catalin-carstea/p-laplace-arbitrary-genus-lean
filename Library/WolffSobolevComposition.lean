module

public import Proof.WolffCompositionJet
public import TauCeti.Analysis.Sobolev.Wkp.Classical
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff

namespace PLaplaceGenus.Wolff

variable {D E : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Composition on a fixed finite-volume patch with the high derivatives
of the inner map controlled in L² and its first derivative controlled pointwise. -/
theorem exists_sobolev_comp_three_of_contDiffOn
    {Ω : Opens D} {μ : Measure D} [μ.IsAddHaarMeasure] [IsFiniteMeasure (μ.restrict Ω)]
    {f : D → E} {g : E → ℝ} {T : Set E}
    (hf : ContDiffOn ℝ 3 f Ω) (hg : ContDiffOn ℝ 3 g T)
    (hT : IsOpen T) (hmap : MapsTo f Ω T)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 1 ≤ B)
    (hgM : ∀ x ∈ Ω, ∀ n ≤ 3, ‖iteratedFDeriv ℝ n g (f x)‖ ≤ M)
    (hfB : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 f x‖ ≤ B)
    (hf₂ : MemLp (iteratedFDeriv ℝ 2 f) 2 (μ.restrict Ω))
    (hf₃ : MemLp (iteratedFDeriv ℝ 3 f) 2 (μ.restrict Ω)) :
    ∃ u : Wkp μ Ω 2 3, (Wkp.value 3 u : D → ℝ) =ᵐ[μ.restrict Ω] g ∘ f ∧
      ‖u‖ ≤ 4 * (3 * M * B ^ 3) *
        (lpNorm (1 : D → ℝ) 2 (μ.restrict Ω) +
          lpNorm (iteratedFDeriv ℝ 2 f) 2 (μ.restrict Ω) +
          lpNorm (iteratedFDeriv ℝ 3 f) 2 (μ.restrict Ω)) := by
  let ν := μ.restrict Ω
  let C := 3 * M * B ^ 3
  let A₂ (x : D) := ‖iteratedFDeriv ℝ 2 f x‖
  let A₃ (x : D) := ‖iteratedFDeriv ℝ 3 f x‖
  let S := (1 : D → ℝ) + A₂ + A₃
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS₁ : MemLp (1 : D → ℝ) 2 ν := memLp_const _
  have hS₂ : MemLp ((1 : D → ℝ) + A₂) 2 ν := hS₁.add hf₂.norm
  have hS : MemLp S 2 ν := hS₂.add hf₃.norm
  have hCS : MemLp (C • S) 2 ν := hS.const_smul C
  have hSbound : lpNorm S 2 ν ≤ lpNorm (1 : D → ℝ) 2 ν +
      lpNorm (iteratedFDeriv ℝ 2 f) 2 ν + lpNorm (iteratedFDeriv ℝ 3 f) 2 ν := by
    refine (lpNorm_add_le hS₂ (g := A₃) (by norm_num)).trans ?_
    rw [show lpNorm A₃ 2 ν = _ from lpNorm_norm hf₃.aestronglyMeasurable 2]
    gcongr
    exact (lpNorm_add_le hS₁ (g := A₂) (by norm_num)).trans_eq
      (by rw [show lpNorm A₂ 2 ν = _ from lpNorm_norm hf₂.aestronglyMeasurable 2])
  have hcomp : ContDiffOn ℝ 3 (g ∘ f) Ω := hg.comp hf hmap
  have hdom (n : ℕ) (hn : n ≤ 3) :
      ∀ᵐ x ∂ν, ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ (C • S) x :=
    (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx =>
      norm_iteratedFDeriv_comp_le_tame_three hf hg Ω.isOpen hT hmap hx hM hB
        (hgM x hx) (hfB x hx) hn
  have hmem (n : ℕ) (hn : n ≤ 3) : MemLp (iteratedFDeriv ℝ n (g ∘ f)) 2 ν := by
    have hcont := ContinuousOn.continuousOn_iteratedFDeriv hcomp Ω.isOpen (by exact_mod_cast hn)
    exact hCS.mono' (hcont.aestronglyMeasurable Ω.isOpen.measurableSet) (hdom n hn)
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn 3 hcomp hmem
  refine ⟨u, hu, (Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 3 u hcomp hu).trans ?_⟩
  have hle (n : ℕ) (hn : n ≤ 3) : lpNorm (iteratedFDeriv ℝ n (g ∘ f)) 2 ν ≤
      C * (lpNorm (1 : D → ℝ) 2 ν +
        lpNorm (iteratedFDeriv ℝ 2 f) 2 ν + lpNorm (iteratedFDeriv ℝ 3 f) 2 ν) := by
    have h := ENNReal.toReal_mono hCS.eLpNorm_ne_top (eLpNorm_mono_ae_real (hmem n hn).aestronglyMeasurable (hdom n hn))
    simp only [toReal_eLpNorm, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at h
    exact h.trans (mul_le_mul_of_nonneg_left hSbound hC)
  refine (Finset.sum_le_sum fun n hn => hle n (Nat.le_of_lt_succ (Finset.mem_range.mp hn))).trans_eq ?_
  simp [C, ν, mul_assoc]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_sobolev_comp_three_of_contDiffOn
