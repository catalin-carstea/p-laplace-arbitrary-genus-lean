import WolffChartMultipliers
import WolffSobolevMultiplier
import TauCeti.Analysis.Sobolev.Wkp.Classical

noncomputable section

open MeasureTheory Filter Set TopologicalSpace TauCeti
open scoped ENNReal ContDiff Gradient BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens E}
local notation "ν" => Measure.restrict (volume : Measure E) Ω

/-- Smooth scaled coefficient jets through order two give actual bounded
multiplication on the canonical (H^2) graph. -/
theorem exists_chart_H2_multipliers_of_jets {ι : Type*}
    (hΩ : IsCompact (closure (Ω : Set E))) (f : ι → E → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {C : ℝ} (hC : 0 ≤ C)
    (hjet : ∀ i n, n ≤ 2 → ∀ x ∈ Ω, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C) :
    ∃ M : ChartMultipliers Ω 2 ι (10 * C), M.coefficient = f := by
  apply exists_chart_smooth_multipliers 2 hΩ f hf (by positivity)
  intro i u
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have h₀ (x : E) (hx : x ∈ Ω) : |f i x| ≤ C := by
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hjet i 0 (by decide) x hx
  have h₁ (x : E) (hx : x ∈ Ω) : ‖∇ (f i) x‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_one, norm_gradient_eq_norm_fderiv] using
      hjet i 1 (by decide) x hx
  have h₂ (j : Fin 2) (x : E) (hx : x ∈ Ω) :
      ‖∇ (fun y => fderiv ℝ (f i) y (e j)) x‖ ≤ C := by
    let P := ContinuousLinearMap.apply ℝ ℝ (e j)
    have hP : ‖P‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
      have h := L.le_opNorm (e j)
      rw [e.norm_eq_one, mul_one] at h
      simpa [P] using h
    have hD := P.norm_iteratedFDeriv_comp_left
      (((hf i).fderiv_right (m := ∞) (by simp)).contDiffAt (x := x))
      (show (1 : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)
    rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv] at hD
    rw [norm_gradient_eq_norm_fderiv]
    exact hD.trans <| (mul_le_mul_of_nonneg_right hP (norm_nonneg _)).trans <| by
      simpa only [one_mul] using hjet i 2 le_rfl x hx
  obtain ⟨v, hv, hN⟩ := exists_sobolev_mul_orderTwo_value_norm e (hf i) hC h₀ h₁ h₂ u
  exact ⟨v, hv, by norm_num at hN ⊢; exact hN⟩

/-- Uniform scaled jets of a smooth coefficient give its own canonical H³
graph representative and a local-volume norm bound. -/
theorem exists_chart_H3_coefficient_of_jets [IsFiniteMeasure ν]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) {C : ℝ} (hC : 0 ≤ C)
    (hjet : ∀ n, n ≤ 3 → ∀ x ∈ Ω, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ∃ u : ChartH Ω 3, (Wkp.value 3 u : E → ℝ) =ᵐ[ν] f ∧
      ‖u‖ ≤ 4 * (C * lpNorm (1 : E → ℝ) 2 ν) := by
  have hdom (n : ℕ) (hn : n ≤ 3) : ∀ᵐ x ∂ν, ‖iteratedFDeriv ℝ n f x‖ ≤ (C • (1 : E → ℝ)) x := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simpa only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using hjet n hn x hx
  have hmeas (n : ℕ) : AEStronglyMeasurable (iteratedFDeriv ℝ n f) ν :=
    (hf.continuous_iteratedFDeriv (by simp : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))).aestronglyMeasurable
  have hCmem : MemLp (C • (1 : E → ℝ)) 2 ν := (memLp_const 1).const_smul C
  have hmem (n : ℕ) (hn : n ≤ 3) : MemLp (iteratedFDeriv ℝ n f) 2 ν :=
    hCmem.mono' (hmeas n) (hdom n hn)
  obtain ⟨u, hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn 3
    (hf.of_le (by simp)).contDiffOn hmem
  refine ⟨u, hu, (Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 3 u
    (hf.of_le (by simp)).contDiffOn hu).trans ?_⟩
  calc
    _ ≤ ∑ _n ∈ Finset.range 4, C * lpNorm (1 : E → ℝ) 2 ν := by
      apply Finset.sum_le_sum
      intro n hn
      have hl := ENNReal.toReal_mono hCmem.eLpNorm_ne_top
        (eLpNorm_mono_ae_real (hmeas n) (hdom n (by have := Finset.mem_range.mp hn; omega)))
      change lpNorm (iteratedFDeriv ℝ n f) 2 ν ≤ lpNorm (C • (1 : E → ℝ)) 2 ν at hl
      rwa [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at hl
    _ = _ := by simp

/-- Build the order-three coefficient multipliers needed for (P^mathsf T)
and ((gamma/j)P) from their uniform scaled jets. -/
theorem exists_chart_H3_multipliers_of_jets {ι : Type*} [IsFiniteMeasure ν]
    (hmul : HasH3Mul Ω) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : ι → E → ℝ), (∀ i, ContDiff ℝ ∞ (f i)) →
      ∀ C : ℝ, 0 ≤ C →
      (∀ i n, n ≤ 3 → ∀ x ∈ Ω, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C) →
      ∃ M : ChartMultipliers Ω 3 ι (A * (4 * (C * lpNorm (1 : E → ℝ) 2 ν))),
        M.coefficient = f := by
  obtain ⟨A, hA, h⟩ := exists_chart_H3_multipliers (ι := ι) hmul
  refine ⟨A, hA, ?_⟩
  intro f hf C hC hjet
  choose u hu hU using fun i => exists_chart_H3_coefficient_of_jets (hf i) hC (hjet i)
  exact h u f _ (mul_nonneg (by norm_num) (mul_nonneg hC lpNorm_nonneg)) hU hu

#print axioms exists_chart_H2_multipliers_of_jets
#print axioms exists_chart_H3_multipliers_of_jets
end PLaplaceGenus.Wolff
