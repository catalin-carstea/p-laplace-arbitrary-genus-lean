import WolffAffineWkpNorm
import TauCeti.Analysis.Sobolev.Wkp.Classical

noncomputable section
open Set Filter MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal BigOperators
namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {Ω : Opens E}
local notation "ν" => (Measure.restrict (volume : Measure E) Ω)

/-- The squared weighted Sobolev norm of a smooth representative is
the sum of the squared scaled classical derivative seminorms. -/
theorem semiclassicalWkpNormSq_eq_classical
    (h : ℝ) (k : ℕ) (u : AffineSobolevSpace Ω k) {f : E → ℝ}
    (hf : ContDiffOn ℝ k f Ω) (hu : (Wkp.value k u : E → ℝ) =ᵐ[ν] f) :
    semiclassicalWkpNormSq h k u =
      ∑ i ∈ Finset.range (k+1), (h^i * lpNorm (iteratedFDeriv ℝ i f) 2 ν)^2 := by
  induction k with
  | zero =>
    rw [semiclassicalWkpNormSq, Finset.sum_range_one, pow_zero, one_mul]
    congr 1
    rw [Lp.norm_def, lpNorm]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      ((ContinuousOn.continuousOn_iteratedFDeriv hf Ω.isOpen le_rfl).aestronglyMeasurable Ω.isOpen.measurableSet) ?_
    filter_upwards [hu] with x hx
    rw [hx, norm_iteratedFDeriv_zero]
  | succ k ih =>
    have hlow : ContDiffOn ℝ k f Ω := hf.of_le (by exact_mod_cast Nat.le_succ k)
    have hev : (Wkp.value k (Wkp.lowerOrder k u) : E → ℝ) =ᵐ[ν] f := by
      simpa only [Wkp.value_succ] using hu
    rw [semiclassicalWkpNormSq, ih _ hlow hev, Wkp.norm_iteratedGradient_eq_lpNorm_of_contDiffOn k u hf hu]
    exact (Finset.sum_range_succ _ _).symm

/-- Pointwise semiclassical jets over one finite-measure read window
produce a weak Sobolev chart element with that scale. -/
theorem exists_scaledForcingChart_of_classicalJets [IsFiniteMeasure ν]
    (h : ℝ) (hh : 0 < h) (k : ℕ) {f : E → ℝ} (hf : ContDiffOn ℝ k f Ω)
    {D : ℝ} (hD : 0 ≤ D)
    (hjet : ∀ i ≤ k, ∀ x ∈ Ω, h^i * ‖iteratedFDeriv ℝ i f x‖ ≤ D) :
    ∃ u : AffineSobolevSpace Ω k, (Wkp.value k u : E → ℝ) =ᵐ[ν] f ∧
      semiclassicalWkpNormSq h k u ≤ (k+1 : ℕ) * (D * lpNorm (1 : E → ℝ) 2 ν)^2 := by
  have hB (i : ℕ) (hi : i ≤ k) :
      MemLp (iteratedFDeriv ℝ i f) 2 ν ∧
        h^i * lpNorm (iteratedFDeriv ℝ i f) 2 ν ≤ D * lpNorm (1 : E → ℝ) 2 ν := by
    let C := D / h^i
    have hC : 0 ≤ C := div_nonneg hD (pow_nonneg hh.le _)
    have hdom : ∀ᵐ x ∂ν, ‖iteratedFDeriv ℝ i f x‖ ≤ (C • (1 : E → ℝ)) x := by
      filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
      change ‖iteratedFDeriv ℝ i f x‖ ≤ C * 1
      rw [mul_one, le_div_iff₀ (pow_pos hh _), mul_comm]
      exact hjet i hi x hx
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ i f) ν :=
      (ContinuousOn.continuousOn_iteratedFDeriv hf Ω.isOpen (by exact_mod_cast hi)).aestronglyMeasurable
        Ω.isOpen.measurableSet
    have hCmem : MemLp (C • (1 : E → ℝ)) 2 ν := (memLp_const 1).const_smul C
    have hN := ENNReal.toReal_mono hCmem.eLpNorm_ne_top (eLpNorm_mono_ae_real hmeas hdom)
    change lpNorm (iteratedFDeriv ℝ i f) 2 ν ≤ lpNorm (C • (1 : E → ℝ)) 2 ν at hN
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at hN
    refine ⟨hCmem.mono' hmeas hdom, (mul_le_mul_of_nonneg_left hN (pow_nonneg hh.le i)).trans ?_⟩
    dsimp [C]
    rw [← mul_assoc, mul_comm (h^i), div_mul_cancel₀ _ (pow_ne_zero i hh.ne')]
  obtain ⟨u,hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn k hf (fun i hi => (hB i hi).1)
  refine ⟨u,hu,?_⟩
  rw [semiclassicalWkpNormSq_eq_classical h k u hf hu]
  calc
    _ ≤ ∑ i ∈ Finset.range (k+1), (D * lpNorm (1 : E → ℝ) 2 ν)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply pow_le_pow_left₀ (mul_nonneg (pow_nonneg hh.le _) lpNorm_nonneg)
      exact (hB i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).2
    _ = _ := by simp

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_scaledForcingChart_of_classicalJets
