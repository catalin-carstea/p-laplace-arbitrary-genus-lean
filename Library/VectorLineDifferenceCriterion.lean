import VectorSobolevDifferenceCriterion
import Mathlib.Analysis.Normed.Operator.Bilinear

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal InnerProductSpace Topology

noncomputable section

namespace PLaplaceGenus

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E} {u : E → F}

set_option maxHeartbeats 4000000 in
/-- A uniform vector difference-quotient bound in one fixed direction
gives an actual L² weak derivativvn that direction. -/
theorem exists_hasWeakLineDerivOn_memLp_of_vector_difference_quotient_bound
    {κ : Type*} [Fintype κ] (v : E) (f : OrthonormalBasis κ ℝ F)
    (hu : MemLp u 2 (μ.restrict (Ω : Set E))) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∃ᶠ t in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (fun x => t⁻¹ • (u (x + t • v) - u x)) (μ.restrict (Ω : Set E)) ∧
      eLpNorm (fun x => t⁻¹ • (u (x + t • v) - u x)) 2 (μ.restrict (Ω : Set E)) ≤
        ENNReal.ofReal C) :
    ∃ Du : E → F, HasWeakLineDerivOn μ Ω u Du v ∧ MemLp Du 2 (μ.restrict (Ω : Set E)) := by
  classical
  have huC (j : κ) :
      LocallyIntegrableOn (fun x => ⟪f j, u x⟫_ℝ) Ω μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (((innerSL ℝ (f j) : F →L[ℝ] ℝ).comp_memLp' hu).locallyIntegrable one_le_two)
  have hScalar : ∀ j : κ,
      ∃ g : Lp ℝ 2 (μ.restrict (Ω : Set E)), HasWeakLineDerivOn μ Ω
        (fun x => ⟪f j, u x⟫_ℝ) g v := by
    intro j
    have hji : ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ᶠ t in 𝓝[≠] (0 : ℝ),
        eLpNorm (fun x => t⁻¹ * (⟪f j, u (x + t • v)⟫_ℝ - ⟪f j, u x⟫_ℝ))
          2 (μ.restrict K) ≤ ENNReal.ofReal C := by
      intro K hK _
      refine hb.mono fun t ht => ?_
      let Q : E → F := fun x => t⁻¹ • (u (x + t • v) - u x)
      have hQ : AEStronglyMeasurable Q (μ.restrict K) :=
        ht.1.mono_measure (Measure.restrict_mono_set _ hK)
      have hread (x : E) :
          t⁻¹ * (⟪f j, u (x + t • v)⟫_ℝ - ⟪f j, u x⟫_ℝ) =
            (innerSL ℝ (f j)) (Q x) := by
        simp [Q, inner_sub_right]
      simp_rw [hread]
      refine (eLpNorm_mono_ae ((innerSL ℝ (f j)).continuous.comp_aestronglyMeasurable hQ)
        (Eventually.of_forall fun x => ?_)).trans
          ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hK)).trans ht.2)
      rw [innerSL_apply_apply, Real.norm_eq_abs]
      simpa only [f.orthonormal.norm_eq_one j, one_mul] using abs_real_inner_le_norm (f j) (Q x)
    obtain ⟨g, _, hg⟩ :=
      exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le (huC j) (v) hC hji
    exact ⟨g, hg⟩
  choose g hg using hScalar
  let U : E → F := fun x => ∑ j, g j x • f j
  have hUL : HasWeakLineDerivOn μ Ω u U v := by
    have hL := HasWeakLineDerivOn.sum Finset.univ
      (fun j _ => (hg j).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (f j)))
    refine (hL.congr_ae (Eventually.of_forall fun x => ?_)).congr_ae_deriv
      (Eventually.of_forall fun x => ?_)
    · simpa only [ContinuousLinearMap.toSpanSingleton_apply, ← OrthonormalBasis.repr_apply_apply]
        using f.sum_repr (u x)
    · simp only [U, ContinuousLinearMap.toSpanSingleton_apply]
  exact ⟨U, hUL, memLp_finsetSum _ fun j _ =>
    (ContinuousLinearMap.toSpanSingleton ℝ (f j)).comp_memLp' (Lp.memLp (g j))⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_hasWeakLineDerivOn_memLp_of_vector_difference_quotient_bound
