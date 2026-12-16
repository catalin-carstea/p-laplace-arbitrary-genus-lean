module

public import TauCeti.Analysis.Sobolev.DifferenceQuotient
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear

public section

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
/-- The finite-dimensional vector-valued L² difference quotient
criterion, assembled from the scalar criterion in an orthonormal
basis of values and an orthonormal basis of directions. -/
theorem exists_hasWeakFDerivOn_memLp_of_vector_difference_quotient_bound
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : OrthonormalBasis ι ℝ E) (f : OrthonormalBasis κ ℝ F)
    (hu : MemLp u 2 (μ.restrict (Ω : Set E))) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i : ι, ∃ᶠ t in 𝓝[≠] (0 : ℝ),
      AEStronglyMeasurable (fun x => t⁻¹ • (u (x + t • e i) - u x)) (μ.restrict (Ω : Set E)) ∧
      eLpNorm (fun x => t⁻¹ • (u (x + t • e i) - u x)) 2 (μ.restrict (Ω : Set E)) ≤
        ENNReal.ofReal C) :
    ∃ Du : E → E →L[ℝ] F, HasWeakFDerivOn μ Ω u Du ∧ MemLp Du 2 (μ.restrict (Ω : Set E)) := by
  classical
  have hu₁ : LocallyIntegrableOn u Ω μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hu.locallyIntegrable one_le_two)
  have huC (j : κ) :
      LocallyIntegrableOn (fun x => ⟪f j, u x⟫_ℝ) Ω μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      (((innerSL ℝ (f j) : F →L[ℝ] ℝ).comp_memLp' hu).locallyIntegrable one_le_two)
  have hScalar : ∀ i : ι, ∀ j : κ,
      ∃ g : Lp ℝ 2 (μ.restrict (Ω : Set E)), HasWeakLineDerivOn μ Ω
        (fun x => ⟪f j, u x⟫_ℝ) g (e i) := by
    intro i j
    have hji : ∀ K ⊆ (Ω : Set E), IsCompact K → ∃ᶠ t in 𝓝[≠] (0 : ℝ),
        eLpNorm (fun x => t⁻¹ * (⟪f j, u (x + t • e i)⟫_ℝ - ⟪f j, u x⟫_ℝ))
          2 (μ.restrict K) ≤ ENNReal.ofReal C := by
      intro K hK _
      refine (hb i).mono fun t ht => ?_
      let Q : E → F := fun x => t⁻¹ • (u (x + t • e i) - u x)
      have hQ : AEStronglyMeasurable Q (μ.restrict K) :=
        ht.1.mono_measure (Measure.restrict_mono_set _ hK)
      have hread (x : E) :
          t⁻¹ * (⟪f j, u (x + t • e i)⟫_ℝ - ⟪f j, u x⟫_ℝ) =
            (innerSL ℝ (f j)) (Q x) := by
        simp [Q, inner_sub_right]
      simp_rw [hread]
      refine (eLpNorm_mono_ae ((innerSL ℝ (f j)).continuous.comp_aestronglyMeasurable hQ)
        (Eventually.of_forall fun x => ?_)).trans
          ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hK)).trans ht.2)
      rw [innerSL_apply_apply, Real.norm_eq_abs]
      simpa only [f.orthonormal.norm_eq_one j, one_mul] using abs_real_inner_le_norm (f j) (Q x)
    obtain ⟨g, _, hg⟩ :=
      exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le (huC j) (e i) hC hji
    exact ⟨g, hg⟩
  choose g hg using hScalar
  let U : ι → E → F := fun i x => ∑ j, g i j x • f j
  have hUL (i : ι) : HasWeakLineDerivOn μ Ω u (U i) (e i) := by
    have hL := HasWeakLineDerivOn.sum Finset.univ
      (fun j _ => (hg i j).clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (f j)))
    refine (hL.congr_ae (Eventually.of_forall fun x => ?_)).congr_ae_deriv
      (Eventually.of_forall fun x => ?_)
    · simpa only [ContinuousLinearMap.toSpanSingleton_apply, ← OrthonormalBasis.repr_apply_apply]
        using f.sum_repr (u x)
    · simp only [U, ContinuousLinearMap.toSpanSingleton_apply]
  have hU (i : ι) : MemLp (U i) 2 (μ.restrict (Ω : Set E)) :=
    memLp_finsetSum _ fun j _ =>
      (ContinuousLinearMap.toSpanSingleton ℝ (f j)).comp_memLp' (Lp.memLp (g i j))
  let Du : E → E →L[ℝ] F := fun x => ∑ i,
    ContinuousLinearMap.smulRightL ℝ E F (innerSL ℝ (e i)) (U i x)
  have hDu (x : E) (i : ι) : Du x (e i) = U i x := by
    simp only [Du, sum_apply, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one, one_pow, one_smul]
    · intro k _ hk
      rw [e.orthonormal.inner_eq_zero hk, zero_smul]
    · exact fun hi => (hi (Finset.mem_univ _) : False).elim
  have hDw : HasWeakFDerivOn μ Ω u Du :=
    e.toBasis.hasWeakFDerivOn_of_forall hu₁ fun i =>
      (hUL i).congr_ae_deriv (Eventually.of_forall fun x => (hDu x i).symm)
  exact ⟨Du, hDw, memLp_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ E F (innerSL ℝ (e i))).comp_memLp' (hU i)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_hasWeakFDerivOn_memLp_of_vector_difference_quotient_bound
