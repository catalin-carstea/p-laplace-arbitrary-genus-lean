import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

open ContinuousLinearMap Filter MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- This is the contraction used in Tau Ceti's Wkp.LineDeriv, with its operator norm retained.
def contractGradientL (v : E) : (j : ℕ) → IteratedGradient E (j + 1) →L[ℝ] IteratedGradient E j
  | 0 => LinearMap.toContinuousLinearMap
      { toFun := fun A : E →L[ℝ] E => ContinuousLinearMap.adjoint A v
        map_add' := fun A B => by simp
        map_smul' := fun c A => by simp }
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractGradientL v j)

theorem norm_contractGradientL_le (v : E) (j : ℕ) :
    ‖contractGradientL v j‖ ≤ ‖v‖ := by
  induction j with
  | zero =>
    refine opNorm_le_bound _ (norm_nonneg _) fun A => ?_
    change ‖ContinuousLinearMap.adjoint A v‖ ≤ ‖v‖ * ‖A‖
    rw [mul_comm, ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]
    exact le_opNorm _ _
  | succ j h =>
    refine opNorm_le_bound _ (norm_nonneg _) fun A => ?_
    change ‖(contractGradientL v j).comp A‖ ≤ ‖v‖ * ‖A‖
    exact ((contractGradientL v j).opNorm_comp_le A).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

theorem exists_sobolev_lineDeriv_highest_norm (v : E) :
    ∀ (k : ℕ) (u : Wkp μ Ω 2 (k + 2)), ∃ d : Wkp μ Ω 2 (k + 1),
      HasWeakLineDerivOn μ Ω (Wkp.value (k + 2) u) (Wkp.value (k + 1) d) v ∧
      Wkp.iteratedGradient k d = (contractGradientL v k).compLp (Wkp.iteratedGradient (k + 1) u) ∧
      ‖d‖ ≤ ‖v‖ * ‖u‖
  | 0, u => by
    let w := Wkp.lowerOrder 1 u
    let g := (contractGradientL v 0).compLp (Wkp.iteratedGradient 1 u)
    let f := (innerSL ℝ v).compLp (Wkp.iteratedGradient 0 w)
    have hd : HasWeakFDerivOn μ Ω f (fun x => innerSL ℝ (g x)) := by
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
      · exact Filter.EventuallyEq.symm ((innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w))
      · filter_upwards [(contractGradientL v 0).coeFn_compLp (Wkp.iteratedGradient 1 u)] with x hx
        ext y
        rw [show g x = _ from hx, innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
        exact (ContinuousLinearMap.adjoint_inner_left _ y v).symm
    let d : Wkp μ Ω 2 1 := W1p.mk f g hd
    have hv : W1p.value d = f := W1p.value_mk f g hd
    have hg : W1p.gradient d = g := W1p.gradient_mk f g hd
    refine ⟨d, ?_, (Wkp.iteratedGradient_zero d).trans hg, ?_⟩
    · change HasWeakLineDerivOn μ Ω (Wkp.value 2 u) (Wkp.value 1 d) v
      rw [Wkp.value_one, hv, Wkp.value_succ]
      refine ((Wkp.hasWeakFDerivOn_value w).hasWeakLineDerivOn v).congr_ae_deriv ?_
      filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 w)] with x hx
      rw [show f x = _ from hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    · change ‖d‖ ≤ ‖v‖ * ‖u‖
      have hF : ‖f‖ ≤ ‖v‖ * ‖w‖ := by
        refine ((innerSL ℝ v).norm_compLp_le _).trans ?_
        rw [innerSL_apply_norm]
        gcongr
        exact Wkp.norm_iteratedGradient_le 0 w
      have hG : ‖g‖ ≤ ‖v‖ * ‖Wkp.iteratedGradient 1 u‖ :=
        ((contractGradientL v 0).norm_compLp_le _).trans
          (mul_le_mul_of_nonneg_right (norm_contractGradientL_le v 0) (norm_nonneg _))
      have hD := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0 d
      rw [Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero, hv, hg] at hD
      have hU := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hU, mul_add, ← mul_pow, ← mul_pow, hD]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hF 2)
        (pow_le_pow_left₀ (norm_nonneg _) hG 2)
  | k + 1, u => by
    let w := Wkp.lowerOrder (k + 2) u
    obtain ⟨d, hd, hdg, hdN⟩ := exists_sobolev_lineDeriv_highest_norm v k w
    let g := (contractGradientL v (k + 1)).compLp (Wkp.iteratedGradient (k + 2) u)
    have hD : HasWeakFDerivOn μ Ω (Wkp.iteratedGradient k d) g := by
      rw [hdg]
      refine (((Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
        (contractGradientL v k)).congr_ae ?_).congr_ae_deriv ?_
      · exact Filter.EventuallyEq.symm ((contractGradientL v k).coeFn_compLp (Wkp.iteratedGradient (k + 1) w))
      · filter_upwards [(contractGradientL v (k + 1)).coeFn_compLp (Wkp.iteratedGradient (k + 2) u)]
          with x hx
        exact hx.symm
    let D := Wkp.mk k d g hD
    refine ⟨D, ?_, Wkp.iteratedGradient_mk k d g hD, ?_⟩
    · rw [Wkp.value_mk, Wkp.value_succ]
      exact hd
    · have hG : ‖g‖ ≤ ‖v‖ * ‖Wkp.iteratedGradient (k + 2) u‖ :=
        ((contractGradientL v (k + 1)).norm_compLp_le _).trans
          (mul_le_mul_of_nonneg_right (norm_contractGradientL_le v (k + 1)) (norm_nonneg _))
      have hD' := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) D
      rw [show Wkp.lowerOrder (k + 1) D = d from Wkp.lowerOrder_mk k d g hD,
        Wkp.iteratedGradient_mk k d g hD] at hD'
      have hU := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 2) u
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hU, mul_add, ← mul_pow, ← mul_pow, hD']
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hdN 2)
        (pow_le_pow_left₀ (norm_nonneg _) hG 2)

/-- A weak directional derivative is bounded in the preceding Sobolev
graph norm by the length of the direction. -/
theorem exists_sobolev_lineDeriv_norm :
    ∀ (k : ℕ) (u : Wkp μ Ω 2 (k + 1)) (v : E), ∃ d : Wkp μ Ω 2 k,
      HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) u) (Wkp.value k d) v ∧ ‖d‖ ≤ ‖v‖ * ‖u‖
  | 0, u, v => by
    let d := (innerSL ℝ v).compLp (Wkp.iteratedGradient 0 u)
    refine ⟨d, ?_, ?_⟩
    · rw [Wkp.value_zero]
      refine ((Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v).congr_ae_deriv ?_
      filter_upwards [(innerSL ℝ v).coeFn_compLp (Wkp.iteratedGradient 0 u)] with x hx
      rw [show d x = _ from hx, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
    · refine ((innerSL ℝ v).norm_compLp_le _).trans ?_
      rw [innerSL_apply_norm]
      gcongr
      exact Wkp.norm_iteratedGradient_le 0 u
  | k + 1, u, v => (exists_sobolev_lineDeriv_highest_norm v k u).imp
    (fun _ h => ⟨h.1, h.2.2⟩)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_gradient_tensor_le_sum_contract {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (A : IteratedGradient E (k + 1)) :
    ‖A‖ ≤ ∑ i, ‖contractGradientL (b i) k A‖ := by
  induction k with
  | zero =>
    let T : E →L[ℝ] E := ContinuousLinearMap.adjoint A
    change ‖(A : E →L[ℝ] E)‖ ≤ ∑ i, ‖T (b i)‖
    rw [← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint (A : E →L[ℝ] E)]
    refine opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg (T (b i))) fun x => ?_
    calc
      ‖T x‖ = ‖∑ i, ⟪b i, x⟫_ℝ • T (b i)‖ := by
        simp_rw [← map_smul]
        rw [← map_sum, b.sum_repr']
      _ ≤ ∑ i, |⟪b i, x⟫_ℝ| * ‖T (b i)‖ := by
        simpa only [norm_smul, Real.norm_eq_abs] using norm_sum_le Finset.univ
          (fun i => ⟪b i, x⟫_ℝ • T (b i))
      _ ≤ ∑ i, ‖T (b i)‖ * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [mul_comm |⟪b i, x⟫_ℝ|]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [b.norm_eq_one, one_mul] using abs_real_inner_le_norm (b i) x)
          (norm_nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  | succ k hk =>
    refine opNorm_le_bound _ (Finset.sum_nonneg fun i _ => norm_nonneg _) fun x => ?_
    refine (hk (A x)).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => ((contractGradientL (b i) k).comp A).le_opNorm x

/-- The weak directional derivatives along an orthonormal basis give
the next Sobolev graph norm, with the sum of their norms controlling the
new highest derivative. -/
theorem exists_Wkp_succ_from_basis_derivs_highest_norm {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (u : Wkp μ Ω 2 (k + 1))
    (d : ι → Wkp μ Ω 2 (k + 1))
    (hd : ∀ i, HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) u) (Wkp.value (k + 1) (d i)) (b i)) :
    ∃ w : Wkp μ Ω 2 (k + 2), Wkp.lowerOrder (k + 1) w = u ∧
      ‖Wkp.iteratedGradient (k + 1) w‖ ≤ ∑ i, ‖Wkp.iteratedGradient k (d i)‖ := by
  classical
  obtain ⟨w, hw⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b (Wkp.value (k + 1) u)
    (k + 1) fun i => ⟨d i, hd i⟩
  have hlow : Wkp.lowerOrder (k + 1) w = u := Wkp.ext (k + 1) ((Wkp.value_succ _ _).symm.trans hw)
  let H := Wkp.iteratedGradient (k + 1) w
  have hRep (i : ι) : (contractGradientL (b i) k).compLp H = Wkp.iteratedGradient k (d i) := by
    obtain ⟨v, hv, hvH, -⟩ := exists_sobolev_lineDeriv_highest_norm (b i) k w
    have hv' := hv
    rw [hw] at hv'
    have heq : v = d i := Wkp.ext (k + 1) (Lp.ext (hv'.ae_eq (hd i)))
    rw [← heq, hvH]
  have hAE : ∀ᵐ x ∂μ.restrict Ω, ∀ i,
      contractGradientL (b i) k (H x) = Wkp.iteratedGradient k (d i) x := by
    refine ae_all_iff.2 fun i => ?_
    have hc := (contractGradientL (b i) k).coeFn_compLp H
    rw [hRep] at hc
    exact Filter.EventuallyEq.symm hc
  let B (i : ι) (x : E) := ‖Wkp.iteratedGradient k (d i) x‖
  have hCmp : eLpNorm (H : E → IteratedGradient E (k + 1)) 2 (μ.restrict Ω) ≤
      eLpNorm (fun x => ∑ i, B i x) 2 (μ.restrict Ω) := by
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable H) ?_
    filter_upwards [hAE] with x hx
    have h := norm_gradient_tensor_le_sum_contract b k (H x)
    simp_rw [hx] at h
    exact h.trans (le_abs_self _)
  have hSum : eLpNorm (fun x => ∑ i, B i x) 2 (μ.restrict Ω) ≤
      ∑ i, ‖Wkp.iteratedGradient k (d i)‖ₑ := by
    have h := eLpNorm_sum_le (μ := μ.restrict Ω) (f := B) (s := Finset.univ)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hB (i : ι) : eLpNorm (B i) 2 (μ.restrict Ω) = ‖Wkp.iteratedGradient k (d i)‖ₑ := by
      rw [Lp.eNorm_def]
      exact eLpNorm_norm _ (Lp.aestronglyMeasurable _)
    rw [show (fun x => ∑ i, B i x) = ∑ i, B i by ext x; simp only [Finset.sum_apply]]
    exact h.trans_eq (Finset.sum_congr rfl fun i _ => hB i)
  have hFin : (∑ i, ‖Wkp.iteratedGradient k (d i)‖ₑ) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => eNorm_ne_top
  have hR := ENNReal.toReal_mono hFin (hCmp.trans hSum)
  rw [← Lp.eNorm_def, toReal_eNorm, ENNReal.toReal_sum (fun i _ => eNorm_ne_top)] at hR
  simp only [toReal_eNorm] at hR
  exact ⟨w, hlow, hR⟩

theorem exists_Wkp_succ_from_basis_derivs {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (k : ℕ) (u : Wkp μ Ω 2 (k + 1))
    (d : ι → Wkp μ Ω 2 (k + 1))
    (hd : ∀ i, HasWeakLineDerivOn μ Ω (Wkp.value (k + 1) u) (Wkp.value (k + 1) (d i)) (b i)) :
    ∃ w : Wkp μ Ω 2 (k + 2), Wkp.lowerOrder (k + 1) w = u ∧
      ‖w‖ ≤ ‖u‖ + ∑ i, ‖d i‖ := by
  obtain ⟨w, hlow, hR⟩ := exists_Wkp_succ_from_basis_derivs_highest_norm b k u d hd
  refine ⟨w, hlow, (Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient (k + 1) w).trans ?_⟩
  rw [hlow]
  exact add_le_add_right (hR.trans (Finset.sum_le_sum fun i _ => Wkp.norm_iteratedGradient_le k (d i))) _

#print axioms exists_sobolev_lineDeriv_norm
#print axioms exists_Wkp_succ_from_basis_derivs_highest_norm
#print axioms exists_Wkp_succ_from_basis_derivs

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.norm_contractGradientL_le
#print axioms PLaplaceGenus.Wolff.exists_sobolev_lineDeriv_highest_norm
