import MatrixLp
import TauCeti.Analysis.Normed.Lp.ProdLp
open MeasureTheory
open scoped ENNReal
namespace PLaplaceGenus
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def scalar0 : P →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
noncomputable def scalar1 : P →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ
noncomputable def injection0 : ℝ →L[ℝ] P := ContinuousLinearMap.toSpanSingleton ℝ normalUnit
noncomputable def injection1 : ℝ →L[ℝ] P := ContinuousLinearMap.toSpanSingleton ℝ tangentUnit
noncomputable def column0 : (P →L[ℝ] P) →L[ℝ] P := ContinuousLinearMap.apply ℝ P normalUnit
noncomputable def column1 : (P →L[ℝ] P) →L[ℝ] P := ContinuousLinearMap.apply ℝ P tangentUnit

lemma normalUnit_norm : ‖normalUnit‖ = 1 := by simp [normalUnit, WithLp.norm_toLp_fst]
lemma tangentUnit_norm : ‖tangentUnit‖ = 1 := by simp [tangentUnit, WithLp.norm_toLp_snd]

lemma lp_clm_le_of_norm_le_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (f : Lp E 2 μ) :
    ‖(L.compLpL 2 μ) f‖ ≤ ‖f‖ := by
  have h := (L.compLpL 2 μ).le_of_opNorm_le ((L.norm_compLpL_le).trans hL) f
  simpa only [one_mul] using h

lemma injection0_norm_le : ‖injection0‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro r
  simp [injection0, norm_smul, normalUnit_norm]

lemma injection1_norm_le : ‖injection1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro r
  simp [injection1, norm_smul, tangentUnit_norm]

lemma scalar0_norm_le : ‖scalar0‖ ≤ 1 := WithLp.norm_fstL_le_one 2 ℝ ℝ ℝ
lemma scalar1_norm_le : ‖scalar1‖ ≤ 1 := WithLp.norm_sndL_le_one 2 ℝ ℝ ℝ

lemma column0_norm_le : ‖column0‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  simpa [column0, normalUnit_norm] using A.le_opNorm normalUnit

lemma column1_norm_le : ‖column1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro A
  simpa [column1, tangentUnit_norm] using A.le_opNorm tangentUnit

/-- The L² norm of a vector field is bounded by the sum of its two coordinate L² norms. -/
theorem lp_vector_norm_le_coordinates (v : Lp P 2 μ) :
    ‖v‖ ≤ ‖(scalar0.compLpL 2 μ) v‖ + ‖(scalar1.compLpL 2 μ) v‖ := by
  let v0 := (scalar0.compLpL 2 μ) v
  let v1 := (scalar1.compLpL 2 μ) v
  let q0 := (injection0.compLpL 2 μ) v0
  let q1 := (injection1.compLpL 2 μ) v1
  have he : v = q0 + q1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add q0 q1, injection0.coeFn_compLpL v0,
      injection1.coeFn_compLpL v1, scalar0.coeFn_compLpL v, scalar1.coeFn_compLpL v] with x hsum h0 h1 ha hb
    rw [hsum, Pi.add_apply, h0, h1, ha, hb]
    apply (WithLp.ext_iff 2).2
    apply Prod.ext <;> simp [injection0, injection1, scalar0, scalar1, normalUnit, tangentUnit]
  calc
    ‖v‖ = ‖q0 + q1‖ := congrArg norm he
    _ ≤ ‖q0‖ + ‖q1‖ := norm_add_le _ _
    _ ≤ ‖v0‖ + ‖v1‖ := add_le_add (lp_clm_le_of_norm_le_one injection0 injection0_norm_le v0)
      (lp_clm_le_of_norm_le_one injection1 injection1_norm_le v1)

/-- Every coordinate entry is bounded by the L² norm of the operator field. -/
theorem lp_operator_coordinate_norm_le (H : Lp (P →L[ℝ] P) 2 μ)
    (i j : Fin 2) :
    ‖((if i = 0 then scalar0 else scalar1).compLpL 2 μ)
      (((if j = 0 then column0 else column1).compLpL 2 μ) H)‖ ≤ ‖H‖ := by
  have hi : ‖(if i = 0 then scalar0 else scalar1)‖ ≤ 1 := by split_ifs; exact scalar0_norm_le; exact scalar1_norm_le
  have hj : ‖(if j = 0 then column0 else column1)‖ ≤ 1 := by split_ifs; exact column0_norm_le; exact column1_norm_le
  exact (lp_clm_le_of_norm_le_one _ hi _).trans (lp_clm_le_of_norm_le_one _ hj H)

noncomputable def rowInjection0 : P →L[ℝ] (P →L[ℝ] P) :=
  (ContinuousLinearMap.smulRightL ℝ P P) scalar0
noncomputable def rowInjection1 : P →L[ℝ] (P →L[ℝ] P) :=
  (ContinuousLinearMap.smulRightL ℝ P P) scalar1

lemma rowInjection0_norm_le : ‖rowInjection0‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 1 * ‖v‖)
  intro w
  have hw := WithLp.norm_fst_le (x := w)
  simp only [rowInjection0, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, scalar0, WithLp.fstL_apply, norm_smul, one_mul]
  nlinarith [norm_nonneg v, norm_nonneg w]

lemma rowInjection1_norm_le : ‖rowInjection1‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ 1 * ‖v‖)
  intro w
  have hw := WithLp.norm_snd_le (x := w)
  simp only [rowInjection1, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, scalar1, WithLp.sndL_apply, norm_smul, one_mul]
  nlinarith [norm_nonneg v, norm_nonneg w]

/-- The L² norm of an operator field is bounded by the sum of the L² norms of its
four matrix coordinates. -/
theorem lp_operator_norm_le_coordinates (H : Lp (P →L[ℝ] P) 2 μ) :
    ‖H‖ ≤
      (‖(scalar0.compLpL 2 μ) ((column0.compLpL 2 μ) H)‖ +
       ‖(scalar1.compLpL 2 μ) ((column0.compLpL 2 μ) H)‖) +
      (‖(scalar0.compLpL 2 μ) ((column1.compLpL 2 μ) H)‖ +
       ‖(scalar1.compLpL 2 μ) ((column1.compLpL 2 μ) H)‖) := by
  let v0 := (column0.compLpL 2 μ) H
  let v1 := (column1.compLpL 2 μ) H
  let q0 := (rowInjection0.compLpL 2 μ) v0
  let q1 := (rowInjection1.compLpL 2 μ) v1
  have he : H = q0 + q1 := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add q0 q1, rowInjection0.coeFn_compLpL v0,
      rowInjection1.coeFn_compLpL v1, column0.coeFn_compLpL H, column1.coeFn_compLpL H] with x hsum h0 h1 ha hb
    rw [hsum, Pi.add_apply, h0, h1, ha, hb]
    apply ContinuousLinearMap.ext
    intro v
    have hv : v = v.fst • normalUnit + v.snd • tangentUnit := by
      apply (WithLp.ext_iff 2).2
      apply Prod.ext <;> simp [normalUnit, tangentUnit]
    calc
      H x v = H x (v.fst • normalUnit + v.snd • tangentUnit) := congrArg _ hv
      _ = _ := by simp [rowInjection0, rowInjection1, column0, column1, scalar0, scalar1]
  calc
    ‖H‖ = ‖q0 + q1‖ := congrArg norm he
    _ ≤ ‖q0‖ + ‖q1‖ := norm_add_le _ _
    _ ≤ ‖v0‖ + ‖v1‖ := add_le_add (lp_clm_le_of_norm_le_one rowInjection0 rowInjection0_norm_le v0)
      (lp_clm_le_of_norm_le_one rowInjection1 rowInjection1_norm_le v1)
    _ ≤ _ := add_le_add (lp_vector_norm_le_coordinates v0) (lp_vector_norm_le_coordinates v1)

#print axioms lp_operator_norm_le_coordinates
#print axioms lp_vector_norm_le_coordinates
#print axioms lp_operator_coordinate_norm_le
end PLaplaceGenus
