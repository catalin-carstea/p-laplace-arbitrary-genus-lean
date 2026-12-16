import TauCeti.Analysis.Calculus.Morse.SpectralSplitting

noncomputable section

open scoped BigOperators ContDiff

namespace PLaplaceGenus

/-- The determinant of the gradient linearization has the sign of the
Morse index parity. The identity includes degenerate jets. -/
theorem hessianOperator_det_eq_morseIndex_sign_mul_abs
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    (TauCeti.hessianOperator f x).toLinearMap.det =
      (-1 : ℝ) ^ TauCeti.morseIndex f x * |(TauCeti.hessianOperator f x).toLinearMap.det| := by
  classical
  let e := hf.isSelfAdjoint_hessianOperator.isSymmetric.eigenvalues rfl
  have hd : (TauCeti.hessianOperator f x).toLinearMap.det = ∏ i, e i :=
    hf.isSelfAdjoint_hessianOperator.isSymmetric.det_eq_prod_eigenvalues rfl
  have hi : TauCeti.morseIndex f x =
      (Finset.univ.filter fun i => e i < 0).card := by
    rw [hf.morseIndex_eq_ncard_hessianOperator_eigenvalues_neg]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp [e]
  rw [hd, hi, Finset.abs_prod]
  calc
    (∏ i, e i) = ∏ i, ((if e i < 0 then (-1 : ℝ) else 1) * |e i|) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : e i < 0
      · simp [h, abs_of_neg h]
      · simp [h, abs_of_nonneg (le_of_not_gt h)]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.prod_const]

end PLaplaceGenus

#print axioms PLaplaceGenus.hessianOperator_det_eq_morseIndex_sign_mul_abs
