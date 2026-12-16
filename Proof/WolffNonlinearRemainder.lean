module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open Set
open scoped Interval

namespace PLaplaceGenus.Wolff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The nonlinear part after subtracting the value and differential at the background. -/
noncomputable def nonlinearRemainder (J : E → F) (a z : E) : F :=
  J (a + z) - J a - fderiv ℝ J a z

private theorem hasDerivAt_affine (a d : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => a + t • d) d s := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  have hL : HasDerivAt L (L 1) s := L.hasFDerivAt.hasDerivAt
  simpa [L] using hL.const_add a

/-- The difference of linearization errors is an integral of the differential
increment along the segment between the two displacements. -/
theorem nonlinearRemainder_sub_eq_integral (J : E → F) {U : Set E} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 1 J U) (a z w : E)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + (w + t • (z - w)) ∈ U) :
    nonlinearRemainder J a z - nonlinearRemainder J a w =
      ∫ t in (0 : ℝ)..1, (fderiv ℝ J (a + (w + t • (z - w))) - fderiv ℝ J a) (z - w) := by
  let d := z - w
  let path (t : ℝ) := a + w + t • d
  have hpath (t : ℝ) : HasDerivAt path d t := hasDerivAt_affine (a + w) d t
  have hmaps : MapsTo path (uIcc (0 : ℝ) 1) U := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simpa only [path, d, add_assoc] using hmem t ht
  have hdiff (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (J ∘ path) (fderiv ℝ J (path t) d) t :=
    ((hJ.contDiffAt (hU.mem_nhds (hmaps ht))).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt t (hpath t)
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ J (path t) d) (uIcc (0 : ℝ) 1) :=
    ((hJ.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_iff_continuousAt.mpr fun t => (hpath t).continuousAt).continuousOn
      hmaps).clm_apply continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hcont.intervalIntegrable
  have hzero : path 0 = a + w := by simp [path]
  have hone : path 1 = a + z := by
    dsimp [path, d]
    simp only [one_smul]
    abel
  simp only [← add_assoc, sub_apply]
  rw [intervalIntegral.integral_sub hcont.intervalIntegrable
    (continuous_const.intervalIntegrable 0 1), hFTC, intervalIntegral.integral_const]
  simp only [sub_zero, one_smul, Function.comp_apply, hone, hzero, map_sub,
    nonlinearRemainder]
  abel

/-- Integrating the second differential recovers the first differential increment. -/
theorem fderiv_sub_eq_integral (J : E → F) {U : Set E} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (a d : E)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t • d ∈ U) :
    fderiv ℝ J (a + d) - fderiv ℝ J a =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ J) (a + t • d) d := by
  let path (t : ℝ) := a + t • d
  have hpath (t : ℝ) : HasDerivAt path d t := hasDerivAt_affine a d t
  have hmaps : MapsTo path (uIcc (0 : ℝ) 1) U := by
    rw [uIcc_of_le zero_le_one]
    exact hmem
  have hDJ : ContDiffOn ℝ 1 (fderiv ℝ J) U := hJ.fderiv_of_isOpen hU (by norm_num)
  have hdiff (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fderiv ℝ J ∘ path) (fderiv ℝ (fderiv ℝ J) (path t) d) t :=
    ((hDJ.contDiffAt (hU.mem_nhds (hmaps ht))).differentiableAt one_ne_zero).hasFDerivAt
      |>.comp_hasDerivAt t (hpath t)
  have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ (fderiv ℝ J) (path t) d)
      (uIcc (0 : ℝ) 1) :=
    ((hDJ.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_iff_continuousAt.mpr fun t => (hpath t).continuousAt).continuousOn
      hmaps).clm_apply continuousOn_const
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hcont.intervalIntegrable
  simpa [path] using hFTC.symm

/-- The Hessian norm along the segment controls the change of the differential. -/
theorem norm_fderiv_sub_le_of_hessian_bound (J : E → F) {U : Set E} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (a d : E) (M : ℝ)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, a + t • d ∈ U)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ J) (a + t • d)‖ ≤ M) :
    ‖fderiv ℝ J (a + d) - fderiv ℝ J a‖ ≤ M * ‖d‖ := by
  rw [fderiv_sub_eq_integral J hU hJ a d hmem]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ J) (a + t • d) d‖ ≤ M * ‖d‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    exact ((fderiv ℝ (fderiv ℝ J) (a + t • d)).le_opNorm d).trans
      (mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩) (norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- The two-parameter integral for the difference of nonlinear remainders. -/
theorem nonlinearRemainder_sub_eq_double_integral (J : E → F) {U : Set E} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (a z w : E)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      a + s • (w + t • (z - w)) ∈ U) :
    nonlinearRemainder J a z - nonlinearRemainder J a w =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        fderiv ℝ (fderiv ℝ J) (a + s • (w + t • (z - w))) (w + t • (z - w)) (z - w) := by
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [nonlinearRemainder_sub_eq_integral J hU (hJ.of_le (by norm_num)) a z w
    (fun t ht => by simpa only [one_smul] using hmem t ht 1 hone)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let d := w + t • (z - w)
  change (fderiv ℝ J (a + d) - fderiv ℝ J a) (z - w) =
    ∫ s in (0 : ℝ)..1, fderiv ℝ (fderiv ℝ J) (a + s • d) d (z - w)
  rw [fderiv_sub_eq_integral J hU hJ a d (hmem t ht)]
  have hDDJ := (hJ.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
    hU le_rfl
  have hpath : Continuous (fun s : ℝ => a + s • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hmaps : MapsTo (fun s : ℝ => a + s • d) (uIcc (0 : ℝ) 1) U := by
    rw [uIcc_of_le zero_le_one]
    exact hmem t ht
  exact ContinuousLinearMap.intervalIntegral_apply
    (((hDDJ.comp hpath.continuousOn hmaps).clm_apply continuousOn_const).intervalIntegrable)
    (z - w)

/-- Displacements on the segment between two vectors stay in the larger norm ball. -/
theorem norm_segment_displacement_le (z w : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖w + t • (z - w)‖ ≤ max ‖z‖ ‖w‖ := by
  have heq : w + t • (z - w) = t • z + (1 - t) • w := by
    simp only [smul_sub, sub_smul, one_smul]
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  calc
    _ ≤ t * max ‖z‖ ‖w‖ + (1 - t) * max ‖z‖ ‖w‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) ht.1)
        (mul_le_mul_of_nonneg_left (le_max_right ..) (sub_nonneg.mpr ht.2))
    _ = _ := by ring

/-- A Hessian bound on the triangle spanned by the displacements gives
the quadratic Lipschitz estimate for the nonlinear remainder. -/
theorem norm_nonlinearRemainder_sub_le (J : E → F) {U : Set E} (hU : IsOpen U)
    (hJ : ContDiffOn ℝ 2 J U) (a z w : E) (M : ℝ) (hM₀ : 0 ≤ M)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      a + s • (w + t • (z - w)) ∈ U)
    (hM : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ J) (a + s • (w + t • (z - w)))‖ ≤ M) :
    ‖nonlinearRemainder J a z - nonlinearRemainder J a w‖ ≤
      M * max ‖z‖ ‖w‖ * ‖z - w‖ := by
  have hone : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [nonlinearRemainder_sub_eq_integral J hU (hJ.of_le (by norm_num)) a z w
    (fun t ht => by simpa only [one_smul] using hmem t ht 1 hone)]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖(fderiv ℝ J (a + (w + t • (z - w))) - fderiv ℝ J a) (z - w)‖ ≤
      M * max ‖z‖ ‖w‖ * ‖z - w‖ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hd := norm_segment_displacement_le z w ht'
    have hD := norm_fderiv_sub_le_of_hessian_bound J hU hJ a (w + t • (z - w))
      M (hmem t ht') (hM t ht')
    exact ((fderiv ℝ J (a + (w + t • (z - w))) - fderiv ℝ J a).le_opNorm (z - w)).trans
      (mul_le_mul_of_nonneg_right (hD.trans (mul_le_mul_of_nonneg_left hd hM₀))
        (norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.nonlinearRemainder_sub_eq_integral
#print axioms PLaplaceGenus.Wolff.nonlinearRemainder_sub_eq_double_integral
#print axioms PLaplaceGenus.Wolff.norm_fderiv_sub_le_of_hessian_bound
#print axioms PLaplaceGenus.Wolff.norm_nonlinearRemainder_sub_le

end
