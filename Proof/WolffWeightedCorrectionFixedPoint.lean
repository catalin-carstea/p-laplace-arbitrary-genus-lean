import Proof.WolffCorrectionFixedPoint

noncomputable section
open Set Function
open scoped NNReal
namespace PLaplaceGenus.Wolff

variable {X F Y G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A boundedly injective jet map realizes the correction norm on a
complete range. The output retains the equation in the original spaces. -/
theorem exists_weighted_correction_fixedPoint
    (A : X →L[ℝ] Y) (B : F →L[ℝ] G) {K : ℝ≥0}
    (hA : AntilipschitzWith K A) (hB : Injective B)
    (R : F →ₗ[ℝ] X) (N : X → F) (err : F)
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (hhδ : h^2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hR : ∀ f, ‖A (R f)‖ ≤ (C_R / h) * ‖B f‖)
    (hErr : ‖B err‖ ≤ C_E * h^4) (hNzero : N 0 = 0)
    (hN : ∀ r v, ‖A r‖ ≤ δ → ‖A v‖ ≤ δ →
      ‖B (N r - N v)‖ ≤ C_N * (‖A r‖ + ‖A v‖) * ‖A (r-v)‖)
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1) :
    ∃ r, ‖A r‖ ≤ h^2 ∧ ‖A r‖ ≤ C_R * (C_E + C_N) * h^3 ∧ -R (err + N r) = r := by
  let e := LinearEquiv.ofInjective A.toLinearMap hA.injective
  let f := LinearEquiv.ofInjective B.toLinearMap hB
  let _ : CompleteSpace A.toLinearMap.range := (hA.isComplete_range A.uniformContinuous).completeSpace_coe
  have he (u : X) : ‖e u‖ = ‖A u‖ := rfl
  have hf (u : F) : ‖f u‖ = ‖B u‖ := rfl
  have hei (u : A.toLinearMap.range) : ‖A (e.symm u)‖ = ‖u‖ := by
    rw [← he, LinearEquiv.apply_symm_apply]
  have hfi (u : B.toLinearMap.range) : ‖B (f.symm u)‖ = ‖u‖ := by
    rw [← hf, LinearEquiv.apply_symm_apply]
  let S := e.toLinearMap.comp (R.comp f.symm.toLinearMap)
  have hS (w : B.toLinearMap.range) : ‖S w‖ ≤ (C_R / h) * ‖w‖ := by
    change ‖e (R (f.symm w))‖ ≤ _
    rw [he, ← hfi w]
    apply hR
  let S' := S.mkContinuous (C_R / h) hS
  let Q (r : A.toLinearMap.range) := f (N (e.symm r))
  have hQzero : Q 0 = 0 := by simp [Q,hNzero]
  have hQ (r v : A.toLinearMap.range) (hr : ‖r‖ ≤ δ) (hv : ‖v‖ ≤ δ) :
      ‖Q r - Q v‖ ≤ C_N * (‖r‖ + ‖v‖) * ‖r-v‖ := by
    dsimp only [Q]
    rw [← map_sub, hf, ← hei r, ← hei v, ← hei (r-v), map_sub]
    simpa only [map_sub] using hN _ _ ((hei r).trans_le hr) ((hei v).trans_le hv)
  obtain ⟨x,hx,hx',hfix⟩ := exists_correction_fixedPoint_of_bound S' Q (f err)
    hh hhδ hR₀ hN₀ hS (by rwa [hf]) hQzero hQ hself hcontr
  let r := e.symm x
  refine ⟨r,(hei x).trans_le hx,(hei x).trans_le hx',?_⟩
  apply e.injective
  rw [map_neg, LinearEquiv.apply_symm_apply]
  change -e (R (err + N r)) = x
  change -e (R (f.symm (f err + f (N r)))) = x at hfix
  rw [← map_add, LinearEquiv.symm_apply_apply] at hfix
  exact hfix

/-- Transport the contraction estimates from jet-map norms to the original
weighted norms within the abstract normed spaces. -/
theorem exists_correction_fixedPoint_of_norm_read
    (A : X →L[ℝ] Y) (B : F →L[ℝ] G) {K : ℝ≥0}
    (hA : AntilipschitzWith K A) (hB : Injective B)
    (nX : X → ℝ) (nF : F → ℝ)
    (hnX : ∀ r, ‖A r‖ = nX r) (hnF : ∀ f, ‖B f‖ = nF f)
    (R : F →ₗ[ℝ] X) (N : X → F) (err : F)
    {h δ C_R C_E C_N : ℝ} (hh : 0 < h) (hhδ : h^2 ≤ δ)
    (hR₀ : 0 ≤ C_R) (hN₀ : 0 ≤ C_N)
    (hR : ∀ f, nX (R f) ≤ (C_R / h) * nF f)
    (hErr : nF err ≤ C_E * h^4) (hNzero : N 0 = 0)
    (hN : ∀ r v, nX r ≤ δ → nX v ≤ δ →
      nF (N r - N v) ≤ C_N * (nX r + nX v) * nX (r-v))
    (hself : C_R * (C_E + C_N) * h ≤ 1) (hcontr : 2 * C_R * C_N * h < 1) :
    ∃ r, nX r ≤ h^2 ∧ nX r ≤ C_R * (C_E + C_N) * h^3 ∧ -R (err + N r) = r := by
  simpa only [hnX] using
    exists_weighted_correction_fixedPoint A B hA hB R N err hh hhδ hR₀ hN₀
      (by simpa only [hnX,hnF] using hR) (by rwa [hnF]) hNzero
      (by simpa only [hnX,hnF] using hN) hself hcontr

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_weighted_correction_fixedPoint

#print axioms PLaplaceGenus.Wolff.exists_correction_fixedPoint_of_norm_read
