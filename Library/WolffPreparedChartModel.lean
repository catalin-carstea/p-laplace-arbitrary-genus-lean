import WolffPreparedModelBackground

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M P₀ : Type*} [TopologicalSpace M]

/-- The model scalar has the exact normalized coframe-gradient read
everywhere, independent of the protected region for the residual. -/
theorem PreparedProfileData.background_global_gradient
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P₀} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P₀ → ℝ}
    {V : ℝ × (ℝ × (P₀ × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N)
    (F : E ≃ₜ E) (hF : (F : E → E) =
      euclideanModulatedAdaptation hp h (Q.B.curry h) (Q.Θ.curry h))
    (hInvS : ContDiff ℝ ∞ (F.symm : E → E)) :
    let β := F.symm
    let X (z : E) := parametricAdaptedJacobian hp Q.B Q.Θ (h,β z,β z 1/h)
    let v := wolffDevelopedProfileFunction h (Q.W.curry h) ∘ β
    let α (z : E) := adaptedRelativeProfileCovector hp (Q.B.curry h) (Q.Θ.curry h)
      (Q.W.curry h) (fun j _ => chartAxis j) (h,β z,β z 1/h)
    ContDiff ℝ ∞ v ∧
    (∀ z, α z = (h * Real.exp (-(z 0 / h))) •
      WithLp.toLp 2 ((X z)ᵀ *ᵥ WithLp.ofLp (gradient v z))) ∧
    ∀ z, X z = euclideanJacobian (fderiv ℝ (F : E → E) (β z)) := by
  intro β X v α
  let F₀ := wolffDevelopedAdaptedMap hp h (Q.B.curry h) (Q.Θ.curry h)
  have hEq : F₀ = (F : E → E) :=
    (wolffDevelopedAdaptedMap_eq_euclidean hp hh.ne' ..).trans hF.symm
  have hW : ContDiff ℝ ∞ (Q.W.curry h) :=
    Q.smooth_W.comp (contDiff_const.prodMk contDiff_id)
  have hB : ContDiff ℝ ∞ (Q.B.curry h) :=
    Q.smooth_B.comp (contDiff_const.prodMk contDiff_id)
  have hΘ : ContDiff ℝ ∞ (Q.Θ.curry h) :=
    Q.smooth_Θ.comp (contDiff_const.prodMk contDiff_id)
  have hProfile : ContDiff ℝ ∞ (wolffDevelopedProfileFunction h (Q.W.curry h)) := by
    unfold wolffDevelopedProfileFunction
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.div_const h).exp).mul
      (hW.comp (contDiff_const.prodMk (wolffDevelopedFastGraph h).contDiff))
  have hV : ContDiff ℝ ∞ v := hProfile.comp hInvS
  have hVeq : v ∘ F₀ = wolffDevelopedProfileFunction h (Q.W.curry h) := by
    funext q
    rw [Function.comp_apply,hEq]
    change wolffDevelopedProfileFunction h (Q.W.curry h) (F.symm (F q)) = _
    rw [F.symm_apply_apply]
  have hX (q : E) : X (F₀ q) = euclideanJacobian (fderiv ℝ F₀ q) := by
    have hDer := hasFDerivAt_parametricAdaptedJacobian hp hh.ne' Q.B Q.Θ Q.smooth_B Q.smooth_Θ q
    have hd : euclideanJacobian (fderiv ℝ F₀ q) = parametricAdaptedJacobian hp Q.B Q.Θ (h,q,q 1/h) := by
      rw [hEq,hF,hDer.fderiv,euclideanJacobian_matrixOperator]
    have hx : β (F₀ q) = q := by
      rw [hEq]
      exact F.symm_apply_apply q
    rw [hd]
    simp only [X,hx]
  have hXa (z : E) : X z = euclideanJacobian (fderiv ℝ (F : E → E) (β z)) := by
    have h := hX (β z)
    rw [hEq,show F (β z) = z from F.apply_symm_apply z] at h
    exact h
  have hα (z : E) : α z =
      (h * Real.exp (-(z 0 / h))) • WithLp.toLp 2 ((X z)ᵀ *ᵥ WithLp.ofLp (gradient v z)) := by
    obtain ⟨q,rfl⟩ := F.surjective z
    rw [← congrFun hEq q]
    let A (x : E) := (h * Real.exp (-(x 0 / h))) •
      WithLp.toLp 2 ((X x)ᵀ *ᵥ WithLp.ofLp (gradient v x))
    have hRead := wolffAdaptedBackgroundCovector_eq_relativeProfile hp hh
      (Q.B.curry h) (Q.Θ.curry h) (Q.W.curry h) hW
      (U := v) (a := A) (P := X) (x := q)
      (hV.differentiable (by simp) _) hVeq.eventuallyEq hB hΘ (hX q) rfl
    change α (F₀ q) = A (F₀ q)
    rw [hRead]
    simp only [α,β,hEq,F.symm_apply_apply]
  exact ⟨hV,hα,hXa⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.background_global_gradient
