import WolffPreparedRadialFluxRead
import WolffBackgroundFluxSmooth
import WolffModulatedPhysicalRead
import Proof.WolffParametricAdaptedJacobian

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M P₀ : Type*} [TopologicalSpace M]

/-- The prepared forcing in the moving chart is the normalized
divergence of its physical background flux. -/
theorem PreparedProfileData.background_forcing
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P₀} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P₀ → ℝ}
    {V : ℝ × (ℝ × (P₀ × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N)
    (O : Opens E) (hOK : (O : Set E) ⊆ K)
    (F : E ≃ₜ E) (hF : (F : E → E) =
      euclideanModulatedAdaptation hp h (Q.B.curry h) (Q.Θ.curry h))
    (hFS : ContDiff ℝ ∞ (F : E → E)) (hInvS : ContDiff ℝ ∞ (F.symm : E → E))
    (hD : ∀ q ∈ O, 0 < (fderiv ℝ (F : E → E) q).det)
    (hJ : ContDiff ℝ ∞ J)
    (hRad : ∀ q ∈ K, J =ᶠ[𝓝 (wolffDevelopedProfileCovector h (Q.W.curry h)
      (wolffDevelopedFastGraph h q))] radialPFlux p) :
    let O' : Opens E := ⟨F '' (O : Set E),F.isOpenMap _ O.isOpen⟩
    let β := F.symm
    let X (z : E) := parametricAdaptedJacobian hp Q.B Q.Θ (h,β z,β z 1/h)
    let v := wolffDevelopedProfileFunction h (Q.W.curry h) ∘ β
    let γ' := Q.Γ ∘ β
    let α (z : E) := adaptedRelativeProfileCovector hp (Q.B.curry h) (Q.Θ.curry h)
      (Q.W.curry h) (fun j _ => chartAxis j) (h,β z,β z 1/h)
    (∀ z ∈ O', α z = (h * Real.exp (-(z 0 / h))) •
      WithLp.toLp 2 ((X z)ᵀ *ᵥ WithLp.ofLp (gradient v z))) ∧
    ContDiffOn ℝ ∞ (wolffAdaptedBackgroundFlux p h γ' X α) O' ∧
    EqOn (wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J (Q.W.curry h) Q.Γ β X)
      (fun z => wolffAdaptedNormalization p h (Real.sqrt (p-1)) γ' z *
        coordinateDivergence (wolffAdaptedBackgroundFlux p h γ' X α) z) O' := by
  intro O' β X v γ' α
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
  have hXpos (z : E) (hz : z ∈ O') : 0 < (X z).det := by
    obtain ⟨q,hq,rfl⟩ := hz
    rw [hXa,show β (F q) = q from F.symm_apply_apply q,euclideanJacobian,LinearMap.det_toMatrix]
    exact hD q hq
  have hα (z : E) (hz : z ∈ O') : α z =
      (h * Real.exp (-(z 0 / h))) • WithLp.toLp 2 ((X z)ᵀ *ᵥ WithLp.ofLp (gradient v z)) := by
    obtain ⟨q,_,rfl⟩ := hz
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
  let Z (x : E) := wolffDevelopedProfileCovector h (Q.W.curry h)
    (wolffDevelopedFastGraph h (β x))
  have hZS : ContDiff ℝ ∞ Z := by
    have hRaw : ContDiff ℝ ∞ (wolffDevelopedProfileCovector h (Q.W.curry h)) :=
      contDiff_profileJetCovector.comp (contDiff_const.prodMk
        ((contDiff_joint_profileJetOf wolffDevelopedProfileDirection (fun _ => contDiff_const)
          (Q.W.curry h) hW).comp (contDiff_const.prodMk contDiff_id)))
    exact hRaw.comp ((wolffDevelopedFastGraph h).contDiff.comp hInvS)
  have hXS (i j : Fin 2) : ContDiff ℝ ∞ (fun x => X x i j) := by
    simp_rw [hXa,euclideanJacobian_apply_axis]
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (((hFS.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).comp hInvS)
  have hγS : ContDiff ℝ ∞ γ' := Q.smooth_Γ.comp hInvS
  have hScale (x : E) (hx : x ∈ O') :
      α x = Real.exp (((β x) 0 - x 0) / h) • Z x := by
    obtain ⟨q,_,rfl⟩ := hx
    have hRel := relativeProfile_at_euclideanModulatedAdaptation hp hh.ne'
      (Q.B.curry h) (Q.Θ.curry h) (Q.W.curry h) (fun i _ => chartAxis i) q
    have hβq : β (F q) = q := F.symm_apply_apply q
    simp only [α,Z,hβq,wolffDevelopedFastGraph_apply,wolffDevelopedProfileCovector,
      wolffDevelopedProfileDirection_eq_product]
    rw [hF]
    exact hRel
  have hJZ : EqOn (J ∘ Z) (radialPFlux p ∘ Z) O' := by
    rintro _ ⟨q,hq,rfl⟩
    have he := (hRad q (hOK hq)).self_of_nhds
    simpa only [Z,β,Function.comp_apply,F.symm_apply_apply] using he
  have hFlux := contDiffOn_wolffAdaptedBackgroundFlux hp hh γ' X α β Z J hγS.contDiffOn
    hInvS.contDiffOn (fun i j => (hXS i j).contDiffOn) hZS.contDiffOn hJ hXpos hScale hJZ
  have hF₀Map : MapsTo F₀ O O' := by
    rw [hEq]
    exact fun q hq => mem_image_of_mem F hq
  have hInvMap : MapsTo β O' O := by
    rintro _ ⟨q,hq,rfl⟩
    exact (F.symm_apply_apply q).symm ▸ hq
  have hInv : RightInvOn β F₀ O' := fun x _ => (congrFun hEq _).trans (F.apply_symm_apply x)
  have hγread : EqOn (γ' ∘ F₀) Q.Γ O := by
    intro q _
    rw [Function.comp_apply,hEq]
    change Q.Γ (F.symm (F q)) = Q.Γ q
    rw [F.symm_apply_apply]
  refine ⟨hα,hFlux,?_⟩
  exact wolffAdaptedPzeroRead_eqOn_background hp hh (Real.sqrt_pos.2 (sub_pos.mpr hp))
    J hJ (Q.W.curry h) hW (Q.B.curry h) (Q.Θ.curry h) hB hΘ β hF₀Map hInvMap hInv v
    (fun x _ => hV.differentiable (by simp) x) (fun q _ => congrFun hVeq q)
    Q.Γ γ' (fun q _ => Q.smooth_Γ.differentiable (by simp) q) (fun q _ => Q.positive_Γ q)
    hγread X (fun q _ => hX q) hXpos α hα (fun q hq => (hRad q (hOK hq)).self_of_nhds)
    (hFlux.of_le (by simp))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.background_forcing
