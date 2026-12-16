import WolffPreparedChartModel
import WolffPreparedBackgroundGerms

noncomputable section

open Filter Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Matrix Gradient Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "H" => EuclideanHalfSpace 2
local notation "IE" => 𝓘(ℝ,E)

set_option maxHeartbeats 2200000 in
/-- The prepared model, its background divergence and the ambient field
reads all refer to the same inverse on a subwindow of the moving chart. -/
theorem PreparedProfileData.fixedR_background_read
    {M P₀ : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {slow : M → P₀} {γM : M → ℝ} {J : E → E} {b θ : ℝ × P₀ → ℝ}
    {V : ℝ × (ℝ × (P₀ × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K slow γM J b θ V N)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hκImm : ∀ x, Injective (mfderiv HS IE κ x))
    (he : EqOn e κ e.source) (hKT : K ⊆ e.target)
    (g : OpenPartialHomeomorph M E) (F : E ≃ₜ E)
    (hInverse : (g.symm : E → M) = e.symm ∘ F.symm)
    (Fmod : (F : E → E) = euclideanModulatedAdaptation hp h (Q.B.curry h) (Q.Θ.curry h))
    (hFS : ContDiff ℝ ∞ (F : E → E)) (hInvS : ContDiff ℝ ∞ (F.symm : E → E))
    (O : Opens E) (hOK : (O : Set E) ⊆ K) (hOT : F '' (O : Set E) ⊆ g.target)
    (hDet : ∀ q ∈ O, 0 < (fderiv ℝ (F : E → E) q).det)
    (hJ : ContDiff ℝ ∞ J)
    (hRad : ∀ q ∈ K, J =ᶠ[𝓝 (wolffDevelopedProfileCovector h (Q.W.curry h)
      (wolffDevelopedFastGraph h q))] radialPFlux p)
    {U : Opens E} (hU : (U : Set E) ⊆ F '' (O : Set E)) :
    let Φ := globalModulatedDeveloping hp h κ (fun y => b (h,slow y)) (fun y => θ (h,slow y))
    let u := ambientApproximateProfile h κ slow V
    let C₀ := Real.sqrt (p-1)
    let β := F.symm
    let C (x : E) := parametricAdaptedJacobian hp Q.B Q.Θ (h,β x,β x 1/h)
    let α (x : E) := adaptedRelativeProfileCovector hp (Q.B.curry h) (Q.Θ.curry h)
      (Q.W.curry h) (fun j _ => chartAxis j) (h,β x,β x 1/h)
    let v₀ := wolffDevelopedProfileFunction h (Q.W.curry h) ∘ β
    let γ := Q.Γ ∘ β
    ContMDiff HS IE ∞ Φ → EqOn g Φ g.source →
    (∀ x ∈ U, u (g.symm x) = v₀ x ∧ γM (g.symm x) = γ x ∧
      intrinsicAdaptedJacobian κ Φ (g.symm x) = C x ∧
      intrinsicNormalizedBackground h κ Φ u (g.symm x) = α x) ∧
    ContDiff ℝ ∞ v₀ ∧
    (∀ z, α z = (h * Real.exp (-(z 0 / h))) •
      WithLp.toLp 2 ((C z)ᵀ *ᵥ WithLp.ofLp (gradient v₀ z))) ∧
    (∀ x ∈ U, 0 < (C x).det) ∧
    ContDiffOn ℝ ∞ (wolffAdaptedBackgroundFlux p h γ C α) U ∧
    EqOn (wolffAdaptedPzeroRead p h C₀ J (Q.W.curry h) Q.Γ β C)
      (fun z => wolffAdaptedNormalization p h C₀ γ z *
        coordinateDivergence (wolffAdaptedBackgroundFlux p h γ C α) z) U := by
  intro Φ u C₀ β C α v₀ γ hΦ hg
  obtain ⟨hv₀,hGrad,hJac⟩ := Q.background_global_gradient hh F Fmod hInvS
  obtain ⟨_,hBg,hForcing⟩ := Q.background_forcing hh O hOK F Fmod hFS hInvS hDet hJ hRad
  have hReads := Q.background_reads hh κ hκ hκImm he hKT g F hInverse hOK hOT hg hΦ
  have hModel (x : E) (hx : x ∈ U) :
      u (g.symm x) = v₀ x ∧ γM (g.symm x) = γ x ∧
      intrinsicAdaptedJacobian κ Φ (g.symm x) = C x ∧
      intrinsicNormalizedBackground h κ Φ u (g.symm x) = α x := by
    obtain ⟨z,hz,rfl⟩ := hU hx
    have hRx := hReads z hz
    simpa only [v₀,γ,C,α,β,Function.comp_apply,F.symm_apply_apply] using hRx.2.2
  have hDet' (x : E) (hx : x ∈ U) : 0 < (C x).det := by
    obtain ⟨z,hz,rfl⟩ := hU hx
    have he := hJac (F z)
    change C (F z) = euclideanJacobian (fderiv ℝ (F : E → E) (β (F z))) at he
    rw [show β (F z) = z from F.symm_apply_apply z] at he
    rw [he,euclideanJacobian,LinearMap.det_toMatrix]
    exact hDet z hz
  exact ⟨hModel,hv₀,hGrad,hDet',hBg.mono hU,hForcing.mono hU⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.fixedR_background_read
