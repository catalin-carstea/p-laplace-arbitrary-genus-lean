import WolffPreparedProfileGerms
import WolffActualPrincipalSheetRead

noncomputable section

open Function Filter Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)

variable {M P : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Values and adapted derivatives on the moving window refer to the
same ambient approximate solution and original weight. -/
theorem PreparedProfileData.background_reads
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (he : EqOn e κ e.source) (hKT : K ⊆ e.target)
    (g : OpenPartialHomeomorph M E) (F : E ≃ₜ E)
    (hInverse : (g.symm : E → M) = e.symm ∘ F.symm)
    {U : Set E} (hUK : U ⊆ K) (hUT : F '' U ⊆ g.target)
    (hG : EqOn g (globalModulatedDeveloping hp h κ
      (fun y => b (h,a y)) (fun y => θ (h,a y))) g.source)
    (hΦ : ContMDiff HS IE ∞ (globalModulatedDeveloping hp h κ
      (fun y => b (h,a y)) (fun y => θ (h,a y)))) :
    let Φ := globalModulatedDeveloping hp h κ (fun y => b (h,a y)) (fun y => θ (h,a y))
    let u := ambientApproximateProfile h κ a V
    ∀ q ∈ U,
      κ (g.symm (F q)) = q ∧ Φ (g.symm (F q)) = F q ∧
      u (g.symm (F q)) = wolffDevelopedProfileFunction h (Q.W.curry h) q ∧
      γ (g.symm (F q)) = Q.Γ q ∧
      intrinsicAdaptedJacobian κ Φ (g.symm (F q)) =
        parametricAdaptedJacobian hp Q.B Q.Θ (h,q,q 1/h) ∧
      intrinsicNormalizedBackground h κ Φ u (g.symm (F q)) =
        adaptedRelativeProfileCovector hp (Q.B.curry h) (Q.Θ.curry h)
          (Q.W.curry h) (fun i _ => chartAxis i) (h,q,q 1/h) := by
  intro Φ u q hq
  have hzT : F q ∈ g.target := hUT (mem_image_of_mem F hq)
  have hx : g.symm (F q) = e.symm q := by
    rw [hInverse,Function.comp_apply,F.symm_apply_apply]
  obtain ⟨hκx,hU,hAdapt⟩ :=
    Q.physical_germs κ hκ.continuous he hKT h (hUK hq)
  have hUread : u (e.symm q) = wolffDevelopedProfileFunction h (Q.W.curry h) q := by
    have hEq := hU.self_of_nhds
    simpa only [Function.comp_apply,hκx] using hEq
  have hΓ : γ (e.symm q) = Q.Γ q := (Q.weight_germ q (hUK hq)).self_of_nhds.symm
  have hΦx : Φ (g.symm (F q)) = F q :=
    (hG (g.map_target hzT)).symm.trans (g.right_inv hzT)
  have hWS : ContDiff ℝ ∞ (Q.W.curry h) :=
    Q.smooth_W.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hQ,hA⟩ := intrinsicAdaptedRead_eq_modulated_from_germs hp hh κ Φ u hκ hImm hΦ
    Q.B Q.Θ Q.smooth_B Q.smooth_Θ (Q.W.curry h) hWS hU hAdapt
  rw [hκx] at hQ hA
  refine ⟨?_,hΦx,?_⟩
  · rw [hx]
    exact hκx
  · rw [hx]
    exact ⟨hUread,hΓ,hQ,hA⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.background_reads
