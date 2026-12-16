import WolffPreparedProfileGerms
import WolffActualPrincipalSheetRead

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι P : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The prepared principal and log-conductivity differential are the
actual intrinsic coefficient reads on the same moving sheet. -/
theorem PreparedProfileData.physical_coefficient_reads
    {p h : ℝ} {hp : 1 < p} (hh : 0 < h)
    {e : OpenPartialHomeomorph M E} {K : Set E}
    {a : M → P} {γ : M → ℝ} {J : E → E} {b θ : ℝ × P → ℝ}
    {V : ℝ × (ℝ × (P × ℝ)) → ℝ} {N : ℕ}
    (Q : PreparedProfileData hp e K a γ J b θ V N)
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ i, (c i).chart ∈ atlas H M)
    (hCov : (univ : Set M) ⊆ ⋃ i, (c i).source)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (he : EqOn e κ e.source) (hKT : K ⊆ e.target)
    (hγ : ContMDiff HS IR ∞ γ) (hγpos : ∀ x, 0 < γ x)
    (g : OpenPartialHomeomorph M E) (F : E ≃ₜ E)
    (hInverse : (g.symm : E → M) = e.symm ∘ F.symm)
    (hGint : g.source ⊆ (HS).interior M)
    {U : Set E} (hUK : U ⊆ K) (hUT : F '' U ⊆ g.target)
    (hG : EqOn g (globalModulatedDeveloping hp h κ
      (fun y => b (h,a y)) (fun y => θ (h,a y))) g.source)
    (hΦ : ContMDiff HS IE ∞ (globalModulatedDeveloping hp h κ
      (fun y => b (h,a y)) (fun y => θ (h,a y))))
    (hΦImm : ∀ x, Injective (mfderiv HS IE (globalModulatedDeveloping hp h κ
      (fun y => b (h,a y)) (fun y => θ (h,a y))) x))
    {r : ℝ} (hr : 0 < r) (Jprincipal : E → E)
    (hJ : ∀ v, r < ‖v‖ → Jprincipal =ᶠ[𝓝 v] radialPFlux p)
    (hAnn : ∀ q ∈ U, r < ‖adaptedRelativeProfileCovector hp (Q.B.curry h)
      (Q.Θ.curry h) (Q.W.curry h) (fun i _ => chartAxis i) (h,q,q 1/h)‖) :
    let Φ := globalModulatedDeveloping hp h κ (fun y => b (h,a y)) (fun y => θ (h,a y))
    let u := ambientApproximateProfile h κ a V
    let β := F.symm
    let B := modulatedPrincipalCoefficient hp (Q.B.curry h) (Q.Θ.curry h)
      (Q.W.curry h) (fun i _ => chartAxis i) h β
    EqOn B ((intrinsicPhysicalPrincipal (Real.sqrt (p-1)) h Jprincipal κ Φ u) ∘ g.symm)
      (F '' U) ∧
    (∀ i, EqOn (fun z => fderiv ℝ ((Real.log ∘ Q.Γ) ∘ β) z (chartAxis i))
      (intrinsicPhysicalLogDerivative Φ γ i ∘ g.symm) (F '' U)) := by
  intro Φ u β B
  refine ⟨?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    have hzT : F q ∈ g.target := hUT (mem_image_of_mem F hq)
    have hx : e.symm q = g.symm (F q) := by
      rw [hInverse,Function.comp_apply,F.symm_apply_apply]
    obtain ⟨hκx,hU,hAdapt⟩ :=
      Q.physical_germs κ hκ.continuous he hKT h (hUK hq)
    have hΦx : Φ (e.symm q) = F q :=
      (congrArg Φ hx).trans ((hG (g.map_target hzT)).symm.trans (g.right_inv hzT))
    have hβ : β (Φ (e.symm q)) = κ (e.symm q) := by
      rw [hΦx,hκx]
      exact F.symm_apply_apply q
    have hAnn' := hAnn q hq
    rw [← hκx] at hAnn'
    have hA := intrinsicPhysicalPrincipal_eq_modulated_from_germs hp hh κ Φ u hκ hImm hΦ
      Q.B Q.Θ Q.smooth_B Q.smooth_Θ (Q.W.curry h)
      (Q.smooth_W.comp (contDiff_const.prodMk contDiff_id)) hU hAdapt β hβ hr Jprincipal hJ hAnn'
    rw [hΦx,hx] at hA
    exact hA.symm
  · intro i
    rintro _ ⟨q,hq,rfl⟩
    have hzT : F q ∈ g.target := hUT (mem_image_of_mem F hq)
    have hγg : Q.Γ ∘ β =ᶠ[𝓝 (F q)] γ ∘ g.symm := by
      have hQ := Q.weight_germ q (hUK hq)
      have hT : Tendsto β (𝓝 (F q)) (𝓝 q) := by
        have hT' : Tendsto (F.symm : E → E) (𝓝 (F q)) (𝓝 (F.symm (F q))) :=
          F.symm.continuous.continuousAt
        rwa [F.symm_apply_apply] at hT'
      filter_upwards [hT.eventually hQ] with z hz
      exact hz.trans (congrArg γ (congrFun hInverse z).symm)
    have hLog : (Real.log ∘ Q.Γ) ∘ β =ᶠ[𝓝 (F q)] (Real.log ∘ γ) ∘ g.symm :=
      hγg.mono fun z hz => congrArg Real.log hz
    change fderiv ℝ ((Real.log ∘ Q.Γ) ∘ β) (F q) (chartAxis i) = _
    rw [hLog.fderiv_eq]
    exact (intrinsicPhysicalLogDerivative_eq_adaptedSheet c hc hCov Φ γ hΦ hΦImm
      hγ hγpos g hG hGint hzT i).symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.PreparedProfileData.physical_coefficient_reads
