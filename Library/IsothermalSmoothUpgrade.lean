import SurfaceIsothermalTransition
import Mathlib.Analysis.Complex.CauchyIntegral

open Matrix Set Filter
open scoped Matrix Topology ContDiff

/-!
# Smoothness of maps pushing one isothermal density to another

Step B7 of Theorem A.1. A planar map `F`, differentiable on an open set `U`,
that pushes a density `A₁` to a density `A₂` by the density law, is smooth
wherever both densities admit smooth isothermal coordinates `e₁`, `e₂`:
in those coordinates `F` reads as the complex differentiable map
`e₂ ∘ φ ∘ F ∘ φ⁻¹ ∘ e₁⁻¹` (by `push_push_eq_one` and
`differentiableOn_isothermal_transition`), which is analytic, and the
isothermal coordinates have smooth local inverses.
-/

namespace PLaplaceGenus

/-- **Step B4c, local form.** In isothermal coordinates for `A₁` and `A₂`, a
differentiable map pushing `A₁` to `A₂` is complex differentiable. -/
theorem differentiableOn_isothermal_push {U : Set ChartPlane} (hU : IsOpen U)
    {F : ChartPlane → ChartPlane} (hF : DifferentiableOn ℝ F U)
    {A₁ A₂ : ChartPlane → Mat₂}
    (hpush : ∀ y ∈ U, let J := euclideanJacobian (fderiv ℝ F y);
      0 < J.det ∧ A₂ (F y) = J.det⁻¹ • (J * A₁ y * Jᵀ))
    {e₁ e₂ : ℂ ≃ₜ ℂ} (he₁ : Differentiable ℝ e₁) (he₂ : Differentiable ℝ e₂)
    {U₁ U₂ : Set ChartPlane} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (h₁ : ∀ y ∈ U₁, let P := complexRealJacobian (fderiv ℝ e₁ (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * A₁ y * Pᵀ) = 1)
    (h₂ : ∀ y ∈ U₂, let P := complexRealJacobian (fderiv ℝ e₂ (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * A₂ y * Pᵀ) = 1) :
    let W := {z : ℂ | chartComplexIso.symm (e₁.symm z) ∈ U ∩ U₁ ∩ F ⁻¹' U₂}
    IsOpen W ∧
      DifferentiableOn ℂ (fun z => e₂ (chartComplexIso (F (chartComplexIso.symm (e₁.symm z))))) W := by
  intro W
  let φ := chartComplexIso
  have hS : IsOpen (U ∩ U₁ ∩ F ⁻¹' U₂) := by
    have := hF.continuousOn.isOpen_inter_preimage hU hU₂
    convert this.inter hU₁ using 1
    ext; simp only [mem_inter_iff, mem_preimage]; tauto
  have hW : IsOpen W := hS.preimage (φ.symm.continuous.comp e₁.symm.continuous)
  refine ⟨hW, ?_⟩
  have key : ∀ z ∈ W, ∃ D : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => e₂ (φ (F (φ.symm (e₁.symm z))))) D z ∧
        0 < (complexRealJacobian D).det ∧
        (complexRealJacobian D).det⁻¹ • (complexRealJacobian D * (complexRealJacobian D)ᵀ) = 1 := by
    intro z hz
    obtain ⟨⟨hxU, hxU₁⟩, hFx⟩ := hz
    have hφx : φ (φ.symm (e₁.symm z)) = e₁.symm z := φ.apply_symm_apply _
    obtain ⟨hP₁, hP₁A⟩ := h₁ _ hxU₁
    obtain ⟨hP₂, hP₂A⟩ := h₂ _ hFx
    obtain ⟨hJ, hpushx⟩ := hpush _ hxU
    simp only [φ] at hφx
    rw [hφx] at hP₁ hP₁A
    have hD₁ : LinearMap.det ((fderiv ℝ e₁ (e₁.symm z) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
      rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
      exact hP₁.ne'
    let L₁ : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD₁).toContinuousLinearEquiv
    have hL₁ : (L₁ : ℂ →L[ℝ] ℂ) = fderiv ℝ e₁ (e₁.symm z) := rfl
    have he₁w : HasFDerivAt e₁ (L₁ : ℂ →L[ℝ] ℂ) (e₁.symm z) := hL₁ ▸ (he₁ _).hasFDerivAt
    have hinv : HasFDerivAt e₁.symm (L₁.symm : ℂ →L[ℝ] ℂ) z :=
      HasFDerivAt.of_local_left_inverse e₁.symm.continuous.continuousAt he₁w
        (Eventually.of_forall fun y => e₁.apply_symm_apply y)
    have hφs := φ.symm.toContinuousLinearEquiv.hasFDerivAt (x := e₁.symm z)
    have hT := ((hF _ hxU).differentiableAt (hU.mem_nhds hxU)).hasFDerivAt
    have hφ := φ.toContinuousLinearEquiv.hasFDerivAt (x := F (φ.symm (e₁.symm z)))
    have he₂' := (he₂ (φ (F (φ.symm (e₁.symm z))))).hasFDerivAt
    have hτ := he₂'.comp z (hφ.comp z (hT.comp z (hφs.comp z hinv)))
    refine ⟨_, hτ, ?_⟩
    have hK : complexRealJacobian (L₁.symm : ℂ →L[ℝ] ℂ) =
        (complexRealJacobian (fderiv ℝ e₁ (e₁.symm z)))⁻¹ := by
      symm
      apply Matrix.inv_eq_right_inv
      rw [← hL₁, ← complexRealJacobian_comp, L₁.coe_comp_coe_symm, complexRealJacobian_id]
    have hD : complexRealJacobian
        ((fderiv ℝ e₂ (φ (F (φ.symm (e₁.symm z))))).comp
          ((φ.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ).comp
            ((fderiv ℝ F (φ.symm (e₁.symm z))).comp
              ((φ.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane).comp
                (L₁.symm : ℂ →L[ℝ] ℂ))))) =
        complexRealJacobian (fderiv ℝ e₂ (φ (F (φ.symm (e₁.symm z))))) *
          euclideanJacobian (fderiv ℝ F (φ.symm (e₁.symm z))) *
          (complexRealJacobian (fderiv ℝ e₁ (e₁.symm z)))⁻¹ := by
      rw [← complexRealJacobian_chartComplexIso_conj, ← hK, ← complexRealJacobian_comp,
        ← complexRealJacobian_comp]
      rfl
    rw [hD]
    exact push_push_eq_one hP₁ hJ hP₂ hP₁A hpushx hP₂A
  choose! D hD hDdet hDpush using key
  have hfd : ∀ z ∈ W, fderiv ℝ (fun z => e₂ (φ (F (φ.symm (e₁.symm z))))) z = D z :=
    fun z hz => (hD z hz).fderiv
  apply differentiableOn_isothermal_transition hW
    (fun z hz => (hD z hz).differentiableAt.differentiableWithinAt)
  · intro z hz
    rw [hfd z hz]
    exact hDdet z hz
  · intro z hz
    rw [hfd z hz]
    exact hDpush z hz

/-- **Step B7.** A differentiable planar map pushing `A₁` to `A₂` is smooth
wherever `A₁` and `A₂` have smooth isothermal coordinates. -/
theorem contDiffOn_of_isothermal_push {U : Set ChartPlane} (hU : IsOpen U)
    {F : ChartPlane → ChartPlane} (hF : DifferentiableOn ℝ F U)
    {A₁ A₂ : ChartPlane → Mat₂}
    (hpush : ∀ y ∈ U, let J := euclideanJacobian (fderiv ℝ F y);
      0 < J.det ∧ A₂ (F y) = J.det⁻¹ • (J * A₁ y * Jᵀ))
    {e₁ e₂ : ℂ ≃ₜ ℂ} {U₁ U₂ : Set ChartPlane} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (he₁ : ContDiffOn ℝ ∞ (fun y => e₁ (chartComplexIso y)) U₁)
    (he₂ : ContDiffOn ℝ ∞ (fun y => e₂ (chartComplexIso y)) U₂)
    (he₁' : Differentiable ℝ e₁) (he₂' : Differentiable ℝ e₂)
    (h₁ : ∀ y ∈ U₁, let P := complexRealJacobian (fderiv ℝ e₁ (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * A₁ y * Pᵀ) = 1)
    (h₂ : ∀ y ∈ U₂, let P := complexRealJacobian (fderiv ℝ e₂ (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * A₂ y * Pᵀ) = 1) :
    ContDiffOn ℝ ∞ F (U ∩ U₁ ∩ F ⁻¹' U₂) := by
  obtain ⟨hW, hτ⟩ := differentiableOn_isothermal_push hU hF hpush he₁' he₂' hU₁ hU₂ h₁ h₂
  set W := {z : ℂ | chartComplexIso.symm (e₁.symm z) ∈ U ∩ U₁ ∩ F ⁻¹' U₂}
  set τ := fun z => e₂ (chartComplexIso (F (chartComplexIso.symm (e₁.symm z))))
  have hτs : ContDiffOn ℝ ∞ τ W := (DifferentiableOn.contDiffOn hτ hW).restrict_scalars ℝ
  let g : ChartPlane ≃ₜ ℂ := chartComplexIso.toHomeomorph.trans e₂
  have hg : ∀ y, g y = e₂ (chartComplexIso y) := fun _ => rfl
  have hFeq : F = fun y => g.symm (τ (e₁ (chartComplexIso y))) := by
    funext y
    simp only [τ, Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [← hg, g.symm_apply_apply]
  intro y hy
  obtain ⟨⟨hyU, hyU₁⟩, hFy⟩ := hy
  have hzW : e₁ (chartComplexIso y) ∈ W := by
    simp only [W, Set.mem_ofPred_eq, Homeomorph.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply]
    exact ⟨⟨hyU, hyU₁⟩, hFy⟩
  have hc₁ : ContDiffAt ℝ ∞ (fun y => e₁ (chartComplexIso y)) y :=
    he₁.contDiffAt (hU₁.mem_nhds hyU₁)
  have hcτ : ContDiffAt ℝ ∞ τ (e₁ (chartComplexIso y)) := hτs.contDiffAt (hW.mem_nhds hzW)
  have hτy : τ (e₁ (chartComplexIso y)) = g (F y) := by
    simp only [τ, Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply, hg]
  -- the inverse of the isothermal coordinate `g` is smooth at `g (F y)`
  have hcg : ContDiffAt ℝ ∞ (g : ChartPlane → ℂ) (F y) := he₂.contDiffAt (hU₂.mem_nhds hFy)
  obtain ⟨hP₂, -⟩ := h₂ _ hFy
  have hD₂ : LinearMap.det
      ((fderiv ℝ e₂ (chartComplexIso (F y)) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
    exact hP₂.ne'
  let L₂ : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD₂).toContinuousLinearEquiv
  have hL₂ : (L₂ : ℂ →L[ℝ] ℂ) = fderiv ℝ e₂ (chartComplexIso (F y)) := rfl
  have hgd : HasFDerivAt (g.toOpenPartialHomeomorph : ChartPlane → ℂ)
      ((chartComplexIso.toContinuousLinearEquiv.trans L₂ : ChartPlane ≃L[ℝ] ℂ) :
        ChartPlane →L[ℝ] ℂ) (g.toOpenPartialHomeomorph.symm (g (F y))) := by
    have h1 := (he₂' (chartComplexIso (F y))).hasFDerivAt
    rw [← hL₂] at h1
    have h2 := h1.comp (F y) (chartComplexIso.toContinuousLinearEquiv.hasFDerivAt (x := F y))
    have e : g.toOpenPartialHomeomorph.symm (g (F y)) = F y := g.symm_apply_apply (F y)
    rw [e]
    exact h2
  have hcgs : ContDiffAt ℝ ∞ (g.symm : ℂ → ChartPlane) (g (F y)) := by
    have := g.toOpenPartialHomeomorph.contDiffAt_symm (n := ∞) (mem_univ _) hgd
      (by simpa using hcg)
    simpa using this
  rw [← hτy] at hcgs
  rw [hFeq]
  exact (hcgs.comp y (hcτ.comp y hc₁)).contDiffWithinAt

end PLaplaceGenus

#print axioms PLaplaceGenus.differentiableOn_isothermal_push
#print axioms PLaplaceGenus.contDiffOn_of_isothermal_push
