import GNComplexAtlasStructure

/-!
# Gunning–Narasimhan E1: positive isothermal charts in the plane-valued form

The Cauchy–Riemann charts of `GNComplexAtlasChart`, composed with the identification
`ℂ ≃ EuclideanSpace ℝ (Fin 2)`, in the form of the endpoint proposal: a smooth chart
`φ : X → ℝ²` near every point, injective with open image and injective derivative, with

  `dφ (J v) = R (dφ v)`,  `R (a, b) = (-b, a)`        (Cauchy–Riemann for `J`).

Together with `0 < A(v, J v)` for the orienting area form this is a positive
isothermal chart (`dφ` maps the oriented frame `(v, J v)` to `(w, R w)`).

We also record how holomorphic functions on `CRSurface A` read on `X`.
-/

open Set Function Metric Topology Bundle Filter
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace PLaplaceGenus.ComplexAtlas

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  {J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
    (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)}

theorem cplx_symm_apply_zero (z : ℂ) : cplx.symm z 0 = z.re := by
  simp [cplx, chartComplexIso, Complex.orthonormalBasisOneI_repr_apply]

theorem cplx_symm_apply_one (z : ℂ) : cplx.symm z 1 = z.im := by
  simp [cplx, chartComplexIso, Complex.orthonormalBasisOneI_repr_apply]

/-- The manifold derivative of a plane-valued map, read as a plane endomorphism. -/
def planeDeriv (f : X → EM) (q : X) : EM →L[ℝ] EM := mfderiv I₂ I₂ f q

namespace IsCRChart

variable {e : OpenPartialHomeomorph X ℂ}

theorem injective_crDeriv (he : IsCRChart J e) {x : X} (hx : x ∈ e.source) :
    Injective (crDeriv e x) := by
  have h := he.mfderiv_symm_crDeriv (e.map_source hx)
  rw [e.left_inv hx] at h
  intro a b hab
  rw [← h a, ← h b, hab]

/-- The plane-valued reading of a Cauchy–Riemann chart. -/
def planeChart (e : OpenPartialHomeomorph X ℂ) (x : X) : EM := cplx.symm (e x)

theorem mfderiv_planeChart (he : IsCRChart J e) {x : X} (hx : x ∈ e.source) (v : EM) :
    planeDeriv (planeChart e) x v = cplx.symm (crDeriv e x v) := by
  have hL : MDifferentiableAt 𝓘(ℝ, ℂ) I₂ (fun z : ℂ => cplx.symm z) (e x) :=
    (cplx.symm.toContinuousLinearEquiv.differentiableAt).mdifferentiableAt
  have hcomp := mfderiv_comp (I := I₂) (I' := 𝓘(ℝ, ℂ)) (I'' := I₂) x
    (g := fun z : ℂ => cplx.symm z) (f := e) hL (he.mdifferentiableAt hx)
  have h1 : mfderiv I₂ I₂ (planeChart e) x =
      mfderiv I₂ I₂ ((fun z : ℂ => cplx.symm z) ∘ e) x := rfl
  unfold planeDeriv
  rw [h1, hcomp, mfderiv_eq_fderiv]
  have h2 : fderiv ℝ (fun z : ℂ => cplx.symm z) (e x) =
      (cplx.symm.toContinuousLinearEquiv : ℂ →L[ℝ] EM) :=
    cplx.symm.toContinuousLinearEquiv.fderiv
  rw [h2]
  rfl

/-- **Positive isothermal chart, plane-valued form.** -/
theorem planeChart_spec (he : IsCRChart J e) :
    InjOn (planeChart e) e.source ∧ IsOpen (planeChart e '' e.source) ∧
      ContMDiffOn I₂ I₂ ∞ (planeChart e) e.source ∧
      (∀ q ∈ e.source, Injective (mfderiv I₂ I₂ (planeChart e) q)) ∧
      ∀ q ∈ e.source, ∀ v : EM,
        planeDeriv (planeChart e) q (J q v) 0 = -(planeDeriv (planeChart e) q v 1) ∧
          planeDeriv (planeChart e) q (J q v) 1 = planeDeriv (planeChart e) q v 0 := by
  refine ⟨fun x hx y hy hxy => e.injOn hx hy (cplx.symm.injective hxy), ?_, ?_, ?_, ?_⟩
  · have : planeChart e '' e.source = cplx.symm '' e.target := by
      rw [← e.image_source_eq_target, image_image]; rfl
    rw [this]
    exact cplx.symm.toHomeomorph.isOpenMap _ e.open_target
  · have hL : ContMDiff 𝓘(ℝ, ℂ) I₂ ∞ (fun z : ℂ => cplx.symm z) :=
      cplx.symm.toContinuousLinearEquiv.contDiff.contMDiff
    exact hL.comp_contMDiffOn he.contMDiffOn
  · intro q hq a b hab
    have ha := he.mfderiv_planeChart hq a
    have hb := he.mfderiv_planeChart hq b
    have : cplx.symm (crDeriv e q a) = cplx.symm (crDeriv e q b) := by
      rw [← ha, ← hb]; exact hab
    exact he.injective_crDeriv hq (cplx.symm.injective this)
  · intro q hq v
    have e1 := he.mfderiv_planeChart hq (J q v)
    have e2 := he.mfderiv_planeChart hq v
    have hcr : crDeriv e q (J q v) = Complex.I * crDeriv e q v := he.cr q hq v
    rw [e1, e2, hcr, cplx_symm_apply_zero, cplx_symm_apply_one, cplx_symm_apply_zero,
      cplx_symm_apply_one]
    simp

end IsCRChart

/-- **E1, local form (endpoint shape).** Every point of a smooth almost complex surface
has a smooth plane-valued chart, injective with open image and injective derivative,
satisfying the Cauchy–Riemann equations for `J`. -/
theorem exists_isothermalChart (hJ : ∀ x v, J x (J x v) = -v) (q₀ : X) :
    ∃ (U : Set X) (φ : X → EM), IsOpen U ∧ q₀ ∈ U ∧ InjOn φ U ∧ IsOpen (φ '' U) ∧
      ContMDiffOn I₂ I₂ ∞ φ U ∧ (∀ q ∈ U, Injective (mfderiv I₂ I₂ φ q)) ∧
      ∀ q ∈ U, ∀ v : EM,
        planeDeriv φ q (J q v) 0 = -(planeDeriv φ q v 1) ∧
          planeDeriv φ q (J q v) 1 = planeDeriv φ q v 0 := by
  obtain ⟨e, he0, he⟩ := exists_crChart J hJ q₀
  obtain ⟨h1, h2, h3, h4, h5⟩ := he.planeChart_spec
  exact ⟨e.source, IsCRChart.planeChart e, e.open_source, he0, h1, h2, h3, h4, h5⟩

end PLaplaceGenus.ComplexAtlas

#print axioms PLaplaceGenus.ComplexAtlas.exists_isothermalChart
