import SurfaceDevelopingCovector
import EuclideanComplexForm
import TauCeti.Analysis.Calculus.Morse.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

open Function Set TauCeti InnerProductSpace
open scoped ContDiff Manifold Gradient InnerProduct InnerProductSpace

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "C" => euclideanTwoToComplex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

theorem fderiv_complex_developingChart
    (κ : M → E) (Q : ℂ → M) (z : ℂ)
    (hκ : MDifferentiableAt HS (𝓡 2) κ (Q z))
    (hQ : MDifferentiableAt IC HS Q z) :
    fderiv ℝ (C ∘ κ ∘ Q) z =
      euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((mfderiv HS (𝓡 2) κ (Q z)).comp (mfderiv IC HS Q z)) := by
  let c := euclideanTwoToComplex.toContinuousLinearEquiv.toContinuousLinearMap
  have hC : HasMFDerivAt (𝓡 2) IC c (κ (Q z)) c :=
    c.hasFDerivAt.hasMFDerivAt
  exact (hC.comp z (hκ.hasMFDerivAt.comp z hQ.hasMFDerivAt)).hasFDerivAt.fderiv

/-- In a smooth coordinate parametrization (Q), the developing
components of a scalar differential are given by the inverse adjoint
of the developing Jacobian applied to the ordinary gradient. -/
theorem surfaceDevelopingCovector_eq_adjoint_inverse_gradient
    (κ : M → E) {f : M → ℝ} (Q : ℂ → M) (z : ℂ)
    (hκ : MDifferentiableAt HS (𝓡 2) κ (Q z))
    (hf : MDifferentiableAt HS 𝓘(ℝ) f (Q z))
    (hQ : MDifferentiableAt IC HS Q z)
    (hκI : (mfderiv HS (𝓡 2) κ (Q z)).IsInvertible)
    (hQI : (mfderiv IC HS Q z).IsInvertible) :
    surfaceDevelopingCovector κ f (Q z) =
      (fderiv ℝ (C ∘ κ ∘ Q) z).inverse.adjoint (∇ (f ∘ Q) z) := by
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ (Q z)
  let P : ℂ →L[ℝ] E := mfderiv IC HS Q z
  let D : E →L[ℝ] ℝ := mfderiv HS 𝓘(ℝ) f (Q z)
  let B : ℂ →L[ℝ] ℂ := fderiv ℝ (C ∘ κ ∘ Q) z
  let u := f ∘ Q
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let c := euclideanTwoToComplex.toContinuousLinearEquiv
  have hB : B = c.toContinuousLinearMap.comp (L.comp P) :=
    fderiv_complex_developingChart κ Q z hκ hQ
  have hBi : B.IsInvertible := hB.symm ▸
    ((ContinuousLinearMap.isInvertible_equiv (f := c)).comp (hκI.comp hQI))
  have hmu : HasMFDerivAt IC 𝓘(ℝ) u z (D.comp P) :=
    hf.hasMFDerivAt.comp z hQ.hasMFDerivAt
  have hFu : HasFDerivAt u (D.comp P) z := hmu.hasFDerivAt
  have hDu : fderiv ℝ u z = D.comp P := hFu.fderiv
  have hBap (v : ℂ) : B v = c (L (P v)) := DFunLike.congr_fun hB v
  have hL (i : Fin 2) : P (B.inverse (c (e i))) = Function.invFun L (e i) := by
    have hI : L.IsInvertible := hκI
    apply hI.injective
    refine (c.injective ?_).trans (Function.rightInverse_invFun hI.surjective (e i)).symm
    rw [← hBap]
    exact hBi.self_apply_inverse _
  have hgrad (v : ℂ) : ⟪∇ u z,v⟫_ℝ = D (P v) := by
    have h := DFunLike.congr_fun (toDual_gradient (f := u) (x := z)) v
    rw [hDu] at h
    exact h
  have hA (i : Fin 2) : ⟪B.inverse.adjoint (∇ u z),c (e i)⟫_ℝ =
      D (Function.invFun L (e i)) := by
    rw [ContinuousLinearMap.adjoint_inner_left, hgrad, hL]
  have hc0 : c (e 0) = 1 := euclideanTwoToComplex_basis_zero
  have hc1 : c (e 1) = Complex.I := euclideanTwoToComplex_basis_one
  have hR := hA 0
  have hI := hA 1
  rw [hc0, Complex.inner] at hR
  rw [hc1, Complex.inner] at hI
  apply Complex.ext
  · simpa [surfaceDevelopingCovector, D, L, e] using hR.symm
  · simpa [surfaceDevelopingCovector, D, L, e, Complex.mul_re] using hI.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDevelopingCovector_eq_adjoint_inverse_gradient
