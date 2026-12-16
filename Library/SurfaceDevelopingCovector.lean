import SurfaceExtensionTangent
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section

set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

open Bundle Function Set TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

omit [IsManifold HS ∞ M] in
private theorem isInvertible_developingDeriv
    (κ : M → E) (x : M) (hκ : Injective (mfderiv HS (𝓡 2) κ x)) :
    (mfderiv HS (𝓡 2) κ x).IsInvertible := by
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hκ, LinearMap.injective_iff_surjective.mp hκ⟩).toContinuousLinearEquiv
  exact ⟨A, ContinuousLinearMap.ext fun _ => rfl⟩

omit [IsManifold HS ∞ M] in
private theorem dualVector_eq_mpullback
    (κ : M → E) (hκ : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    (k : Fin 2) (x : M) :
    (Function.invFun (mfderiv HS (𝓡 2) κ x) (EuclideanSpace.basisFun (Fin 2) ℝ k)) =
      VectorField.mpullback HS (𝓡 2) κ (fun _ => EuclideanSpace.basisFun (Fin 2) ℝ k) x := by
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
  let e := EuclideanSpace.basisFun (Fin 2) ℝ k
  have hL : L.IsInvertible := isInvertible_developingDeriv κ x (hκ x)
  change Function.invFun L e = L.inverse e
  apply hL.injective
  exact (Function.rightInverse_invFun hL.surjective e).trans (hL.self_apply_inverse e).symm

/-- The global developing coframe reads an actual smooth covector up to the
boundary. Each component is the derivative on a pulled-back constant vector. -/
theorem contMDiff_surfaceDevelopingDualDerivative
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ) ∞ f) (k : Fin 2) :
    ContMDiff HS 𝓘(ℝ) ∞ (fun x => mfderiv HS 𝓘(ℝ) f x
      (Function.invFun (mfderiv HS (𝓡 2) κ x) (EuclideanSpace.basisFun (Fin 2) ℝ k))) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ k
  let V (x : E) : TangentSpace (𝓡 2) x := e
  have hV : ContMDiff (𝓡 2) ((𝓡 2).tangent) ∞ (T% V) :=
    (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (V := V)).mpr contDiff_const
  have hPull := hV.mpullback_vectorField (m := ∞) hκ
    (fun x => isInvertible_developingDeriv κ x (hImm x)) (by simp)
  have hT := (hf.contMDiff_tangentMap (m := ∞) (by simp)).comp hPull
  have hOut := (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp hT
  convert hOut using 1
  funext x
  exact congrArg (mfderiv HS 𝓘(ℝ) f x) (dualVector_eq_mpullback κ hImm k x)

omit [IsManifold HS ∞ M] in
theorem surfaceDevelopingDualDerivatives_eq_zero_iff
    (κ : M → E) (hκ : ∀ x, Injective (mfderiv HS (𝓡 2) κ x)) (f : M → ℝ) (x : M) :
    (∀ k, mfderiv HS 𝓘(ℝ) f x
      (Function.invFun (mfderiv HS (𝓡 2) κ x) (EuclideanSpace.basisFun (Fin 2) ℝ k)) = 0) ↔ mfderiv HS 𝓘(ℝ) f x = 0 := by
  let D := mfderiv HS 𝓘(ℝ) f x
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
  let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let A := ((LinearEquiv.ofBijective L.toLinearMap
    ⟨hκ x, LinearMap.injective_iff_surjective.mp (hκ x)⟩).toContinuousLinearEquiv).symm
  refine ⟨fun h => ?_, fun h k => by simp [h]⟩
  have hA (k : Fin 2) : A (e k) = Function.invFun L (e k) := by
    have hi : Injective L := hκ x
    apply hi
    exact (A.symm_apply_apply (e k)).trans
      (Function.rightInverse_invFun (LinearMap.injective_iff_surjective.mp hi) (e k)).symm
  have hz : (D.comp A.toContinuousLinearMap).toLinearMap = 0 :=
    e.ext fun k => by
      change D (A (e k)) = 0
      rw [hA k]
      exact h k
  ext v
  obtain ⟨y,rfl⟩ := A.surjective v
  exact DFunLike.congr_fun hz y

/-- The two readings of the same scalar covector in the dual of
the developing coframe, encoded in the standard complex plane. -/
def surfaceDevelopingCovector (κ : M → E) (f : M → ℝ) (x : M) : ℂ :=
  let D : E →L[ℝ] ℝ := mfderiv HS 𝓘(ℝ) f x
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  (D (Function.invFun L (e 0)) : ℂ) + Complex.I * (D (Function.invFun L (e 1)) : ℂ)

theorem contMDiff_surfaceDevelopingCovector
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ) ∞ f) :
    ContMDiff HS 𝓘(ℝ, ℂ) ∞ (surfaceDevelopingCovector κ f) := by
  have hd (i : Fin 2) := contMDiff_surfaceDevelopingDualDerivative κ hκ hImm hf i
  have hI : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * (t : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact (Complex.ofRealCLM.contDiff.contMDiff.comp (hd 0)).add (hI.contMDiff.comp (hd 1))

omit [IsManifold HS ∞ M] in
theorem surfaceDevelopingCovector_eq_zero_iff
    (κ : M → E) (hκ : ∀ x, Injective (mfderiv HS (𝓡 2) κ x)) (f : M → ℝ) (x : M) :
    surfaceDevelopingCovector κ f x = 0 ↔ mfderiv HS 𝓘(ℝ) f x = 0 := by
  rw [← surfaceDevelopingDualDerivatives_eq_zero_iff κ hκ]
  let D : E →L[ℝ] ℝ := mfderiv HS 𝓘(ℝ) f x
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let b (k : Fin 2) : ℝ := D (Function.invFun L (e k))
  change ((b 0 : ℂ) + Complex.I * (b 1 : ℂ) = 0) ↔ ∀ k, b k = 0
  constructor
  · intro h k
    fin_cases k
    · simpa using congrArg Complex.re h
    · simpa using congrArg Complex.im h
  · intro h
    simp [h]

end PLaplaceGenus

#print axioms PLaplaceGenus.contMDiff_surfaceDevelopingCovector
#print axioms PLaplaceGenus.surfaceDevelopingCovector_eq_zero_iff
