import SurfaceDevelopingDualFields
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section

open Function Set TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "IS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {S N H Q P : Type*}
  [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [TopologicalSpace H]
  {I : ModelWithCorners ℝ Q H} [TopologicalSpace N] [ChartedSpace H N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Pushing the interior slow vector forward gives the actual dual
developing vector on the compact carrier. -/
theorem mfderiv_lift_apply_eq_developingDualVector
    (κ : S → E) (hκ : ContMDiff IS IE ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IS IE κ y))
    (j : N → S) (hj : ContMDiff I IS ∞ j)
    (x : N) (k : Fin 2) (v : TangentSpace I x)
    (hv : mfderiv I IE (κ ∘ j) x v = EuclideanSpace.basisFun (Fin 2) ℝ k) :
    mfderiv I IS j x v = surfaceDevelopingDualVector κ k (j x) := by
  apply hImm (j x)
  rw [mfderiv_surfaceDevelopingDualVector κ hImm]
  rw [mfderiv_comp x (hκ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))] at hv
  exact hv

/-- The embedding and the logarithmic conductivity use the same
intrinsic derivative read on the carrier and on its interior lift. -/
theorem mfderiv_developingDualVector_eq_mvfderiv_lift
    (κ : S → E) (hκ : ContMDiff IS IE ∞ κ)
    (hImm : ∀ y, Injective (mfderiv IS IE κ y))
    (j : N → S) (hj : ContMDiff I IS ∞ j)
    (a : S → P) (ha : ContMDiff IS 𝓘(ℝ, P) ∞ a)
    (b : N → P) (hb : b = a ∘ j)
    (x : N) (k : Fin 2) (v : TangentSpace I x)
    (hv : mfderiv I IE (κ ∘ j) x v = EuclideanSpace.basisFun (Fin 2) ℝ k) :
    mfderiv IS 𝓘(ℝ, P) a (j x) (surfaceDevelopingDualVector κ k (j x)) =
      mvfderiv I b x v := by
  rw [hb]
  change _ = mfderiv I 𝓘(ℝ, P) (a ∘ j) x v
  rw [mfderiv_comp x (ha.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
  change _ = mfderiv IS 𝓘(ℝ, P) a (j x) (mfderiv I IS j x v)
  rw [mfderiv_lift_apply_eq_developingDualVector κ hκ hImm j hj x k v hv]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.mfderiv_developingDualVector_eq_mvfderiv_lift
