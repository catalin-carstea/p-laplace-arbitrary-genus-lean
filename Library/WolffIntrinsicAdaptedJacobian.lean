import WolffDevelopingBranchDerivative
import Proof.WolffProfilePrincipalDifference
import Mathlib.Analysis.Calculus.FDeriv.WithLp

noncomputable section

open Filter Function Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ, E)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The adapted derivative on the original developing frame, independent
of a choice of local inverse sheet. -/
def intrinsicAdaptedJacobian (κ Φ : M → E) (x : M) : Mat₂ :=
  fun i j => surfaceDevelopingDualDerivative κ j (fun y => Φ y i) x

/-- For any inverse sheet of the original developing map, the intrinsic
matrix is the ordinary derivative of the local adapted map. -/
theorem intrinsicAdaptedJacobian_eq_localSheet
    {ι : Type*} [T2Space M] [IsManifold I ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ Φ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (hΦ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => Φ x i))
    (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (heInt : e.source ⊆ (𝓡∂ 2).interior M)
    (F : E → E) (hLocal : EqOn (Φ ∘ e.symm) F e.target)
    {y : E} (hy : y ∈ e.target) :
    intrinsicAdaptedJacobian κ Φ (e.symm y) = euclideanJacobian (fderiv ℝ F y) := by
  have hEq : Φ ∘ e.symm =ᶠ[𝓝 y] F := hLocal.eventuallyEq_of_mem (e.open_target.mem_nhds hy)
  have hF (i : Fin 2) : DifferentiableAt ℝ (fun z => Φ (e.symm z) i) y :=
    ((contDiffOn_developingBranch_read c hc hCov κ hκ hImm e he heInt
      (fun z => Φ z i) (hΦ i)).contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hDiff : DifferentiableAt ℝ (Φ ∘ e.symm) y :=
    (differentiableAt_piLp 2).2 hF
  have hD (i : Fin 2) :
      fderiv ℝ (fun z => Φ (e.symm z) i) y =
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (Φ ∘ e.symm) y) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hDiff.hasFDerivAt).fderiv
  funext i j
  change surfaceDevelopingDualDerivative κ j (fun z => Φ z i) (e.symm y) =
    euclideanJacobian (fderiv ℝ F y) i j
  have h := hD i
  rw [hEq.fderiv_eq] at h
  calc
    _ = fderiv ℝ (fun z => Φ (e.symm z) i) y (chartAxis j) :=
      (fderiv_developingBranch_eq_dualDerivative
        c hc hCov κ hκ hImm e he heInt (fun z => Φ z i) (hΦ i) hy j).symm
    _ = (EuclideanSpace.proj (𝕜 := ℝ) i) (fderiv ℝ F y (chartAxis j)) :=
      DFunLike.congr_fun h (chartAxis j)
    _ = _ := by
      change (fderiv ℝ F y (EuclideanSpace.basisFun (Fin 2) ℝ j)) i = _
      rw [EuclideanSpace.basisFun_apply]
      exact (euclideanJacobian_apply_axis (fderiv ℝ F y) i j).symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.intrinsicAdaptedJacobian_eq_localSheet
