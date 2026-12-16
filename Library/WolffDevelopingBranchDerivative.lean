import WolffDevelopingBranchSmooth
import SurfaceDevelopingDualFields
import WolffChartFrameOps
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

noncomputable section

open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology BigOperators

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IE" => 𝓘(ℝ, E)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

/-- The ordinary derivative on an inverse sheet is exactly the intrinsic
dual derivative along the corresponding global developing coframe. -/
theorem fderiv_developingBranch_eq_mfderiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (heInt : e.source ⊆ (𝓡∂ 2).interior M)
    (g : M → V) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g)
    {y : E} (hy : y ∈ e.target) (k : Fin 2) :
    fderiv ℝ (g ∘ e.symm) y (chartAxis k) =
      mfderiv I 𝓘(ℝ, V) g (e.symm y) (surfaceDevelopingDualVector κ k (e.symm y)) := by
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  have hxy : κ x = y := (he hx).symm.trans (e.right_inv hy)
  have hRead : (g ∘ e.symm) ∘ κ =ᶠ[𝓝 x] g := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    change g (e.symm (κ z)) = g z
    rw [← he hz, e.left_inv hz]
  have hs := contDiffOn_developingBranch_vector_read c hc hCov κ hκ hImm e he heInt g hg
  have hDiff : DifferentiableAt ℝ (g ∘ e.symm) y :=
    (hs.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hh : MDifferentiableAt IE 𝓘(ℝ, V) (g ∘ e.symm) (κ x) :=
    (hxy.symm ▸ hDiff).mdifferentiableAt
  have hG : mfderiv I 𝓘(ℝ, V) ((g ∘ e.symm) ∘ κ) x = mfderiv I 𝓘(ℝ, V) g x :=
    hRead.mfderiv_eq
  rw [mfderiv_comp x hh (hκ.mdifferentiableAt (by simp))] at hG
  let v := surfaceDevelopingDualVector κ k x
  have hApply := congrArg (fun L : TangentSpace I x →L[ℝ] V => L v) hG
  change (mfderiv IE 𝓘(ℝ, V) (g ∘ e.symm) (κ x) : E →L[ℝ] V)
      (mfderiv I IE κ x v) = (mfderiv I 𝓘(ℝ, V) g x : TangentSpace I x →L[ℝ] V) v at hApply
  have hv : mfderiv I IE κ x v = EuclideanSpace.basisFun (Fin 2) ℝ k :=
    mfderiv_surfaceDevelopingDualVector κ hImm k x
  rw [hv,mfderiv_eq_fderiv,hxy] at hApply
  exact hApply

/-- The ordinary derivative on an inverse sheet is exactly the intrinsic
dual derivative along the corresponding global developing coframe. -/
theorem fderiv_developingBranch_eq_dualDerivative
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (heInt : e.source ⊆ (𝓡∂ 2).interior M)
    (g : M → ℝ) (hg : ContMDiff I IR ∞ g)
    {y : E} (hy : y ∈ e.target) (k : Fin 2) :
    fderiv ℝ (g ∘ e.symm) y (chartAxis k) =
      surfaceDevelopingDualDerivative κ k g (e.symm y) := by
  exact fderiv_developingBranch_eq_mfderiv c hc hCov κ hκ hImm e he heInt g hg hy k

/-- The actual ordinary divergence on each inverse sheet reads one
intrinsic scalar built from the common flux components. -/
theorem coordinateDivergence_developingBranch_eq_dualSum
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (heInt : e.source ⊆ (𝓡∂ 2).interior M)
    (F : M → E) (hF : ∀ i, ContMDiff I IR ∞ (fun x => F x i))
    {y : E} (hy : y ∈ e.target) :
    coordinateDivergence (F ∘ e.symm) y =
      ∑ i, surfaceDevelopingDualDerivative κ i (fun x => F x i) (e.symm y) := by
  rw [coordinateDivergence_eq_sum]
  exact Finset.sum_congr rfl (fun i _ =>
    fderiv_developingBranch_eq_dualDerivative c hc hCov κ hκ hImm e he heInt
      (fun x => F x i) (hF i) hy i)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.fderiv_developingBranch_eq_dualDerivative
#print axioms PLaplaceGenus.Wolff.coordinateDivergence_developingBranch_eq_dualSum

#print axioms PLaplaceGenus.Wolff.fderiv_developingBranch_eq_mfderiv
