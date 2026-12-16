import WolffLocalDevelopingArea
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section

open Set Function TopologicalSpace Filter
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

/-- The transition from a true inverse sheet to a fixed reference
chart is smooth at every point where both charts are defined. -/
theorem contDiffOn_referenceCoordinates_comp_inverseSheet
    (C : RelativelyCompactSurfaceChart M) (hC : C.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source) :
    let T := (referenceInteriorBranch C hC).symm.trans e
    ContDiffOn ℝ ∞ T.symm T.target := by
  let B := referenceInteriorBranch C hC
  let T := B.symm.trans e
  change ContDiffOn ℝ ∞ T.symm T.target
  intro y hy
  let q := T.symm y
  have hqT : q ∈ T.source := T.map_target hy
  have hq : q ∈ C.domain := hqT.1
  let F := κ ∘ C.coordinates.symm
  have hFA : ContDiffAt ℝ ∞ F q := by
    have hF : ContDiffOn ℝ ∞ F C.coordinateClosure :=
      DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff
        (fun _ : Unit => C) (fun _ => hC) hκ ()
    exact ((hF.mono (C.domain_subset_coordinateClosure hC)) q hq).contDiffAt
      (C.domain.isOpen.mem_nhds hq)
  have hdet : (fderiv ℝ F q).det ≠ 0 := by
    have h := surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv
      κ hκ hImm C hC (C.domain_subset_coordinateClosure hC hq)
    rw [surfaceDevelopingJacobian_eq_fderiv κ hκ C hC hq, euclideanJacobian,
      LinearMap.det_toMatrix] at h
    exact h
  let L : E ≃L[ℝ] E := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hdet)).toContinuousLinearEquiv
  have hEq : (L : E →L[ℝ] E) = fderiv ℝ F q := by
    apply ContinuousLinearMap.ext
    intro z
    exact LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr hdet) z
  have hTF : (T : E → E) =ᶠ[nhds q] F := by
    filter_upwards [T.open_source.mem_nhds hqT] with z hz
    have hz' : z ∈ B.target ∩ B.symm ⁻¹' e.source := hz
    exact he hz'.2
  have hTA : ContDiffAt ℝ ∞ T q := hFA.congr_of_eventuallyEq hTF
  have hTD : HasFDerivAt T (L : E →L[ℝ] E) q := by
    rw [hEq]
    exact (hFA.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq hTF
  exact (T.contDiffAt_symm hy hTD hTA).contDiffWithinAt

/-- An open inverse sheet of an immersive developing map pulls ambient
smooth maps to normed vector spaces back to smooth planar maps. -/
theorem contDiffOn_developingBranch_vector_read
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) κ x))
    (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (heInt : e.source ⊆ (𝓡∂ 2).interior M)
    (g : M → V) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) :
    ContDiffOn ℝ ∞ (g ∘ e.symm) e.target := by
  intro y hy
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hCov (mem_univ x))
  let C := c j
  let B := referenceInteriorBranch C (hc j)
  let q := B x
  have hxB : x ∈ B.source := ⟨hj, heInt hx⟩
  have hq : q ∈ C.domain := B.map_source hxB
  let T := B.symm.trans e
  have hyT : y ∈ T.target := by
    change y ∈ e.target ∩ e.symm ⁻¹' B.source
    exact ⟨hy, hxB⟩
  have hTq : T.symm y = q := rfl
  have hInv : ContDiffAt ℝ ∞ T.symm y :=
    ((contDiffOn_referenceCoordinates_comp_inverseSheet C (hc j) κ hκ hImm e he) y hyT).contDiffAt
      (T.open_target.mem_nhds hyT)
  have hGA : ContDiffAt ℝ ∞ (g ∘ C.coordinates.symm) q := by
    have hG : ContDiffOn ℝ ∞ (g ∘ C.coordinates.symm) C.coordinateClosure :=
      DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff
        (fun _ : Unit => C) (fun _ => hc j) hg ()
    exact ((hG.mono (C.domain_subset_coordinateClosure (hc j))) q hq).contDiffAt
      (C.domain.isOpen.mem_nhds hq)
  have hComp := (hTq ▸ hGA).comp y hInv
  apply (hComp.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [T.open_target.mem_nhds hyT] with z hz
  have hz' : z ∈ e.target ∩ e.symm ⁻¹' B.source := hz
  change g (e.symm z) = g (B.symm (B (e.symm z)))
  rw [B.left_inv hz'.2]

/-- Scalar specialization of smooth reading across an inverse sheet. -/
theorem contDiffOn_developingBranch_read
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv I 𝓘(ℝ, E) κ x))
    (e : OpenPartialHomeomorph M E)
    (he : EqOn e κ e.source) (heInt : e.source ⊆ (𝓡∂ 2).interior M)
    (g : M → ℝ) (hg : ContMDiff I 𝓘(ℝ, ℝ) ∞ g) :
    ContDiffOn ℝ ∞ (g ∘ e.symm) e.target :=
  contDiffOn_developingBranch_vector_read c hc hCov κ hκ hImm e he heInt g hg

#print axioms contDiffOn_referenceCoordinates_comp_inverseSheet
#print axioms contDiffOn_developingBranch_read
end PLaplaceGenus.Wolff
