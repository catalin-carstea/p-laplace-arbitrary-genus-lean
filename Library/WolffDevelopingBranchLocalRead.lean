import WolffDevelopingBranchSmooth
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Analysis.Calculus.Gradient

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

private theorem exists_smooth_germ_of_contMDiffOn {U : Opens M} {u : M → ℝ}
    (hu : ContMDiffOn HS IR ∞ u U) {x : M} (hx : x ∈ U) :
    ∃ v : M → ℝ, ContMDiff HS IR ∞ v ∧ v =ᶠ[𝓝 x] u := by
  obtain ⟨χ,hχ,hχ₁,_,hχU,_⟩ :=
    (isCompact_singleton (x := x)).exists_contMDiff_one_nhds_tsupport_subset HS
      U.isOpen (singleton_subset_iff.mpr hx)
  let v (y : M) := χ y * u y
  refine ⟨v,?_,?_⟩
  · intro y
    by_cases hy : y ∈ U
    · exact hχ.contMDiffAt.mul ((hu y hy).contMDiffAt (U.isOpen.mem_nhds hy))
    · have hZero : v =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds (fun h => hy (hχU h))] with z hz
        exact (congrArg (fun a : ℝ => a * u z) (image_eq_zero_of_notMem_tsupport hz)).trans (zero_mul _)
      exact contMDiffAt_const.congr_of_eventuallyEq hZero
  · have hχx : ∀ᶠ y in 𝓝 x, χ y = 1 := by simpa only [nhdsSet_singleton] using hχ₁
    filter_upwards [hχx] with y hy
    exact (congrArg (fun a : ℝ => a * u y) hy).trans (one_mul _)

/-- The same potential is smooth and noncritical in the developed chart
on the image of its regular locus. -/
theorem developingBranch_localSmooth_noncritical
    (c : ι → RelativelyCompactSurfaceChart M) (hc : ∀ j, (c j).chart ∈ atlas H M)
    (hCover : (univ : Set M) ⊆ ⋃ j, (c j).source)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ) (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source) (hIn : e.source ⊆ (HS).interior M)
    (U : Opens M) (u : M → ℝ) (hu : ContMDiffOn HS IR ∞ u U)
    (hNZ : ∀ x ∈ U, mfderiv HS IR u x ≠ 0) :
    let V := e.target ∩ e.symm ⁻¹' (U : Set M)
    IsOpen V ∧ ContDiffOn ℝ ∞ (u ∘ e.symm) V ∧
      ∀ y ∈ V, gradient (u ∘ e.symm) y ≠ 0 := by
  intro V
  have hV : IsOpen V := e.isOpen_inter_preimage_symm U.isOpen
  have hSmooth : ContDiffOn ℝ ∞ (u ∘ e.symm) V := by
    intro y hy
    obtain ⟨v,hv,hvu⟩ := exists_smooth_germ_of_contMDiffOn hu hy.2
    have hEq : v ∘ e.symm =ᶠ[𝓝 y] u ∘ e.symm :=
      (e.continuousOn_invFun.continuousAt (e.open_target.mem_nhds hy.1)).tendsto.eventually hvu
    have hDiff := (contDiffOn_developingBranch_read c hc hCover κ hκ hImm e he hIn v hv
      y hy.1).contDiffAt (e.open_target.mem_nhds hy.1)
    exact (hDiff.congr_of_eventuallyEq hEq.symm).contDiffWithinAt
  refine ⟨hV,hSmooth,?_⟩
  intro y hy hzero
  let x := e.symm y
  have hx : x ∈ e.source := e.map_target hy.1
  have hκx : κ x = y := (he hx).symm.trans (e.right_inv hy.1)
  have hNear : (u ∘ e.symm) ∘ κ =ᶠ[𝓝 x] u := by
    filter_upwards [e.open_source.mem_nhds hx] with z hz
    change u (e.symm (κ z)) = u z
    rw [← he hz,e.left_inv hz]
  have hv : DifferentiableAt ℝ (u ∘ e.symm) (κ x) := by
    rw [hκx]
    exact ((hSmooth y hy).contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hChain := mfderiv_comp x hv.mdifferentiableAt (hκ.mdifferentiableAt (by simp))
  rw [hNear.mfderiv_eq,mfderiv_eq_fderiv,hκx,← toDual_gradient,hzero,map_zero,ContinuousLinearMap.zero_comp] at hChain
  exact hNZ x hy.2 hChain

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.developingBranch_localSmooth_noncritical
