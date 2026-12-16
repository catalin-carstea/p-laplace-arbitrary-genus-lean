import SurfaceDevelopingTestSpace
import Mathlib.Geometry.Manifold.MFDeriv.Basic

noncomputable section

open Set Function Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "I" => 𝓡∂ 2

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

/-- Compact smooth tests on the interior of a smaller surface extend by
zero through its open embedding into the larger solving surface. -/
theorem exists_compactSmoothTest_extend_openSurface
    (e : OpenPartialHomeomorph M N) (hInv : ContMDiffOn I I ∞ e.symm e.target)
    {D : Set N} (hD : e.target ⊆ D)
    (φ : SurfaceCompactSmoothTests e.source) :
    ∃ ψ : SurfaceCompactSmoothTests D, tsupport ψ.val ⊆ e.target ∧
      EqOn ψ.val (φ.val ∘ e.symm) e.target := by
  classical
  let K := e '' tsupport φ.val
  let f := e.target.indicator (φ.val ∘ e.symm)
  have hK : IsCompact K := φ.property.2.1.image_of_continuousOn (e.continuousOn.mono φ.property.2.2)
  have hKt : K ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (φ.property.2.2 hx)
  have hZero (x : N) (hx : x ∉ K) : f x = 0 := by
    by_cases ht : x ∈ e.target
    · rw [show f x = φ.val (e.symm x) from indicator_of_mem ht _]
      by_contra hc
      exact hx ⟨e.symm x, subset_tsupport _ hc, e.right_inv ht⟩
    · exact indicator_of_notMem ht _
  have hSupp : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (hZero x h)
  have hSmooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ f := by
    intro x
    by_cases hx : x ∈ e.target
    · have hn : e.target ∈ 𝓝 x := e.open_target.mem_nhds hx
      have hBase : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ.val (univ : Set M) := φ.property.1.contMDiffOn
      have hC := (hBase.comp hInv (mapsTo_univ _ _)).contMDiffAt hn
      apply hC.congr_of_eventuallyEq
      filter_upwards [hn] with y hy
      exact indicator_of_mem hy _
    · have hOff : ∀ᶠ y in 𝓝 x, y ∈ Kᶜ :=
        hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from fun h => hx (hKt h))
      exact contMDiffAt_const.congr_of_eventuallyEq (hOff.mono hZero)
  exact ⟨⟨f, hSmooth, hK.of_isClosed_subset isClosed_closure hSupp, hSupp.trans (hKt.trans hD)⟩,
    hSupp.trans hKt, fun _ hx => indicator_of_mem hx _⟩

#print axioms exists_compactSmoothTest_extend_openSurface
end PLaplaceGenus.Wolff
