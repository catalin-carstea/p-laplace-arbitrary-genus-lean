import WolffSmoothZeroExtension
import SurfaceDevelopingTestSpace

noncomputable section

open Set Function TopologicalSpace
open scoped ContDiff Manifold Distributions Topology

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M]

/-- A compact smooth test supported in an inverse sheet gives a planar test
by zero extension through the image of its compact support. -/
theorem exists_developingBranch_compactTest
    (e : OpenPartialHomeomorph M E) (g : M → ℝ)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ e.source)
    (hsmooth : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target)
    (Ω : Opens E) (hΩ : (Ω : Set E) = e.target) :
    ∃ f : 𝓓(Ω, ℝ), EqOn f (g ∘ e.symm) e.target := by
  let K := e '' tsupport g
  have hK : IsCompact K := hgc.image_of_continuousOn (e.continuousOn.mono hgs)
  have hKt : K ⊆ e.target := by
    rintro x ⟨y, hy, rfl⟩
    exact e.map_source (hgs hy)
  have hzero : ∀ x ∈ e.target, x ∉ K → (g ∘ e.symm) x = 0 := by
    intro x hx hn
    by_contra h
    exact hn ⟨e.symm x, subset_tsupport g h, e.right_inv hx⟩
  obtain ⟨hsm, hs⟩ := contDiff_indicator_of_closed_support e.open_target hK.isClosed hKt hsmooth hzero
  refine ⟨⟨e.target.indicator (g ∘ e.symm), hsm, hK.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (hΩ ▸ hKt)⟩, ?_⟩
  intro x hx
  exact indicator_of_mem hx _

variable [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The physical derivative of a localized test is the developed chart
derivative evaluated on the forward image of the tangent vector. -/
theorem developingBranch_compactTest_mfderiv
    (e : OpenPartialHomeomorph M E) (κ : M → E) (he : EqOn e κ e.source)
    {g : M → ℝ} {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hread : EqOn f (g ∘ e.symm) e.target)
    {x : M} (hx : x ∈ e.source) (hκ : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) κ x) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g x =
      (fderiv ℝ f (κ x)).comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x) := by
  have hEq : g =ᶠ[nhds x] f ∘ κ := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simpa only [comp_apply, ← he hy, e.left_inv hy] using (hread (e.map_source hy)).symm
  rw [hEq.mfderiv_eq]
  rw [mfderiv_comp x ((hf.differentiable (by simp)).differentiableAt.mdifferentiableAt) hκ,
    mfderiv_eq_fderiv]
  rfl

#print axioms exists_developingBranch_compactTest
#print axioms developingBranch_compactTest_mfderiv
end PLaplaceGenus.Wolff
