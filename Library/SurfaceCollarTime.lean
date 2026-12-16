import SurfaceInwardNormalizedField
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A unit-speed defining function is an exact readout of elapsed time
along a connected interval of an actual integral curve. The interval may
include its initial endpoint. -/
theorem surfaceCollar_definingFunction_read_time
    {f : M → ℝ} (hf : ContMDiff HS 𝓘(ℝ) ∞ f)
    {X : ∀ x : M, TangentSpace HS x} {γ : ℝ → M} {s : Set ℝ}
    (hγ : IsMIntegralCurveOn γ X s) (hs : IsPreconnected s)
    (hunit : ∀ u ∈ s, mvfderiv HS f (γ u) (X (γ u)) = 1)
    {s₀ t : ℝ} (hs₀ : s₀ ∈ s) (ht : t ∈ s) :
    f (γ t) = f (γ s₀) + (t - s₀) := by
  let g : ℝ → ℝ := fun u => f (γ u) - u
  have hd (u : ℝ) (hu : u ∈ s) : HasDerivWithinAt g 0 s u := by
    have h := TauCeti.Manifold.hasDerivWithinAt_comp_curve
      ((hf.contMDiffAt (x := γ u)).mdifferentiableAt (by simp)) (hγ u hu)
    have h' : HasDerivWithinAt (f ∘ γ) 1 s u := by rwa [hunit u hu] at h
    change HasDerivWithinAt (f ∘ γ - id) 0 s u
    simpa only [sub_self] using h'.sub ((hasDerivAt_id u).hasDerivWithinAt (s := s))
  have hconv : Convex ℝ s := Real.convex_iff_isPreconnected.2 hs
  have hConst : g t = g s₀ := by
    simpa [sub_eq_zero] using hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ ↦ 0) (C := 0) hd (fun _ _ ↦ by simp) hs₀ ht
  dsimp only [g] at hConst
  linarith

variable [CompactSpace M]

/-- A continuous defining function on a compact surface has a positive
sublevel band inside any prescribed open boundary neighborhood. -/
theorem exists_surfaceBoundary_sublevel_subset {f : M → ℝ}
    (hf : Continuous f) (hfi : ∀ x, 0 < f x ↔ x ∈ (𝓡∂ 2).interior M)
    {U : Set M} (hU : IsOpen U) (hBU : (𝓡∂ 2).boundary M ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ {x | f x < δ} ⊆ U := by
  have hpos (x : M) (hx : x ∉ U) : 0 < f x := by
    apply (hfi x).mpr
    change (𝓡∂ 2).IsInteriorPoint x
    by_contra hxi
    exact hx (hBU (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint x).mpr hxi))
  by_cases hne : (Uᶜ : Set M).Nonempty
  · obtain ⟨x, hx, hmin⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hf.continuousOn
    refine ⟨f x, hpos x hx, ?_⟩
    intro y hy
    by_contra hnot
    have hxy : f x ≤ f y := hmin (show y ∈ Uᶜ from hnot)
    exact hxy.not_gt (show f y < f x from hy)
  · exact ⟨1, zero_lt_one, fun x _ => by
      by_contra hnot
      exact hne ⟨x, hnot⟩⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceCollar_definingFunction_read_time
#print axioms PLaplaceGenus.exists_surfaceBoundary_sublevel_subset
