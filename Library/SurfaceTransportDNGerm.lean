import SurfaceTransportDNHol
import HolomorphicInterpolationBasic

/-!
# Transport along the push-in: functions holomorphic on the interior of `X = ψ(M)`

Bridges the chart-family holomorphy of `HolomorphicInterpolationBasic`/`CharacterMapGHol`
(`HolChartFamily.HolAt`, `HolChartFamily.HolOnInterior`) on `Y = ConformalOpen hA Q` with the
pull-back of `SurfaceTransportDNHol`.

* `mdifferentiableAt_of_differentiableAt_chart` : differentiability in one atlas chart gives
  `MDifferentiableAt`.
* `HolChartFamily.HolAt.mdifferentiableAt` : `F.HolAt f y` and `y` in some chart of `F` give
  `MDifferentiableAt f y`.
* `SurfacePushIn.toY_mem_interior_range` : interior points of `M` go to interior points of
  `X = range ψ` in `Y`.
* `SurfacePushIn.pullback_holOnInterior` : **if `φ` is holomorphic on the interior of `X`
  (`HolOnInterior`), its pull-back is holomorphic on the conformal interior of `N`.** The
  hypothesis is stated as the body of `HolChartFamily.HolOnInterior` (`CharacterMapGHol`), to
  which it is definitionally equal: `CharacterMapGHol` cannot currently be imported together
  with `SurfacePushInExtend` (duplicate `Mathlib.Analysis.Convex.Uniform` /
  `Proof.GreenTraceSupplement.Mathlib.Analysis.Convex.Uniform`).
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

section Chart

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ, ℂ) 1 Y]

theorem mdifferentiableAt_of_differentiableAt_chart {e : OpenPartialHomeomorph Y ℂ}
    (he : e ∈ atlas ℂ Y) {y : Y} (hy : y ∈ e.source) {f : Y → ℂ}
    (hf : DifferentiableAt ℂ (f ∘ e.symm) (e y)) : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y := by
  have h1 : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (f ∘ e.symm) (e y) :=
    mdifferentiableAt_iff_differentiableAt.2 hf
  have h2 := h1.comp y (mdifferentiableAt_atlas he hy)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hy] with y' hy'
  simp [e.left_inv hy']

theorem HolChartFamily.HolAt.mdifferentiableAt {ι : Type*} {F : HolChartFamily Y ι}
    {f : Y → ℂ} {y : Y} (hf : F.HolAt f y) {j : ι} (hj : y ∈ (F.chart j).source) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f y :=
  mdifferentiableAt_of_differentiableAt_chart (F.chart_mem_atlas j) hj (hf j hj)

end Chart

namespace SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ) (N : InteriorConformalDensity c)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

include hψ hbij in
/-- Interior points of `M` are sent to interior points of `X = range ψ ⊆ Y`. -/
theorem toY_mem_interior_range {x : M} (hx : x ∈ (𝓡∂ 2).interior M) :
    toY hA hU (Q := Q) x ∈ interior (range (toY hA hU (Q := Q))) := by
  let S : Set (ConformalOpen hA Q) :=
    ConformalOpen.val ⁻¹' ((pushOpens ψ hψ hbij : Opens M) : Set M)
  have hSo : IsOpen S := (pushOpens ψ hψ hbij).isOpen.preimage ConformalOpen.continuous_val
  have hSr : S ⊆ range (toY hA hU (Q := Q)) := by
    rintro p ⟨z, -, hz⟩
    exact ⟨z, ConformalOpen.val_injective hz⟩
  exact interior_maximal hSr hSo ⟨x, hx, rfl⟩

/-- **Pull-back of functions holomorphic on the interior of `X = ψ(M)`.** If `φ` on `X` is the
restriction of `f : Y → ℂ` holomorphic (in the charts of a family `F`) at every interior point
of `X`, and every point of `X` lies in a chart of `F`, then `x ↦ f (ψ x)` is holomorphic on the
conformal interior of `N` and restricts to `φ ∘ ψ`. -/
theorem pullback_holOnInterior
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor N).coeff i q)
    {κ : Type*} (F : HolChartFamily (ConformalOpen hA Q) κ)
    (hF : ∀ x : M, ∃ j, toY hA hU (Q := Q) x ∈ (F.chart j).source)
    {φ : range (toY hA hU (Q := Q)) → ℂ} (hφ : ∃ f : ConformalOpen hA Q → ℂ, (∀ y : range (toY hA hU (Q := Q)), φ y = f y) ∧
      ∀ y ∈ interior (range (toY hA hU (Q := Q))), F.HolAt f y) :
    ∃ f : ConformalOpen hA Q → ℂ, (∀ x : M, φ ⟨toY hA hU x, mem_range_self x⟩ = f (toY hA hU x)) ∧
      ∀ x : ConformalInterior hA N,
        MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => f (toY hA hU y.val))
          x := by
  obtain ⟨f, hfφ, hfhol⟩ := hφ
  refine ⟨f, fun x => hfφ _, fun x => ?_⟩
  obtain ⟨j, hj⟩ := hF x.val
  have hmem := toY_mem_interior_range hA hψ hbij hU (Q := Q) x.val_mem_interior
  exact pullback_mdifferentiableAt hA hψ hinj hint hbij hor N hU hQ f x
    ((hfhol _ hmem).mdifferentiableAt hj)

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.mdifferentiableAt_of_differentiableAt_chart
#print axioms PLaplaceGenus.HolChartFamily.HolAt.mdifferentiableAt
#print axioms PLaplaceGenus.SurfacePushIn.toY_mem_interior_range
#print axioms PLaplaceGenus.SurfacePushIn.pullback_holOnInterior
