import WolffForcingDomainRegularAt
import SurfaceSmoothGradients
import SurfaceJetsFromSmooth

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff BigOperators

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "E" => SurfacePlane
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- A regular strict sublevel reads as a regular forcing domain on each
interior reference chart. The positive defining function is the level
minus the actual scalar read in that chart. -/
theorem forcingDomainRegularAt_of_surface_sublevel
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas H M)
    (f : M → ℝ) (hf : ContMDiff HS IR ∞ f) (δ : ℝ) (A Ω : Opens E)
    (hA : (A : Set E) ⊆ c.domain)
    (hΩ : ∀ q ∈ A, q ∈ Ω ↔ f (c.coordinates.symm q) < δ)
    {q : E} (hq : q ∈ A) (hlev : f (c.coordinates.symm q) ≤ δ)
    (hreg : f (c.coordinates.symm q) = δ → mfderiv HS IR f (c.coordinates.symm q) ≠ 0) :
    ForcingDomainRegularAt Ω q := by
  rcases hlev.lt_or_eq with hlt | heq
  · exact Or.inl ((hΩ q hq).mpr hlt)
  · let g (y : E) : ℝ := δ - f (c.coordinates.symm y)
    have hfA : ContDiffOn ℝ ∞ (f ∘ c.coordinates.symm) A :=
      (DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff
        (fun _ : Unit => c) (fun _ => hc) hf ()).mono
        (hA.trans (c.domain_subset_coordinateClosure hc))
    have hg : ContDiffOn ℝ ∞ g A := contDiffOn_const.sub hfA
    have hq' := c.domain_subset_coordinateClosure hc (hA hq)
    let y := (HS).symm q
    have hyt : y ∈ c.chart.target := by
      obtain ⟨z,hz,rfl⟩ := hq'
      have hz' := c.compact_closure_source.2 hz
      have ht := c.coordinates.map_source (show z ∈ c.coordinates.source by
        simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hz')
      exact ((c.chart.extend_target (I := HS)) ▸ ht).1
    have hsurj : Surjective (intrinsicInverseChartDeriv c y) :=
      (mdifferentiable_of_mem_atlas (I := HS) hc).symm.mfderiv_surjective hyt
    have hnon : fderiv ℝ (f ∘ c.coordinates.symm) q ≠ 0 := by
      intro hz
      rw [c.fderiv_coordinateWeight_eq_surfaceChartDifferential hc hf (hA hq)] at hz
      change (mfderiv HS IR f (c.coordinates.symm q)).comp (intrinsicInverseChartDeriv c y) = 0 at hz
      apply hreg heq
      ext v
      obtain ⟨w,rfl⟩ := hsurj v
      exact DFunLike.congr_fun hz w
    have hd := ((hfA.contDiffAt (A.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hD : fderiv ℝ g q = -(fderiv ℝ (f ∘ c.coordinates.symm) q) := by
      change fderiv ℝ ((fun _ : E => δ) - f ∘ c.coordinates.symm) q = _
      simpa only [zero_sub] using ((hasFDerivAt_const δ q).sub hd).fderiv
    have hi : ∃ i : Fin 2, fderiv ℝ g q (EuclideanSpace.basisFun (Fin 2) ℝ i) ≠ 0 := by
      by_contra! hz
      have hZ : fderiv ℝ g q = 0 := by
        have hL : (fderiv ℝ g q).toLinearMap = 0 := by
          apply (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext
          intro i
          exact hz i
        exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v
      exact hnon (neg_eq_zero.mp (hD.symm.trans hZ))
    obtain ⟨i,hi'⟩ := hi
    exact Or.inr ⟨A,g,i,hq,hg,sub_eq_zero.mpr heq.symm,hi',
      fun w hw => (hΩ w hw).trans sub_pos.symm⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.forcingDomainRegularAt_of_surface_sublevel
