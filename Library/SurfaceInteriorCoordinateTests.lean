import SurfaceSmoothGradients

noncomputable section

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function TopologicalSpace TauCeti
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M]

/-- A smooth surface test with compact support contained in the chart
and in the manifold interior has a compactly supported (C^1) coordinate
test. The ordinary chart pullback is unchanged on the chart domain. -/
theorem exists_coordinateTest_of_interior_supported
    (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {ψ : M → ℝ} (hψ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ d.source)
    (hψI : tsupport ψ ⊆ (𝓡∂ 2).interior M) :
    ∃ θ : ChartPlane → ℝ, ContDiff ℝ 1 θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ d.domain ∧ EqOn θ (ψ ∘ d.coordinates.symm) d.domain := by
  classical
  let Ω : Set ChartPlane := d.domain
  let θ : ChartPlane → ℝ := Ω.indicator (ψ ∘ d.coordinates.symm)
  let K := d.coordinates '' tsupport ψ
  have hKc : IsCompact K := hψc.image_of_continuousOn
    (d.chart.continuousOn_extend.mono fun x hx => by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset (hψs hx))
  have hKΩ : K ⊆ Ω := by
    rintro _ ⟨x, hx, rfl⟩
    rw [show Ω = d.coordinates '' (d.source ∩ (𝓡∂ 2).interior M) from
      (d.coordinates_image_source_interior hd).symm]
    exact ⟨x, ⟨hψs hx, hψI hx⟩, rfl⟩
  have hθeq : EqOn θ (ψ ∘ d.coordinates.symm) Ω := fun _ hx => indicator_of_mem hx _
  have hθK : support θ ⊆ K := by
    intro q hq
    have hqΩ : q ∈ Ω := by
      by_contra hq'
      exact hq (indicator_of_notMem hq' _)
    have hq' : q ∈ d.coordinates '' (d.source ∩ (𝓡∂ 2).interior M) :=
      (d.coordinates_image_source_interior hd).symm ▸ hqΩ
    obtain ⟨x, ⟨hxs, hxI⟩, rfl⟩ := hq'
    have hxC : x ∈ d.coordinates.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hxs
    refine ⟨x, subset_tsupport _ ?_, rfl⟩
    change θ (d.coordinates x) ≠ 0 at hq
    rw [hθeq hqΩ] at hq
    change ψ (d.coordinates.symm (d.coordinates x)) ≠ 0 at hq
    rwa [d.coordinates.left_inv hxC] at hq
  have hθt : tsupport θ ⊆ K := closure_minimal hθK hKc.isClosed
  obtain ⟨hφ, _, _, _⟩ := d.coordinateWeight_contDiffOn_bounds hd hψ
  have hθd : ContDiff ℝ 1 θ := contDiff_iff_contDiffAt.mpr fun q => by
    by_cases hq : q ∈ Ω
    · have he : θ =ᶠ[𝓝 q] ψ ∘ d.coordinates.symm :=
        d.domain.isOpen.eventually_mem hq |>.mono fun _ hy => hθeq hy
      exact (((hφ q hq).contDiffAt (d.domain.isOpen.mem_nhds hq)).of_le (by simp)).congr_of_eventuallyEq he
    · have he : θ =ᶠ[𝓝 q] fun _ => 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hs => hq (hKΩ (hθt hs)))
      exact contDiffAt_const.congr_of_eventuallyEq he
  exact ⟨θ, hθd, hKc.of_isClosed_subset (isClosed_tsupport θ) hθt, hθt.trans hKΩ, hθeq⟩

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_coordinateTest_of_interior_supported
