import SurfaceHolderRange
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

noncomputable section

open Set Filter Function
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

variable {M V : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [T2Space M]
omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem coordinateClosure_subset_extendedTarget (c : RelativelyCompactSurfaceChart M) :
    c.coordinateClosure ⊆ c.coordinates.target := by
  rintro q ⟨x, hx, rfl⟩
  apply c.coordinates.map_source
  simpa only [coordinates, OpenPartialHomeomorph.extend_source]
    using c.compact_closure_source.2 hx

omit [T2Space M] in
/-- A smooth manifold function is Lipschitz on a compact part of a single
extended chart if it is smooth at each preimage point. The compact set may
touch the boundary or have several components. -/
theorem exists_lipschitzOnWith_reading_of_contMDiffAt
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hKtarget : K ⊆ c.coordinates.target) {f : M → V}
    (hf : ∀ q ∈ K, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, V) 1 f (c.coordinates.symm q)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (f ∘ c.coordinates.symm) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro q hq
  have hqt := hKtarget hq
  have hsrc : c.coordinates.symm q ∈ c.chart.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using c.coordinates.map_target hqt
  have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
    (IsManifold.subset_maximalAtlas hc) hsrc).1
      (hf q hq).contMDiffWithinAt
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
  simp only [preimage_univ, univ_inter, coordinates, c.coordinates.right_inv hqt] at h
  have hconv : Convex ℝ (range (𝓡∂ 2)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact convex_halfSpace_ge ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).isLinear) 0
  obtain ⟨L, t, ht, hfL⟩ := h.exists_lipschitzOnWith hconv
  exact ⟨L, t, nhdsWithin_mono _ (hKtarget.trans
    (c.chart.extend_target_subset_range (I := 𝓡∂ 2))) ht, hfL⟩

#print axioms exists_lipschitzOnWith_reading_of_contMDiffAt

end PLaplaceGenus.RelativelyCompactSurfaceChart
