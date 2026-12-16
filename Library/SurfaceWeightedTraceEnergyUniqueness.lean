import SurfaceFluxPartition
import SurfaceTraceDirichlet

noncomputable section

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 190000

open Filter Function MeasureTheory Set TopologicalSpace TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-- Two minimizers in the same positively weighted trace fiber
are the same compatible Sobolev section. -/
theorem eq_of_weightedSurfaceTraceEnergy_minimizers
    {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ho : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (hCover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hRoot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (weight : M → ℝ) (hWeight : Continuous weight)
    (hPos : ∀ x, 0 < weight x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    (by
      exact
        let a := toSobolevChartFamily c hc ho
        let V := a.compatibleSubmodule (p := p) hpTop
        let T (z : V) : BoundaryTraceSpace (p := p) c hc :=
          surfaceBoundaryTraceL c hc ho hp hpTop (by
            dsimp (config := { failIfUnchanged := false, instances := true }) only [V, a] at z ⊢
            with_reducible exact z)
        let part := surfaceWeightedPartition c hc ho g weight ρ hρ
        let bulk (w : V) := ∑ i, ∫ x in (a.domain i : Set ChartPlane),
          part.weighted i x * SobolevChartFamily.chartEnergyDensity (part.metric i) (w.val i) x
        ∀ (u v : V), T u = T v →
          (∀ w : V, T w = T u → bulk u ≤ bulk w) →
          (∀ w : V, T w = T v → bulk v ≤ bulk w) → u = v) := by
  intro a V T part bulk u v hT hU hV
  let existence := existsUnique_surfaceEnergy_traceFiber hp hpTop c hc ho hCover
    g weight hWeight hPos root hRoot (T u)
  let θ := existence.choose
  let hθ := existence.choose_spec.1
  have hUnique := existence.choose_spec.2
  let bulk' (z : V) := ∑ i, ∫ x in (a.domain i : Set ChartPlane),
    (θ i ((c i).coordinates.symm x) * weight ((c i).coordinates.symm x)) *
      SobolevChartFamily.chartEnergyDensity (g.coeff i) (z.val i) x
  have hPartition (z : V) : bulk z = bulk' z := by
    have hEnergy := surface_energy_partition_independent_of_continuous c hc ho hp hpTop g weight
      hWeight (fun x => (hPos x).le) ρ θ hρ hθ (by
        dsimp (config := { failIfUnchanged := false, instances := true }) only [V, a] at z ⊢
        with_reducible exact z)
    dsimp (config := { failIfUnchanged := false, instances := true })
      only [bulk, bulk', part, a, surfaceWeightedPartition, id] at hEnergy ⊢
    with_reducible exact hEnergy
  have hU' (z : V) (hz : T z = T u) : bulk' u ≤ bulk' z :=
    ((hPartition u).symm.trans_le (hU z hz)).trans_eq (hPartition z)
  have hV' (z : V) (hz : T z = T u) : bulk' v ≤ bulk' z :=
    ((hPartition v).symm.trans_le (hV z (hz.trans hT))).trans_eq (hPartition z)
  let minimizer : V := by
    have m := hUnique.choose
    dsimp (config := { failIfUnchanged := false, instances := true }) only [V, a] at m ⊢
    with_reducible exact m
  have sameMinimizer (z : V)
      (hz : T z = T u ∧ ∀ y : V, T y = T u → bulk' z ≤ bulk' y) :
      z = minimizer := by
    have hMin := hUnique.choose_spec.2
    have h := hMin (by
      dsimp (config := { failIfUnchanged := false, instances := true }) only [V, a] at z ⊢
      with_reducible exact z)
    dsimp (config := { failIfUnchanged := false, instances := true })
      only [T, θ, V, a, bulk', minimizer, id] at hz h ⊢
    with_reducible exact h hz
  exact (sameMinimizer u ⟨rfl, hU'⟩).trans (sameMinimizer v ⟨hT.symm, hV'⟩).symm

end PLaplaceGenus

#print axioms PLaplaceGenus.eq_of_weightedSurfaceTraceEnergy_minimizers
