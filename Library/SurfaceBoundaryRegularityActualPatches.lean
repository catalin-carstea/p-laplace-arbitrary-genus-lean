import SurfaceFiniteBoundaryRegularityPatches
import SurfaceBoundaryRegularitySmoothTrace
import SurfaceWeakPChartAllPBoundaryC1

noncomputable section

open Set Filter MeasureTheory Metric TopologicalSpace TauCeti
open scoped ContDiff Manifold ENNReal Topology Matrix.Norms.Elementwise

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]

local notation "a" => toSobolevChartFamily c hc horient
local notation "P" => ENNReal.ofReal p
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := P) a ENNReal.ofReal_ne_top
local notation "T" => surfaceBoundaryTraceL c hc horient
  (ENNReal.one_lt_ofReal.mpr hp) ENNReal.ofReal_ne_top

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- Produce the centered boundary C¹ readouts for the same weak section
on each of the selected supplemental chart patches. -/
theorem exists_surface_boundaryC1_reads_of_smoothDatum
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : V)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (idx : κ → ι) (hz : ∀ j, (c (idx j)).center.val 0 = 0)
    (O : κ → Opens ChartPlane) (A : κ → ChartPlane → Mat₂)
    (hCO : ∀ j, closedBall (c (idx j)).center.val ((c (idx j)).radius / 2) ⊆ O j)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) (O j))
    (hpos : ∀ j q, q ∈ O j → (A j q).PosDef)
    (hRead : ∀ j q, q ∈ (c (idx j)).domain → A j q =
      weightedPChartMatrix p (σ ((c (idx j)).coordinates.symm q)) (g.coeff (idx j) q))
    (hInterior : ∀ j, ContDiffOn ℝ 3
      (fun q => weightedPChartMatrix p (σ ((c (idx j)).coordinates.symm q)) (g.coeff (idx j) q))
      (c (idx j)).domain)
    (htrace : ∀ j, ∀ᵐ y ∂volume.restrict (c (idx j)).innerBoundaryWindow,
      ((c (idx j)).chartFractionalTraceL (ENNReal.one_lt_ofReal.mpr hp)
        ENNReal.ofReal_ne_top (u.val (idx j))).1.1 y =
          f ((c (idx j)).chart.symm (surfaceBoundaryModelPoint y))) :
    ∃ F : κ → NormalPlane → ℝ,
      ∀ j, let B := ball (chartToNormalPlane (c (idx j)).center.val) ((c (idx j)).radius / 4096)
      ContDiffOn ℝ 1 (F j) B ∧
        ∀ᵐ q ∂volume.restrict ((c (idx j)).domain : Set ChartPlane),
          chartToNormalPlane q ∈ B → W1p.value (u.val (idx j)) q = F j (chartToNormalPlane q) := by
  classical
  have hlocal (j : κ) :
      ∃ F : NormalPlane → ℝ,
        let B := ball (chartToNormalPlane (c (idx j)).center.val) ((c (idx j)).radius / 4096)
        ContDiffOn ℝ 1 F B ∧
          ∀ᵐ q ∂volume.restrict ((c (idx j)).domain : Set ChartPlane),
            chartToNormalPlane q ∈ B → W1p.value (u.val (idx j)) q = F (chartToNormalPlane q) := by
    obtain ⟨b, hb, hbeq⟩ := exists_smooth_flatTrace_read (c (idx j)) (hc (idx j)) hf
    exact surfacePChart_exists_boundary_contDiffOn_one_of_smooth_trace_all_p hc horient hp
      g σ hσ hσpos ρ hρ u hweak (idx j) (hz j) (hInterior j) (hCO j) (hA j) (hpos j) (hRead j)
      (f := b) (hb.of_le (by simp)) (by
        filter_upwards [htrace j, ae_restrict_mem (c (idx j)).isOpen_innerBoundaryWindow.measurableSet]
          with y hy hyW
        exact hy.trans (hbeq y hyW).symm)
  exact ⟨fun j => Classical.choose (hlocal j), fun j => Classical.choose_spec (hlocal j)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surface_boundaryC1_reads_of_smoothDatum
