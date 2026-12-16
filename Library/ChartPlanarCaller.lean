import ChartPlanarAssembly
import ChartPlanarUniform

/-!
# Per-chart planar data with one exponent for all conformal factors supported in `L₀`

`exists_exponent_chartPlanarData` : for a compact `L₀ ⊆ interior X` over which (in the cores of the
charts) `hY` has only simple `c₀`-points and `hY'` vanishes identically near no point, there is one
exponent `D ≥ 3` such that, for every conformal factor `S = 1` off a compact `L ⊆ L₀` and every
amplitude `a` holomorphic in the charts, the phase `(hY - c₀)^D` and the datum `q a` have per-chart
planar data with exponent `D`. This is the form a caller of `ChartPlanarPremise` can use when the
conformal factors are built with support near the fiber (where the `c₀`-points are simple).
-/

open Set Filter Function MeasureTheory Complex Metric
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

open DegeneratePhase

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι}

/-- **One exponent for all conformal factors supported in `L₀`.** -/
theorem exists_exponent_chartPlanarData {X : Set Y} (hX : IsCompact X) {hY : Y → ℂ} {c₀ : ℂ}
    {L₀ : Set Y} (hL₀ : IsCompact L₀) (hL₀X : L₀ ⊆ interior X)
    (hhY : ∀ j, DifferentiableOn ℂ (F.ofFun hY j) (F.chart j).target)
    (hsimple : ∀ i, ∀ z ∈ F.core i, (F.chart i).symm z ∈ L₀ → F.ofFun hY i z = c₀ →
      deriv (F.ofFun hY i) z ≠ 0)
    (hnc : ∀ i, ∀ z ∈ F.core i, (F.chart i).symm z ∈ L₀ →
      ¬ (deriv (F.ofFun hY i) =ᶠ[𝓝 z] 0)) :
    ∃ D : ℕ, 3 ≤ D ∧ ∀ (S : Y → ℝ) (aY : Y → ℂ),
      (∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target) →
      (∀ y, 0 < S y) →
      (∀ j, DifferentiableOn ℂ (F.ofFun aY j) (F.chart j).target) →
      ∀ L : Set Y, IsCompact L → L ⊆ L₀ → (∀ y ∉ L, S y = 1) →
      Nonempty (∀ i, F.ChartPlanarData X (fun y => (hY y - c₀) ^ D)
        (sliceExt (sliceRestr' F hX (F.cgoPotential S) * sliceRestr' F hX (F.ofFun aY)))
        (D : ℝ) i) := by
  have hC : ∀ i, IsCompact (F.core i ∩ (F.chart i).symm ⁻¹' L₀) := fun i =>
    (F.isCompact_core i).of_isClosed_subset
      (((F.chart i).continuousOn_symm.mono (F.core_subset_target i)).preimage_isClosed_of_isClosed
        (F.isCompact_core i).isClosed hL₀.isClosed) inter_subset_left
  have hU := fun i => exists_uniform_critOrder (h := F.ofFun hY i) (c₀ := c₀) (hC i)
    (fun z hz => (hhY i).analyticAt ((F.chart i).open_target.mem_nhds
      (F.core_subset_target i hz.1)))
    (fun z hz => hsimple i z hz.1 hz.2) (fun z hz => hnc i z hz.1 hz.2)
  choose D₀ hD₀ using hU
  refine ⟨3 + ∑ i, D₀ i, by omega, fun S aY hS hSpos ha L hL hLL₀ hL1 => ?_⟩
  refine ⟨fun i => (chartPlanarData_of_critOrder hX hS hSpos ha hL
    (hLL₀.trans hL₀X) hL1 (by exact_mod_cast (by omega : 1 ≤ 3 + ∑ i, D₀ i))
    (fun j z hz hzL => ?_) i).some⟩
  have hle : D₀ j ≤ ∑ i, D₀ i :=
    Finset.single_le_sum (f := D₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact hD₀ j _ (by omega) (by omega) z ⟨hz, hLL₀ hzL⟩

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.exists_exponent_chartPlanarData
