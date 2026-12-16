import WolffRegularLevelChart
import WolffSmoothChartExtension

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A locally defined regular function for a domain gives a smooth chart
that makes the local domain the positive first-coordinate half-plane. -/
theorem exists_regularDomain_halfPlane_chart {D W : Set E}
    (hW : IsOpen W) {x : E} (hxW : x ∈ W)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g W) (hzero : g x = 0)
    (i : Fin 2) (hregular : fderiv ℝ g x (b i) ≠ 0)
    (hD : ∀ y ∈ W, y ∈ D ↔ 0 < g y) :
    ∃ e : OpenPartialHomeomorph E E,
      x ∈ e.source ∧ e.source ⊆ W ∧ e x = 0 ∧
      ContDiff ℝ ∞ (e : E → E) ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y ∈ e.source, y ∈ D ↔ 0 < e y 0) ∧
      (∀ y ∈ e.source, (fderiv ℝ e y).det ≠ 0) ∧
      ∀ y ∈ e.target, (fderiv ℝ e.symm y).det ≠ 0 := by
  obtain ⟨ζ, hζ, _, _, hagree⟩ := exists_contDiff_compactSupport_eq_near_compact
    (K := {x}) isCompact_singleton hW (singleton_subset_iff.mpr hxW) hg
  have heq : ζ =ᶠ[𝓝 x] g := hagree x (mem_singleton x)
  have hn : W ∩ {y | ζ y = g y} ∈ 𝓝 x := inter_mem (hW.mem_nhds hxW) heq
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hzero' : ζ x = 0 := heq.eq_of_nhds.trans hzero
  have hregular' : fderiv ℝ ζ x (b i) ≠ 0 := by
    rw [heq.fderiv_eq (𝕜 := ℝ)]
    exact hregular
  obtain ⟨e, hex, hes, he0, he, hei, hlevel, hdet, hidet⟩ :=
    exists_regular_level_halfPlane_chart ζ hζ hzero' i hregular'
      Metric.isOpen_ball (Metric.mem_ball_self hr)
  refine ⟨e, hex, fun y hy => (hball (hes hy)).1, he0, he, hei, ?_, hdet, hidet⟩
  intro y hy
  have hy' := hball (hes hy)
  rw [hlevel y, hy'.2]
  exact hD y hy'.1

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_regularDomain_halfPlane_chart
