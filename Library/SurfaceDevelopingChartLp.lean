import SurfaceDevelopingChartMeasure
import Mathlib.Tactic.GCongr

noncomputable section

set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold ENNReal Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

omit [Fintype ι] [MeasurableSpace M] [BorelSpace M] in
include hc hκ hImm in
/-- The adapted chart density is bounded below by a positive constant on
each closed chart core. -/
theorem exists_surfaceDevelopingAreaDensity_floor (j : ι) :
    ∃ m : ℝ, 0 < m ∧ ∀ q ∈ (c j).coordinateClosure, m ≤ surfaceDevelopingAreaDensity κ (c j) q := by
  let J := surfaceDevelopingAreaDensity κ (c j)
  have hJ : ContinuousOn J (c j).coordinateClosure :=
    continuous_abs.comp_continuousOn (continuous_id.matrix_det.comp_continuousOn
      (continuousOn_surfaceDevelopingJacobian κ hκ (c j) (hc j)))
  by_cases he : ((c j).coordinateClosure).Nonempty
  · obtain ⟨q, hq, hmin⟩ := (c j).isCompact_coordinateClosure.exists_isMinOn he hJ
    have hpos : 0 < J q := abs_pos.mpr
      (surfaceDevelopingJacobian_det_ne_zero_of_injective_mfderiv κ hκ hImm (c j) (hc j) hq)
    exact ⟨J q, hpos, fun x hx => hmin hx⟩
  · exact ⟨1, zero_lt_one, fun x hx => (he ⟨x, hx⟩).elim⟩

include hc horient hκ hImm hρ in
/-- An Lᵖ function on the actual adapted-area testing region has an
unweighted chart reading, with the exact norm comparison from the
lower density bound. -/
theorem surfaceDeveloping_memLp_chartRead
    (j : ι) {O : Set M} {Ω : Set E} (hΩ : MeasurableSet Ω) (hΩD : Ω ⊆ (c j).domain)
    (hΩO : (c j).coordinates.symm '' Ω ⊆ O) {p : ℝ≥0∞}
    {u : M → ℝ} (hu : MemLp u p ((surfaceDevelopingAreaMeasure c κ ρ).restrict O))
    {m : ℝ} (hm : 0 < m) (hmFloor : ∀ q ∈ Ω, m ≤ surfaceDevelopingAreaDensity κ (c j) q) :
    MemLp (u ∘ (c j).coordinates.symm) p ((volume : Measure E).restrict Ω) ∧
      eLpNorm (u ∘ (c j).coordinates.symm) p ((volume : Measure E).restrict Ω) ≤
        ((ENNReal.ofReal m)⁻¹) ^ ((1 / p).toReal) *
          eLpNorm u p ((surfaceDevelopingAreaMeasure c κ ρ).restrict O) := by
  let ν := (volume : Measure E).restrict Ω
  let w := surfaceDevelopingBareChartDensity c κ j
  let μ := surfaceDevelopingAreaMeasure c κ ρ
  let F := (c j).coordinates.symm
  let m₀ := ENNReal.ofReal m
  have hm₀ : m₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hm₁ : m₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hμ : μ.restrict (F '' Ω) = Measure.map F (ν.withDensity w) :=
    surfaceDevelopingAreaMeasure_restrict_chartImage c hc horient κ hκ hImm ρ hρ j hΩ hΩD
  have hF : AEMeasurable F (ν.withDensity w) :=
    ((((c j).continuousOn_coordinateClosure_inverse.mono
      (hΩD.trans ((c j).domain_subset_coordinateClosure (hc j)))).aemeasurable hΩ)).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have huLocal : MemLp u p (μ.restrict (F '' Ω)) :=
    hu.mono_measure (Measure.restrict_mono_set μ hΩO)
  have huMap : MemLp u p (Measure.map F (ν.withDensity w)) := hμ ▸ huLocal
  have huRead := huMap.comp_of_map hF
  have hFloor : ∀ᵐ q ∂ν, m₀ ≤ w q := by
    classical
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) hΩ] with q hq
    change ENNReal.ofReal m ≤ surfaceDevelopingBareChartDensity c κ j q
    rw [surfaceDevelopingBareChartDensity, piecewise_eq_of_mem _ _ _ (hΩD hq)]
    exact ENNReal.ofReal_le_ofReal (hmFloor q hq)
  have hFloor' : m₀ • ν ≤ ν.withDensity w := by
    rw [← withDensity_const]
    exact withDensity_mono hFloor
  have hDom : ν ≤ m₀⁻¹ • ν.withDensity w := by
    have hmul : m₀⁻¹ • (m₀ • ν) ≤ m₀⁻¹ • ν.withDensity w := by gcongr
    rw [smul_smul, ENNReal.inv_mul_cancel hm₀ hm₁, one_smul] at hmul
    exact hmul
  refine ⟨huRead.of_measure_le_smul (ENNReal.inv_ne_top.mpr hm₀) hDom, ?_⟩
  calc
    _ ≤ m₀⁻¹ ^ ((1 / p).toReal) * eLpNorm (u ∘ F) p (ν.withDensity w) :=
      eLpNorm_le_of_measure_le_smul hDom
    _ = m₀⁻¹ ^ ((1 / p).toReal) * eLpNorm u p (μ.restrict (F '' Ω)) := by
      rw [← eLpNorm_map_measure huMap.aestronglyMeasurable hF, ← hμ]
    _ ≤ _ := mul_le_mul' le_rfl (eLpNorm_mono_measure u (Measure.restrict_mono_set μ hΩO))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceDevelopingAreaDensity_floor
#print axioms PLaplaceGenus.surfaceDeveloping_memLp_chartRead
