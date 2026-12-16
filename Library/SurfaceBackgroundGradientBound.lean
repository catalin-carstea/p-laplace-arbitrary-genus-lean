import ConductivityCritical
import SurfaceEnergyData

open Filter Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient

set_option maxHeartbeats 2400000 in
/-- Continuous representatives of the chart gradients give a single bound
for their metric lengths on the finite atlas. -/
theorem exists_bound_chartMetricGradient
    (g : SurfaceMetricInCharts c) (v : ι → ChartPlane → Covector)
    (hv : ∀ i, ContinuousOn (v i) (c i).coordinateClosure)
    (u : (a).compatibleSubmodule (p := p) hpTop)
    (hgrad : ∀ i, ∀ᵐ x ∂(a).chartMeasure i, WithLp.ofLp (W1p.gradient (u.1 i) x) = v i x) :
    ∃ R > 0, ∀ i, ∀ᵐ x ∂(a).chartMeasure i,
      Real.sqrt (lengthSq (g.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x))) ≤ R := by
  have hcont (i : ι) : ContinuousOn (fun x => Real.sqrt (lengthSq (g.coeff i x) (v i x)))
      (c i).coordinateClosure := by
    apply Real.continuous_sqrt.comp_continuousOn
    intro x hx
    exact (continuousAt_lengthSq (g.coeff i x) (g.posDef i x hx) (v i x)).comp_continuousWithinAt
      (f := fun y => (g.coeff i y, v i y)) ((g.continuousOn i x hx).prodMk (hv i x hx))
  have hlocal (i : ι) : ∃ Rᵢ : ℝ, ∀ x ∈ (c i).coordinateClosure,
      Real.sqrt (lengthSq (g.coeff i x) (v i x)) ≤ Rᵢ := by
    obtain ⟨Rᵢ, hRᵢ⟩ := (c i).isCompact_coordinateClosure.bddAbove_image (hcont i)
    exact ⟨Rᵢ, fun x hx => hRᵢ ⟨x, hx, rfl⟩⟩
  choose Rᵢ hRᵢ using hlocal
  let R := (∑ i, |Rᵢ i|) + 1
  refine ⟨R, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_lt_one, fun i => ?_⟩
  filter_upwards [hgrad i, ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hg hx
  rw [hg]
  exact (hRᵢ i x ((c i).domain_subset_coordinateClosure (hc i) hx)).trans
    ((le_abs_self _).trans ((Finset.single_le_sum (fun j _ => abs_nonneg (Rᵢ j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)))

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_bound_chartMetricGradient
