import SurfaceLinearizedDNQuadraticMinimum
import WolffMovingProtectedWindows

noncomputable section

open Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold Matrix

namespace PLaplaceGenus

local notation "H" => EuclideanHalfSpace 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [Fintype ι]

/-- A nonzero continuous differential has a uniform positive metric
length on the closed cores of a finite surface atlas. -/
theorem NoncriticalCovectors.exists_metricLength_floor
    {c : ι → RelativelyCompactSurfaceChart M}
    (v : NoncriticalCovectors c) (g : SurfaceMetricInCharts c) :
    ∃ m : ℝ, 0 < m ∧ ∀ i q, q ∈ (c i).coordinateClosure →
      m ≤ Real.sqrt (lengthSq (g.coeff i q) (v.value i q)) := by
  let L (i : ι) (q : ChartPlane) := Real.sqrt (lengthSq (g.coeff i q) (v.value i q))
  have hLoc (i : ι) : ∃ m : ℝ, 0 < m ∧ ∀ q ∈ (c i).coordinateClosure, m ≤ L i q := by
    let S := (c i).coordinateClosure
    have hc : ContinuousOn (g.coeff i) S := g.continuousOn i
    have hv : ContinuousOn (v.value i) S := v.continuousOn i
    have hInv : ContinuousOn (fun q => (g.coeff i q)⁻¹) S := by
      intro q hq
      have hAt : ContinuousAt Inv.inv (g.coeff i q) := by
        apply continuousAt_matrix_inv
        rw [Ring.inverse_eq_inv']
        exact continuousAt_inv₀ (g.posDef i q hq).det_pos.ne'
      exact hAt.comp_continuousWithinAt (hc q hq)
    have hVec : ContinuousOn (fun q => (g.coeff i q)⁻¹ *ᵥ v.value i q) S := by
      rw [continuousOn_iff_continuous_domRestrict] at hInv hv ⊢
      exact hInv.matrix_mulVec hv
    have hSq : ContinuousOn (fun q => lengthSq (g.coeff i q) (v.value i q)) S := by
      rw [continuousOn_iff_continuous_domRestrict] at hv hVec ⊢
      exact hv.dotProduct hVec
    have hL : ContinuousOn (L i) S := Real.continuous_sqrt.comp_continuousOn hSq
    by_cases hS : S.Nonempty
    · obtain ⟨q,hq,hmin⟩ := (c i).isCompact_coordinateClosure.exists_isMinOn hS hL
      have hp : 0 < L i q := Real.sqrt_pos.2
        ((g.posDef i q hq).inv.dotProduct_mulVec_pos (v.ne_zero i q hq))
      exact ⟨L i q,hp,fun x hx => hmin hx⟩
    · exact ⟨1,zero_lt_one,fun x hx => (hS ⟨x,hx⟩).elim⟩
  choose m hm hBound using hLoc
  obtain ⟨m₀,hm₀,hM⟩ := Wolff.exists_pos_le_finite m hm
  exact ⟨m₀,hm₀,fun i q hq => (hM i).trans (hBound i q hq)⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.NoncriticalCovectors.exists_metricLength_floor
