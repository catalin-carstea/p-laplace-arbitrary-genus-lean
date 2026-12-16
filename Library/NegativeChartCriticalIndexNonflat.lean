import ChartDualGradientCriticalIndex

open Filter Set Metric
open scoped Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

/-- An isolated critical point cannot lie in an open zero-gradient germ. -/
theorem HasNegativeChartCriticalIndex.not_eventually_zero
    {U : Set E} {v : E → ℝ} {x : E} (h : HasNegativeChartCriticalIndex U v x) :
    ¬ ∀ᶠ y in 𝓝 x, chartDifferential v y = 0 := by
  intro hflat
  obtain ⟨_, _, r, hr, _, hIso, _⟩ := h
  obtain ⟨δ, hδ, hZero⟩ := Metric.mem_nhds_iff.1 hflat
  let t := min r δ / 2
  have ht : 0 < t := half_pos (lt_min hr hδ)
  have htr : t < r := (half_lt_self (lt_min hr hδ)).trans_le (min_le_left _ _)
  have htδ : t < δ := (half_lt_self (lt_min hr hδ)).trans_le (min_le_right _ _)
  let y := x + t • e 0
  have hd : dist y x = t := by
    rw [dist_eq_norm, show y - x = t • e 0 by simp [y], norm_smul, e.norm_eq_one, Real.norm_eq_abs,
      abs_of_pos ht, mul_one]
  have hy₀ : chartDifferential v y = 0 := hZero (mem_ball.2 (by rw [hd]; exact htδ))
  have hyx := (hIso y (mem_closedBall.2 (by rw [hd]; exact htr.le))).1 hy₀
  rw [hyx, dist_self] at hd
  exact ht.ne' hd.symm

end PLaplaceGenus

#print axioms PLaplaceGenus.HasNegativeChartCriticalIndex.not_eventually_zero
