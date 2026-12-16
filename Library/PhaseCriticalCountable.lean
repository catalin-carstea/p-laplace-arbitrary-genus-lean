import PhaseCriticalCountablePlanar
import SurfaceOscillationSurface

/-!
# Oscillating phases from chartwise non-local-constancy
-/

namespace PLaplaceGenus

open Set Filter Topology

/-- A function holomorphic on an open set and locally constant nowhere on it has a derivative that
vanishes identically near no point. -/
theorem not_eventually_deriv_zero_of_not_locallyConst {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hg : DifferentiableOn ℂ g U) (hne : ∀ z ∈ U, ¬ ∀ᶠ w in 𝓝 z, g w = g z) :
    ∀ z ∈ U, ¬ ∀ᶠ w in 𝓝 z, deriv g w = 0 := by
  intro z hz h
  apply hne z hz
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h.and (hU.mem_nhds hz))
  have hc : ∀ w ∈ Metric.ball z ε, g w = g z :=
    fun w hw => (convex_ball z ε).is_const_of_fderivWithin_eq_zero
      (hg.mono (fun x hx => (hball x hx).2)) (fun x hx => by
        have := (hball x hx).1
        rw [fderivWithin_of_isOpen Metric.isOpen_ball hx]
        apply ContinuousLinearMap.ext_ring
        exact this) hw (Metric.mem_ball_self hε)
  exact Metric.eventually_nhds_iff_ball.2 ⟨ε, hε, hc⟩

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} {F : HolChartFamily Y ι}

/-- Chartwise countable critical set from `deriv` not vanishing near any point. -/
theorem IsOscillatingPhase.of_not_eventually_deriv_zero {X : Set Y} {Φ : Y → ℂ}
    (holo : ∀ i, DifferentiableOn ℂ (F.phaseChart Φ i) (F.chart i).target)
    (hne : ∀ i, ∀ z ∈ (F.chart i).target,
      ¬ ∀ᶠ w in 𝓝 z, deriv (F.phaseChart Φ i) w = 0) :
    F.IsOscillatingPhase X Φ :=
  IsOscillatingPhase.of_countable holo fun i =>
    countable_deriv_zero_of_not_eventually (F.chart i).open_target (holo i) (hne i)

/-- **Oscillating phase from non-local-constancy**: if `Φ` is holomorphic in every chart and
`Φ ∘ (chart i).symm` is locally constant at no point of the target of chart `i`, then `Φ` is an
oscillating phase over every `X`. -/
theorem IsOscillatingPhase.of_not_locallyConst {X : Set Y} {Φ : Y → ℂ}
    (holo : ∀ i, DifferentiableOn ℂ (F.phaseChart Φ i) (F.chart i).target)
    (hne : ∀ i, ∀ z ∈ (F.chart i).target,
      ¬ ∀ᶠ w in 𝓝 z, F.phaseChart Φ i w = F.phaseChart Φ i z) :
    F.IsOscillatingPhase X Φ :=
  IsOscillatingPhase.of_not_eventually_deriv_zero holo fun i =>
    not_eventually_deriv_zero_of_not_locallyConst (F.chart i).open_target (holo i) (hne i)

end HolChartFamily

#print axioms countable_deriv_zero_of_not_eventually
#print axioms HolChartFamily.IsOscillatingPhase.of_not_locallyConst

end PLaplaceGenus
