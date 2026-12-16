import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Bounded

open Set
open scoped NNReal

namespace PLaplaceGenus

/-- Combine three Lipschitz bounds and two compact suprema into one
constant, for use with the value and derivatives of a transition. -/
theorem exists_jointLipschitzBound
    {X U V W : Type*} [MetricSpace X] [PseudoMetricSpace U]
    [NormedAddCommGroup V] [NormedAddCommGroup W] {s : Set X} (hs : IsCompact s)
    {F : X → U} {D : X → V} {Q : X → W} {L₀ L₁ L₂ : ℝ≥0}
    (hF : LipschitzOnWith L₀ F s) (hD : LipschitzOnWith L₁ D s) (hQ : LipschitzOnWith L₂ Q s) :
    ∃ L : ℝ≥0, 1 ≤ L ∧ LipschitzOnWith L F s ∧ LipschitzOnWith L D s ∧
      LipschitzOnWith L Q s ∧ (∀ x ∈ s, ‖D x‖ ≤ L) ∧ ∀ x ∈ s, ‖Q x‖ ≤ L := by
  obtain ⟨B₁, hB₁⟩ := hs.exists_bound_of_continuousOn hD.continuousOn
  obtain ⟨B₂, hB₂⟩ := hs.exists_bound_of_continuousOn hQ.continuousOn
  let L : ℝ≥0 := max (max 1 L₀) (max (max L₁ L₂) (max B₁.toNNReal B₂.toNNReal))
  have hleft : max 1 L₀ ≤ L := le_max_left _ _
  have hmidt : max (max L₁ L₂) (max B₁.toNNReal B₂.toNNReal) ≤ L := le_max_right _ _
  have hmid : max L₁ L₂ ≤ L := (le_max_left ..).trans hmidt
  have hright : max B₁.toNNReal B₂.toNNReal ≤ L := (le_max_right ..).trans hmidt
  have h₁ : (B₁.toNNReal : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_max_left ..).trans hright
  have h₂ : (B₂.toNNReal : ℝ) ≤ (L : ℝ) := by exact_mod_cast (le_max_right ..).trans hright
  exact ⟨L, (le_max_left ..).trans hleft, hF.weaken ((le_max_right ..).trans hleft),
    hD.weaken ((le_max_left ..).trans hmid), hQ.weaken ((le_max_right ..).trans hmid),
    fun x hx => (hB₁ x hx).trans ((Real.le_coe_toNNReal _).trans h₁),
    fun x hx => (hB₂ x hx).trans ((Real.le_coe_toNNReal _).trans h₂)⟩

#print axioms exists_jointLipschitzBound

end PLaplaceGenus
