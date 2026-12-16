module

public import SobolevH3Algebra
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal Topology

namespace PLaplaceGenus.Wolff

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [FiniteDimensional ℝ D] [MeasurableSpace D] [BorelSpace D]
variable {Ω : Opens D}

local notation "V" => Wkp volume Ω 2 3
local notation "ν" => Measure.restrict (volume : Measure D) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

/-- A Cauchy sequence of canonical graph elements has the pointwise limit
of its measurable representatives whenever that limit exists almost everywhere. -/
theorem exists_h3_graph_limit (r : ℕ → V) (hr : CauchySeq r) (F : D → ℝ)
    (hF : ∀ᵐ x ∂ν, Tendsto (fun n => val (r n) x) atTop (nhds (F x))) :
    ∃ u : V, Tendsto r atTop (nhds u) ∧ (val u : D → ℝ) =ᵐ[ν] F := by
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hr
  let L := Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 3
  have hL (w : V) : L w = val w := Wkp.valueL_apply 3 w
  have hp := (L.continuous.tendsto u).comp hu
  obtain ⟨ns, hns, hs⟩ := (tendstoInMeasure_of_tendsto_Lp hp).exists_seq_tendsto_ae
  refine ⟨u, hu, ?_⟩
  filter_upwards [hs, hF] with x hx hFx
  simp only [Function.comp_apply, hL] at hx
  exact tendsto_nhds_unique hx (hFx.comp hns.tendsto_atTop)

/-- The two-sequence remainder estimate survives passage to graph limits.
The right side retains the norm of the difference. -/
theorem norm_h3_remainder_sub_le_of_graph_limits
    {r s : ℕ → V} {R S : V}
    (hr : Tendsto r atTop (nhds R)) (hs : Tendsto s atTop (nhds S))
    {Z W Δ : ℕ → ℝ} {z w d C : ℝ}
    (hz : Tendsto Z atTop (nhds z)) (hw : Tendsto W atTop (nhds w))
    (hd : Tendsto Δ atTop (nhds d))
    (h : ∀ᶠ n in atTop, ‖r n - s n‖ ≤ C * (Z n + W n) * Δ n) :
    ‖R - S‖ ≤ C * (z + w) * d :=
  le_of_tendsto_of_tendsto (hr.sub hs).norm
    ((tendsto_const_nhds.mul (hz.add hw)).mul hd) h

#print axioms exists_h3_graph_limit
#print axioms norm_h3_remainder_sub_le_of_graph_limits
end PLaplaceGenus.Wolff
