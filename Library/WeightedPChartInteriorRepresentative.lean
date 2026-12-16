import WeakWeightedPChartActualOffCriticalC3
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Matrix
open scoped ContDiff ENNReal Gradient Distributions Matrix.Norms.Elementwise Topology

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 4200000 in
/-- Patch the actual interior representatives of a weighted weak solution into
one representative on the full chart patch, which may approach a flat face. -/
theorem exists_interior_representative_of_weighted_pChartFlux
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {U : Opens E} {A : E → Mat₂} (hA : ContDiffOn ℝ 3 A U)
    (hpos : ∀ x ∈ U, (A x).PosDef)
    (u : W1p Vol U (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(U, ℝ), ∫ x in (U : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0) :
    ∃ v : E → ℝ, ContDiffOn ℝ 1 v U ∧
      (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] v ∧
      (W1p.gradient u : E → E) =ᵐ[(Vol).restrict (U : Set E)] ∇ v ∧
      ContDiffOn ℝ 3 v ((U : Set E) ∩ {x | ∇ v x ≠ 0}) := by
  classical
  have hlocal (z : U) : ∃ r > 0, closedBall z.val r ⊆ (U : Set E) :=
    nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds z.property)
  choose r hr hball using hlocal
  let B (z : U) := ball z.val (r z / 32)
  have hBU (z : U) : B z ⊆ U :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith [hr z])).trans (hball z))
  have hzB (z : U) : z.val ∈ B z := mem_ball_self (div_pos (hr z) (by norm_num))
  choose v hv hvEq hvG hv₃ using fun z : U =>
    exists_contDiffOn_one_and_contDiffOn_three_offCritical_of_weak_weightedPChartFlux
      hp hA hpos u hweak (hr z) (hball z)
  let f (x : E) := if hx : x ∈ U then v ⟨x, hx⟩ x else 0
  have heq (i j : U) : EqOn (v i) (v j) (B i ∩ B j) := by
    refine Measure.eqOn_open_of_ae_eq (μ := Vol) ?_ (isOpen_ball.inter isOpen_ball)
      ((hv i).continuousOn.mono inter_subset_left) ((hv j).continuousOn.mono inter_subset_right)
    exact ((hvEq i).filter_mono (ae_mono (Measure.restrict_mono_set Vol inter_subset_left))).symm.trans
      ((hvEq j).filter_mono (ae_mono (Measure.restrict_mono_set Vol inter_subset_right)))
  have hfex (i : U) : EqOn f (v i) (B i) := by
    intro x hx
    have hU : x ∈ U := hBU i hx
    change (if hxU : x ∈ U then v ⟨x, hxU⟩ x else 0) = _
    rw [dite_eq_left hU]
    exact heq ⟨x, hU⟩ i ⟨hzB ⟨x, hU⟩, hx⟩
  have hflocal (x : U) : f =ᶠ[𝓝 x.val] v x := by
    filter_upwards [show B x ∈ 𝓝 x.val from isOpen_ball.mem_nhds (hzB x)] with y hy
    exact hfex x hy
  have hC : ContDiffOn ℝ 1 f U := fun x hx => by
    let z : U := ⟨x, hx⟩
    exact (((hv z).contDiffAt (isOpen_ball.mem_nhds (hzB z))).congr_of_eventuallyEq
      (hflocal z)).contDiffWithinAt
  have hcover : (U : Set E) ⊆ ⋃ z : U, B z := fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzB ⟨z, hz⟩⟩
  obtain ⟨t, ht, htcover⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set E)).elim_countable_subcover
    B (fun _ => isOpen_ball) hcover
  have hAE : (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] f := by
    apply ae_mono (Measure.restrict_mono_set Vol htcover)
    apply (ae_eq_restrict_biUnion_iff _ ht _ _).2
    intro z _
    exact (hvEq z).trans ((ae_restrict_mem (μ := Vol) (isOpen_ball.measurableSet : MeasurableSet (B z))).mono
      (fun x hx => (hfex z hx).symm))
  refine ⟨f, hC, hAE, W1p.gradient_ae_eq_of_contDiffOn u hC hAE, ?_⟩
  intro x hx
  let z : U := ⟨x, hx.1⟩
  have hdx : ∇ f x = ∇ (v z) x := by
    unfold gradient
    rw [(hflocal z).fderiv_eq]
  have hcrit : ∇ (v z) x ≠ 0 := fun h => hx.2 (hdx.trans h)
  have hlocalOpen : IsOpen (B z ∩ {y | ∇ (v z) y ≠ 0}) := by
    have hg : ContinuousOn (∇ (v z)) (B z) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
        ((hv z).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
    exact hg.isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  exact (((hv₃ z).contDiffAt (hlocalOpen.mem_nhds ⟨hzB z, hcrit⟩)).congr_of_eventuallyEq
    (hflocal z)).contDiffWithinAt

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_interior_representative_of_weighted_pChartFlux
