import SurfaceChartLift
import SurfaceSmoothTraceValues
import WeakDerivativeCompactChain

open Function Filter MeasureTheory Set Metric TopologicalSpace Topology TauCeti
open scoped ENNReal ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev H := normalHalfSpace (E := ℝ) 0
local notation "Vol" => (volume : Measure NormalPlane)

/-- The actual half-space trace reads a local C¹ representative on the
face portion of any open window with compact closure in its domain. -/
theorem halfSpaceTrace_eq_local_boundary_value_of_contDiffOn
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {W O K : Set NormalPlane} (hW : IsOpen W) (hO : IsOpen O)
    (hK : IsCompact K) (hOK : O ⊆ K) (hKW : K ⊆ W)
    (u : W1p Vol H p) {f : NormalPlane → ℝ} (hf : ContDiffOn ℝ 1 f W)
    (hu : ∀ᵐ x ∂(Vol).restrict (H : Set NormalPlane), x ∈ O → W1p.value u x = f x) :
    ∀ᵐ y ∂(volume.restrict {y : ℝ | WithLp.toLp 2 (0, y) ∈ O}),
      W1p.halfSpaceTrace hp 0 u y = f (WithLp.toLp 2 (0, y)) := by
  obtain ⟨F, hF, hFc, he⟩ := exists_contDiff_one_hasCompactSupport_eventuallyEq_of_compact hK hW hKW hf
  have hmemF : MemLp F p ((Vol).restrict (H : Set NormalPlane)) :=
    (hF.continuous.memLp_of_hasCompactSupport hFc).mono_measure Measure.restrict_le_self
  have hmemDF : MemLp (fderiv ℝ F) p ((Vol).restrict (H : Set NormalPlane)) :=
    ((hF.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hFc.fderiv ℝ)).mono_measure Measure.restrict_le_self
  obtain ⟨w, hw, _⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
    hmemF hmemDF (hF.contDiffOn.hasWeakFDerivOn_fderiv (Ω := H))
  have huv : ∀ᵐ x ∂(Vol).restrict (H : Set NormalPlane), x ∈ O → W1p.value u x = W1p.value w x := by
    filter_upwards [hu, hw] with x hx hxw hxO
    exact (hx hxO).trans (((he x (hOK hxO)).self_of_nhds).symm.trans hxw.symm)
  have htrace := halfSpaceTrace_ae_eq_of_values_open hp hO huv
  have hwTrace := W1p.halfSpaceTrace_apply_ae_of_continuousOn hp 0
    (hF.continuous.continuousOn) hw
  filter_upwards [htrace, ae_restrict_of_ae (s := {y : ℝ | WithLp.toLp 2 (0,y) ∈ O}) hwTrace,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (hO.preimage (by fun_prop)).measurableSet]
    with y h₁ h₂ hy
  exact h₁.trans (h₂.trans (he _ (hOK hy)).self_of_nhds)

end PLaplaceGenus

#print axioms PLaplaceGenus.halfSpaceTrace_eq_local_boundary_value_of_contDiffOn
