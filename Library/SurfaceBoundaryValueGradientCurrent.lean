import SurfaceChartLocalCovector
import WeightedChartFluxFactor
import FactoredGradientFlux
import ConjugateChartWirtinger
import Proof.FoundationSupplement.TauCeti.MeasureTheory.Function.LocalRepresentative

open Filter Function MeasureTheory Set TopologicalSpace TauCeti Matrix
open scoped ENNReal ContDiff Gradient InnerProductSpace Matrix.Norms.Elementwise Topology

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev E := ChartPlane
private abbrev F := NormalPlane
private abbrev i := chartToNormalPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)

set_option maxHeartbeats 4700000 in
/-- The chosen (C^1) face representative and the chosen interior
representative of the same Sobolev value give the same actual gradient
and weighted p-current on their common interior. The face formulas
extend both fields continuously across the flat face, including at
critical points. -/
theorem boundary_value_gradient_current_compatible
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    {P : ℝ≥0∞} [Fact (1 ≤ P)] (u : W1p Vol c.domain P)
    {v : E → ℝ} (hv : ContDiffOn ℝ 1 v c.domain)
    (hvu : (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (c.domain : Set E)] v)
    {B : Set F} (hB : IsOpen B) {f : F → ℝ} (hf : ContDiffOn ℝ 1 f B)
    (hfu : ∀ᵐ x ∂(Vol).restrict (c.domain : Set E), i x ∈ B → W1p.value u x = f (i x))
    {p : ℝ} (hp : 1 < p) {A : E → Mat₂}
    (hA : ContinuousOn A (i ⁻¹' B)) (hpos : ∀ x ∈ i ⁻¹' B, (A x).PosDef) :
    let Q := i ⁻¹' B
    let Z := (c.domain : Set E) ∩ Q
    let G := fun x => chartDifferential (f ∘ i) x
    let J := fun x => WithLp.toLp 2 (pChartFlux p (A x) (G x))
    EqOn v (f ∘ i) Z ∧
      EqOn (chartDifferential v) G Z ∧
      ContinuousOn G Q ∧ ContinuousOn J Q ∧
      EqOn (fun x => WithLp.toLp 2 (pChartFlux p (A x) (chartDifferential v x))) J Z ∧
      (∀ᵐ x ∂(Vol).restrict (c.domain : Set E), i x ∈ B →
        WithLp.ofLp (W1p.gradient u x) = G x ∧
        WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x))) = J x) := by
  intro Q Z G J
  have hQ : IsOpen Q := hB.preimage i.continuous
  have hZ : IsOpen Z := c.domain.isOpen.inter hQ
  have hFace : ContDiffOn ℝ 1 (f ∘ i) Q :=
    hf.comp i.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ hx => hx)
  have ha : (f ∘ i) =ᵐ[(Vol).restrict Z] v := by
    have h := (ae_restrict_iff' hQ.measurableSet).2 hfu
    rw [Measure.restrict_restrict hQ.measurableSet, Set.inter_comm] at h
    have h' : (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict Z] (f ∘ i) := h
    exact h'.symm.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hvu)
  have hEq : EqOn v (f ∘ i) Z := Measure.eqOn_open_of_ae_eq ha.symm hZ
    (hv.continuousOn.mono inter_subset_left) (hFace.continuousOn.mono inter_subset_right)
  have hEqD : EqOn (chartDifferential v) G Z := by
    intro x hx
    have he := hEq.eventuallyEq_of_mem (hZ.mem_nhds hx)
    exact congrArg (fun D : E →L[ℝ] ℝ => fun k => D (e k)) (he.fderiv_eq (𝕜 := ℝ))
  have hGrad : ContinuousOn (∇ (f ∘ i)) Q :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hFace.continuousOn_fderiv_of_isOpen hQ le_rfl)
  have hRead (v : E → ℝ) (x : E) : WithLp.ofLp (∇ v x) = chartDifferential v x := by
    funext k
    change (∇ v x) k = fderiv ℝ v x (e k)
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm, EuclideanSpace.basisFun_inner]
  have hG : ContinuousOn G Q := by
    refine ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).continuous.comp_continuousOn hGrad).congr ?_
    intro x hx
    exact (hRead _ _).symm
  let L := pChartFluxFactor ∘ A
  have hL : ContinuousOn L Q :=
    (contDiffOn_pChartFluxFactor (n := 1)).continuousOn.comp hA
      (fun x hx => ⟨(hpos x hx).diag_pos, (hpos x hx).det_pos⟩)
  have hJ₀ : ContinuousOn (fun x => factoredGradientFlux (p - 2) (L x) (∇ (f ∘ i) x)) Q := by
    have hL' := ContinuousLinearMap.adjoint.continuous.comp_continuousOn hL
    have hr := (continuous_radialGradientPower (E := E) (by linarith : -1 < p - 2)).comp_continuousOn
      (hL.clm_apply hGrad)
    exact hL'.clm_apply hr
  have hJ : ContinuousOn J Q := hJ₀.congr fun x hx => by
    change J x = factoredGradientFlux (p - 2) (pChartFluxFactor (A x)) (∇ (f ∘ i) x)
    rw [factoredGradientFlux_pChartFluxFactor p (hpos x hx)]
    exact congrArg (fun w => WithLp.toLp 2 (pChartFlux p (A x) w)) (hRead _ _).symm
  refine ⟨hEq, hEqD, hG, hJ, ?_, ?_⟩
  · intro x hx
    exact congrArg (fun w => WithLp.toLp 2 (pChartFlux p (A x) w)) (hEqD hx)
  · have ha := c.ae_chartCovector_eq_of_local_contDiffOn u hB Subset.rfl hf hfu
    filter_upwards [ha] with x hx h
    have hGx := (hx h).trans (hRead _ _)
    exact ⟨hGx, congrArg (fun w => WithLp.toLp 2 (pChartFlux p (A x) w)) hGx⟩

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.boundary_value_gradient_current_compatible
