import AtlasSingularConductivityGraph
import SurfaceLiftContinuity
import SuppliedTraceGraph

open Filter Matrix MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Manifold ContDiff InnerProductSpace BigOperators

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num
local instance : TopologicalSpace.PseudoMetrizableSpace Mat₂ :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))
local instance : SecondCountableTopology Mat₂ :=
  inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))

variable {M ι K : Type*} [TopologicalSpace M] [T2Space M] [PreconnectedSpace M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hp₂.ne_top
local notation "V₂" => SobolevChartFamily.compatibleSubmodule (p := 2) a two_ne_top
local notation "T₂" => surfaceBoundaryTraceL c hc horient (p := 2) one_lt_two two_ne_top

include hp in
set_option maxHeartbeats 14000000 in
set_option synthInstance.maxHeartbeats 260000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a finite-dimensional family of admissible lifts, the singular
conductivity minimum is a quadratic form of the trace parameter and has
a unique compatible W¹² minimizer depending continuously and linearly on it. -/
theorem exists_surfaceSingular_quadraticProjection
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ)
    (hσpos : ∀ x, 0 < σ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u : Vp) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ i, ∀ᵐ x ∂(a).chartMeasure i,
      Real.sqrt (lengthSq (g.coeff i x) (WithLp.ofLp (W1p.gradient (u.1 i) x))) ≤ R)
    (L : K →L[ℝ] V₂) :
    let part := surfaceWeightedPartition c hc horient g σ ρ hρ
    let Q := (a).singularChartDensity hp₂.ne_top part u
    let admissible := fun z : V₂ =>
      (∀ i, ∀ᵐ x ∂(a).chartMeasure i, W1p.gradient (u.1 i) x = 0 → W1p.gradient (z.1 i) x = 0) ∧
        (∀ i, Integrable (Q z i) ((a).chartMeasure i))
    let E := fun z : V₂ => ∑ i, ∫ x, Q z i x ∂(a).chartMeasure i
    (∀ k, admissible (L k)) →
    ∃ (q : QuadraticForm ℝ K) (v : K →L[ℝ] V₂),
      (∀ k, admissible (v k) ∧ T₂ (v k) = T₂ (L k) ∧ q k = E (v k)) ∧
      ∀ k z, admissible z → T₂ z = T₂ (L k) →
        q k ≤ E z ∧ (E z = q k ↔ z = v k) := by
  intro part Q admissible E hL
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp₂.ne_top hp
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono two_ne_top hp₂
  obtain ⟨fields, hG, hw, hFields⟩ := exists_surfaceGradientFields_ae c hc horient 2
    zero_lt_two g σ hσ (fun x => (hσpos x).le) ρ hρ
  obtain ⟨coeff, hcoeff, hpositive, hdom⟩ :=
    compact_surface_coefficients c hc g.coeff g.continuousOn g.posDef σ hσ hσpos
  have ha (i : ι) : ∀ᵐ x ∂(a).chartMeasure i, (part.original i x, part.metric i x) ∈ coeff := by
    filter_upwards [ae_restrict_mem (c i).domain.isOpen.measurableSet] with x hx
    exact hdom i x hx
  have hGm (i : ι) : AEStronglyMeasurable (part.metric i) ((a).chartMeasure i) :=
    ((g.continuousOn i).mono ((c i).domain_subset_coordinateClosure (hc i))).aestronglyMeasurable
      (c i).domain.isOpen.measurableSet
  have hwm (i : ι) : AEStronglyMeasurable (part.weighted i) ((a).chartMeasure i) := by
    have hh : ContinuousOn (part.weighted i) (c i).coordinateClosure :=
      ((ρ i).property.continuous.mul hσ).comp_continuousOn (c i).continuousOn_coordinateClosure_inverse
    exact (hh.mono ((c i).domain_subset_coordinateClosure (hc i))).aestronglyMeasurable
      (c i).domain.isOpen.measurableSet
  let Γ := (a).singularVariationGraph hp₂.ne_top part u
  have hΓ : IsClosed (Γ : Set (V₂ × PiLp 2 (fun i => (a).ChartLp 2 i))) := (a).isClosed_singularVariationGraph hp₂.ne_top part u hwm hGm
  let : CompleteSpace V₂ := (a).completeSpace_compatibleSubmodule two_ne_top
  have hex (z : V₂) : (∃! y, (z, y) ∈ Γ) ↔ admissible z := by
    rw [(a).existsUnique_singularVariationGraph_iff hp₂.ne_top hpR hp₂R part u z hwm hGm hw hG]
    rw [(a).mem_criticalVanishing hp₂.ne_top]
  have hn (z : Γ) : ‖z.val.2‖ ^ (2 : ℕ) = E z.val.1 :=
    (a).singularVariationGraph_norm_sq hp₂.ne_top hpR hp₂R part u z hw hG
  obtain ⟨B, hB⟩ := (a).exists_raw_gradient_le_singularVariationGraph hp₂.ne_top hpR hp₂R part u
    fields hcoeff hpositive ha hw hFields hR hbound
  obtain ⟨C, hC⟩ := exists_poincare_of_surfaceTrace_zero one_lt_two two_ne_top c hc horient hinner root hroot
  have hcoerc (z : Γ) (hz : T₂ z.val.1 = 0) : ‖z.val.1‖ ≤ ((C * B : ℝ≥0) : ℝ) * ‖z.val.2‖ := by
    rw [NNReal.coe_mul, mul_assoc]
    exact (hC z.val.1 hz).trans (mul_le_mul_of_nonneg_left (hB z) C.coe_nonneg)
  obtain ⟨q, v, hv, hmin⟩ := exists_supplied_trace_quadraticProjection Γ hΓ T₂ L
    (fun k => ((hex (L k)).mpr (hL k)).exists) (C * B) hcoerc
  let V := ((ContinuousLinearMap.fst ℝ V₂ _).comp Γ.subtypeL).comp v
  refine ⟨q, V, ?_, ?_⟩
  · intro k
    have hx : admissible (v k).val.1 := by
      have hg := (v k).property
      refine ⟨?_, (a).integrable_singularChartDensity_of_mem_graph hp₂.ne_top hpR hp₂R part u
        (v k) hw hG⟩
      exact ((a).mem_criticalVanishing hp₂.ne_top u _).mp
        (((a).mem_singularVariationGraph hp₂.ne_top part u _).mp hg).1
    exact ⟨hx, (hv k).1, (hv k).2.trans (hn (v k))⟩
  · intro k z hz hzT
    obtain ⟨y, hy, hUy⟩ := (hex z).mpr hz
    let z' : Γ := ⟨(z, y), hy⟩
    have h := hmin k z' hzT
    exact ⟨h.1.trans_eq (hn z'), by
      rw [← hn z']
      constructor
      · intro hzQ
        exact congrArg (fun w : Γ => w.val.1) (h.2.2.mp hzQ)
      · intro heq
        have hqv := (hv k).2.trans (hn (v k))
        change z = (v k).val.1 at heq
        rw [hn z']
        exact (congrArg E heq).trans hqv.symm⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSingular_quadraticProjection
