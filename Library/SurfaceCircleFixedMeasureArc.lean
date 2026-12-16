import SurfaceCircleFixedMeasure

noncomputable section

open Function MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace PLaplaceGenus

variable {N κ : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N]
    [Fintype κ]

set_option maxHeartbeats 5500000 in
/-- On a physical window belonging to one component, an injective
parameter branch inside some period represents the restriction of this
fixed measure exactly. -/
theorem circleComponentMeasuredBoundary_restrict_arc
    (e : κ → Circle → N) (he : ∀ i, Continuous (e i))
    (density : κ → Circle → ℝ≥0) (hdensity : ∀ i, Continuous (density i))
    (j : κ) (b : ℝ) {W : Set N} (hW : MeasurableSet W)
    {T : Set ℝ} (hT : T ⊆ Ioc b (b + 1))
    (letQ : κ → ℝ → N) (hQ : ∀ i t, letQ i t = e i (Circle.exp ((2 * Real.pi) * t)))
    (hInj : InjOn (letQ j) (Ioc b (b + 1))) (hImg : letQ j '' T = W)
    (hDis : ∀ i, i ≠ j → Disjoint (range (e i)) W) :
    (circleComponentMeasuredBoundary e density).restrict W =
      Measure.map (letQ j) ((volume.restrict T).withDensity
        (fun t => (density j (Circle.exp ((2 * Real.pi) * t)) : ℝ≥0∞))) := by
  classical
  have hMeas (i : κ) : Measurable (letQ i) := by
    rw [show letQ i = (fun t : ℝ => e i (Circle.exp ((2 * Real.pi) * t))) from funext (hQ i)]
    exact ((he i).comp (isLocalHomeomorph_circleExp.continuous.comp (continuous_const.mul continuous_id))).measurable
  rw [circleComponentMeasuredBoundary_eq_period e he density hdensity (fun _ => b)]
  let ν (i : κ) := (volume.restrict (Ioc b (b + 1))).withDensity
    (fun t => (density i (Circle.exp ((2 * Real.pi) * t)) : ℝ≥0∞))
  have hmap (i : κ) : (fun t : ℝ => e i (Circle.exp ((2 * Real.pi) * t))) = letQ i :=
    (funext (hQ i)).symm
  simp_rw [hmap]
  change (Measure.restrictₗ W) (∑ i, Measure.map (letQ i) (ν i)) = _
  rw [map_sum]
  simp only [Measure.restrictₗ_apply]
  rw [Finset.sum_eq_single j]
  · dsimp only [ν]
    rw [Measure.restrict_map (hMeas j) hW, restrict_withDensity (hMeas j hW), Measure.restrict_restrict (hMeas j hW)]
    have hSets : letQ j ⁻¹' W ∩ Ioc b (b + 1) = T := by
      ext t
      constructor
      · rintro ⟨htW, htD⟩
        have hx : letQ j t ∈ letQ j '' T := hImg.symm ▸ htW
        obtain ⟨r, hr, heq⟩ := hx
        exact ((hInj (hT hr) htD heq) ▸ hr)
      · intro ht
        exact ⟨hImg ▸ mem_image_of_mem _ ht, hT ht⟩
    rw [hSets]
  · intro i _ hi
    dsimp only [ν]
    rw [Measure.restrict_map (hMeas i) hW]
    have he : letQ i ⁻¹' W = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun t ht =>
      disjoint_left.mp (hDis i hi) ⟨_, (hQ i t).symm⟩ ht)
    rw [he, Measure.restrict_empty, Measure.map_zero]
  · simp

omit [TopologicalSpace N] [BorelSpace N] in
/-- Continuous densities on the compact component circles give a finite
measure, with no additional bounds supplied by the caller. -/
theorem isFiniteMeasure_circleComponentMeasuredBoundary
    (e : κ → Circle → N) (density : κ → Circle → ℝ≥0)
    (hdensity : ∀ i, Continuous (density i)) :
    IsFiniteMeasure (circleComponentMeasuredBoundary e density) := by
  let ν := fun i => (volume : Measure UnitAddCircle).withDensity
    (fun z => (density i (AddCircle.toCircle z) : ℝ≥0∞))
  let (i : κ) : IsFiniteMeasure (ν i) := by
    obtain ⟨C, hC⟩ := (isCompact_range (hdensity i)).bddAbove
    apply isFiniteMeasure_withDensity
    refine ne_of_lt ((lintegral_mono (g := fun _ => (C : ℝ≥0∞)) (fun z => ?_)).trans_lt ?_)
    · change (density i (AddCircle.toCircle z) : ℝ≥0∞) ≤ (C : ℝ≥0∞)
      exact_mod_cast hC (mem_range_self (AddCircle.toCircle z))
    · rw [lintegral_const, UnitAddCircle.measure_univ, mul_one]
      exact ENNReal.coe_lt_top
  unfold circleComponentMeasuredBoundary
  change IsFiniteMeasure (∑ i, Measure.map (e i ∘ (@AddCircle.toCircle 1)) (ν i))
  infer_instance

/-- Strictly positive circle densities and the covering component maps
give positive measure to every nonempty open physical boundary window. -/
theorem isOpenPosMeasure_circleComponentMeasuredBoundary
    (e : κ → Circle → N) (he : ∀ i, Continuous (e i))
    (hCover : ∀ x, ∃ i z, e i z = x)
    (density : κ → Circle → ℝ≥0) (hdensity : ∀ i, Continuous (density i))
    (hpos : ∀ i z, 0 < density i z) :
    (circleComponentMeasuredBoundary e density).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨x,hx⟩ := hne
  obtain ⟨i,z,hz⟩ := hCover x
  let Q : UnitAddCircle → N := e i ∘ AddCircle.toCircle
  let D := fun y : UnitAddCircle => (density i (AddCircle.toCircle y) : ℝ≥0∞)
  have hQ := (he i).comp (@AddCircle.continuous_toCircle 1)
  have hD : Measurable D := ((hdensity i).comp AddCircle.continuous_toCircle).measurable.coe_nnreal_ennreal
  let ν (j : κ) := Measure.map (e j ∘ (@AddCircle.toCircle 1))
    ((volume : Measure UnitAddCircle).withDensity
      (fun y => (density j (AddCircle.toCircle y) : ℝ≥0∞)))
  have hle : ν i ≤ circleComponentMeasuredBoundary e density := by
    unfold circleComponentMeasuredBoundary
    rw [← Measure.sum_fintype]
    exact Measure.le_sum ν i
  have hν : ν i U ≠ 0 := by
    change Measure.map Q (volume.withDensity D) U ≠ 0
    rw [Measure.map_apply hQ.measurable hU.measurableSet]
    intro hz0
    have hz1 := (withDensity_apply_eq_zero (μ := (volume : Measure UnitAddCircle))
      (s := Q ⁻¹' U) hD).1 hz0
    have hFull : {y | D y ≠ 0} = univ := by
      ext y
      exact ⟨fun _ => mem_univ _, fun _ => by
        change (density i (AddCircle.toCircle y) : ℝ≥0∞) ≠ 0
        exact_mod_cast (hpos i (AddCircle.toCircle y)).ne'⟩
    rw [hFull, univ_inter] at hz1
    apply (hU.preimage hQ).measure_ne_zero (volume : Measure UnitAddCircle) _ hz1
    obtain ⟨y,hy⟩ := (AddCircle.homeomorphCircle (by norm_num : (1 : ℝ) ≠ 0)).surjective z
    rw [AddCircle.homeomorphCircle_apply] at hy
    exact ⟨y, show Q y ∈ U by simp only [Q, Function.comp_apply, hy, hz, hx]⟩
  exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hν) (hle U))

#print axioms isFiniteMeasure_circleComponentMeasuredBoundary
#print axioms isOpenPosMeasure_circleComponentMeasuredBoundary
#print axioms circleComponentMeasuredBoundary_restrict_arc

end PLaplaceGenus
