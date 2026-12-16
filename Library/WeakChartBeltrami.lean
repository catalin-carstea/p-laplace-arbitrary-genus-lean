import MeasuredBeltramiFactors
import WeightedChartGradientBeltrami
import TauCeti.Analysis.Sobolev.W1p.LevelSet

open Filter Set MeasureTheory TopologicalSpace TauCeti Complex
open scoped ENNReal ContDiff Topology InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

variable {Ω : Opens E}

abbrev ChartW12 (Ω : Opens E) := W1p (volume : Measure E) Ω 2

/-- Complex field represented by two real W¹² functions. -/
def weakChartComplexField (u v : ChartW12 Ω) (x : E) : ℂ :=
  Complex.mk (W1p.value u x) (W1p.value v x)

/-- Euclidean coordinate weak derivative of a real pair, regarded as
a complex field. -/
def weakChartComplexPartial (u v : ChartW12 Ω) (i : Fin 2) (x : E) : ℂ :=
  Complex.mk (innerSL ℝ (W1p.gradient u x) (e i)) (innerSL ℝ (W1p.gradient v x) (e i))

def weakChartWirtingerZ (u v : ChartW12 Ω) (x : E) : ℂ :=
  (weakChartComplexPartial u v 0 x - Complex.I * weakChartComplexPartial u v 1 x) / 2

def weakChartWirtingerBarZ (u v : ChartW12 Ω) (x : E) : ℂ :=
  (weakChartComplexPartial u v 0 x + Complex.I * weakChartComplexPartial u v 1 x) / 2

private theorem measurable_mk_complex {F G : E → ℝ} (hF : Measurable F) (hG : Measurable G) :
    Measurable (fun x => Complex.mk (F x) (G x)) := by
  have he : (⇑Complex.equivRealProdCLM.symm ∘ fun x => (F x, G x)) =
      (fun x => Complex.mk (F x) (G x)) := by
    funext x
    apply Complex.ext <;> simp
  rw [← he]
  exact Complex.equivRealProdCLM.symm.continuous.measurable.comp (hF.prodMk hG)

theorem measurable_weakChartComplexField (u v : ChartW12 Ω) :
    Measurable (weakChartComplexField u v) :=
  measurable_mk_complex (Lp.stronglyMeasurable (W1p.value u)).measurable
    (Lp.stronglyMeasurable (W1p.value v)).measurable

private theorem measurable_weakChartComplexPartial (u v : ChartW12 Ω) (i : Fin 2) :
    Measurable (weakChartComplexPartial u v i) := by
  have h : Continuous (fun w : E => innerSL ℝ w (e i)) :=
    (ContinuousLinearMap.apply ℝ ℝ (e i)).continuous.comp (innerSL ℝ).continuous
  exact measurable_mk_complex (h.measurable.comp (Lp.stronglyMeasurable (W1p.gradient u)).measurable)
    (h.measurable.comp (Lp.stronglyMeasurable (W1p.gradient v)).measurable)

theorem measurable_weakChartWirtingerZ (u v : ChartW12 Ω) :
    Measurable (weakChartWirtingerZ u v) :=
  ((measurable_weakChartComplexPartial u v 0).sub
    (measurable_const.mul (measurable_weakChartComplexPartial u v 1))).div_const 2

theorem measurable_weakChartWirtingerBarZ (u v : ChartW12 Ω) :
    Measurable (weakChartWirtingerBarZ u v) :=
  ((measurable_weakChartComplexPartial u v 0).add
    (measurable_const.mul (measurable_weakChartComplexPartial u v 1))).div_const 2

/-- Both weak Wirtinger reads vanish on the full measurable zero set,
including critical sets of positive measure. -/
theorem weakChartWirtinger_ae_zero_on_zero (u v : ChartW12 Ω) :
    ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E), weakChartComplexField u v x = 0 →
      weakChartWirtingerZ u v x = 0 ∧ weakChartWirtingerBarZ u v x = 0 := by
  filter_upwards [W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u 0,
    W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top v 0] with x hu hv
  intro hx
  have hu₀ := hu (congrArg Complex.re hx)
  have hv₀ := hv (congrArg Complex.im hx)
  simp [weakChartWirtingerZ, weakChartWirtingerBarZ, weakChartComplexPartial, hu₀, hv₀,
    show Complex.mk 0 0 = 0 from rfl]

/-- A differential inequality for a W¹² field away from its zero set
therefore gives a measurable Beltrami equation almost everywhere
on the whole domain. -/
theorem exists_weakChartBeltrami_factors_of_nonzero
    (u v : ChartW12 Ω) {k d : ℝ} (hk : 0 ≤ k) (hd : 0 ≤ d)
    (hI : ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E), weakChartComplexField u v x ≠ 0 →
      ‖weakChartWirtingerBarZ u v x‖ ≤
        k * ‖weakChartWirtingerZ u v x‖ + d * ‖weakChartComplexField u v x‖) :
    ∃ μ α : E → ℂ, Measurable μ ∧ Measurable α ∧
      ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E),
        ‖μ x‖ ≤ k ∧ ‖α x‖ ≤ d ∧
          weakChartWirtingerBarZ u v x =
            μ x * weakChartWirtingerZ u v x + α x * weakChartComplexField u v x := by
  let s := {x | ‖weakChartWirtingerBarZ u v x‖ ≤
    k * ‖weakChartWirtingerZ u v x‖ + d * ‖weakChartComplexField u v x‖}
  have hs : ∀ᵐ x ∂(volume : Measure E).restrict (Ω : Set E), x ∈ s := by
    filter_upwards [hI, weakChartWirtinger_ae_zero_on_zero u v] with x hI h0
    by_cases hx : weakChartComplexField u v x = 0
    · obtain ⟨hz, hbar⟩ := h0 hx
      simp [s, hz, hbar, hx]
    · exact hI hx
  obtain ⟨μ, α, hμ, hα, hEq⟩ := exists_measurable_beltrami_factors_of_measurable_inequality
    (Ω := s) (measurable_weakChartComplexField u v) (measurable_weakChartWirtingerZ u v)
    (measurable_weakChartWirtingerBarZ u v) hk hd (fun _ hx => hx)
  exact ⟨μ, α, hμ, hα, hs.mono (fun _ hx => hEq _ hx)⟩

private theorem ae_weak_gradient_fderiv_of_value {V : Opens E} (hV : V ≤ Ω)
    (u : ChartW12 Ω) {f : E → ℝ} (hf : ContDiffOn ℝ 1 f V)
    (hu : W1p.value u =ᵐ[(volume : Measure E).restrict (V : Set E)] f) :
    (fun x => innerSL ℝ (W1p.gradient u x)) =ᵐ[(volume : Measure E).restrict (V : Set E)]
      fderiv ℝ f := by
  have h := ((W1p.hasWeakFDerivOn u).mono hV).congr_ae hu
  exact h.ae_eq_fderiv
    ((hf.continuousOn_fderiv_of_isOpen V.isOpen le_rfl).locallyIntegrableOn V.isOpen.measurableSet)
    (fun x hx => (hf.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt one_ne_zero)

/-- Where the complex field is C¹, its weak and classical Wirtinger
readings agree almost everywhere in the chart. -/
theorem ae_weakChartWirtinger_eq_chartWirtinger_on_contDiff
    {V : Opens E} (hV : V ≤ Ω) (u v : ChartW12 Ω) {f : E → ℂ}
    (hf : ContDiffOn ℝ 1 f V)
    (hu : weakChartComplexField u v =ᵐ[(volume : Measure E).restrict (V : Set E)] f) :
    (weakChartWirtingerZ u v =ᵐ[(volume : Measure E).restrict (V : Set E)] chartWirtingerZ f) ∧
    (weakChartWirtingerBarZ u v =ᵐ[(volume : Measure E).restrict (V : Set E)] chartWirtingerBarZ f) := by
  have hR : ContDiffOn ℝ 1 (fun x => (f x).re) V := Complex.reCLM.contDiff.comp_contDiffOn hf
  have hI : ContDiffOn ℝ 1 (fun x => (f x).im) V := Complex.imCLM.contDiff.comp_contDiffOn hf
  have hRv : W1p.value u =ᵐ[(volume : Measure E).restrict (V : Set E)] fun x => (f x).re :=
    hu.mono fun _ hx => congrArg Complex.re hx
  have hIv : W1p.value v =ᵐ[(volume : Measure E).restrict (V : Set E)] fun x => (f x).im :=
    hu.mono fun _ hx => congrArg Complex.im hx
  have hRgrad := ae_weak_gradient_fderiv_of_value hV u hR hRv
  have hIgrad := ae_weak_gradient_fderiv_of_value hV v hI hIv
  have hP : ∀ᵐ x ∂(volume : Measure E).restrict (V : Set E), ∀ i,
      weakChartComplexPartial u v i x = fderiv ℝ f x (e i) := by
    filter_upwards [hRgrad, hIgrad, ae_restrict_mem (μ := (volume : Measure E)) V.isOpen.measurableSet]
      with x hRx hIx hx
    intro i
    have hfd := (hf.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
    have hRC : fderiv ℝ (fun y => (f y).re) x = Complex.reCLM.comp (fderiv ℝ f x) :=
      (Complex.reCLM.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    have hIC : fderiv ℝ (fun y => (f y).im) x = Complex.imCLM.comp (fderiv ℝ f x) :=
      (Complex.imCLM.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    apply Complex.ext
    · exact congrArg (fun D : E →L[ℝ] ℝ => D (e i)) (hRx.trans hRC)
    · exact congrArg (fun D : E →L[ℝ] ℝ => D (e i)) (hIx.trans hIC)
  constructor
  · filter_upwards [hP] with x hx
    simp only [weakChartWirtingerZ, chartWirtingerZ, hx]
  · filter_upwards [hP] with x hx
    simp only [weakChartWirtingerBarZ, chartWirtingerBarZ, hx]

end PLaplaceGenus

#print axioms PLaplaceGenus.weakChartWirtinger_ae_zero_on_zero
#print axioms PLaplaceGenus.exists_weakChartBeltrami_factors_of_nonzero

#print axioms PLaplaceGenus.ae_weakChartWirtinger_eq_chartWirtinger_on_contDiff
