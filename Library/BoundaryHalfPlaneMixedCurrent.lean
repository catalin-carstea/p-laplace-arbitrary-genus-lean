import BoundaryHalfPlaneContinuity

open MeasureTheory Set Filter Complex
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- The continuous mixed derivative of the cutoff potential, defined up to
the face by the differentiated Fourier symbols. -/
def halfPlaneCutoffMixedDerivative (a b c : ℝ) (g : ℝ → ℂ) (R : ℝ) (q : ℝ × ℝ) : ℂ :=
  let gS := fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ
  let gT := fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ
  let gTS := fun ξ : ℝ => -halfPlaneDecay a b c ξ * gS ξ
  ((halfPlaneCutoffPartial R true q : ℂ) * halfPlaneExtension a b c gT q.2 q.1 +
      (halfPlaneCutoffMixedPartial R q : ℂ) * halfPlaneExtension a b c g q.2 q.1) +
    ((halfPlaneCutoff R q : ℂ) * halfPlaneExtension a b c gTS q.2 q.1 +
      (halfPlaneCutoffPartial R false q : ℂ) * halfPlaneExtension a b c gS q.2 q.1)

theorem continuousOn_halfPlaneCutoffMixedDerivative {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (hgTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * g ξ)))
    (R : ℝ) :
    ContinuousOn (halfPlaneCutoffMixedDerivative a b c g R) closedPhysicalHalfPlane := by
  have h1 := (Complex.continuous_ofReal.comp (continuous_halfPlaneCutoffPartial R true)).continuousOn
    |>.mul (continuousOn_halfPlaneExtension (a := a) (b := b) hc hgT)
  have h2 := (Complex.continuous_ofReal.comp (continuous_halfPlaneCutoffMixedPartial R)).continuousOn
    |>.mul (continuousOn_halfPlaneExtension (a := a) (b := b) hc hg)
  have h3 := (Complex.continuous_ofReal.comp (contDiff_halfPlaneCutoff R).continuous).continuousOn
    |>.mul (continuousOn_halfPlaneExtension (a := a) (b := b) hc hgTS)
  have h4 := (Complex.continuous_ofReal.comp (continuous_halfPlaneCutoffPartial R false)).continuousOn
    |>.mul (continuousOn_halfPlaneExtension (a := a) (b := b) hc hgS)
  exact (h1.add h2).add (h3.add h4)

private theorem hasDerivAt_realCoeff_mul {f : ℝ → ℝ} {g : ℝ → ℂ}
    {x F : ℝ} {G : ℂ} (hf : HasDerivAt f F x) (hg : HasDerivAt g G x) :
    HasDerivAt (fun y => (f y : ℂ) * g y) ((f x : ℂ) * G + (F : ℂ) * g x) x := by
  have h : HasDerivAt (fun y => f y • g y) (f x • G + F • g x) x := hf.smul hg
  rw [hasDerivAt_iff_isLittleO]
  simpa only [Complex.real_smul] using h.isLittleO

theorem hasDerivAt_halfPlaneCutoffDerivativeTrace_tangent_inward {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (hgTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * g ξ)))
    (R S : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (fun t => halfPlaneCutoffDerivativeTrace a b c g R true (t, S))
      (halfPlaneCutoffMixedDerivative a b c g R (T, S)) T := by
  have h1 := hasDerivAt_realCoeff_mul (hasDerivAt_halfPlaneCutoffPartial_tangent_inward R T S)
    (hasDerivAt_halfPlaneExtension_inward hc hg hgT S hT)
  have h2 := hasDerivAt_realCoeff_mul (hasDerivAt_halfPlaneCutoff_inward R T S)
    (hasDerivAt_halfPlaneExtension_inward hc hgS hgTS S hT)
  exact h1.add h2

theorem hasDerivAt_halfPlaneCutoffDerivativeTrace_inward_tangent {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (hgTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * g ξ)))
    (R S : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    HasDerivAt (fun s => halfPlaneCutoffDerivativeTrace a b c g R false (T, s))
      (halfPlaneCutoffMixedDerivative a b c g R (T, S)) S := by
  let gST := fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * (-halfPlaneDecay a b c ξ * g ξ)
  have hST : gST = fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * g ξ) := by
    funext ξ
    dsimp [gST]
    ring
  have hgST : Integrable gST := hST ▸ hgTS
  have h1 := hasDerivAt_realCoeff_mul (hasDerivAt_halfPlaneCutoffPartial_inward_tangent R T S)
    (hasDerivAt_halfPlaneExtension_tangent (a := a) (b := b) hc hg hgS S hT)
  have h2 := hasDerivAt_realCoeff_mul (hasDerivAt_halfPlaneCutoff_tangent R T S)
    (hasDerivAt_halfPlaneExtension_tangent (a := a) (b := b) hc hgT hgST S hT)
  have heq : halfPlaneCutoffMixedDerivative a b c g R (T, S) =
      ((halfPlaneCutoffPartial R false (T, S) : ℂ) *
        halfPlaneExtension a b c (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ) S T +
          (halfPlaneCutoffMixedPartial R (T, S) : ℂ) * halfPlaneExtension a b c g S T) +
        ((halfPlaneCutoff R (T, S) : ℂ) * halfPlaneExtension a b c gST S T +
          (halfPlaneCutoffPartial R true (T, S) : ℂ) *
            halfPlaneExtension a b c (fun ξ => -halfPlaneDecay a b c ξ * g ξ) S T) := by
    dsimp only [halfPlaneCutoffMixedDerivative]
    rw [hST]
    ring
  rw [heq]
  exact h1.add h2

/-- The true cutoff stream current in chart order, including its continuous
inward boundary extension. -/
def halfPlaneCutoffStreamChartCurrent (a b c : ℝ) (g : ℝ → ℂ) (R : ℝ) (q : ℝ × ℝ) : ℂ × ℂ :=
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  (-halfPlaneCutoffDerivativeTrace a b c m R true q,
    halfPlaneCutoffDerivativeTrace a b c m R false q)

theorem halfPlaneCutoffStreamChartCurrent_eq {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (R : ℝ) {q : ℝ × ℝ} (hq : 0 < q.1) :
    halfPlaneCutoffStreamChartCurrent a b c g R q =
      (halfPlaneCutoffStreamFlux a b c g R q.2 q.1).swap := by
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  have hmT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgT
  dsimp only [halfPlaneCutoffStreamChartCurrent, halfPlaneCutoffStreamFlux, Prod.swap]
  rw [halfPlaneCutoffDerivativeTrace_tangent_eq hc
    (integrable_streamSymbol_mul a b c hg) hmS R (show q ∈ closedPhysicalHalfPlane from hq.le),
    halfPlaneCutoffDerivativeTrace_inward_eq hc (integrable_streamSymbol_mul a b c hg) hmT R hq]

/-- In normal-first coordinates the partials of the two current components
cancel pointwise in the interior. -/
theorem halfPlaneCutoffStreamChartCurrent_div_free {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * g ξ))
    (hgTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * g ξ)))
    (R S : ℝ) {T : ℝ} (hT : 0 < T) :
    let J := halfPlaneCutoffStreamChartCurrent a b c g R
    let H := halfPlaneCutoffMixedDerivative a b c (fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ)
      R (T, S)
    HasDerivAt (fun t => (J (t, S)).1) (-H) T ∧
      HasDerivAt (fun s => (J (T, s)).2) H S := by
  intro J H
  let m := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  have hm := integrable_streamSymbol_mul a b c hg
  have hmS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgS
  have hmT : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * m ξ) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgT
  have hmTS : Integrable (fun ξ : ℝ => -halfPlaneDecay a b c ξ * ((Complex.I * (ξ : ℂ)) * m ξ)) := by
    simpa only [m, mul_assoc, mul_left_comm] using integrable_streamSymbol_mul a b c hgTS
  exact ⟨(hasDerivAt_halfPlaneCutoffDerivativeTrace_tangent_inward hc hm hmS hmT hmTS R S hT).neg,
    hasDerivAt_halfPlaneCutoffDerivativeTrace_inward_tangent hc hm hmS hmT hmTS R S hT.le⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlaneCutoffStreamChartCurrent_eq
#print axioms PLaplaceGenus.halfPlaneCutoffStreamChartCurrent_div_free
