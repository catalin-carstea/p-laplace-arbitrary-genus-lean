import ChartFluxLoopWinding
import WeakWeightedPChartInteriorCriticalIndex
import WeakWeightedPChartSubquadraticC1

open Filter Set Function TopologicalSpace TauCeti Metric Matrix unitInterval Complex
open scoped Topology ContDiff Gradient ComplexConjugate Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane

/-- An isolated zero of the ordinary ordered chart gradient with
strictly negative winding on every sufficiently small positive circle. -/
def HasNegativeChartCriticalIndex (V : Set E) (v : E → ℝ) (x : E) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ r > 0, closedBall x r ⊆ V ∧
    (∀ y ∈ closedBall x r, chartDifferential v y = 0 ↔ y = x) ∧
    ∀ ρ > 0, ρ ≤ r → ∃ f : C(I, ℂ),
      (∀ t, let y := chartComplexIso.symm (planarCirclePath (chartComplexIso x) ρ t)
        f t = Complex.mk (chartDifferential v y 0) (chartDifferential v y 1)) ∧
      ∃ hp : f 0 = f 1, ∃ h₀ : ∀ t, f t ≠ 0, complexLoopWinding f hp h₀ = -(m : ℤ)

theorem chartDifferential_zero_iff_gradient_zero (v : E → ℝ) (x : E) :
    chartDifferential v x = 0 ↔ ∇ v x = 0 := by
  rw [← chartComplexGradient_eq_zero_iff, chartComplexGradient_eq_conjugateChartIso_gradient,
    map_eq_zero_iff _ conjugateChartIso.injective]

theorem chartComplexIso_gradient_eq_coordinate (v : E → ℝ) (x : E) :
    chartComplexIso (∇ v x) = Complex.mk (chartDifferential v x 0) (chartDifferential v x 1) := by
  have h := conj_chartComplexGradient v x
  rw [chartComplexGradient_eq_conjugateChartIso_gradient] at h
  change conj (conj (chartComplexIso (∇ v x))) = _ at h
  rwa [Complex.conj_conj] at h

theorem weakChartQuarterTurn_injective : Injective weakChartQuarterTurn := by
  intro x y h
  have hh := congrArg weakChartQuarterTurn h
  rwa [weakChartQuarterTurn_square, weakChartQuarterTurn_square, neg_inj] at hh

theorem weightedPChartFlux_eq_zero_iff {A : Mat₂} (hA : A.PosDef) (p : ℝ) (v : E) :
    WithLp.toLp 2 (pChartFlux p A (WithLp.ofLp v)) = 0 ↔ v = 0 := by
  constructor
  · intro h
    by_contra hv
    have hp := re_pChartFlux_div_pos hA p hv
    simp [h] at hp
  · intro hv
    simp [hv, pChartFlux]

private def HasNegativeChartFieldIndex (V : Set E) (a : E → E) (x : E) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ r > 0, closedBall x r ⊆ V ∧
    (∀ y ∈ closedBall x r, a y = 0 ↔ y = x) ∧
    ∀ ρ > 0, ρ ≤ r → ∃ f : C(I, ℂ),
      (∀ t, f t = chartComplexIso (a (chartComplexIso.symm (planarCirclePath (chartComplexIso x) ρ t)))) ∧
      ∃ hp : f 0 = f 1, ∃ h₀ : ∀ t, f t ≠ 0, complexLoopWinding f hp h₀ = -(m : ℤ)

private theorem negativeChartFieldIndex_iff_gradient (V : Set E) (v : E → ℝ) (x : E) :
    HasNegativeChartFieldIndex V (∇ v) x ↔ HasNegativeChartCriticalIndex V v x := by
  unfold HasNegativeChartFieldIndex HasNegativeChartCriticalIndex
  simp only [chartComplexIso_gradient_eq_coordinate, chartDifferential_zero_iff_gradient_zero]

set_option maxHeartbeats 2000000 in
private theorem negativeChartFieldIndex_transfer_from_dual
    {V : Opens E} {a b : E → E} (ha : ContinuousOn a V) (hb : ContinuousOn b V)
    {q : ℝ} (hq : 1 < q) {B : E → Mat₂} (hB : ContinuousOn B V) (hpos : ∀ y ∈ V, (B y).PosDef)
    (hflux : ∀ y ∈ V, weakChartQuarterTurn (a y) =
      WithLp.toLp 2 (pChartFlux q (B y) (WithLp.ofLp (b y))))
    {x : E} (hx : x ∈ V) (h₀ : a x = 0)
    (hn : ¬ ∀ᶠ y in 𝓝 x, a y = 0)
    (hDual : b x = 0 → (¬ ∀ᶠ y in 𝓝 x, b y = 0) →
      HasNegativeChartFieldIndex (V : Set E) b x) :
    HasNegativeChartFieldIndex (V : Set E) a x := by
  let J := fun y => WithLp.toLp 2 (pChartFlux q (B y) (WithLp.ofLp (b y)))
  have hZero (y : E) (hy : y ∈ V) : a y = 0 ↔ b y = 0 := by
    have h3 : weakChartQuarterTurn (a y) = 0 ↔ a y = 0 :=
      map_eq_zero_iff _ weakChartQuarterTurn_injective
    have h4 : weakChartQuarterTurn (a y) = 0 ↔ b y = 0 := by
      rw [hflux y hy]
      exact weightedPChartFlux_eq_zero_iff (hpos y hy) q (b y)
    exact h3.symm.trans h4
  have hn' : ¬ ∀ᶠ y in 𝓝 x, b y = 0 := by
    intro h
    apply hn
    filter_upwards [h, (show ∀ᶠ y in 𝓝 x, y ∈ V from V.isOpen.mem_nhds hx)] with y hy hyV
    exact (hZero y hyV).2 hy
  obtain ⟨m, hm, r, hr, hrV, hIso, hWind⟩ := hDual ((hZero x hx).1 h₀) hn'
  refine ⟨m, hm, r, hr, hrV, fun y hy => (hZero y (hrV hy)).trans (hIso y hy), ?_⟩
  intro ρ hρ hρr
  let γ : C(I, E) := ⟨chartComplexIso.symm ∘ planarCirclePath (chartComplexIso x) ρ,
    chartComplexIso.symm.continuous.comp (planarCirclePath (chartComplexIso x) ρ).continuous⟩
  have hγ : γ 0 = γ 1 := congrArg chartComplexIso.symm (planarCirclePath_closed (chartComplexIso x) ρ)
  have hDist (t : I) : dist (γ t) x = ρ := by
    rw [← chartComplexIso.dist_map]
    change dist (chartComplexIso (chartComplexIso.symm (planarCirclePath (chartComplexIso x) ρ t))) _ = _
    rw [chartComplexIso.apply_symm_apply, dist_planarCirclePath _ hρ.le]
  have hγB (t : I) : γ t ∈ closedBall x r := mem_closedBall.2 (by rw [hDist]; exact hρr)
  have hγV (t : I) : γ t ∈ V := hrV (hγB t)
  have hγne (t : I) : γ t ≠ x := fun he => by
    have hh := hDist t
    rw [he, dist_self] at hh
    exact hρ.ne' hh.symm
  obtain ⟨g, hg, hgp, hg₀, hW⟩ := hWind ρ hρ hρr
  have hj : ContinuousOn J V := continuousOn_weightedPChartFlux_comp hq hB hpos hb
  have hLoop {f : E → E} (hf : ContinuousOn f V) :
      Continuous (chartComplexIso ∘ f ∘ γ) :=
    chartComplexIso.continuous.comp (continuousOn_univ.1
      (hf.comp γ.continuous.continuousOn (fun t _ => hγV t)))
  let f : C(I, ℂ) := ⟨fun t => chartComplexIso (a (γ t)), hLoop (f := a) ha⟩
  let j : C(I, ℂ) := ⟨fun t => chartComplexIso (J (γ t)), hLoop (f := J) hj⟩
  have hfp : f 0 = f 1 := congrArg (fun y => chartComplexIso (a y)) hγ
  have hjp : j 0 = j 1 := congrArg (fun y => chartComplexIso (J y)) hγ
  have hfx (t : I) : a (γ t) ≠ 0 := fun hz =>
    hγne t ((hIso (γ t) (hγB t)).1 ((hZero (γ t) (hγV t)).1 hz))
  have hfj (t : I) : j t = Complex.I * f t := by
    change chartComplexIso (J (γ t)) = Complex.I * chartComplexIso (a (γ t))
    rw [show J (γ t) = weakChartQuarterTurn (a (γ t)) from (hflux _ (hγV t)).symm,
      chartComplexIso_quarterTurn]
  have hf₀ (t : I) : f t ≠ 0 := (map_ne_zero_iff _ chartComplexIso.injective).2 (hfx t)
  have hj₀ (t : I) : j t ≠ 0 := by rw [hfj]; exact mul_ne_zero Complex.I_ne_zero (hf₀ t)
  have hWfj := complexLoopWinding_eq_of_const_scale hjp hfp hj₀ hf₀ Complex.I_ne_zero hfj
  have hWjg := complexLoopWinding_eq_of_pos_real_ratio hjp hgp hj₀ hg₀ (fun t => by
    have hgEq : g t = chartComplexIso (b (γ t)) := hg t
    have hGw : b (γ t) ≠ 0 := fun hw => hg₀ t (by rw [hgEq, hw, map_zero])
    rw [hgEq]
    exact re_pChartFlux_div_pos (hpos _ (hγV t)) q hGw)
  exact ⟨f, fun _ => rfl, hfp, hf₀, hWfj.symm.trans (hWjg.trans hW)⟩

/-- The conjugate stream and original gradient have the same critical
zeros and local winding. The dual chart flux is positive definite
and the reflected current is a fixed quarter-turn. -/
theorem negativeChartCriticalIndex_transfer_from_dual
    {V : Opens E} {v w : E → ℝ} (hv : ContDiffOn ℝ 1 v V) (hw : ContDiffOn ℝ 1 w V)
    {q : ℝ} (hq : 1 < q) {B : E → Mat₂} (hB : ContinuousOn B V) (hpos : ∀ y ∈ V, (B y).PosDef)
    (hflux : ∀ y ∈ V, weakChartQuarterTurn (∇ v y) =
      WithLp.toLp 2 (pChartFlux q (B y) (WithLp.ofLp (∇ w y))))
    {x : E} (hx : x ∈ V) (h₀ : chartDifferential v x = 0)
    (hn : ¬ ∀ᶠ y in 𝓝 x, chartDifferential v y = 0)
    (hDual : chartDifferential w x = 0 → (¬ ∀ᶠ y in 𝓝 x, chartDifferential w y = 0) →
      HasNegativeChartCriticalIndex (V : Set E) w x) :
    HasNegativeChartCriticalIndex (V : Set E) v x := by
  have hvc : ContinuousOn (∇ v) V := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hv.continuousOn_fderiv_of_isOpen V.isOpen le_rfl)
  have hwc : ContinuousOn (∇ w) V := (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
    (hw.continuousOn_fderiv_of_isOpen V.isOpen le_rfl)
  have hn' : ¬ ∀ᶠ y in 𝓝 x, ∇ v y = 0 := by
    simpa only [chartDifferential_zero_iff_gradient_zero] using hn
  have hDual' : ∇ w x = 0 → (¬ ∀ᶠ y in 𝓝 x, ∇ w y = 0) →
      HasNegativeChartFieldIndex (V : Set E) (∇ w) x := by
    rw [negativeChartFieldIndex_iff_gradient]
    simpa only [chartDifferential_zero_iff_gradient_zero] using hDual
  exact (negativeChartFieldIndex_iff_gradient _ _ _).1
    (negativeChartFieldIndex_transfer_from_dual hvc hwc hq hB hpos hflux hx
      ((chartDifferential_zero_iff_gradient_zero _ _).1 h₀) hn' hDual')

end PLaplaceGenus

#print axioms PLaplaceGenus.negativeChartCriticalIndex_transfer_from_dual
