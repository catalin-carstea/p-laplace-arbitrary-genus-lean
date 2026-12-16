import GNSpineDual

/-!
# Spines, VII: straight segments in charts as graph edges

The edges of a spine are built from straight segments in charts (handle cores in Morse charts,
polygonal arcs in coordinate discs). A segment `[a, b]` inside the target of the chart at `x`,
run with the flat reparametrization `Real.smoothTransition`, is a path with a smooth constant
extension, regular on `(0,1)` and injective on `[0,1]` (`chartSegment`).

* `hasDerivAt_smoothTransition_pos`: `Real.smoothTransition` has positive derivative on `(0,1)`.
* `chartSegment`, `chartSegment_extend`, `contMDiff_chartSegment_extend`,
  `curveVelocity_chartSegment_ne_zero`, `injOn_chartSegment_extend`.
* `EmbeddedSmoothGraph.ofInjective`: an embedded smooth graph from smooth edges, regular and
  injective on their parameter intervals, whose interior points avoid all other edges.
-/

noncomputable section
open Set Function Topology TauCeti
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

/-- The derivative of `exp (-1/x)` glue at a positive point. -/
theorem hasDerivAt_expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have h0 := (hasDerivAt_inv hx.ne').neg
  have h1 : HasDerivAt (fun y : ℝ => -y⁻¹) ((x ^ 2)⁻¹) x := by
    rw [neg_neg] at h0
    exact h0
  have h2 := (Real.hasDerivAt_exp (-x⁻¹)).comp x h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [expNegInvGlue, not_le.mpr hy]

/-- **The flat transition is strictly increasing to first order on `(0,1)`.** -/
theorem hasDerivAt_smoothTransition_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃ d, 0 < d ∧ HasDerivAt Real.smoothTransition d x := by
  have hx0 : 0 < x := hx.1
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have hf : HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x :=
    hasDerivAt_expNegInvGlue_of_pos hx0
  have hg : HasDerivAt (fun y => expNegInvGlue (1 - y))
      (Real.exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹ * (-1)) x :=
    (hasDerivAt_expNegInvGlue_of_pos hx1).comp x ((hasDerivAt_id x).const_sub 1)
  have hden : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
    (Real.smoothTransition.pos_denom x).ne'
  have hd := hf.div (hf.add hg) hden
  have hst : Real.smoothTransition =
      fun y => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)) := rfl
  rw [hst]
  refine ⟨_, ?_, hd⟩
  have hfx : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos hx0
  have hgx : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos hx1
  have hf'x : 0 < Real.exp (-x⁻¹) * (x ^ 2)⁻¹ := mul_pos (Real.exp_pos _) (by positivity)
  have hg'x : 0 < Real.exp (-(1 - x)⁻¹) * ((1 - x) ^ 2)⁻¹ :=
    mul_pos (Real.exp_pos _) (by positivity)
  apply div_pos _ (pow_pos (Real.smoothTransition.pos_denom x) 2)
  simp only [Pi.add_apply]
  nlinarith [mul_pos hf'x hgx, mul_pos hfx hg'x]

theorem smoothTransition_mem_Icc (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩

theorem smoothTransition_projIcc (t : ℝ) :
    Real.smoothTransition (projIcc (0 : ℝ) 1 zero_le_one t) = Real.smoothTransition t := by
  rcases le_total t 0 with h | h
  · rw [projIcc_of_le_left _ h, Real.smoothTransition.zero_of_nonpos h]
    exact Real.smoothTransition.zero
  rcases le_total 1 t with h' | h'
  · rw [projIcc_of_right_le _ h', Real.smoothTransition.one_of_one_le h']
    exact Real.smoothTransition.one
  · rw [projIcc_of_mem _ ⟨h, h'⟩]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X]

/-- The planar curve `t ↦ a + σ(t) • (b - a)` along the segment. -/
def segCurve (a b : EM) (t : ℝ) : EM := a + Real.smoothTransition t • (b - a)

theorem segCurve_mem_segment (a b : EM) (t : ℝ) : segCurve a b t ∈ segment ℝ a b := by
  rw [segment_eq_image']
  exact ⟨_, smoothTransition_mem_Icc t, rfl⟩

theorem contDiff_segCurve (a b : EM) : ContDiff ℝ ∞ (segCurve a b) :=
  contDiff_const.add (Real.smoothTransition.contDiff.smul contDiff_const)

/-- **A straight segment in a chart.** For a segment `[a, b]` in the target of the chart at
`x`, the path `t ↦ φ⁻¹ (a + σ(t) • (b - a))` with the flat transition `σ`. -/
def chartSegment (x : X) (a b : EM) (h : segment ℝ a b ⊆ (chartAt EM x).target) :
    Path ((chartAt EM x).symm a) ((chartAt EM x).symm b) where
  toFun t := (chartAt EM x).symm (segCurve a b t)
  continuous_toFun := (chartAt EM x).continuousOn_symm.comp_continuous
    ((contDiff_segCurve a b).continuous.comp continuous_subtype_val)
    fun t => h (segCurve_mem_segment a b t)
  source' := by simp [segCurve]
  target' := by simp [segCurve]

theorem chartSegment_extend (x : X) (a b : EM) (h : segment ℝ a b ⊆ (chartAt EM x).target)
    (t : ℝ) : (chartSegment x a b h).extend t = (chartAt EM x).symm (segCurve a b t) := by
  rw [Path.extend, ContinuousMap.coe_mk, IccExtend_apply]
  change (chartAt EM x).symm (segCurve a b (projIcc 0 1 zero_le_one t)) = _
  simp only [segCurve, smoothTransition_projIcc]

variable [IsManifold I₂ ∞ X]

theorem contMDiff_chartSegment_extend (x : X) (a b : EM)
    (h : segment ℝ a b ⊆ (chartAt EM x).target) :
    ContMDiff 𝓘(ℝ) I₂ ∞ (chartSegment x a b h).extend := by
  have he : ((chartSegment x a b h).extend : ℝ → X) =
      (chartAt EM x).symm ∘ segCurve a b := funext (chartSegment_extend x a b h)
  rw [he]
  exact (contMDiffOn_extChartAt_symm (I := I₂) x).comp_contMDiff
    (contDiff_segCurve a b).contMDiff (fun t => by
      rw [extChartAt_target]
      exact ⟨h (segCurve_mem_segment a b t), ⟨segCurve a b t, rfl⟩⟩)

/-- A chart segment between distinct points is regular on `(0,1)`. -/
theorem curveVelocity_chartSegment_ne_zero (x : X) {a b : EM} (hab : a ≠ b)
    (h : segment ℝ a b ⊆ (chartAt EM x).target) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Manifold.curveVelocity I₂ (chartSegment x a b h).extend t ≠ 0 := by
  set γ : ℝ → X := ⇑(chartSegment x a b h).extend with hγ
  intro h0
  obtain ⟨d, hd, hσ⟩ := hasDerivAt_smoothTransition_pos ht
  have hg : HasDerivAt (segCurve a b) (d • (b - a)) t := (hσ.smul_const (b - a)).const_add a
  have hγd : MDifferentiableAt 𝓘(ℝ) I₂ γ t :=
    (contMDiff_chartSegment_extend x a b h t).mdifferentiableAt (by simp)
  have hsrc : γ t ∈ (chartAt EM x).source := by
    rw [hγ, chartSegment_extend]
    exact (chartAt EM x).map_target (h (segCurve_mem_segment a b t))
  have hmd : MDifferentiableAt I₂ 𝓘(ℝ, EM) (extChartAt I₂ x) (γ t) :=
    mdifferentiableAt_extChartAt (by simpa using hsrc)
  have h2 := (hmd.hasMFDerivAt).comp t (Manifold.hasMFDerivAt_curveVelocity hγd)
  have hcomp : (extChartAt I₂ x ∘ γ) = segCurve a b := funext fun s => by
    simp only [comp_apply, hγ, chartSegment_extend, extChartAt, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, id]
    exact (chartAt EM x).right_inv (h (segCurve_mem_segment a b s))
  have h3 : HasFDerivAt (segCurve a b) ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv I₂ 𝓘(ℝ, EM) (extChartAt I₂ x) (γ t) (Manifold.curveVelocity I₂ γ t) : EM)) t := by
    have h4 := hasMFDerivAt_iff_hasFDerivAt.mp h2
    rw [hcomp] at h4
    refine h4.congr_fderiv ?_
    ext1
    exact (mfderiv I₂ 𝓘(ℝ, EM) (extChartAt I₂ x) (γ t)).map_smul ((1 : ℝ →L[ℝ] ℝ) 1)
      (Manifold.curveVelocity I₂ γ t)
  have h5 := congrArg (fun F : ℝ →L[ℝ] EM => F 1) (hg.hasFDerivAt.unique h3)
  have h6 : (1 : ℝ) • (d • (b - a)) = (1 : ℝ) • (mfderiv I₂ 𝓘(ℝ, EM) (extChartAt I₂ x) (γ t)
      (Manifold.curveVelocity I₂ γ t) : EM) := h5
  rw [h0, map_zero, smul_zero, one_smul] at h6
  exact (smul_ne_zero hd.ne' (sub_ne_zero.mpr hab.symm)) h6

omit [IsManifold I₂ ∞ X] in
/-- A chart segment between distinct points is injective on `[0,1]`. -/
theorem injOn_chartSegment_extend (x : X) {a b : EM} (hab : a ≠ b)
    (h : segment ℝ a b ⊆ (chartAt EM x).target) :
    InjOn (chartSegment x a b h).extend (Icc 0 1) := by
  intro s hs t ht hst
  rw [chartSegment_extend, chartSegment_extend] at hst
  have hinjT : InjOn (chartAt EM x).symm (chartAt EM x).target := by
    simpa using (chartAt EM x).symm.injOn
  have h1 := hinjT (h (segCurve_mem_segment a b s))
    (h (segCurve_mem_segment a b t)) hst
  simp only [segCurve, add_right_inj] at h1
  have h2 := smul_left_injective ℝ (sub_ne_zero.mpr hab.symm) h1
  exact PeriodTopology.smoothTransition_strictMonoOn.injOn hs ht h2

/-- **An embedded smooth graph from injective edges.** Smooth edges, regular on `(0,1)` and
injective on `[0,1]`, whose interior points are met by no other edge, form an embedded smooth
graph. -/
def EmbeddedSmoothGraph.ofInjective {V Ed : Type} (pos : V → X) (src tgt : Ed → V)
    (arc : ∀ e, Path (pos (src e)) (pos (tgt e)))
    (smooth : ∀ e, ContMDiff 𝓘(ℝ) I₂ ∞ (arc e).extend)
    (regular : ∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, Manifold.curveVelocity I₂ (arc e).extend t ≠ 0)
    (inj : ∀ e, InjOn (arc e).extend (Icc 0 1))
    (cross : ∀ e e', e' ≠ e → ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (arc e').extend t ≠ (arc e).extend s) :
    EmbeddedSmoothGraph X where
  V := V
  Ed := Ed
  pos := pos
  src := src
  tgt := tgt
  arc := arc
  smooth := smooth
  regular := regular
  embedded := by
    intro e s hs e' t ht h
    by_cases he : e' = e
    · subst he
      exact ⟨rfl, inj e' ht (Ioo_subset_Icc_self hs) h⟩
    · exact absurd h (cross e e' he s hs t ht)

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.hasDerivAt_expNegInvGlue_of_pos
#print axioms PLaplaceGenus.GNIntegrate.hasDerivAt_smoothTransition_pos
#print axioms PLaplaceGenus.GNIntegrate.smoothTransition_projIcc
#print axioms PLaplaceGenus.GNIntegrate.chartSegment
#print axioms PLaplaceGenus.GNIntegrate.chartSegment_extend
#print axioms PLaplaceGenus.GNIntegrate.contMDiff_chartSegment_extend
#print axioms PLaplaceGenus.GNIntegrate.curveVelocity_chartSegment_ne_zero
#print axioms PLaplaceGenus.GNIntegrate.injOn_chartSegment_extend
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.ofInjective
