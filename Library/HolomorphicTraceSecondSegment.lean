import HolomorphicTraceSecondCurrent
import SurfaceInverseBoundaryWeight

/-!
# Lemma 9: the surface-2 fields of `HolomorphicTraceCGOSegment`

On a face segment `Icc a b` of the chart `c k` lying in the inner boundary window, from

* surface 1: a complex chart reading `Φ₁` (conformal for `normalizedDensity C₁`) along the face,
  the arc `γ = Φ₁ ∘ S(·,0)` with `γ' = Φ₁'(-e₁)`, and real smooth `C₁`-solutions `u₁, w₁` with
  `σ e^{εtF}(1 + r) ∘ Φ₁ = u₁ + i w₁` on the closed chart core near the face;
* surface 2: a chart reading `Φ₂` conformal for `normalizedDensity C₂` and the named hypothesis
  `SecondSurfaceComplexReading` (smooth functions on `M` have complex readings through `Φ₂`,
  differentiable at the arc — a Seeley extension across the face);

we produce `γ₂, γ₂', v₂, s₁, s₂` and the fields `hγ₂, hsγ, hv₂, htrace, hcur, hs, hs0` of
`HolomorphicTraceCGOSegment`, with `v₂ = (real C₂-solution) + i (real C₂-solution)` from
`exists_secondSolution_sameFaceCurrent` and `s_j = (det C_j)^{1/4}` on the face.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- On the closed chart core the chart covector of a smooth function is its one-sided
derivative within the core. -/
theorem surfaceChartCovector_eq_fderivWithin {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (k : ι) {q : E} (hq : q ∈ (c k).coordinateClosure) :
    surfaceChartCovector f (c k) q = fun l => fderivWithin ℝ (f ∘ (c k).coordinates.symm)
      (c k).coordinateClosure q (EuclideanSpace.single l 1) := by
  have h1 := surfaceChartCovector_continuousOn f hf (c k) (hc k)
  have h2 := (DirichletHolder.contDiffOn_smoothChartCovector c hc hf k).continuousOn
  have heq := Set.EqOn.of_subset_closure
    (fun q hq => (DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hf hq).symm) h1 h2
    ((c k).domain_subset_coordinateClosure (hc k))
    ((c k).coordinateClosure_eq_closure_domain (hc k)).le hq
  rw [heq]
  funext l
  simp [DirichletHolder.smoothChartCovector, EuclideanSpace.basisFun_apply]

/-- **Named hypothesis (boundary reading on surface 2).** Every smooth function on `M` has,
through the surface-2 chart reading `Φ₂`, a real function on `ℂ` differentiable at each arc point
`Φ₂ (S(x,0))`, `x ∈ Icc a b`, that agrees with it on the closed chart core near the face. -/
def SecondSurfaceComplexReading (d : RelativelyCompactSurfaceChart M) (Φ₂ : E → ℂ)
    (a b : ℝ) : Prop :=
  ∀ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f → ∃ W : ℂ → ℝ, ∀ x ∈ Icc a b,
    DifferentiableAt ℝ W (Φ₂ (stripToFace (x, 0))) ∧
      ∀ᶠ y in 𝓝[d.coordinateClosure] stripToFace (x, 0), W (Φ₂ y) = f (d.coordinates.symm y)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Near a face parameter in the inner window, face points stay in the closed chart core. -/
theorem tendsto_stripToFace_nhdsWithin (d : RelativelyCompactSurfaceChart M) {x : ℝ}
    (hx : -x ∈ d.innerBoundaryWindow) :
    Tendsto (fun y => stripToFace (y, 0)) (𝓝 x) (𝓝[d.coordinateClosure] stripToFace (x, 0)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(contDiff_stripToFace_face.continuous.tendsto x), ?_⟩
  have hopen : ∀ᶠ y in 𝓝 x, -y ∈ d.innerBoundaryWindow :=
    (continuous_neg.tendsto x).eventually ((d.isOpen_innerBoundaryWindow).mem_nhds hx)
  filter_upwards [hopen] with y hy
  exact boundaryModelPoint_mem_coordinateClosure d hy

/-- **The surface-2 data of Lemma 9 on a face segment** of the chart `c k`, for the surface-1
exponential solutions `σ e^{εtF}(1 + r)` on the arc `γ` with velocity `γ'` and weight `s`: the
fields `γ₂, γ₂', v₂, s₁, s₂, hγ₂, hsγ, hv₂, htrace, hcur, hs, hs0` of
`HolomorphicTraceCGOSegment`, together with the real smooth `C₂`-solutions `u₂, w₂` read by
`v₂` through the surface-2 chart reading `Φ₂` (`γ₂ = Φ₂ ∘ S(·,0)`), and `s_j = (det C_j)^{1/4}`. -/
structure SecondSurfaceSegmentFields (k : ι) (C₁ C₂ : SurfaceConductivityDensity c)
    (Φ₂ : E → ℂ) (a b : ℝ) (σ F s : ℂ → ℂ) (r : ℝ → ℝ → ℂ → ℂ) (γ γ' : ℝ → ℂ) where
  γ₂ : ℝ → ℂ
  γ₂' : ℝ → ℂ
  v₂ : ℝ → ℝ → ℂ → ℂ
  s₁ : ℝ → ℝ
  s₂ : ℝ → ℝ
  u₂ : ℝ → ℝ → M → ℝ
  w₂ : ℝ → ℝ → M → ℝ
  hu₂ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₂ ε t)
  hw₂ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ ε t)
  hdivu₂ : ∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
    chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector (u₂ ε t) (c k') x) q = 0
  hdivw₂ : ∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
    chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector (w₂ ε t) (c k') x) q = 0
  hγ₂Φ : ∀ x, γ₂ x = Φ₂ (stripToFace (x, 0))
  hread : ∀ ε t, ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
    v₂ ε t (Φ₂ y) =
      (u₂ ε t ((c k).coordinates.symm y) : ℂ) + I * (w₂ ε t ((c k).coordinates.symm y) : ℂ)
  hs₁ : ∀ x, s₁ x = Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)
  hs₂ : ∀ x, s₂ x = Real.sqrt (Real.sqrt (C₂.coeff k (stripToFace (x, 0))).det)
  hγ₂ : ∀ x ∈ Icc a b, HasDerivAt γ₂ (γ₂' x) x
  hsγ : ∀ x ∈ Icc a b, s (γ x) = (s₁ x : ℂ)
  hv₂ : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ (v₂ ε t) (γ₂ x)
  htrace : ∀ ε t, ∀ x ∈ Icc a b,
    (fun y => σ (γ y) * cexp (((ε * t : ℝ) : ℂ) * F (γ y)) * (1 + r ε t (γ y))) =ᶠ[𝓝 x]
      fun y => v₂ ε t (γ₂ y)
  hcur : ∀ ε t, ∀ x ∈ Icc a b,
    (s₁ x : ℂ) ^ 2 * isoStar (fderiv ℝ
      (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x)) (γ' x) =
    (s₂ x : ℂ) ^ 2 * isoStar (fderiv ℝ (v₂ ε t) (γ₂ x)) (γ₂' x)
  hs : ∀ x ∈ Icc a b, s₁ x = s₂ x
  hs0 : ∀ x ∈ Icc a b, s₁ x ≠ 0

variable [Fintype ι]
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
/-- **The surface-2 fields of Lemma 9 on a face segment.** -/
theorem exists_secondSurface_segmentFields [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) (k : ι) {a b : ℝ}
    (hin : ∀ x ∈ Icc a b, -x ∈ (c k).innerBoundaryWindow)
    {σ F s : ℂ → ℂ} {r : ℝ → ℝ → ℂ → ℂ} {γ γ' : ℝ → ℂ}
    {Φ₁ : E → ℂ} {D₁ : ℝ → E →L[ℝ] ℂ}
    (hΦ₁ : ∀ x ∈ Icc a b, HasFDerivAt Φ₁ (D₁ x) (stripToFace (x, 0)))
    (hdet₁ : ∀ x ∈ Icc a b, (chartComplexJacobian (D₁ x)).det ≠ 0)
    (hP₁ : ∀ x ∈ Icc a b, chartComplexJacobian (D₁ x) *
        normalizedDensity (C₁.coeff k (stripToFace (x, 0))) * (chartComplexJacobian (D₁ x))ᵀ =
      (chartComplexJacobian (D₁ x)).det • (1 : Mat₂))
    (hγ : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, γ y = Φ₁ (stripToFace (y, 0)))
    (hγ' : ∀ x ∈ Icc a b, γ' x = D₁ x (EuclideanSpace.single 1 (-1)))
    (hsγ : ∀ x ∈ Icc a b,
      s (γ x) = ((Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det) : ℝ) : ℂ))
    {u₁ w₁ : ℝ → ℝ → M → ℝ}
    (hu₁ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₁ ε t))
    (hw₁ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ ε t))
    (hdivu₁ : ∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
      chartDivergence (fun x => C₁.coeff k' x *ᵥ surfaceChartCovector (u₁ ε t) (c k') x) q = 0)
    (hdivw₁ : ∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
      chartDivergence (fun x => C₁.coeff k' x *ᵥ surfaceChartCovector (w₁ ε t) (c k') x) q = 0)
    (hV₁ : ∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ
      (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x))
    (hread₁ : ∀ ε t, ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
      σ (Φ₁ y) * cexp (((ε * t : ℝ) : ℂ) * F (Φ₁ y)) * (1 + r ε t (Φ₁ y)) =
        (u₁ ε t ((c k).coordinates.symm y) : ℂ) + I * (w₁ ε t ((c k).coordinates.symm y) : ℂ))
    {Φ₂ : E → ℂ} {D₂ : ℝ → E →L[ℝ] ℂ}
    (hΦ₂ : ∀ x ∈ Icc a b, HasFDerivAt Φ₂ (D₂ x) (stripToFace (x, 0)))
    (hdet₂ : ∀ x ∈ Icc a b, (chartComplexJacobian (D₂ x)).det ≠ 0)
    (hP₂ : ∀ x ∈ Icc a b, chartComplexJacobian (D₂ x) *
        normalizedDensity (C₂.coeff k (stripToFace (x, 0))) * (chartComplexJacobian (D₂ x))ᵀ =
      (chartComplexJacobian (D₂ x)).det • (1 : Mat₂))
    (hread₂ : SecondSurfaceComplexReading (c k) Φ₂ a b) :
    Nonempty (SecondSurfaceSegmentFields k C₁ C₂ Φ₂ a b σ F s r γ γ') := by
  -- surface-2 solutions with the traces of `u₁, w₁` and equal face currents
  choose u₂ hu₂ hdivu₂ hbu hfu using fun ε t =>
    exists_secondSolution_sameFaceCurrent hc horient hcover root hroot C₁ C₂ h₁ h₂ hDN
      (hu₁ ε t) (hdivu₁ ε t)
  choose w₂ hw₂ hdivw₂ hbw hfw using fun ε t =>
    exists_secondSolution_sameFaceCurrent hc horient hcover root hroot C₁ C₂ h₁ h₂ hDN
      (hw₁ ε t) (hdivw₁ ε t)
  -- their complex readings on surface 2
  choose Wu hWu using fun ε t => hread₂ (u₂ ε t) (hu₂ ε t)
  choose Ww hWw using fun ε t => hread₂ (w₂ ε t) (hw₂ ε t)
  let qx : ℝ → E := fun x => stripToFace (x, 0)
  let K := (c k).coordinateClosure
  have hqK : ∀ x ∈ Icc a b, qx x ∈ K := fun x hx =>
    boundaryModelPoint_mem_coordinateClosure (c k) (hin x hx)
  have hdetpos : ∀ (C : SurfaceConductivityDensity c), ∀ x ∈ Icc a b,
      0 < (C.coeff k (qx x)).det := fun C x hx => (C.posDef k _ (hqK x hx)).det_pos
  have hdeteq : ∀ x ∈ Icc a b, Real.sqrt (C₁.coeff k (qx x)).det =
      Real.sqrt (C₂.coeff k (qx x)).det := fun x hx =>
    boundary_weight_eq_of_sameWeakLinearDN hc horient C₁ C₂ hDN k (hin x hx)
  refine ⟨⟨fun x => Φ₂ (qx x), fun x => D₂ x (EuclideanSpace.single 1 (-1)),
    fun ε t z => (Wu ε t z : ℂ) + I * (Ww ε t z : ℂ),
    fun x => Real.sqrt (Real.sqrt (C₁.coeff k (qx x)).det),
    fun x => Real.sqrt (Real.sqrt (C₂.coeff k (qx x)).det), u₂, w₂, hu₂, hw₂, hdivu₂, hdivw₂,
    fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, hsγ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro ε t x hx
    filter_upwards [(hWu ε t x hx).2, (hWw ε t x hx).2] with y h1 h2
    simp only [h1, h2]
  · intro x hx
    exact (hΦ₂ x hx).comp_hasDerivAt x (hasDerivAt_stripToFace_face x)
  · intro ε t x hx
    exact (ofRealCLM.differentiableAt.comp _ (hWu ε t x hx).1).add
      ((differentiableAt_const I).mul (ofRealCLM.differentiableAt.comp _ (hWw ε t x hx).1))
  · intro ε t x hx
    have hT := tendsto_stripToFace_nhdsWithin (c k) (hin x hx)
    have hopen : ∀ᶠ y in 𝓝 x, -y ∈ (c k).innerBoundaryWindow :=
      (continuous_neg.tendsto x).eventually (((c k).isOpen_innerBoundaryWindow).mem_nhds (hin x hx))
    filter_upwards [hγ x hx, hT.eventually (hread₁ ε t x hx), hT.eventually (hWu ε t x hx).2,
      hT.eventually (hWw ε t x hx).2, hopen] with y hy h1 h2 h3 hyw
    have hbd : (c k).coordinates.symm (qx y) ∈ (𝓡∂ 2).boundary M := by
      have hball : chartProductCoordinates.symm (0, -y) ∈ ball (c k).center.val (c k).radius := by
        rw [SurfaceBoundaryRectangle.chartProductCoordinates_symm_boundary]
        exact ball_subset_ball (half_le_self (c k).radius_pos.le)
          (mem_ball.2 ((c k).mem_innerBoundaryWindow_iff.1 hyw))
      exact face_mem_boundary hc k hball
    rw [hy, h1, h2, h3, hbu ε t _ hbd, hbw ε t _ hbd]
  · intro ε t x hx
    have hγx : γ x = Φ₁ (qx x) := (hγ x hx).self_of_nhds
    rw [hγ' x hx, hγx]
    have hK : UniqueDiffWithinAt ℝ K (qx x) := uniqueDiffOn_coordinateClosure hc k _ (hqK x hx)
    have hread₂' : ∀ᶠ y in 𝓝[K] qx x, (fun z => (Wu ε t z : ℂ) + I * (Ww ε t z : ℂ)) (Φ₂ y) =
        ((u₂ ε t ∘ (c k).coordinates.symm) y : ℂ) + I * ((w₂ ε t ∘ (c k).coordinates.symm) y : ℂ) := by
      filter_upwards [(hWu ε t x hx).2, (hWw ε t x hx).2] with y h1 h2
      simp only [Function.comp, h1, h2]
    have hre := hfu ε t k (-x) (hin x hx)
    have him := hfw ε t k (-x) (hin x hx)
    change (C₁.coeff k (qx x) *ᵥ surfaceChartCovector (u₁ ε t) (c k) (qx x)) 0 =
      (C₂.coeff k (qx x) *ᵥ surfaceChartCovector (u₂ ε t) (c k) (qx x)) 0 at hre
    change (C₁.coeff k (qx x) *ᵥ surfaceChartCovector (w₁ ε t) (c k) (qx x)) 0 =
      (C₂.coeff k (qx x) *ᵥ surfaceChartCovector (w₂ ε t) (c k) (qx x)) 0 at him
    rw [surfaceChartCovector_eq_fderivWithin hc (hu₁ ε t) k (hqK x hx),
      surfaceChartCovector_eq_fderivWithin hc (hu₂ ε t) k (hqK x hx)] at hre
    rw [surfaceChartCovector_eq_fderivWithin hc (hw₁ ε t) k (hqK x hx),
      surfaceChartCovector_eq_fderivWithin hc (hw₂ ε t) k (hqK x hx)] at him
    have hV₁' := hV₁ ε t x hx
    rw [hγx] at hV₁'
    exact isoStar_current_eq_of_complexReadings (hdetpos C₁ x hx) (hdetpos C₂ x hx) hK
      (hqK x hx) (hΦ₁ x hx) (hΦ₂ x hx) (hdet₁ x hx) (hdet₂ x hx) (hP₁ x hx) (hP₂ x hx) hV₁'
      (((ofRealCLM.differentiableAt.comp _ (hWu ε t x hx).1).add
        ((differentiableAt_const I).mul (ofRealCLM.differentiableAt.comp _ (hWw ε t x hx).1))))
      (hread₁ ε t x hx) hread₂' hre him
      (Real.sq_sqrt (Real.sqrt_nonneg _)) (Real.sq_sqrt (Real.sqrt_nonneg _))
  · intro x hx
    rw [hdeteq x hx]
  · intro x hx
    exact (Real.sqrt_pos.2 (Real.sqrt_pos.2 (hdetpos C₁ x hx))).ne'

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceChartCovector_eq_fderivWithin
#print axioms PLaplaceGenus.tendsto_stripToFace_nhdsWithin
#print axioms PLaplaceGenus.exists_secondSurface_segmentFields
