import HolomorphicTraceSecondOuter

/-!
# Lemma 9: the surface-2 fields on every face segment of a chart ball

The versions of `exists_secondSurface_segmentFields` and
`exists_secondSurface_segmentFields_near` for segments in the whole strip window `stripWindow (c k)`
(the face of the chart ball, as required by `HolomorphicTraceCGOSegmentPremise`), using the face
transport `faceCurrent_eq_on_ball`, `faceDet_eq_on_ball` and the sub-chart readings of
`HolomorphicTraceSecondOuter`.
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

/-- Near a face parameter of the chart ball, face points stay in the closed chart core. -/
theorem tendsto_stripToFace_nhdsWithin_ball (d : RelativelyCompactSurfaceChart M) {x : ℝ}
    (hx : x ∈ stripWindow d) :
    Tendsto (fun y => stripToFace (y, 0)) (𝓝 x) (𝓝[d.coordinateClosure] stripToFace (x, 0)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨(contDiff_stripToFace_face.continuous.tendsto x), ?_⟩
  filter_upwards [(isOpen_stripWindow d).mem_nhds hx] with y hy
  exact face_mem_coordinateClosure (c := fun _ : Unit => d) () hy

variable [Fintype ι]
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
/-- **The surface-2 solution and equal face currents on the whole chart face.** -/
theorem exists_secondSolution_sameFaceCurrent_ball [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂)
    {v₁ : M → ℝ} (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁)
    (hdiv₁ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0) :
    ∃ v₂ : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂ ∧
      (∀ k, ∀ q ∈ (c k).domain,
        chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0) ∧
      (∀ x ∈ (𝓡∂ 2).boundary M, v₂ x = v₁ x) ∧
      ∀ j, ∀ y, chartProductCoordinates.symm (0, y) ∈ ball (c j).center.val (c j).radius →
        (C₁.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₁ (c j) (chartProductCoordinates.symm (0, y))) 0 =
          (C₂.coeff j (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector v₂ (c j) (chartProductCoordinates.symm (0, y))) 0 := by
  obtain ⟨v₂, hv₂, hdiv₂, hbd, hface⟩ := exists_secondSolution_sameFaceCurrent hc horient hcover
    root hroot C₁ C₂ h₁ h₂ hDN hv₁ hdiv₁
  exact ⟨v₂, hv₂, hdiv₂, hbd, fun j y hy =>
    faceCurrent_eq_on_ball hc horient hcover C₁ C₂ hv₁ hv₂ hface j hy⟩

include hc horient in
/-- **The surface-2 fields of Lemma 9 on any face segment of the chart ball.** -/
theorem exists_secondSurface_segmentFields_ball [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) (k : ι) {a b : ℝ}
    (hwin : Icc a b ⊆ stripWindow (c k))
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
  have hqK : ∀ x ∈ Icc a b, qx x ∈ K := fun x hx => face_mem_coordinateClosure k (hwin hx)
  have hdetpos : ∀ (C : SurfaceConductivityDensity c), ∀ x ∈ Icc a b,
      0 < (C.coeff k (qx x)).det := fun C x hx => (C.posDef k _ (hqK x hx)).det_pos
  have hdeteq : ∀ x ∈ Icc a b, Real.sqrt (C₁.coeff k (qx x)).det =
      Real.sqrt (C₂.coeff k (qx x)).det := fun x hx =>
    congrArg Real.sqrt (faceDet_eq_on_ball hc horient hcover C₁ C₂ hDN k (y := -x) (hwin hx))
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
    have hT := tendsto_stripToFace_nhdsWithin_ball (c k) (hwin hx)
    have hopen : ∀ᶠ y in 𝓝 x, y ∈ stripWindow (c k) :=
      (isOpen_stripWindow (c k)).mem_nhds (hwin hx)
    filter_upwards [hγ x hx, hT.eventually (hread₁ ε t x hx), hT.eventually (hWu ε t x hx).2,
      hT.eventually (hWw ε t x hx).2, hopen] with y hy h1 h2 h3 hyw
    have hbd : (c k).coordinates.symm (qx y) ∈ (𝓡∂ 2).boundary M := face_mem_boundary hc k hyw
    rw [hy, h1, h2, h3, hbu ε t _ hbd, hbw ε t _ hbd]
  · intro ε t x hx
    have hγx : γ x = Φ₁ (qx x) := (hγ x hx).self_of_nhds
    rw [hγ' x hx, hγx]
    have hK : UniqueDiffWithinAt ℝ K (qx x) := uniqueDiffOn_coordinateClosure hc k _ (hqK x hx)
    have hread₂' : ∀ᶠ y in 𝓝[K] qx x, (fun z => (Wu ε t z : ℂ) + I * (Ww ε t z : ℂ)) (Φ₂ y) =
        ((u₂ ε t ∘ (c k).coordinates.symm) y : ℂ) + I * ((w₂ ε t ∘ (c k).coordinates.symm) y : ℂ) := by
      filter_upwards [(hWu ε t x hx).2, (hWw ε t x hx).2] with y h1 h2
      simp only [Function.comp, h1, h2]
    have hre := faceCurrent_eq_on_ball hc horient hcover C₁ C₂ (hu₁ ε t) (hu₂ ε t) (hfu ε t) k
      (y := -x) (hwin hx)
    have him := faceCurrent_eq_on_ball hc horient hcover C₁ C₂ (hw₁ ε t) (hw₂ ε t) (hfw ε t) k
      (y := -x) (hwin hx)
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

include hc horient in
/-- **The surface-2 fields of Lemma 9 near any point of the chart face.** For `x₀` in the strip
window there are a `C¹` isothermal homeomorphism `e` and a neighbourhood `W` of `x₀` on which
`e ∘ chartComplexIso` is conformal for `normalizedDensity C₂`, such that every segment in `W` carries
the surface-2 fields for any surface-1 data. -/
theorem exists_secondSurface_segmentFields_near_ball [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hc horient C₁ C₂) (k : ι) {x₀ : ℝ}
    (hx₀ : x₀ ∈ stripWindow (c k)) :
    ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧ ∃ W ∈ 𝓝 x₀,
    (∀ x ∈ W, x ∈ stripWindow (c k) ∧
      HasFDerivAt (fun y => e (chartComplexIso y))
        (isothermalReadingDeriv e (stripToFace (x, 0))) (stripToFace (x, 0)) ∧
      (chartComplexJacobian (isothermalReadingDeriv e (stripToFace (x, 0)))).det ≠ 0 ∧
      chartComplexJacobian (isothermalReadingDeriv e (stripToFace (x, 0))) *
          normalizedDensity (C₂.coeff k (stripToFace (x, 0))) *
          (chartComplexJacobian (isothermalReadingDeriv e (stripToFace (x, 0))))ᵀ =
        (chartComplexJacobian (isothermalReadingDeriv e (stripToFace (x, 0)))).det •
          (1 : Mat₂)) ∧
    ∀ a b : ℝ, Icc a b ⊆ W →
    ∀ {σ F s : ℂ → ℂ} {r : ℝ → ℝ → ℂ → ℂ} {γ γ' : ℝ → ℂ}
      {Φ₁ : E → ℂ} {D₁ : ℝ → E →L[ℝ] ℂ},
      (∀ x ∈ Icc a b, HasFDerivAt Φ₁ (D₁ x) (stripToFace (x, 0))) →
      (∀ x ∈ Icc a b, (chartComplexJacobian (D₁ x)).det ≠ 0) →
      (∀ x ∈ Icc a b, chartComplexJacobian (D₁ x) *
          normalizedDensity (C₁.coeff k (stripToFace (x, 0))) * (chartComplexJacobian (D₁ x))ᵀ =
        (chartComplexJacobian (D₁ x)).det • (1 : Mat₂)) →
      (∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, γ y = Φ₁ (stripToFace (y, 0))) →
      (∀ x ∈ Icc a b, γ' x = D₁ x (EuclideanSpace.single 1 (-1))) →
      (∀ x ∈ Icc a b,
        s (γ x) = ((Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det) : ℝ) : ℂ)) →
    ∀ {u₁ w₁ : ℝ → ℝ → M → ℝ},
      (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₁ ε t)) →
      (∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ ε t)) →
      (∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
        chartDivergence (fun x => C₁.coeff k' x *ᵥ surfaceChartCovector (u₁ ε t) (c k') x) q = 0) →
      (∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
        chartDivergence (fun x => C₁.coeff k' x *ᵥ surfaceChartCovector (w₁ ε t) (c k') x) q = 0) →
      (∀ ε t, ∀ x ∈ Icc a b, DifferentiableAt ℝ
        (fun z => σ z * cexp (((ε * t : ℝ) : ℂ) * F z) * (1 + r ε t z)) (γ x)) →
      (∀ ε t, ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
        σ (Φ₁ y) * cexp (((ε * t : ℝ) : ℂ) * F (Φ₁ y)) * (1 + r ε t (Φ₁ y)) =
          (u₁ ε t ((c k).coordinates.symm y) : ℂ) +
            I * (w₁ ε t ((c k).coordinates.symm y) : ℂ)) →
    Nonempty (SecondSurfaceSegmentFields k C₁ C₂ (fun y => e (chartComplexIso y)) a b σ F s r
      γ γ') := by
  obtain ⟨U, hU, hqU, e, he, hes, hiso⟩ :=
    exists_secondSurface_isothermalReading_ball hc horient C₂ h₂ k hx₀
  let W : Set ℝ := (fun x => stripToFace (x, 0)) ⁻¹' U ∩ stripWindow (c k)
  have hW : W ∈ 𝓝 x₀ :=
    ((hU.preimage contDiff_stripToFace_face.continuous).inter
      (isOpen_stripWindow (c k))).mem_nhds ⟨hqU, hx₀⟩
  have hWK : ∀ x ∈ W, stripToFace (x, 0) ∈ U ∩ (c k).coordinateClosure := fun x hx =>
    ⟨hx.1, face_mem_coordinateClosure k hx.2⟩
  refine ⟨e, he, hes, W, hW, fun x hx => ⟨hx.2, hiso _ (hWK x hx)⟩, fun a b hab => ?_⟩
  intro σ F s r γ γ' Φ₁ D₁ hΦ₁ hdet₁ hP₁ hγ hγ' hsγ u₁ w₁ hu₁ hw₁ hdivu₁ hdivw₁ hV₁ hread₁
  have hwin : Icc a b ⊆ stripWindow (c k) := fun x hx => (hab hx).2
  have hUK : ∀ x ∈ Icc a b, stripToFace (x, 0) ∈ U ∩ (c k).coordinateClosure := fun x hx =>
    hWK x (hab hx)
  exact exists_secondSurface_segmentFields_ball hc horient hcover root hroot C₁ C₂ h₁ h₂ hDN k hwin
    hΦ₁ hdet₁ hP₁ hγ hγ' hsγ hu₁ hw₁ hdivu₁ hdivw₁ hV₁ hread₁
    (Φ₂ := fun y => e (chartComplexIso y))
    (D₂ := fun x => isothermalReadingDeriv e (stripToFace (x, 0)))
    (fun x hx => (hiso _ (hUK x hx)).1) (fun x hx => (hiso _ (hUK x hx)).2.1)
    (fun x hx => (hiso _ (hUK x hx)).2.2)
    (secondSurfaceComplexReading_of_homeomorph_ball hc k hes hwin)

end PLaplaceGenus

#print axioms PLaplaceGenus.tendsto_stripToFace_nhdsWithin_ball
#print axioms PLaplaceGenus.exists_secondSurface_segmentFields_ball
#print axioms PLaplaceGenus.exists_secondSurface_segmentFields_near_ball
#print axioms PLaplaceGenus.exists_secondSolution_sameFaceCurrent_ball
