import HolomorphicTraceEnergy

/-!
# Transfer of a holomorphic trace: the convention bridge (Lemma 9)

The chart-local sign lemma `holomorphicTrace_boundary_claim_chart` works on a
strip `(x, y)` with interior `y > 0`, boundary face `y = 0` and positive
boundary tangent `+e_x`. The energy lemma `holomorphicTrace_energy` works in
the chart coordinates `(q₀, q₁)` of `chartProductCoordinates`, with interior
`q₀ > 0`, face `q₀ = 0` and positive boundary tangent `-e₁`.

The two are related by `stripToFace (x, y) = (q₀, q₁) = (y, -x)`. Its matrix
`!![0, 1; -1, 0]` is a rotation (orthogonal, determinant one), so it preserves
orientation and the conformal structure; it maps the face `y = 0` to the face
`q₀ = 0`, the interior to the interior and `+e_x` to `-e₁`.

* `hasDerivAt_faceTrace` : on a chart face, the tangential derivative of the
  trace of a smooth function is the second component of its chart covector.
* `hasDerivAt_stripTrace` : in the strip parameter `x`,
  `d/dx f(S(x,0)) = faceTangentPairing (∇f)` with
  `faceTangentPairing ξ = ξ(-e₁) = -ξ 1`.
* `faceTangentPairing_chartHodgeStar` : `(⋆ξ)(-e₁) = -(Nξ)₀`.
* `faceHyp_of_strip_deriv` : the conclusion `deriv w x = starDh x` of the sign
  lemma, with `w(x) = l(S(x,0))` and `starDh x = (⋆dh)(S_* e_x)`, is exactly
  the face hypothesis `(N∇h)₀ = ∂₁l` at `S(x,0) = (0, -x)`.
* `holomorphicTrace_faceHyps_of_strip` : both face hypotheses `hbh`, `hbl` of
  `holomorphicTrace_energy` from the two applications of the sign lemma
  (to `F`, giving `dw = ⋆dh`, and to `-iF`, giving `d(-u) = ⋆dl`).
* `holomorphicTrace_mdifferentiable_of_strip` : the energy conclusion with these
  strip hypotheses.
-/

open Set MeasureTheory TopologicalSpace Matrix TauCeti Filter Metric
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-! ### The coordinate change -/

/-- The strip-to-face coordinate change `(x, y) ↦ (q₀, q₁) = (y, -x)`. -/
def stripToFace (p : ℝ × ℝ) : ChartPlane := chartProductCoordinates.symm (p.2, -p.1)

/-- The matrix of `stripToFace`. -/
def stripToFaceMatrix : Mat₂ := !![0, 1; -1, 0]

@[simp] theorem stripToFace_zero (p : ℝ × ℝ) : stripToFace p 0 = p.2 := rfl

@[simp] theorem stripToFace_one (p : ℝ × ℝ) : stripToFace p 1 = -p.1 := rfl

theorem stripToFace_eq_mulVec (p : ℝ × ℝ) (m : Fin 2) :
    stripToFace p m = (stripToFaceMatrix *ᵥ ![p.1, p.2]) m := by
  fin_cases m <;> simp [stripToFaceMatrix, mulVec, dotProduct, Fin.sum_univ_two]

theorem stripToFaceMatrix_det : stripToFaceMatrix.det = 1 := by
  simp [stripToFaceMatrix, det_fin_two]

theorem stripToFaceMatrix_orthogonal : stripToFaceMatrixᵀ * stripToFaceMatrix = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [stripToFaceMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- The face `y = 0` goes to the face `q₀ = 0`, with `q₁ = -x`. -/
theorem stripToFace_face (x : ℝ) : stripToFace (x, 0) = chartProductCoordinates.symm (0, -x) := rfl

/-- The interior `y > 0` goes to the interior `q₀ > 0`. -/
theorem stripToFace_interior_iff (p : ℝ × ℝ) : 0 < stripToFace p 0 ↔ 0 < p.2 := Iff.rfl

theorem chartProductCoordinates_symm_zero_one :
    chartProductCoordinates.symm ((0 : ℝ), (1 : ℝ)) = EuclideanSpace.single 1 1 := by
  apply chartProductCoordinates.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, chartProductCoordinates_apply]
  simp

/-- The positive strip tangent `+e_x` goes to the positive face tangent `-e₁`. -/
theorem hasDerivAt_stripToFace_face (x : ℝ) :
    HasDerivAt (fun x' => stripToFace (x', 0)) (EuclideanSpace.single 1 (-1)) x := by
  have hl : HasDerivAt (fun x' : ℝ => ((0 : ℝ), -x')) ((0 : ℝ), (-1 : ℝ)) x :=
    (hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_neg x)
  have h := chartProductCoordinates.symm.hasFDerivAt.comp_hasDerivAt x hl
  refine h.congr_deriv ?_
  apply chartProductCoordinates.injective
  simp

/-- The pullback of a chart covector by the strip tangent: `ξ(-e₁)`. -/
def faceTangentPairing (ξ : Covector) : ℝ := -ξ 1

/-- `(⋆_N ξ)(-e₁) = -(Nξ)₀`. -/
theorem faceTangentPairing_chartHodgeStar (N : Mat₂) (ξ : Covector) :
    faceTangentPairing (chartHodgeStar N ξ) = -(N *ᵥ ξ) 0 := by
  simp only [faceTangentPairing, chartHodgeStar_one, mulVec_two]

/-- **Pointwise bridge.** `ξ_l(-e₁) = (⋆_N ξ_h)(-e₁)` iff `(N ξ_h)₀ = ξ_l 1`. -/
theorem faceTangentPairing_eq_iff (N : Mat₂) (ξh ξl : Covector) :
    faceTangentPairing ξl = faceTangentPairing (chartHodgeStar N ξh) ↔ (N *ᵥ ξh) 0 = ξl 1 := by
  rw [faceTangentPairing_chartHodgeStar, faceTangentPairing]
  constructor <;> intro h <;> linarith

/-! ### Tangential derivatives of traces on a chart face -/

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A point of the chart face inside the chart ball, as a point of the model
half space. -/
def facePoint (y : ℝ) : EuclideanHalfSpace 2 :=
  ⟨chartProductCoordinates.symm (0, y), le_of_eq (show (0 : ℝ) = _ from rfl)⟩

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem facePoint_mem
    (d : RelativelyCompactSurfaceChart M) {y : ℝ}
    (hy : chartProductCoordinates.symm (0, y) ∈ ball d.center.val d.radius) :
    d.chart.symm (facePoint y) ∈ d.source ∧
      d.coordinates (d.chart.symm (facePoint y)) = chartProductCoordinates.symm (0, y) := by
  have ht : facePoint y ∈ d.chart.target := d.closedBall_subset_target
    (show (facePoint y).val ∈ closedBall d.center.val d.radius from ball_subset_closedBall hy)
  refine ⟨⟨facePoint y, show (facePoint y).val ∈ ball d.center.val d.radius from hy, rfl⟩, ?_⟩
  change (𝓡∂ 2) (d.chart (d.chart.symm (facePoint y))) = _
  rw [d.chart.right_inv ht]
  rfl

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem faceTrace_mem
    (d : RelativelyCompactSurfaceChart M) {y : ℝ}
    (hy : chartProductCoordinates.symm (0, y) ∈ ball d.center.val d.radius) :
    chartProductCoordinates.symm (0, y) ∈ d.coordinates.target ∧
      chartProductCoordinates.symm (0, y) ∈ d.coordinateClosure := by
  obtain ⟨hs, he⟩ := facePoint_mem d hy
  refine ⟨?_, ⟨_, subset_closure hs, he⟩⟩
  rw [← he]
  apply d.coordinates.map_source
  simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.source_subset hs

omit [T2Space M] in
theorem contDiffOn_coordinateReading_target (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    ContDiffOn ℝ ∞ (f ∘ d.coordinates.symm) d.coordinates.target := by
  intro q hq
  have hsrc : d.coordinates.symm q ∈ d.coordinates.source := d.coordinates.map_target hq
  have hsrc' : d.coordinates.symm q ∈ d.chart.source := by
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using hsrc
  have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
    (IsManifold.subset_maximalAtlas hd) hsrc').1
      (hf (d.coordinates.symm q)).contMDiffWithinAt
  rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
  simp only [preimage_univ, univ_inter, coordinates, d.coordinates.right_inv hq] at h
  exact h.mono (d.chart.extend_target_subset_range (I := 𝓡∂ 2))

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem coordinateClosure_subset_target' (d : RelativelyCompactSurfaceChart M) :
    d.coordinateClosure ⊆ d.coordinates.target := by
  rintro _ ⟨x, hx, rfl⟩
  apply d.coordinates.map_source
  simpa only [coordinates, OpenPartialHomeomorph.extend_source]
    using d.compact_closure_source.2 hx

/-- **Tangential derivative on a chart face.** For smooth `f` and a face point
`(0, y)` inside the chart ball, the trace `y ↦ f(0, y)` has derivative the
second component `∂₁f` of the chart covector of `f`. -/
theorem hasDerivAt_faceTrace (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {y : ℝ}
    (hy : chartProductCoordinates.symm (0, y) ∈ ball d.center.val d.radius) :
    HasDerivAt (fun y' => f (d.coordinates.symm (chartProductCoordinates.symm (0, y'))))
      (surfaceChartCovector f d (chartProductCoordinates.symm (0, y)) 1) y := by
  set g := f ∘ d.coordinates.symm with hg
  set T := d.coordinates.target
  have hgc := contDiffOn_coordinateReading_target d hd hf
  have huniq : UniqueDiffOn ℝ T := by
    rw [show T = (𝓡∂ 2).symm ⁻¹' d.chart.target ∩ range (𝓡∂ 2) from d.chart.extend_target]
    exact (𝓡∂ 2).uniqueDiffOn_preimage d.chart.open_target
  set φ : ℝ → ChartPlane := fun y' => chartProductCoordinates.symm (0, y')
  have hφc : Continuous φ :=
    chartProductCoordinates.symm.continuous.comp (continuous_const.prodMk continuous_id)
  set U : Set ℝ := φ ⁻¹' ball d.center.val d.radius
  have hU : IsOpen U := isOpen_ball.preimage hφc
  have hφ : HasDerivAt φ (EuclideanSpace.single 1 1) y := by
    have hl : HasDerivAt (fun y' : ℝ => ((0 : ℝ), y')) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y (0 : ℝ)).prodMk (hasDerivAt_id y)
    have h := chartProductCoordinates.symm.hasFDerivAt.comp_hasDerivAt y hl
    rw [← chartProductCoordinates_symm_zero_one]
    exact h
  have hpT := (faceTrace_mem d hy).1
  have hgd : HasFDerivWithinAt g (fderivWithin ℝ g T (φ y)) T (φ y) :=
    ((hgc.differentiableOn (by simp)) _ hpT).hasFDerivWithinAt
  have hcomp := hgd.comp_hasDerivWithinAt y hφ.hasDerivWithinAt
    (s := U) (fun y' hy' => (faceTrace_mem d hy').1)
  have hderiv : HasDerivAt (g ∘ φ) (fderivWithin ℝ g T (φ y) (EuclideanSpace.single 1 1)) y :=
    hcomp.hasDerivAt (hU.mem_nhds hy)
  refine hderiv.congr_deriv ?_
  -- identify the within-derivative with the chart covector by continuity
  have hK := coordinateClosure_subset_target' d
  have hF1 : ContinuousOn (fun q => fderivWithin ℝ g T q (EuclideanSpace.single 1 1))
      d.coordinateClosure :=
    ((hgc.continuousOn_fderivWithin huniq (by simp)).clm_apply continuousOn_const).mono hK
  have hF2 : ContinuousOn (fun q => surfaceChartCovector f d q 1) d.coordinateClosure :=
    (continuous_apply 1).comp_continuousOn (surfaceChartCovector_continuousOn f hf d hd)
  have hsub := d.domain_subset_coordinateClosure hd
  have heq : EqOn (fun q => fderivWithin ℝ g T q (EuclideanSpace.single 1 1))
      (fun q => surfaceChartCovector f d q 1) (d.domain : Set ChartPlane) := by
    intro q hq
    have hn : T ∈ 𝓝 q := mem_of_superset (d.domain.isOpen.mem_nhds hq) (hsub.trans hK)
    simp only
    rw [fderivWithin_of_mem_nhds hn, hg,
      d.fderiv_coordinateWeight_eq_surfaceChartDifferential hd hf hq]
    simp [surfaceChartCovector, EuclideanSpace.basisFun_apply]
  have hall := heq.of_subset_closure hF1 hF2 hsub
    (d.coordinateClosure_eq_closure_domain hd).subset
  exact hall (faceTrace_mem d hy).2

/-- **Tangential derivative in the strip parameter.** With `x ↦ S(x, 0)` the
face parametrized by the strip coordinate, `d/dx f(S(x,0)) = (∇f)(-e₁)`. -/
theorem hasDerivAt_stripTrace (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {x : ℝ}
    (hx : stripToFace (x, 0) ∈ ball d.center.val d.radius) :
    HasDerivAt (fun x' => f (d.coordinates.symm (stripToFace (x', 0))))
      (faceTangentPairing (surfaceChartCovector f d (stripToFace (x, 0)))) x := by
  have h := hasDerivAt_faceTrace d hd hf (y := -x) hx
  have h2 := h.scomp x (hasDerivAt_neg x)
  simp only [smul_eq_mul, neg_mul, one_mul] at h2
  exact h2

/-- **Bridge at one face point.** Suppose `w` agrees near `x` with the strip
trace of `l`, and `starDh x = (⋆_N dh)(S_* e_x)` is the pullback of the star
of the chart covector of `h` by the strip tangent. Then the conclusion
`deriv w x = starDh x` of the sign lemma is the face hypothesis
`(N ∇h)₀ = ∂₁l` at the face point `S(x, 0) = (0, -x)`. -/
theorem faceHyp_of_strip_deriv (d : RelativelyCompactSurfaceChart M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M) {h l : M → ℝ}
    (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l) (N : Mat₂) {x : ℝ}
    (hx : stripToFace (x, 0) ∈ ball d.center.val d.radius) {w starDh : ℝ → ℝ}
    (hw : w =ᶠ[𝓝 x] fun x' => l (d.coordinates.symm (stripToFace (x', 0))))
    (hstar : starDh x =
      faceTangentPairing (chartHodgeStar N (surfaceChartCovector h d (stripToFace (x, 0)))))
    (hderiv : deriv w x = starDh x) :
    (N *ᵥ surfaceChartCovector h d (chartProductCoordinates.symm (0, -x))) 0 =
      surfaceChartCovector l d (chartProductCoordinates.symm (0, -x)) 1 := by
  have hD := (hasDerivAt_stripTrace d hd hl hx).congr_of_eventuallyEq hw
  rw [hD.deriv, hstar] at hderiv
  exact (faceTangentPairing_eq_iff N _ _).1 hderiv

/-! ### Both face hypotheses of the energy lemma -/

variable {ι : Type*} [Fintype ι] {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem eventually_strip_mem_ball (d : RelativelyCompactSurfaceChart M) {x : ℝ}
    (hx : stripToFace (x, 0) ∈ ball d.center.val d.radius) :
    ∀ᶠ x' in 𝓝 x, stripToFace (x', 0) ∈ ball d.center.val d.radius := by
  have hc : Continuous fun x' : ℝ => stripToFace (x', 0) :=
    chartProductCoordinates.symm.continuous.comp
      (continuous_const.prodMk continuous_neg)
  exact (isOpen_ball.preimage hc).mem_nhds hx

omit [Fintype ι] in
/-- **Convention bridge for Lemma 9.** In every chart `k`, parametrize the face
by the strip coordinate `x ↦ S(x, 0) = (0, -x)`.

* Sign lemma for `F = u + i w`: `wl k` is the imaginary boundary trace (equal
  to `l` on the boundary, `l` the harmonic extension of `w`), `starDh k x` is
  `(⋆_N dh)(S_* e_x)`, and the sign lemma gives `deriv (wl k) x = starDh k x`.
* Sign lemma for `-iF = w - i u`: `wh k` is its imaginary trace `-u = -h`,
  `starDl k x = (⋆_N dl)(S_* e_x)`, and the sign lemma gives
  `deriv (wh k) x = starDl k x`.

Then the face hypotheses `hbh`, `hbl` of `holomorphicTrace_energy` hold, in
exactly the form stated there. -/
theorem holomorphicTrace_faceHyps_of_strip
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (N : ι → ChartPlane → Mat₂) {h l : M → ℝ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l)
    {wl wh starDh starDl : ι → ℝ → ℝ}
    (hwl : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      wl k x = l ((c k).coordinates.symm (stripToFace (x, 0))))
    (hwh : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      wh k x = -h ((c k).coordinates.symm (stripToFace (x, 0))))
    (hsh : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      starDh k x = faceTangentPairing (chartHodgeStar (N k (stripToFace (x, 0)))
        (surfaceChartCovector h (c k) (stripToFace (x, 0)))))
    (hsl : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      starDl k x = faceTangentPairing (chartHodgeStar (N k (stripToFace (x, 0)))
        (surfaceChartCovector l (c k) (stripToFace (x, 0)))))
    (hdh : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      deriv (wl k) x = starDh k x)
    (hdl : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      deriv (wh k) x = starDl k x) :
    (∀ k (y : ℝ), chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
      (N k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector h (c k) (chartProductCoordinates.symm (0, y))) 0 =
        surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y)) 1) ∧
    (∀ k (y : ℝ), chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius →
      (N k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector l (c k) (chartProductCoordinates.symm (0, y))) 0 =
        -surfaceChartCovector h (c k) (chartProductCoordinates.symm (0, y)) 1) := by
  constructor
  · intro k y hy
    have hx : stripToFace (-y, 0) ∈ ball (c k).center.val (c k).radius := by
      rw [stripToFace_face, neg_neg]; exact hy
    have hev : wl k =ᶠ[𝓝 (-y)] fun x' => l ((c k).coordinates.symm (stripToFace (x', 0))) :=
      (eventually_strip_mem_ball (c k) hx).mono fun x' hx' => hwl k x' hx'
    have := faceHyp_of_strip_deriv (c k) (hc k) hl (N k (stripToFace (-y, 0))) hx hev
      (hsh k (-y) hx) (hdh k (-y) hx)
    rw [neg_neg] at this
    rwa [stripToFace_face, neg_neg] at this
  · intro k y hy
    have hx : stripToFace (-y, 0) ∈ ball (c k).center.val (c k).radius := by
      rw [stripToFace_face, neg_neg]; exact hy
    have hev : wh k =ᶠ[𝓝 (-y)]
        fun x' => (fun z => -h z) ((c k).coordinates.symm (stripToFace (x', 0))) :=
      (eventually_strip_mem_ball (c k) hx).mono fun x' hx' => hwh k x' hx'
    have := faceHyp_of_strip_deriv (c k) (hc k) hh.neg (N k (stripToFace (-y, 0))) hx hev
      (hsl k (-y) hx) (hdl k (-y) hx)
    rw [neg_neg] at this
    rw [stripToFace_face, neg_neg] at this
    rw [this]
    have hneg : surfaceChartCovector (fun z => -h z) (c k) (chartProductCoordinates.symm (0, y)) 1 =
        -surfaceChartCovector h (c k) (chartProductCoordinates.symm (0, y)) 1 := by
      have h1 := (hasDerivAt_faceTrace (c k) (hc k) hh.neg hy)
      have h2 := (hasDerivAt_faceTrace (c k) (hc k) hh hy).neg
      exact h1.unique h2
    exact hneg

/-- **Lemma 9, energy conclusion from the strip form of the claim.**
`holomorphicTrace_mdifferentiable` with its face hypotheses supplied by
`holomorphicTrace_faceHyps_of_strip` (with `N = normalizedDensity C`). -/
theorem holomorphicTrace_mdifferentiable_of_strip [CompactSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (hA : OrientedSurfaceCover c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {h l : M → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (hl : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l)
    (hdivh : ∀ k, ∀ q ∈ (c k).domain, chartDivergence
      (fun x => normalizedDensity (C.coeff k x) *ᵥ surfaceChartCovector h (c k) x) q = 0)
    (hdivl : ∀ k, ∀ q ∈ (c k).domain, chartDivergence
      (fun x => normalizedDensity (C.coeff k x) *ᵥ surfaceChartCovector l (c k) x) q = 0)
    {wl wh starDh starDl : ι → ℝ → ℝ}
    (hwl : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      wl k x = l ((c k).coordinates.symm (stripToFace (x, 0))))
    (hwh : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      wh k x = -h ((c k).coordinates.symm (stripToFace (x, 0))))
    (hsh : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      starDh k x = faceTangentPairing (chartHodgeStar
        (normalizedDensity (C.coeff k (stripToFace (x, 0))))
        (surfaceChartCovector h (c k) (stripToFace (x, 0)))))
    (hsl : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      starDl k x = faceTangentPairing (chartHodgeStar
        (normalizedDensity (C.coeff k (stripToFace (x, 0))))
        (surfaceChartCovector l (c k) (stripToFace (x, 0)))))
    (hdh : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      deriv (wl k) x = starDh k x)
    (hdl : ∀ k x, stripToFace (x, 0) ∈ ball (c k).center.val (c k).radius →
      deriv (wh k) x = starDl k x)
    (x : ConformalInterior hA (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun y : ConformalInterior hA (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient) =>
        (h y.val : ℂ) + (l y.val : ℂ) * Complex.I) x := by
  obtain ⟨hbh, hbl⟩ := holomorphicTrace_faceHyps_of_strip hc
    (fun k q => normalizedDensity (C.coeff k q)) hh hl hwl hwh hsh hsl hdh hdl
  exact holomorphicTrace_mdifferentiable hc horient C hC hA ρ hρ hh hl hdivh hdivl hbh hbl x

end PLaplaceGenus

#print axioms PLaplaceGenus.stripToFaceMatrix_det
#print axioms PLaplaceGenus.hasDerivAt_stripToFace_face
#print axioms PLaplaceGenus.faceTangentPairing_eq_iff
#print axioms PLaplaceGenus.hasDerivAt_faceTrace
#print axioms PLaplaceGenus.hasDerivAt_stripTrace
#print axioms PLaplaceGenus.faceHyp_of_strip_deriv
#print axioms PLaplaceGenus.holomorphicTrace_faceHyps_of_strip
#print axioms PLaplaceGenus.holomorphicTrace_mdifferentiable_of_strip
