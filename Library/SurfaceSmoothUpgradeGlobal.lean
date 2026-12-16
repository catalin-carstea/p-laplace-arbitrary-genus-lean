import SurfaceInverseUniquenessConverse
import IsothermalBoundarySmoothUpgrade
import SurfaceDensitySplitting
import SmoothSurfaceMetricExistence

/-!
# Theorem A.1, step B7 globalized: the smooth upgrade on the bordered surface

A `C¹` self-map `Φ` of the surface that fixes the boundary pointwise, keeps the
interior in the interior and pulls a smooth density `C₂` back to a smooth density
`C₁` is smooth (`contMDiff_of_pullbackEq`). At each point the chart reading of `Φ`
pushes the determinant-one part `normalizedDensity C₁` to `normalizedDensity C₂`
(`PullbackEq.normalized_push`). At interior points both have smooth isothermal
coordinates and `contDiffOn_of_isothermal_push` applies
(`contDiffAt_of_isothermal_push`). At boundary points `Φ` fixes the point, the
reading is `C¹` on a closed flat half ball and fixes its face, and
`exists_contDiffOn_flatHalfBallCore_of_isothermal_push` applies with the boundary
isothermal chart `exists_smooth_isothermalChart_at_innerBoundary`.

For a `C¹` diffeomorphism the pullback law inverts (`pullbackEq_symm`), and a
boundary-fixing bijection preserves the interior, so both `Φ` and `Φ⁻¹` are smooth
(`exists_smooth_diffeomorph_of_pullbackEq`).
-/

noncomputable section

open Set Metric Filter Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

omit [ChartedSpace (EuclideanHalfSpace 2) M] in
/-- The coordinates of a trimmed chart source are the closed-side half ball. -/
theorem RelativelyCompactSurfaceChart.coordinates_image_source
    (c : RelativelyCompactSurfaceChart M) :
    c.coordinates '' c.source = ball c.center.val c.radius ∩ {v | 0 ≤ v 0} := by
  ext v
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzt := c.closedBall_subset_target (ball_subset_closedBall hz)
    change (c.chart (c.chart.symm z)).val ∈ ball c.center.val c.radius ∩ {v | 0 ≤ v 0}
    rw [c.chart.right_inv hzt]
    exact ⟨hz, z.property⟩
  · rintro ⟨hb, h0⟩
    let z : EuclideanHalfSpace 2 := ⟨v, h0⟩
    have hz : z ∈ (Subtype.val : EuclideanHalfSpace 2 → EuclideanSpace ℝ (Fin 2)) ⁻¹'
        ball c.center.val c.radius := hb
    have hzt := c.closedBall_subset_target (ball_subset_closedBall hz)
    refine ⟨c.chart.symm z, mem_image_of_mem _ hz, ?_⟩
    change (c.chart (c.chart.symm z)).val = v
    rw [c.chart.right_inv hzt]

/-- Smoothness of a self-map at a point is smoothness of its reading in any two
atlas charts. -/
theorem contMDiffAt_iff_chartReading {n : WithTop ℕ∞} [IsManifold (𝓡∂ 2) n M]
    {Φ : M → M} {a b : RelativelyCompactSurfaceChart M}
    (ha : a.chart ∈ atlas (EuclideanHalfSpace 2) M) (hb : b.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ a.chart.source) (hΦx : Φ x ∈ b.chart.source) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) n Φ x ↔ ContinuousAt Φ x ∧
      ContDiffWithinAt ℝ n (b.coordinates ∘ Φ ∘ a.coordinates.symm) (range (𝓡∂ 2))
        (a.coordinates x) :=
  contMDiffAt_iff_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha)
    (IsManifold.subset_maximalAtlas hb) hx hΦx


/-- Smooth isothermal coordinates on a ball of the chart plane. -/
theorem exists_planar_smooth_isothermal {A : ChartPlane → Mat₂} {q : ChartPlane} {r : ℝ}
    (hr : 0 < r) (hA : ∀ k l, ContDiffOn ℝ ∞ (fun y => A y k l) (ball q r))
    (hPos : ∀ y ∈ ball q r, (A y).PosDef) (hdet : ∀ y ∈ ball q r, (A y).det = 1) :
    ∃ s > 0, ∃ e : ℂ ≃ₜ ℂ, Differentiable ℝ e ∧
      ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) (ball q s) ∧
      ∀ y ∈ ball q s, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
        0 < P.det ∧ P.det⁻¹ • (P * A y * Pᵀ) = 1 := by
  let φ := chartComplexIso
  have hball : ∀ (t : ℝ) (z : ℂ), z ∈ ball (φ q) t → φ.symm z ∈ ball q t := by
    intro t z hz
    rw [mem_ball] at hz ⊢
    rw [← φ.dist_map, φ.apply_symm_apply]
    exact hz
  have hball' : ∀ (t : ℝ) (y : ChartPlane), y ∈ ball q t → φ y ∈ ball (φ q) t := by
    intro t y hy
    rw [mem_ball] at hy ⊢
    rw [φ.dist_map]
    exact hy
  obtain ⟨s, hs, -, e, he, -, heS, hE⟩ := exists_smooth_normalizedConductivityChart
    (A := fun z => A (φ.symm z)) (c := φ q) hr
    (fun k l => (hA k l).comp φ.symm.contDiff.contDiffOn (fun z hz => hball r z hz))
    (fun z hz => hPos _ (hball r z hz)) (fun z hz => hdet _ (hball r z hz))
  refine ⟨s, hs, e, he.differentiable (by norm_num), ?_, ?_⟩
  · exact heS.comp φ.contDiff.contDiffOn (fun y hy => hball' s y hy)
  · intro y hy
    have h := hE (φ y) (hball' s y hy)
    simp only [LinearIsometryEquiv.symm_apply_apply] at h
    exact h

/-- **Interior local upgrade.** A map differentiable on an open set and pushing
`A₁` to `A₂` is smooth at a point near which `A₁` is smooth, and near whose
image `A₂` is smooth (both positive definite of determinant one). -/
theorem contDiffAt_of_isothermal_push {U : Set ChartPlane} (hU : IsOpen U)
    {F : ChartPlane → ChartPlane} (hF : DifferentiableOn ℝ F U)
    {A₁ A₂ : ChartPlane → Mat₂}
    (hpush : ∀ y ∈ U, let J := euclideanJacobian (fderiv ℝ F y);
      0 < J.det ∧ A₂ (F y) = J.det⁻¹ • (J * A₁ y * Jᵀ))
    {q : ChartPlane} (hq : q ∈ U) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hA₁ : ∀ k l, ContDiffOn ℝ ∞ (fun y => A₁ y k l) (ball q r₁))
    (hA₁pos : ∀ y ∈ ball q r₁, (A₁ y).PosDef) (hA₁det : ∀ y ∈ ball q r₁, (A₁ y).det = 1)
    (hA₂ : ∀ k l, ContDiffOn ℝ ∞ (fun y => A₂ y k l) (ball (F q) r₂))
    (hA₂pos : ∀ y ∈ ball (F q) r₂, (A₂ y).PosDef)
    (hA₂det : ∀ y ∈ ball (F q) r₂, (A₂ y).det = 1) :
    ContDiffAt ℝ ∞ F q := by
  obtain ⟨s₁, hs₁, e₁, he₁', he₁, h₁⟩ := exists_planar_smooth_isothermal hr₁ hA₁ hA₁pos hA₁det
  obtain ⟨s₂, hs₂, e₂, he₂', he₂, h₂⟩ := exists_planar_smooth_isothermal hr₂ hA₂ hA₂pos hA₂det
  have h := contDiffOn_of_isothermal_push hU hF hpush isOpen_ball isOpen_ball he₁ he₂ he₁' he₂'
    h₁ h₂
  have hFq : ContinuousAt F q := (hF q hq).continuousWithinAt.continuousAt (hU.mem_nhds hq)
  have hmem : U ∩ ball q s₁ ∩ F ⁻¹' ball (F q) s₂ ∈ 𝓝 q :=
    inter_mem (inter_mem (hU.mem_nhds hq) (ball_mem_nhds q hs₁))
      (hFq.preimage_mem_nhds (ball_mem_nhds _ hs₂))
  exact h.contDiffAt hmem


section Global

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- In an atlas chart, interior points have positive normal coordinate. -/
theorem surfaceInteriorPoint_iff_pos {e : OpenPartialHomeomorph M (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) M) {x : M} (hx : x ∈ e.source) :
    (𝓡∂ 2).IsInteriorPoint x ↔ 0 < (e x).val 0 := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) he hx]
  have hr := interior_range_modelWithCornersEuclideanHalfSpace 2
  constructor
  · intro h
    have h' := e.interior_extend_target_subset_interior_range h
    rw [hr] at h'
    exact h'
  · intro h
    apply e.mem_interior_extend_target (e.map_source hx)
    rw [hr]
    exact h

/-- Coordinates of an open set of interior points form an open set. -/
theorem RelativelyCompactSurfaceChart.isOpen_coordinates_image (a : RelativelyCompactSurfaceChart M)
    (ha : a.chart ∈ atlas (EuclideanHalfSpace 2) M) {S : Set M} (hS : IsOpen S)
    (hsrc : S ⊆ a.chart.source) (hint : S ⊆ (𝓡∂ 2).interior M) :
    IsOpen (a.coordinates '' S) := by
  apply isOpen_iff_mem_nhds.2
  rintro _ ⟨x, hx, rfl⟩
  have hpos := (surfaceInteriorPoint_iff_pos ha (hsrc hx)).1 (hint hx)
  have hext : a.coordinates x ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hpos
  exact a.chart.extend_image_nhds_mem_nhds_of_mem_interior_range (hsrc hx) hext (hS.mem_nhds hx)

variable {ι : Type*} {c : ι → RelativelyCompactSurfaceChart M}

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The normalized readings of a smooth density are smooth, positive definite and of
determinant one on any subset of the closed chart core. -/
theorem SurfaceConductivityDensity.IsSmooth.normalized_on {C : SurfaceConductivityDensity c}
    (hC : C.IsSmooth c) {i : ι} {K : Set ChartPlane} (hK : K ⊆ (c i).coordinateClosure) :
    (∀ k l, ContDiffOn ℝ ∞ (fun y => normalizedDensity (C.coeff i y) k l) K) ∧
      (∀ y ∈ K, (normalizedDensity (C.coeff i y)).PosDef) ∧
      (∀ y ∈ K, (normalizedDensity (C.coeff i y)).det = 1) :=
  ⟨fun k l => (hC.normalized_contDiffOn i k l).mono hK,
    fun _ hy => (C.splitting i (hK hy)).2.2.1, fun _ hy => (C.splitting i (hK hy)).2.2.2⟩

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- `PullbackEq` read at an interior point: the chart reading of `Φ` pushes the
normalized reading of `C₁` to that of `C₂`. -/
theorem SurfaceConductivityDensity.PullbackEq.normalized_push {Φ : M → M}
    {C₁ C₂ : SurfaceConductivityDensity c} (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂)
    {i j : ι} {p : M} (hp : p ∈ (c i).source) (hΦp : Φ p ∈ (c j).source)
    (hpint : p ∈ (𝓡∂ 2).interior M) {y : ChartPlane} (hy : (c i).coordinates p = y) :
    let J := euclideanJacobian (fderiv ℝ ((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm) y)
    0 < J.det ∧ normalizedDensity (C₂.coeff j (((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm) y)) =
      J.det⁻¹ • (J * normalizedDensity (C₁.coeff i y) * Jᵀ) := by
  subst hy
  intro J
  obtain ⟨hJ, heq⟩ := hpull i j p hp hΦp hpint
  have hJ' : 0 < J.det := hJ
  have hFp : ((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm) ((c i).coordinates p) =
      (c j).coordinates (Φ p) := by
    simp only [Function.comp_apply]
    rw [(c i).chart.extend_left_inv ((c i).source_subset hp)]
  refine ⟨hJ', ?_⟩
  rw [hFp]
  have heq' : C₂.coeff j ((c j).coordinates (Φ p)) = J.det⁻¹ • (J * C₁.coeff i ((c i).coordinates p) * Jᵀ) :=
    heq
  rw [heq']
  exact normalizedDensity_change_coordinates hJ'


/-- **Step B7, global form.** On a surface covered by the inner sources of atlas charts,
a `C¹` self-map fixing the boundary pointwise, keeping the interior in the interior and
pulling the smooth density `C₂` back to the smooth density `C₁` is smooth at every point. -/
theorem contMDiffAt_of_pullbackEq [T2Space M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {C₁ C₂ : SurfaceConductivityDensity c} (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    {Φ : M → M} (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hint : ∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M)
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) (x : M) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ Φ x := by
  have hcont : Continuous Φ := hΦ.continuous
  have hmem : ∀ y : M, ∃ i, y ∈ (c i).innerSource := fun y =>
    mem_iUnion.1 (hcover ▸ mem_univ y)
  have hread : ∀ i j (p : M), p ∈ (c i).chart.source → Φ p ∈ (c j).chart.source →
      ContDiffWithinAt ℝ 1 ((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm) (range (𝓡∂ 2))
        ((c i).coordinates p) :=
    fun i j p hp hΦp => ((contMDiffAt_iff_chartReading (hc i) (hc j) hp hΦp).1 (hΦ p)).2
  obtain ⟨i, hxi⟩ := hmem x
  have hxs : x ∈ (c i).source := (c i).innerSource_subset_source hxi
  have hxc : x ∈ (c i).chart.source := (c i).source_subset hxs
  by_cases hx : x ∈ (𝓡∂ 2).interior M
  · obtain ⟨j, hΦxj⟩ := hmem (Φ x)
    have hΦxs : Φ x ∈ (c j).source := (c j).innerSource_subset_source hΦxj
    have hΦxc : Φ x ∈ (c j).chart.source := (c j).source_subset hΦxs
    let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
    let S := ((c i).source ∩ Φ ⁻¹' (c j).source) ∩ (𝓡∂ 2).interior M
    have hSo : IsOpen S := ((c i).isOpen_source.inter ((c j).isOpen_source.preimage hcont)).inter
      ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
    have hU := (c i).isOpen_coordinates_image (hc i) hSo
      (fun p hp => (c i).source_subset hp.1.1) (fun p hp => hp.2)
    have hFp : F ((c i).coordinates x) = (c j).coordinates (Φ x) := by
      simp only [F, Function.comp_apply]
      rw [(c i).chart.extend_left_inv hxc]
    have hdiff : DifferentiableOn ℝ F ((c i).coordinates '' S) := by
      rintro _ ⟨p, hp, rfl⟩
      have hpc := (c i).source_subset hp.1.1
      have hr := hread i j p hpc ((c j).source_subset hp.1.2)
      have hint' : range (𝓡∂ 2) ∈ 𝓝 ((c i).coordinates p) := by
        apply mem_interior_iff_mem_nhds.1
        rw [interior_range_modelWithCornersEuclideanHalfSpace]
        exact (surfaceInteriorPoint_iff_pos (hc i) hpc).1 hp.2
      exact ((hr.contDiffAt hint').differentiableAt (by norm_num)).differentiableWithinAt
    have hpush : ∀ y ∈ (c i).coordinates '' S, let J := euclideanJacobian (fderiv ℝ F y);
        0 < J.det ∧ normalizedDensity (C₂.coeff j (F y)) =
          J.det⁻¹ • (J * normalizedDensity (C₁.coeff i y) * Jᵀ) := by
      rintro _ ⟨p, hp, rfl⟩
      exact hpull.normalized_push hp.1.1 hp.1.2 hp.2 rfl
    have hq : (c i).coordinates x ∈ ((c i).domain : Set ChartPlane) := by
      rw [← (c i).coordinates_image_source_interior (hc i)]
      exact ⟨x, ⟨hxs, hx⟩, rfl⟩
    have hFq : F ((c i).coordinates x) ∈ ((c j).domain : Set ChartPlane) := by
      rw [hFp, ← (c j).coordinates_image_source_interior (hc j)]
      exact ⟨Φ x, ⟨hΦxs, hint x hx⟩, rfl⟩
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 (c i).domain.isOpen _ hq
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.1 (c j).domain.isOpen _ hFq
    obtain ⟨n₁, p₁, d₁⟩ := h₁.normalized_on (hb₁.trans ((c i).domain_subset_coordinateClosure (hc i)))
    obtain ⟨n₂, p₂, d₂⟩ := h₂.normalized_on (hb₂.trans ((c j).domain_subset_coordinateClosure (hc j)))
    have hF := contDiffAt_of_isothermal_push hU hdiff hpush ⟨x, ⟨⟨hxs, hΦxs⟩, hx⟩, rfl⟩
      hr₁ hr₂ n₁ p₁ d₁ n₂ p₂ d₂
    exact (contMDiffAt_iff_chartReading (hc i) (hc j) hxc hΦxc).2
      ⟨hcont.continuousAt, hF.contDiffWithinAt⟩
  · have hxB : x ∈ (𝓡∂ 2).boundary M := by
      rw [← (𝓡∂ 2).compl_interior]
      exact hx
    have hΦx : Φ x = x := hfix x hxB
    let F := (c i).coordinates ∘ Φ ∘ (c i).coordinates.symm
    let q := (c i).coordinates x
    have hq0 : q 0 = 0 := (surfaceBoundaryPoint_iff_chart_zero (hc i) hxc).1 hxB
    let S := (c i).source ∩ Φ ⁻¹' (c i).source
    have hSo : IsOpen S := (c i).isOpen_source.inter ((c i).isOpen_source.preimage hcont)
    have hxS : x ∈ S := ⟨hxs, by rw [mem_preimage, hΦx]; exact hxs⟩
    have hT : (c i).coordinates.target ∩ (c i).coordinates.symm ⁻¹' S ∈
        𝓝[range (𝓡∂ 2)] q := by
      refine inter_mem ((c i).chart.extend_target_mem_nhdsWithin hxc) ?_
      have h := hSo.mem_nhds hxS
      rw [← (c i).chart.map_extend_symm_nhdsWithin_range (I := 𝓡∂ 2) hxc] at h
      exact h
    obtain ⟨δ, hδ, hδT⟩ := Metric.mem_nhdsWithin_iff.1 hT
    have hK : ∀ v ∈ shiftedFlatHalfBallCore 0 q (δ / 2),
        v ∈ (c i).coordinates.target ∧ (c i).coordinates.symm v ∈ S := by
      intro v hv
      apply hδT
      refine ⟨mem_ball.2 ((mem_closedBall.1 hv.1).trans_lt (by linarith)), ?_⟩
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hv.2
    have hF1 : ContDiffOn ℝ 1 F (shiftedFlatHalfBallCore 0 q (δ / 2)) := by
      intro v hv
      obtain ⟨ht, hp⟩ := hK v hv
      have h := hread i i _ ((c i).source_subset hp.1) ((c i).source_subset hp.2)
      rw [(c i).coordinates.right_inv ht] at h
      refine h.mono fun w hw => ?_
      rw [range_modelWithCornersEuclideanHalfSpace]
      exact hw.2
    have hface : ∀ v ∈ shiftedFlatHalfBallCore 0 q (δ / 2), v 0 = 0 → F v = v := by
      intro v hv hv0
      obtain ⟨ht, hp⟩ := hK v hv
      have hpB : (c i).coordinates.symm v ∈ (𝓡∂ 2).boundary M := by
        apply (surfaceBoundaryPoint_iff_chart_zero (hc i) ((c i).source_subset hp.1)).2
        change ((c i).coordinates ((c i).coordinates.symm v)) 0 = 0
        rw [(c i).coordinates.right_inv ht]
        exact hv0
      simp only [F, Function.comp_apply]
      rw [hfix _ hpB, (c i).coordinates.right_inv ht]
    have hFH : MapsTo F (shiftedFlatHalfBallCore 0 q (δ / 2)) {z | 0 ≤ z 0} := fun v _ =>
      ((c i).chart (Φ ((c i).coordinates.symm v))).property
    have hKcl : shiftedFlatHalfBallCore 0 q (δ / 2) ⊆ (c i).coordinateClosure := by
      intro v hv
      obtain ⟨ht, hp⟩ := hK v hv
      exact ⟨_, subset_closure hp.1, (c i).coordinates.right_inv ht⟩
    obtain ⟨n₁, p₁, d₁⟩ := h₁.normalized_on hKcl
    have hpush : ∀ y ∈ shiftedFlatHalfBallOpen 0 q (δ / 2),
        let J := euclideanJacobian (fderiv ℝ F y)
        0 < J.det ∧ normalizedDensity (C₂.coeff i (F y)) =
          J.det⁻¹ • (J * normalizedDensity (C₁.coeff i y) * Jᵀ) := by
      intro y hy
      have hyK : y ∈ shiftedFlatHalfBallCore 0 q (δ / 2) :=
        shiftedFlatHalfBallOpen_subset_core 0 q (δ / 2) hy
      obtain ⟨ht, hp⟩ := hK y hyK
      have hpint : (c i).coordinates.symm y ∈ (𝓡∂ 2).interior M := by
        apply (surfaceInteriorPoint_iff_pos (hc i) ((c i).source_subset hp.1)).2
        change 0 < ((c i).coordinates ((c i).coordinates.symm y)) 0
        rw [(c i).coordinates.right_inv ht]
        exact hy.2
      exact hpull.normalized_push hp.1 hp.2 hpint ((c i).coordinates.right_inv ht)
    obtain ⟨n₂, p₂, d₂⟩ := h₂.normalized_on (i := i) subset_rfl
    obtain ⟨U, hUo, hqU, e, he, -, heU, hE⟩ :=
      exists_smooth_isothermalChart_at_innerBoundary (c i) (hc i) x hxi hxB n₂ p₂ d₂
    have hsrc_cl : (c i).coordinates '' (c i).source ⊆ (c i).coordinateClosure :=
      image_mono subset_closure
    have hqb : q ∈ ball (c i).center.val (c i).radius := by
      have h : q ∈ (c i).coordinates '' (c i).source := ⟨x, hxs, rfl⟩
      rw [(c i).coordinates_image_source] at h
      exact h.1
    obtain ⟨s, hs, hFs⟩ := exists_contDiffOn_flatHalfBallCore_of_isothermal_push q hq0
      (by linarith) hF1 hface hFH n₁ p₁ d₁ hpush (hUo.inter isOpen_ball) ⟨hqU, hqb⟩
      (heU.mono inter_subset_left) (he.differentiable (by norm_num)) (fun z hz => by
        have hz' : z ∈ (c i).coordinates '' (c i).source := by
          rw [(c i).coordinates_image_source]
          exact ⟨hz.1.2, hz.2⟩
        exact hE z ⟨hz.1.1, hsrc_cl hz'⟩)
    have hqK : q ∈ shiftedFlatHalfBallCore 0 q s :=
      ⟨mem_closedBall_self hs.le, by show 0 ≤ q 0; rw [hq0]⟩
    have hKnhds : shiftedFlatHalfBallCore 0 q s ∈ 𝓝[range (𝓡∂ 2)] q := by
      have e : shiftedFlatHalfBallCore 0 q s = closedBall q s ∩ range (𝓡∂ 2) := by
        rw [range_modelWithCornersEuclideanHalfSpace]
        rfl
      rw [e]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds q hs))
        self_mem_nhdsWithin
    have hΦxc : Φ x ∈ (c i).chart.source := by rw [hΦx]; exact hxc
    exact (contMDiffAt_iff_chartReading (hc i) (hc i) hxc hΦxc).2
      ⟨hcont.continuousAt, (hFs q hqK).mono_of_mem_nhdsWithin hKnhds⟩


/-- **Step B7, global form.** The smooth upgrade of a `C¹` self-map. -/
theorem contMDiff_of_pullbackEq [T2Space M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {C₁ C₂ : SurfaceConductivityDensity c} (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    {Φ : M → M} (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hint : ∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M)
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Φ :=
  fun x => contMDiffAt_of_pullbackEq hc hcover h₁ h₂ hΦ hfix hint hpull x

/-- The chart reading of a `C¹` self-map is differentiable at interior points. -/
theorem chartReading_differentiableAt {Φ : M → M} (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ)
    {a b : RelativelyCompactSurfaceChart M}
    (ha : a.chart ∈ atlas (EuclideanHalfSpace 2) M) (hb : b.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {p : M} (hp : p ∈ a.chart.source) (hΦp : Φ p ∈ b.chart.source)
    (hpint : p ∈ (𝓡∂ 2).interior M) :
    DifferentiableAt ℝ (b.coordinates ∘ Φ ∘ a.coordinates.symm) (a.coordinates p) := by
  have hr := ((contMDiffAt_iff_chartReading ha hb hp hΦp).1 (hΦ p)).2
  have hint' : range (𝓡∂ 2) ∈ 𝓝 (a.coordinates p) := by
    apply mem_interior_iff_mem_nhds.1
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact (surfaceInteriorPoint_iff_pos ha hp).1 hpint
  exact (hr.contDiffAt hint').differentiableAt (by norm_num)

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- A bijection fixing the boundary pointwise keeps interior points interior. -/
theorem mem_interior_of_fix_boundary (Φ : M ≃ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    {x : M} (hx : x ∈ (𝓡∂ 2).interior M) : Φ x ∈ (𝓡∂ 2).interior M := by
  by_contra h
  have hB : Φ x ∈ (𝓡∂ 2).boundary M := by
    rw [← (𝓡∂ 2).compl_interior]
    exact h
  have hx' : Φ x = x := Φ.injective (hfix _ hB)
  rw [hx'] at h
  exact h hx

omit [IsManifold (𝓡∂ 2) ∞ M] in
/-- The inverse of a boundary-fixing bijection fixes the boundary. -/
theorem symm_fix_boundary (Φ : M ≃ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) :
    ∀ x ∈ (𝓡∂ 2).boundary M, Φ.symm x = x := fun x hx => by
  conv_lhs => rw [← hfix x hx]
  exact Φ.symm_apply_apply x

/-- **Inverting the pullback law.** If a `C¹` diffeomorphism fixing the boundary pulls
`C₂` back to `C₁`, its inverse pulls `C₁` back to `C₂`. -/
theorem pullbackEq_symm (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {C₁ C₂ : SurfaceConductivityDensity c} (Φ : M ≃ₘ^1⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) :
    SurfaceConductivityDensity.PullbackEq c Φ.symm C₂ C₁ := by
  intro i j x hxi hyj hx
  set y := Φ.symm x with hy
  have hfix' := symm_fix_boundary Φ.toEquiv hfix
  have hyint : y ∈ (𝓡∂ 2).interior M := mem_interior_of_fix_boundary Φ.symm.toEquiv hfix' hx
  have hΦy : Φ y = x := Φ.apply_symm_apply x
  have hΦyi : Φ y ∈ (c i).source := by rw [hΦy]; exact hxi
  obtain ⟨hJ, heq⟩ := hpull j i y hyj hΦyi hyint
  let G := (c i).coordinates ∘ Φ ∘ (c j).coordinates.symm
  let H := (c j).coordinates ∘ Φ.symm ∘ (c i).coordinates.symm
  have hxc : x ∈ (c i).chart.source := (c i).source_subset hxi
  have hyc : y ∈ (c j).chart.source := (c j).source_subset hyj
  have hHz : H ((c i).coordinates x) = (c j).coordinates y := by
    simp only [H, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hxc]
  have hGd : DifferentiableAt ℝ G ((c j).coordinates y) :=
    chartReading_differentiableAt Φ.contMDiff (hc j) (hc i) hyc ((c i).source_subset hΦyi) hyint
  have hHd : DifferentiableAt ℝ H ((c i).coordinates x) :=
    chartReading_differentiableAt Φ.symm.contMDiff (hc i) (hc j) hxc hyc hx
  -- `G ∘ H = id` near the coordinates of `x`
  let t := (c i).chart.source ∩ Φ.symm ⁻¹' (c j).chart.source
  have ht : t ∈ 𝓝 x := ((c i).chart.open_source.inter
    ((c j).chart.open_source.preimage Φ.symm.continuous)).mem_nhds ⟨hxc, hyc⟩
  have hext : (c i).coordinates x ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact (surfaceInteriorPoint_iff_pos (hc i) hxc).1 hx
  have hev : (G ∘ H) =ᶠ[𝓝 ((c i).coordinates x)] id := by
    filter_upwards [(c i).chart.extend_image_nhds_mem_nhds_of_mem_interior_range hxc hext ht]
    rintro _ ⟨w, hw, rfl⟩
    simp only [G, H, Function.comp_apply, id]
    rw [(c i).chart.extend_left_inv hw.1, (c j).chart.extend_left_inv hw.2,
      Φ.apply_symm_apply]
  have hcomp : HasFDerivAt (G ∘ H)
      ((fderiv ℝ G ((c j).coordinates y)).comp (fderiv ℝ H ((c i).coordinates x)))
      ((c i).coordinates x) := by
    have h := hGd.hasFDerivAt
    rw [← hHz] at h
    have := h.comp ((c i).coordinates x) hHd.hasFDerivAt
    rw [hHz] at this
    exact this
  have hid : (fderiv ℝ G ((c j).coordinates y)).comp (fderiv ℝ H ((c i).coordinates x)) =
      ContinuousLinearMap.id ℝ ChartPlane :=
    hcomp.unique ((hasFDerivAt_id _).congr_of_eventuallyEq hev)
  have hJK : euclideanJacobian (fderiv ℝ G ((c j).coordinates y)) *
      euclideanJacobian (fderiv ℝ H ((c i).coordinates x)) = 1 := by
    rw [← euclideanJacobian_comp, hid, euclideanJacobian_id]
  have hKJ := mul_eq_one_comm.1 hJK
  have hJ' : 0 < (euclideanJacobian (fderiv ℝ G ((c j).coordinates y))).det := hJ
  have hdet : (euclideanJacobian (fderiv ℝ H ((c i).coordinates x))).det *
      (euclideanJacobian (fderiv ℝ G ((c j).coordinates y))).det = 1 := by
    rw [← Matrix.det_mul, hKJ, Matrix.det_one]
  have hK : 0 < (euclideanJacobian (fderiv ℝ H ((c i).coordinates x))).det := by
    by_contra hneg
    have hneg := not_lt.1 hneg
    have := mul_nonpos_of_nonpos_of_nonneg hneg hJ'.le
    linarith
  refine ⟨hK, ?_⟩
  have heq' : C₂.coeff i ((c i).coordinates x) =
      (euclideanJacobian (fderiv ℝ G ((c j).coordinates y))).det⁻¹ •
        (euclideanJacobian (fderiv ℝ G ((c j).coordinates y)) * C₁.coeff j ((c j).coordinates y) *
          (euclideanJacobian (fderiv ℝ G ((c j).coordinates y)))ᵀ) := by
    rw [← hΦy]
    exact heq
  exact density_change_symm hKJ heq'

/-- **Step B7 for diffeomorphisms.** A `C¹` diffeomorphism of the surface fixing the
boundary and pulling the smooth density `C₂` back to the smooth density `C₁` is a smooth
diffeomorphism. -/
theorem exists_smooth_diffeomorph_of_pullbackEq [T2Space M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {C₁ C₂ : SurfaceConductivityDensity c} (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (Φ : M ≃ₘ^1⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hpull : SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂) :
    ∃ Ψ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (Ψ : M → M) = Φ := by
  have hfix' := symm_fix_boundary Φ.toEquiv hfix
  refine ⟨{ toEquiv := Φ.toEquiv
            contMDiff_toFun := contMDiff_of_pullbackEq hc hcover h₁ h₂ Φ.contMDiff hfix
              (fun x hx => mem_interior_of_fix_boundary Φ.toEquiv hfix hx) hpull
            contMDiff_invFun := contMDiff_of_pullbackEq hc hcover h₂ h₁ Φ.symm.contMDiff hfix'
              (fun x hx => mem_interior_of_fix_boundary Φ.symm.toEquiv hfix' hx)
              (pullbackEq_symm hc Φ hfix hpull) }, rfl⟩

end Global

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffAt_of_isothermal_push
#print axioms PLaplaceGenus.contMDiffAt_of_pullbackEq
#print axioms PLaplaceGenus.contMDiff_of_pullbackEq
#print axioms PLaplaceGenus.pullbackEq_symm
#print axioms PLaplaceGenus.exists_smooth_diffeomorph_of_pullbackEq
