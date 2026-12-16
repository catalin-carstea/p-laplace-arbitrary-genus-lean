import HolomorphicTraceFirstLocal
import WeightedBoundaryAssembly

/-!
# Lemma 9, linked assembly: segment data exporting their solutions

The existing constructions `exists_nhds_firstSurfaceSegmentData` and
`exists_secondSurface_segmentFields_ball` only produce `Nonempty` segment data, forgetting which
solutions they contain. For the linked assembly of Lemma 9 (the second solution must be the
`C₂`-solution with the boundary values of the *global* CGO family on all of `∂M`), we need:

* `exists_nhds_firstSurfaceSegmentData_linked` : as `exists_nhds_firstSurfaceSegmentData`, also
  exporting that for `ε = ±1` and all large `t` the solutions of the segment data are the real and
  imaginary parts of `L.v (εt)` (the solutions of the local CGO family `L`);
* `exists_secondSurface_segmentFields_ball_linked` : as `exists_secondSurface_segmentFields_ball`,
  but for *given* surface-2 solutions `u₂, w₂` with the boundary values and the face currents
  (`SameFaceCurrents`) of the surface-1 solutions, and exporting `D.u₂ = u₂`, `D.w₂ = w₂`.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex Bornology
open scoped Manifold ContDiff Topology


namespace PLaplaceGenus

local notation "E" => ChartPlane

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] in
/-- **Surface-1 segment data from a local CGO family.** Every nondegenerate segment in some
neighbourhood of `x₀` carries `FirstSurfaceSegmentData`. -/
theorem exists_nhds_firstSurfaceSegmentData_linked {k : ι} {C₁ : SurfaceConductivityDensity c}
    {f g : M → ℝ} {x₀ : ℝ} (L : FirstSurfaceLocalCGO k C₁ f g x₀) :
    ∃ W ∈ 𝓝 x₀, ∀ a b : ℝ, a < b → Icc a b ⊆ W →
      ∃ D : FirstSurfaceSegmentData k C₁ f g a b, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
        ∀ᶠ t in atTop, D.u₁ ε t = (fun p => (L.v ((ε * t : ℝ) : ℂ) p).re) ∧
          D.w₁ ε t = (fun p => (L.v ((ε * t : ℝ) : ℂ) p).im) := by
  classical
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 (L.hO.mem_nhds L.hx₀)
  set δ := ε₀ / 2 with hδ
  have hδ0 : 0 < δ := half_pos hε₀
  set lo := x₀ - δ
  set hi := x₀ + δ
  have hJO : Icc lo hi ⊆ L.O := by
    intro y hy
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by simp only [lo] at hy; linarith [hy.1], by simp only [hi] at hy; linarith [hy.2]⟩
  refine ⟨Ioo lo hi, Ioo_mem_nhds (by linarith) (by linarith), fun a b hab hsub => ?_⟩
  -- the clamp
  let cl : ℝ → ℝ := fun x => max lo (min hi x)
  have hcl : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
  have hclJ : ∀ x, cl x ∈ Icc lo hi := fun x =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclid : ∀ x ∈ Icc lo hi, cl x = x := fun x hx => by
    simp only [cl, min_eq_right hx.2, max_eq_right hx.1]
  have hclO : ∀ x, cl x ∈ L.O := fun x => hJO (hclJ x)
  have hIccJ : ∀ x ∈ Icc a b, x ∈ Ioo lo hi := fun x hx => hsub hx
  have hIccO : ∀ x ∈ Icc a b, x ∈ L.O := fun x hx => hJO (Ioo_subset_Icc_self (hIccJ x hx))
  have hclev : ∀ x ∈ Icc a b, ∀ᶠ y in 𝓝 x, cl y = y := fun x hx => by
    filter_upwards [Ioo_mem_nhds (hIccJ x hx).1 (hIccJ x hx).2] with y hy
    exact hclid y (Ioo_subset_Icc_self hy)
  have hclx : ∀ x ∈ Icc a b, cl x = x := fun x hx => (hclev x hx).self_of_nhds
  -- the arc
  let γ : ℝ → ℂ := fun x => L.Φ₁ (stripToFace (cl x, 0))
  let γ' : ℝ → ℂ := fun x =>
    fderiv ℝ L.Φ₁ (stripToFace (cl x, 0)) (EuclideanSpace.single 1 (-1))
  have hq : Continuous fun x => stripToFace (cl x, 0) :=
    contDiff_stripToFace_face.continuous.comp hcl
  have hγc : Continuous γ := L.hΦ₁.continuous.comp hq
  have hγΩ : ∀ x, γ x ∈ L.Ω := fun x => L.hOΩ _ (hclO x)
  have hγ'c : Continuous γ' :=
    ((L.hΦ₁.continuous_fderiv one_ne_zero).comp hq).clm_apply continuous_const
  -- the weights
  let σ : ℂ → ℂ := fun z => (((L.sR z)⁻¹ : ℝ) : ℂ)
  let s : ℂ → ℂ := fun z => ((L.sR z : ℝ) : ℂ)
  have hσC : ContDiffOn ℝ 1 σ L.Ω :=
    ofRealCLM.contDiff.comp_contDiffOn (L.hsR.inv fun z hz => (L.hsR0 z hz).ne')
  have hsC : ContDiffOn ℝ 1 s L.Ω := ofRealCLM.contDiff.comp_contDiffOn L.hsR
  have hσd : ∀ z ∈ L.Ω, HasFDerivAt σ (fderiv ℝ σ z) z := fun z hz =>
    ((hσC.contDiffAt (L.hΩ.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  -- the constant `Mb`
  have hcont : ContinuousOn (fun x => ‖s (γ x)‖ + ‖fderiv ℝ σ (γ x)‖ + ‖deriv L.F (γ x)‖ +
      ‖γ' x‖) (Icc a b) := by
    have h1 : Continuous fun x => s (γ x) :=
      hsC.continuousOn.comp_continuous hγc hγΩ
    have h2 : Continuous fun x => fderiv ℝ σ (γ x) :=
      (hσC.continuousOn_fderiv_of_isOpen L.hΩ le_rfl).comp_continuous hγc hγΩ
    have h3 : Continuous fun x => deriv L.F (γ x) :=
      L.hF.deriv.continuousOn.comp_continuous hγc hγΩ
    exact (((h1.norm.add h2.norm).add h3.norm).add hγ'c.norm).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  -- the solution family, extended trivially to the parameters without a solution
  let P : ℂ → Prop := fun κ => FirstCGOSolutionAt k C₁ L.O L.Φ₁ L.F L.sR κ (L.ρ κ) (L.v κ)
  let ρ' : ℂ → ℂ → ℂ := fun κ => if P κ then L.ρ κ else fun _ => -1
  let vv : ℂ → M → ℂ := fun κ => if P κ then L.v κ else fun _ => 0
  have hK : IsCompact (γ '' Icc a b) := isCompact_Icc.image hγc
  have hKΩ : γ '' Icc a b ⊆ L.Ω := by rintro _ ⟨x, -, rfl⟩; exact hγΩ x
  obtain ⟨hr0, hr1⟩ := cgo_remainder_atTop (ρ := ρ') (K := γ '' Icc a b) (γ := γ)
    (fun x hx => ⟨x, hx, rfl⟩)
    (fun δ hδ => by
      filter_upwards [L.hv, L.hρ0 _ hKΩ hK δ hδ] with κ hP hb z hz
      have hP' : P κ := hP
      have e : ρ' κ = L.ρ κ := by simp only [ρ', hP', ↓reduceIte]
      rw [e]
      exact hb z hz)
    (fun δ hδ => by
      filter_upwards [L.hv, L.hρ1 _ hKΩ hK δ hδ] with κ hP hb z hz
      have hP' : P κ := hP
      have e : ρ' κ = L.ρ κ := by simp only [ρ', hP', ↓reduceIte]
      rw [e]
      exact hb z hz)
  refine ⟨{
    Φ₁ := L.Φ₁
    D₁ := fun x => fderiv ℝ L.Φ₁ (stripToFace (x, 0))
    hΦ₁ := fun x _ => (L.hΦ₁.differentiable one_ne_zero _).hasFDerivAt
    hdet₁ := fun x hx => L.hdet₁ x (hIccO x hx)
    hP₁ := fun x hx => L.hP₁ x (hIccO x hx)
    γ := γ
    γ' := γ'
    hγ := hγc
    hγΦ := fun x hx => by
      filter_upwards [hclev x hx] with y hy
      simp only [γ, hy]
    hγ'D := fun x hx => by simp only [γ', hclx x hx]
    hγinj := fun x hx y hy hxy => by
      have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
      have hy' : y ∈ Icc a b := Ioo_subset_Icc_self hy
      simp only [γ, hclx x hx', hclx y hy'] at hxy
      exact L.hinj (hIccO x hx') (hIccO y hy') hxy
    hγ'0 := fun x hx => by
      have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
      simp only [γ', hclx x hx']
      exact apply_single_one_ne_zero_of_det (L.hdet₁ x (hIccO x hx')) (-1) (by norm_num)
    U := L.Ω
    hU := L.hΩc
    F := L.F
    hFU := L.hF
    hnc := L.hnc
    hγU := fun x _ => hγΩ x
    hb₀ := (L.hF.deriv.continuousOn.comp_continuous hγc hγΩ).mul hγ'c
    hFb := fun x hx => by
      simp only [γ, hclx x hx]
      exact L.hFb x (hIccO x hx)
    σ := σ
    s := s
    Lσ := fun z => fderiv ℝ σ z
    Mb := max B 0
    hMb := le_max_right _ _
    hσ := fun x _ => hσd _ (hγΩ x)
    hsσ := fun x _ => by
      simp only [s, σ]
      rw [← ofReal_mul, mul_inv_cancel₀ (L.hsR0 _ (hγΩ x)).ne', ofReal_one]
    hbd := fun x hx => by
      have h := hB x hx
      have hn : 0 ≤ ‖s (γ x)‖ + ‖fderiv ℝ σ (γ x)‖ + ‖deriv L.F (γ x)‖ + ‖γ' x‖ := by positivity
      rw [Real.norm_of_nonneg hn] at h
      have h' := h.trans (le_max_left B 0)
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        linarith [norm_nonneg (s (γ x)), norm_nonneg (fderiv ℝ σ (γ x)),
          norm_nonneg (deriv L.F (γ x)), norm_nonneg (γ' x)]
    hsγ := fun x hx => by
      simp only [s, γ, hclx x hx]
      rw [L.hsγ x (hIccO x hx)]
    r := fun ε t => ρ' ((ε * t : ℝ) : ℂ)
    hr := fun ε t x _ => by
      by_cases hP : P ((ε * t : ℝ) : ℂ)
      · simp only [ρ', hP, ↓reduceIte]
        exact L.hρd _ _ (hγΩ x)
      · simp only [ρ', hP, ↓reduceIte]
        exact differentiableAt_const _
    hr0 := hr0
    hr1 := hr1
    u₁ := fun ε t p => (vv ((ε * t : ℝ) : ℂ) p).re
    w₁ := fun ε t p => (vv ((ε * t : ℝ) : ℂ) p).im
    hu₁ := fun ε t => by
      by_cases hP : P ((ε * t : ℝ) : ℂ)
      · simp only [vv, hP, ↓reduceIte]; exact hP.1
      · simp only [vv, hP, ↓reduceIte, zero_re]; exact contMDiff_const
    hw₁ := fun ε t => by
      by_cases hP : P ((ε * t : ℝ) : ℂ)
      · simp only [vv, hP, ↓reduceIte]; exact hP.2.1
      · simp only [vv, hP, ↓reduceIte, zero_im]; exact contMDiff_const
    hdivu₁ := fun ε t k' q hq => by
      by_cases hP : P ((ε * t : ℝ) : ℂ)
      · simp only [vv, hP, ↓reduceIte]; exact hP.2.2.1 k' q hq
      · simp only [vv, hP, ↓reduceIte, zero_re]; exact chartDivergence_covector_zero C₁ k' q
    hdivw₁ := fun ε t k' q hq => by
      by_cases hP : P ((ε * t : ℝ) : ℂ)
      · simp only [vv, hP, ↓reduceIte]; exact hP.2.2.2.1 k' q hq
      · simp only [vv, hP, ↓reduceIte, zero_im]; exact chartDivergence_covector_zero C₁ k' q
    hread₁ := fun ε t x hx => by
      by_cases hP : P ((ε * t : ℝ) : ℂ)
      · filter_upwards [hP.2.2.2.2 x (hIccO x hx)] with y hy
        simp only [σ, ρ', vv, hP, ↓reduceIte]
        rw [hy, mul_comm I, Complex.re_add_im]
      · filter_upwards with y
        simp only [σ, ρ', vv, hP, ↓reduceIte]
        simp }, fun ε hε => ?_⟩
  filter_upwards [eventually_atTop_of_cobounded L.hv ε hε] with t ht
  have hP : P ((ε * t : ℝ) : ℂ) := ht
  refine ⟨funext fun p => ?_, funext fun p => ?_⟩ <;> simp only [vv, hP, ↓reduceIte]


variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) [Fintype ι]
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc horient in
/-- **The surface-2 fields of Lemma 9 on any face segment of the chart ball.** -/
theorem exists_secondSurface_segmentFields_ball_linked [CompactSpace M] [PreconnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C₁ C₂ : SurfaceConductivityDensity c)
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
    (hread₂ : SecondSurfaceComplexReading (c k) Φ₂ a b)
    (u₂ w₂ : ℝ → ℝ → M → ℝ)
    (hu₂ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (u₂ ε t))
    (hw₂ : ∀ ε t, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ ε t))
    (hdivu₂ : ∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
      chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector (u₂ ε t) (c k') x) q = 0)
    (hdivw₂ : ∀ ε t, ∀ k', ∀ q ∈ (c k').domain,
      chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector (w₂ ε t) (c k') x) q = 0)
    (hbu : ∀ ε t, ∀ x ∈ (𝓡∂ 2).boundary M, u₂ ε t x = u₁ ε t x)
    (hbw : ∀ ε t, ∀ x ∈ (𝓡∂ 2).boundary M, w₂ ε t x = w₁ ε t x)
    (hfu : ∀ ε t, SameFaceCurrents c C₁ C₂ (u₁ ε t) (u₂ ε t))
    (hfw : ∀ ε t, SameFaceCurrents c C₁ C₂ (w₁ ε t) (w₂ ε t)) :
    ∃ D : SecondSurfaceSegmentFields k C₁ C₂ Φ₂ a b σ F s r γ γ', D.u₂ = u₂ ∧ D.w₂ = w₂ := by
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
    fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, hsγ, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl⟩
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
    have hre := hfu ε t k (-x) (hwin hx)
    have him := hfw ε t k (-x) (hwin hx)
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

#print axioms PLaplaceGenus.exists_nhds_firstSurfaceSegmentData_linked
#print axioms PLaplaceGenus.exists_secondSurface_segmentFields_ball_linked
