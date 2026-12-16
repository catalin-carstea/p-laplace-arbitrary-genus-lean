import HolomorphicTraceFirstAssembly

/-!
# Lemma 9, surface 2: the geometric part of the strip chart data

For the surface-2 isothermal reading `Φ₂ = e ∘ chartComplexIso` (smooth and orientation-preserving
conformal near the face), the strip chart `Z = Φ₂ ∘ stripToFace`, its Beltrami coefficient `μ`,
the face values `Z(x,0) = γ₂ x`, `Z_x(x,0) = γ₂' x` and the agreement of the derivatives of any
two readings on the arc are constructed here. What remains of `SecondSurfaceStripData` is the
analytic data `SecondSurfaceAnalyticData` (harmonic conjugate trace, holomorphic `H`, conformal
weight `sR` with the isothermal equation of the readings, and the weighted bound of Lemma 7).

* `stripCLM` : `stripToFace` as a continuous linear map.
* `surjective_of_chartComplexJacobian_det_ne_zero`, `fderiv_eq_of_comp_eventuallyEq` : two
  readings agreeing through a nondegenerate `Φ` on a set with unique derivatives have equal
  derivatives.
* `im_div_pos_of_det` : the Beltrami coefficient of an orientation-preserving strip chart has
  positive imaginary part.
* `exists_strip_beltrami` : a global `C¹` Beltrami coefficient near a compact set.
* `secondSurfaceStripData_of_analytic` : `SecondSurfaceStripData` with the weighted bound from the
  analytic data.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function Matrix Complex
open scoped Manifold ContDiff Topology Laplacian

namespace PLaplaceGenus

local notation "E" => ChartPlane

/-- `stripToFace` as a continuous linear map. -/
def stripCLM : ℝ × ℝ →L[ℝ] E :=
  (chartProductCoordinates.symm : ℝ × ℝ →L[ℝ] E).comp
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (-(ContinuousLinearMap.fst ℝ ℝ ℝ)))

theorem stripCLM_apply (p : ℝ × ℝ) : stripCLM p = stripToFace p := rfl

theorem stripCLM_one_zero : stripCLM (1, 0) = EuclideanSpace.single 1 (-1) := by
  ext i; fin_cases i <;> simp [stripCLM_apply]

theorem stripCLM_zero_one : stripCLM (0, 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [stripCLM_apply]

/-- Chain rule for strip readings. -/
theorem hasFDerivAt_comp_stripToFace {Φ : E → ℂ} {D : E →L[ℝ] ℂ} {p : ℝ × ℝ}
    (h : HasFDerivAt Φ D (stripToFace p)) :
    HasFDerivAt (fun p => Φ (stripToFace p)) (D.comp stripCLM) p :=
  h.comp p stripCLM.hasFDerivAt

/-- A real-linear map `E → ℂ` with nondegenerate chart Jacobian is surjective. -/
theorem surjective_of_chartComplexJacobian_det_ne_zero {D : E →L[ℝ] ℂ}
    (h : (chartComplexJacobian D).det ≠ 0) : Surjective D := by
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun v hv' => ?_
    have hdec : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
      ext i; fin_cases i <;> simp
    rw [hdec, map_add, map_smul, map_smul] at hv'
    have hre := congrArg Complex.re hv'
    have him := congrArg Complex.im hv'
    simp only [add_re, smul_re, smul_eq_mul, zero_re, add_im, smul_im, zero_im] at hre him
    rw [chartComplexJacobian, Matrix.det_fin_two_of] at h
    set A := D (EuclideanSpace.single 0 1)
    set B := D (EuclideanSpace.single 1 1)
    have h0 : v 0 * (A.re * B.im - B.re * A.im) = 0 := by linear_combination B.im * hre - B.re * him
    have h1 : v 1 * (A.re * B.im - B.re * A.im) = 0 := by linear_combination A.re * him - A.im * hre
    have hv0 : v 0 = 0 := (mul_eq_zero.1 h0).resolve_right h
    have hv1 : v 1 = 0 := (mul_eq_zero.1 h1).resolve_right h
    ext i; fin_cases i
    · exact hv0
    · exact hv1
  have hfin : Module.finrank ℝ E = Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex]; simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (D : E →ₗ[ℝ] ℂ))).1 hinj

/-- **Equal derivatives of two readings.** If `A ∘ Φ = B ∘ Φ` near `q` within a set `K` with
unique derivatives at `q`, `Φ` is differentiable at `q` with nondegenerate derivative and `A`, `B`
are differentiable at `Φ q`, then `DA (Φ q) = DB (Φ q)`. -/
theorem fderiv_eq_of_comp_eventuallyEq {K : Set E} {q : E} (hK : UniqueDiffWithinAt ℝ K q)
    (hq : q ∈ K) {Φ : E → ℂ} {D : E →L[ℝ] ℂ} (hΦ : HasFDerivAt Φ D q)
    (hD : (chartComplexJacobian D).det ≠ 0) {A B : ℂ → ℂ} (hA : DifferentiableAt ℝ A (Φ q))
    (hB : DifferentiableAt ℝ B (Φ q))
    (hAB : (fun y => A (Φ y)) =ᶠ[𝓝[K] q] fun y => B (Φ y)) :
    fderiv ℝ A (Φ q) = fderiv ℝ B (Φ q) := by
  have h1 : HasFDerivWithinAt (fun y => A (Φ y)) ((fderiv ℝ A (Φ q)).comp D) K q :=
    (hA.hasFDerivAt.comp q hΦ).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (fun y => A (Φ y)) ((fderiv ℝ B (Φ q)).comp D) K q :=
    (hB.hasFDerivAt.comp q hΦ).hasFDerivWithinAt.congr_of_eventuallyEq hAB
      (hAB.self_of_nhdsWithin hq)
  have heq := hK.eq h1 h2
  have hs := surjective_of_chartComplexJacobian_det_ne_zero hD
  ext1 w
  obtain ⟨v, rfl⟩ := hs w
  exact congrArg (fun L : E →L[ℝ] ℂ => L v) heq

/-- **Orientation.** For an orientation-preserving `D` (positive chart Jacobian), the strip
Beltrami coefficient `Z_y / Z_x = D e₀ / D (S_* e_x)` has positive imaginary part. -/
theorem im_div_pos_of_det {D : E →L[ℝ] ℂ} (h : 0 < (chartComplexJacobian D).det) :
    0 < (D (EuclideanSpace.single 0 1) / D (EuclideanSpace.single 1 (-1))).im := by
  have hneg : EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) = -EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hneg, map_neg]
  have hB : D (EuclideanSpace.single 1 1) ≠ 0 := by
    have := apply_single_one_ne_zero_of_det h.ne' 1 one_ne_zero
    exact this
  rw [chartComplexJacobian, Matrix.det_fin_two_of] at h
  set A := D (EuclideanSpace.single 0 1)
  set B := D (EuclideanSpace.single 1 1)
  have hN : 0 < Complex.normSq (-B) := Complex.normSq_pos.2 (neg_ne_zero.2 hB)
  rw [Complex.div_im, neg_re, neg_im]
  have : A.im * -B.re / Complex.normSq (-B) - A.re * -B.im / Complex.normSq (-B) =
      (A.re * B.im - B.re * A.im) / Complex.normSq (-B) := by ring
  rw [this]
  exact div_pos h hN

/-- **A global `C¹` Beltrami coefficient of a strip chart near a compact set.** If `Z` is `C²` on
an open `W ⊇ R` (`R` compact) with `Z_x ≠ 0` on `R`, there is a global `C¹` function `μ` with
`Z_x μ = Z_y` near every point of `R` and `μ = Z_y / Z_x` on `R`. -/
theorem exists_strip_beltrami {Z : ℝ × ℝ → ℂ} {W R : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hZ : ContDiffOn ℝ 2 Z W) (hR : IsCompact R) (hRW : R ⊆ W)
    (hZx : ∀ p ∈ R, fderiv ℝ Z p (1, 0) ≠ 0) :
    ∃ μ : ℝ × ℝ → ℂ, ContDiff ℝ 1 μ ∧
      (∀ p ∈ R, ∀ᶠ q in 𝓝 p, fderiv ℝ Z q (1, 0) * μ q = fderiv ℝ Z q (0, 1)) ∧
      ∀ p ∈ R, μ p = fderiv ℝ Z p (0, 1) / fderiv ℝ Z p (1, 0) := by
  have hD1 : ContDiffOn ℝ 1 (fun q => fderiv ℝ Z q) W := hZ.fderiv_of_isOpen hW (by norm_num)
  have hX : ContDiffOn ℝ 1 (fun q => fderiv ℝ Z q (1, 0)) W := hD1.clm_apply contDiffOn_const
  have hY : ContDiffOn ℝ 1 (fun q => fderiv ℝ Z q (0, 1)) W := hD1.clm_apply contDiffOn_const
  set W' := W ∩ (fun q => fderiv ℝ Z q (1, 0)) ⁻¹' {0}ᶜ
  have hW' : IsOpen W' := hX.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hRW' : R ⊆ W' := fun p hp => ⟨hRW hp, hZx p hp⟩
  have hμ0 : ContDiffOn ℝ 1 (fun q => fderiv ℝ Z q (0, 1) / fderiv ℝ Z q (1, 0)) W' :=
    by
      have h := (hY.mono (inter_subset_left (t := (fun q => fderiv ℝ Z q (1, 0)) ⁻¹' {0}ᶜ))).mul
        ((hX.mono inter_subset_left).inv fun q (hq : q ∈ W') => hq.2)
      simpa only [div_eq_mul_inv, Pi.inv_apply] using h
  obtain ⟨χ, K', hχ, hK'c, hK'W, hχ1, hχ0⟩ := exists_strip_cutoff hR hW' hRW'
  obtain ⟨hglob, hloc⟩ := contDiff_cutoff_mul hW' hχ hK'c hK'W hχ0 hχ1 hμ0
  refine ⟨_, hglob, fun p hp => ?_, fun p hp => (hloc p hp).self_of_nhds⟩
  filter_upwards [hloc p hp, hW'.mem_nhds (hRW' hp)] with q hq hqW
  rw [hq, mul_div_cancel₀ _ hqW.2]

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- **Analytic surface-2 data on the face segment** for the surface-2 reading `Φ₂` of the chart
`d`, the arc `γ₂ = Φ₂ ∘ S(·,0)`, the weights `s₂` and the surface-2 solutions `u₂, w₂`, for the
claim with `g` and density `N`, on the strip rectangle `Icc a b ×ˢ Icc 0 η₀` (strip chart
`Z = Φ₂ ∘ stripToFace`):

* the boundary values `ht` of a harmonic conjugate (`d(ht) = (⋆_N dg)(S_* e_x)`);
* an open `V ⊇ Z(R)` with `H` `C¹` on `V`, `∂̄H = 0` on `Z(R)` (holomorphic on the closed
  rectangle, not across the boundary), `H(γ₂ x) = g(S(x,0)) + i ht x`;
* a `C¹` weight `sR` on `V`, positive on `Z(R)`, with `sR(γ₂ x) = s₂ x`;
* `C²` readings `v ε t` on `V` of `u₂ ε t + i w₂ ε t` through `Φ₂` near `Z(R)`, solving
  `div (sR² ∇v) = 0` on `Z(R)` (in the form `sR Δv + 2 ∇sR · ∇v = 0`). -/
structure SecondSurfaceAnalyticData (d : RelativelyCompactSurfaceChart M) (N : E → Mat₂)
    (g : M → ℝ) (a b : ℝ) (Φ₂ : E → ℂ) (γ₂ : ℝ → ℂ) (s₂ : ℝ → ℝ)
    (u₂ w₂ : ℝ → ℝ → M → ℝ) where
  η₀ : ℝ
  hη₀ : 0 < η₀
  ht : ℝ → ℝ
  hht : ContDiff ℝ 2 ht
  hstar : ∀ x ∈ Icc a b, HasDerivAt ht (faceTangentPairing (chartHodgeStar
    (N (stripToFace (x, 0))) (surfaceChartCovector g d (stripToFace (x, 0))))) x
  V : Set ℂ
  hV : IsOpen V
  hRV : ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, Φ₂ (stripToFace p) ∈ V
  H : ℂ → ℂ
  hH : ContDiffOn ℝ 1 H V
  hHz : ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, dzbar H (Φ₂ (stripToFace p)) = 0
  sR : ℂ → ℝ
  hsR : ContDiffOn ℝ 1 sR V
  v : ℝ → ℝ → ℂ → ℂ
  hv : ∀ ε t, ContDiffOn ℝ 2 (v ε t) V
  hvread : ∀ ε t, ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, ∀ᶠ y in 𝓝[d.coordinateClosure] stripToFace p,
    v ε t (Φ₂ y) = (u₂ ε t (d.coordinates.symm y) : ℂ) + I * (w₂ ε t (d.coordinates.symm y) : ℂ)
  hs0 : ∀ p ∈ Icc a b ×ˢ Icc 0 η₀, 0 < sR (Φ₂ (stripToFace p))
  hdiv : ∀ ε t, ∀ p ∈ Icc a b ×ˢ Icc 0 η₀,
    (sR (Φ₂ (stripToFace p)) : ℂ) * Δ (v ε t) (Φ₂ (stripToFace p)) +
      2 * ((fderiv ℝ sR (Φ₂ (stripToFace p)) 1 : ℂ) *
          fderiv ℝ (v ε t) (Φ₂ (stripToFace p)) 1 +
        (fderiv ℝ sR (Φ₂ (stripToFace p)) I : ℂ) * fderiv ℝ (v ε t) (Φ₂ (stripToFace p)) I) = 0
  hsγ : ∀ x ∈ Icc a b, sR (γ₂ x) = s₂ x
  hHγ : ∀ x ∈ Icc a b, H (γ₂ x) =
    (g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ)

/-- The weighted bound only gets easier on a thinner rectangle. -/
theorem StripWeightedBound.mono {a b η η' : ℝ} (hηη : η ≤ η') {Z : ℝ × ℝ → ℂ}
    {H : ℂ → ℂ} {sR : ℂ → ℝ} {v : ℝ → ℝ → ℂ → ℂ}
    (h : StripWeightedBound a b η' Z H sR v) :
    StripWeightedBound a b η Z H sR v := by
  obtain ⟨C₀, hC⟩ := h
  refine ⟨C₀, fun ε hε => ?_⟩
  filter_upwards [hC ε hε] with t ht p hp
  exact ht p ⟨hp.1, hp.2.1, hp.2.2.trans hηη⟩

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- **The surface-2 strip chart data from the analytic data.** For the smooth isothermal
surface-2 reading `Φ₂ = e ∘ chartComplexIso` on an open `U` containing the face points of the
segment, the strip chart `Z = Φ₂ ∘ stripToFace`, its Beltrami coefficient and a thinner
rectangle give `SecondSurfaceStripData` with the weighted bound. -/
theorem secondSurfaceStripData_of_analytic {k : ι} {C₁ C₂ : SurfaceConductivityDensity c}
    {e : ℂ ≃ₜ ℂ} {U : Set E} (hU : IsOpen U)
    (hsm : ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U)
    (hiso : ∀ q ∈ U ∩ (c k).coordinateClosure, SecondIsothermalAt C₂ k e q)
    {a b : ℝ} (hwin : Icc a b ⊆ stripWindow (c k)) (hfU : ∀ x ∈ Icc a b, stripToFace (x, 0) ∈ U)
    {N : E → Mat₂} {g : M → ℝ} {σ F s : ℂ → ℂ} {r : ℝ → ℝ → ℂ → ℂ} {γ γ' : ℝ → ℂ}
    (D₂ : SecondSurfaceSegmentFields k C₁ C₂ (fun y => e (chartComplexIso y)) a b σ F s r γ γ')
    (A : SecondSurfaceAnalyticData (c k) N g a b (fun y => e (chartComplexIso y)) D₂.γ₂ D₂.s₂
      D₂.u₂ D₂.w₂)
    (hWb : StripWeightedBound a b A.η₀ (fun p => e (chartComplexIso (stripToFace p)))
      A.H A.sR A.v) :
    ∃ S : SecondSurfaceStripData (c k) N g a b D₂.γ₂ D₂.γ₂' D₂.s₂ D₂.v₂,
      StripWeightedBound a b S.η S.Z S.H S.sR S.v := by
  set Z : ℝ × ℝ → ℂ := fun p => e (chartComplexIso (stripToFace p)) with hZdef
  have hqK : ∀ x ∈ Icc a b, stripToFace (x, 0) ∈ (c k).coordinateClosure := fun x hx =>
    face_mem_coordinateClosure k (hwin hx)
  have hisoF : ∀ x ∈ Icc a b, SecondIsothermalAt C₂ k e (stripToFace (x, 0)) := fun x hx =>
    hiso _ ⟨hfU x hx, hqK x hx⟩
  -- smoothness and derivative of the strip chart
  have hZs : ContDiffOn ℝ ∞ Z (stripToFace ⁻¹' U) :=
    hsm.comp stripCLM.contDiff.contDiffOn fun p hp => hp
  have hZc : Continuous Z :=
    e.continuous.comp (chartComplexIso.continuous.comp stripCLM.continuous)
  have hZd : ∀ x ∈ Icc a b, HasFDerivAt Z
      ((isothermalReadingDeriv e (stripToFace (x, 0))).comp stripCLM) (x, 0) := fun x hx =>
    hasFDerivAt_comp_stripToFace (hisoF x hx).1
  have hZx0 : ∀ x ∈ Icc a b, fderiv ℝ Z (x, 0) (1, 0) =
      isothermalReadingDeriv e (stripToFace (x, 0)) (EuclideanSpace.single 1 (-1)) := by
    intro x hx
    rw [(hZd x hx).fderiv, ContinuousLinearMap.comp_apply, stripCLM_one_zero]
  have hZy0 : ∀ x ∈ Icc a b, fderiv ℝ Z (x, 0) (0, 1) =
      isothermalReadingDeriv e (stripToFace (x, 0)) (EuclideanSpace.single 0 1) := by
    intro x hx
    rw [(hZd x hx).fderiv, ContinuousLinearMap.comp_apply, stripCLM_zero_one]
  -- the open set where the strip chart is good
  have hS : IsOpen (stripToFace ⁻¹' U) := hU.preimage stripCLM.continuous
  have hDZ : ContinuousOn (fun p => fderiv ℝ Z p (1, 0)) (stripToFace ⁻¹' U ∩ Z ⁻¹' A.V) :=
    (((hZs.continuousOn_fderiv_of_isOpen hS (by simp)).clm_apply continuousOn_const)).mono
      inter_subset_left
  set O := (stripToFace ⁻¹' U ∩ Z ⁻¹' A.V) ∩ (fun p => fderiv ℝ Z p (1, 0)) ⁻¹' {0}ᶜ with hOdef
  have hO : IsOpen O :=
    hDZ.isOpen_inter_preimage (hS.inter (A.hV.preimage hZc)) isOpen_compl_singleton
  have hface : Icc a b ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    have hy0 : y = 0 := hy
    subst hy0
    refine ⟨⟨hfU x hx, A.hRV (x, 0) ⟨hx, le_rfl, A.hη₀.le⟩⟩, ?_⟩
    change fderiv ℝ Z (x, 0) (1, 0) ≠ 0
    rw [hZx0 x hx]
    exact apply_single_one_ne_zero_of_det (hisoF x hx).2.1.ne' (-1) (by norm_num)
  obtain ⟨u, w, -, hw, hsu, h0w, huw⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    hO hface
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.isOpen_iff.1 hw 0 (h0w rfl)
  set η := min A.η₀ (ε₁ / 2) with hηdef
  have hη : 0 < η := lt_min A.hη₀ (half_pos hε₁)
  have hηη : η ≤ A.η₀ := min_le_left _ _
  have hRO : Icc a b ×ˢ Icc 0 η ⊆ O := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine huw ⟨?_, hball ?_⟩
    · exact hsu hx
    · rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hy.1], by linarith [hy.2, min_le_right A.η₀ (ε₁ / 2)]⟩
  have hRR₀ : Icc a b ×ˢ Icc 0 η ⊆ Icc a b ×ˢ Icc 0 A.η₀ := fun p hp =>
    ⟨hp.1, hp.2.1, hp.2.2.trans hηη⟩
  have hOU : O ⊆ stripToFace ⁻¹' U := fun p hp => hp.1.1
  have hZ2 : ContDiffOn ℝ 2 Z O := (hZs.mono hOU).of_le (by norm_cast)
  obtain ⟨μ, hμ, hμZ, hμR⟩ := exists_strip_beltrami hO hZ2 (isCompact_Icc.prod isCompact_Icc)
    hRO (fun p hp => (hRO hp).2)
  refine ⟨{
    η := η
    hη := hη
    μ := μ
    hμ := hμ
    hμim := ?_
    ht := A.ht
    hht := A.hht
    hstar := A.hstar
    W := O
    V := A.V
    hW := hO
    hV := A.hV
    hRW := hRO
    Z := Z
    hZ := hZ2
    hZV := fun p hp => hp.1.2
    H := A.H
    hH := A.hH
    hHz := fun p hp => A.hHz p (hRR₀ hp)
    sR := A.sR
    hsR := A.hsR
    v := A.v
    hv := A.hv
    hs0 := fun p hp => A.hs0 p (hRR₀ hp)
    hdiv := fun ε t p hp => A.hdiv ε t p (hRR₀ hp)
    hμZ := hμZ
    hZ0 := fun x _ => (D₂.hγ₂Φ x).symm
    hZx := ?_
    hsγ := A.hsγ
    hHγ := A.hHγ
    hvD := ?_ },
    hWb.mono hηη⟩
  · intro x hx
    rw [hμR (x, 0) ⟨hx, le_rfl, hη.le⟩, hZy0 x hx, hZx0 x hx]
    exact im_div_pos_of_det (hisoF x hx).2.1
  · intro x hx
    rw [hZx0 x hx]
    have h1 : HasDerivAt D₂.γ₂
        (isothermalReadingDeriv e (stripToFace (x, 0)) (EuclideanSpace.single 1 (-1))) x := by
      have h := (hisoF x hx).1.comp_hasDerivAt x (hasDerivAt_stripToFace_face x)
      have hfun : D₂.γ₂ = fun x' => e (chartComplexIso (stripToFace (x', 0))) := funext D₂.hγ₂Φ
      rw [hfun]
      exact h
    exact h1.unique (D₂.hγ₂ x hx)
  · intro ε t x hx
    have hV : e (chartComplexIso (stripToFace (x, 0))) ∈ A.V :=
      A.hRV (x, 0) ⟨hx, le_rfl, A.hη₀.le⟩
    have hA : DifferentiableAt ℝ (A.v ε t) (e (chartComplexIso (stripToFace (x, 0)))) :=
      ((A.hv ε t).contDiffAt (A.hV.mem_nhds hV)).differentiableAt (by norm_num)
    have hB : DifferentiableAt ℝ (D₂.v₂ ε t) (e (chartComplexIso (stripToFace (x, 0)))) := by
      have := D₂.hv₂ ε t x hx
      rwa [D₂.hγ₂Φ x] at this
    rw [D₂.hγ₂Φ x]
    exact fderiv_eq_of_comp_eventuallyEq (Φ := fun y => e (chartComplexIso y))
      (uniqueDiffOn_coordinateClosure hc k _ (hqK x hx)) (hqK x hx) (hisoF x hx).1
      (hisoF x hx).2.1.ne' hA hB
      (by filter_upwards [A.hvread ε t (x, 0) ⟨hx, le_rfl, A.hη₀.le⟩, D₂.hread ε t x hx]
            with y h1 h2
          exact h1.trans h2.symm)

/-- **Residual hypothesis (surface-2 analytic data).** For every smooth `C₂`-harmonic `g`, every
smooth orientation-preserving isothermal surface-2 reading `e ∘ chartComplexIso` on an open `U`
of the chart plane of `c k`, every nondegenerate face segment with face points in `U`, every
surface-1 data `D₁` for the claim for `g` and surface-2 fields `D₂` for them: analytic data
(`SecondSurfaceAnalyticData`: harmonic conjugate trace, holomorphic `H = g + i g̃`, conformal
weight `sR` and `C²` readings of the surface-2 solutions solving the isothermal equation). -/
def SecondSurfaceAnalyticPremise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c), C₁.IsSmooth c → C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ g : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g → IsChartHarmonic c C₂ g →
      ∀ (k : ι) (U : Set E) (e : ℂ ≃ₜ ℂ), IsOpen U → ContDiff ℝ 1 e → ContDiff ℝ 1 e.symm →
        ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U →
        (∀ q ∈ U ∩ (c k).coordinateClosure, SecondIsothermalAt C₂ k e q) →
      ∀ a b : ℝ, a < b → Icc a b ⊆ stripWindow (c k) →
        (∀ x ∈ Icc a b, stripToFace (x, 0) ∈ U) →
      ∀ (f : M → ℝ) (D₁ : FirstSurfaceSegmentData k C₁ f g a b)
        (D₂ : SecondSurfaceSegmentFields k C₁ C₂ (fun y => e (chartComplexIso y)) a b
          D₁.σ D₁.F D₁.s D₁.r D₁.γ D₁.γ'),
        Nonempty (SecondSurfaceAnalyticData (c k) (fun q => normalizedDensity (C₂.coeff k q)) g
          a b (fun y => e (chartComplexIso y)) D₂.γ₂ D₂.s₂ D₂.u₂ D₂.w₂)

/-- **Residual hypothesis (the weighted bound of Lemma 7 in the surface-2 strip chart).** In the
situation of `SecondSurfaceAnalyticPremise`, for every analytic data `A`, the readings `A.v` of the
surface-2 solutions satisfy `StripWeightedBound` on the strip rectangle of `A`:
eventually `e^{-εt Re H(Z)} sR(Z) |D A.v ε t (Z)| ≤ C₀ t`, `Z = Φ₂ ∘ stripToFace`. -/
def StripWeightedBoundPremise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c), C₁.IsSmooth c → C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ g : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ g → IsChartHarmonic c C₂ g →
      ∀ (k : ι) (U : Set E) (e : ℂ ≃ₜ ℂ), IsOpen U → ContDiff ℝ 1 e → ContDiff ℝ 1 e.symm →
        ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U →
        (∀ q ∈ U ∩ (c k).coordinateClosure, SecondIsothermalAt C₂ k e q) →
      ∀ a b : ℝ, a < b → Icc a b ⊆ stripWindow (c k) →
        (∀ x ∈ Icc a b, stripToFace (x, 0) ∈ U) →
      ∀ (f : M → ℝ) (D₁ : FirstSurfaceSegmentData k C₁ f g a b)
        (D₂ : SecondSurfaceSegmentFields k C₁ C₂ (fun y => e (chartComplexIso y)) a b
          D₁.σ D₁.F D₁.s D₁.r D₁.γ D₁.γ')
        (A : SecondSurfaceAnalyticData (c k) (fun q => normalizedDensity (C₂.coeff k q)) g
          a b (fun y => e (chartComplexIso y)) D₂.γ₂ D₂.s₂ D₂.u₂ D₂.w₂),
        StripWeightedBound a b A.η₀ (fun p => e (chartComplexIso (stripToFace p)))
          A.H A.sR A.v

omit hc in
/-- The surface-2 strip premise from the analytic data and the weighted bound. -/
theorem secondSurfaceStripPremise_of_analytic [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hAn : SecondSurfaceAnalyticPremise c) (hW : StripWeightedBoundPremise c) :
    SecondSurfaceStripPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN g hg hgh k U e hU he hes hsm hiso a b hab hwin hfU f D₁ D₂
  obtain ⟨A⟩ := hAn hA hcover hbd C₁ C₂ h₁ h₂ hDN g hg hgh k U e hU he hes hsm hiso a b hab hwin
    hfU f D₁ D₂
  exact secondSurfaceStripData_of_analytic hA.mem_atlas hU hsm hiso hwin hfU D₂ A
    (hW hA hcover hbd C₁ C₂ h₁ h₂ hDN g hg hgh k U e hU he hes hsm hiso a b hab hwin hfU f D₁ D₂ A)

omit hc in
/-- **The segment premise of (C)** from local CGO families of surface 1, the surface-2 analytic
data, the weighted bound of Lemma 7, and a root chart on the boundary. -/
theorem holomorphicTraceCGOSegmentPremise_of_localCGO [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (root : ι) (hroot : (c root).center.val 0 = 0)
    (h1 : FirstSurfaceLocalCGOPremise c) (hAn : SecondSurfaceAnalyticPremise c)
    (hW : StripWeightedBoundPremise c) : HolomorphicTraceCGOSegmentPremise c :=
  holomorphicTraceCGOSegmentPremise_of_weighted root hroot
    (firstSurfaceSegmentPremise_of_localCGO h1) (secondSurfaceStripPremise_of_analytic hAn hW)

omit hc in
/-- **B5a caller** from local CGO families of surface 1, the surface-2 analytic data, the weighted
bound of Lemma 7, and a root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_localCGO_analytic [Fintype ι] [CompactSpace M]
    [ConnectedSpace M] (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfaceLocalCGOPremise c)
    (hAn : SecondSurfaceAnalyticPremise c) (hW : StripWeightedBoundPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_claim_root hc horient root hroot
    (holomorphicTraceClaimPremise_of_cgoSegments
      (holomorphicTraceCGOSegmentPremise_of_localCGO root hroot h1 hAn hW))

end PLaplaceGenus

#print axioms PLaplaceGenus.stripCLM_one_zero
#print axioms PLaplaceGenus.surjective_of_chartComplexJacobian_det_ne_zero
#print axioms PLaplaceGenus.fderiv_eq_of_comp_eventuallyEq
#print axioms PLaplaceGenus.im_div_pos_of_det
#print axioms PLaplaceGenus.exists_strip_beltrami
#print axioms PLaplaceGenus.StripWeightedBound.mono
#print axioms PLaplaceGenus.secondSurfaceStripData_of_analytic
#print axioms PLaplaceGenus.secondSurfaceStripPremise_of_analytic
#print axioms PLaplaceGenus.holomorphicTraceCGOSegmentPremise_of_localCGO
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_localCGO_analytic
