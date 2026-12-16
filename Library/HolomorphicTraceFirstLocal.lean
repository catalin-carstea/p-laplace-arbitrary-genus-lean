import HolomorphicTraceFirstSegment
import SurfaceAdmissibleCollar

/-!
# Lemma 9, surface 1: segment data from a local CGO family in a `C¹` chart reading

`FirstSurfaceLocalCGO k C₁ f g x₀` is the surface-1 input of Lemma 9 near the face parameter `x₀`
of the chart `c k`, in the form produced by Lemma 6 read in a complex chart:

* a `C¹` chart reading `Φ₁ : E → ℂ`, injective along the face parameters `O ∋ x₀` with
  nondegenerate derivative there, conformal for `normalizedDensity C₁` at the face points;
* a holomorphic `F` on an open preconnected `Ω ⊇ Φ₁(S(O,0))`, nonconstant, with boundary values
  `F(Φ₁ (S(x,0))) = g + i f`;
* a `C¹` positive weight `sR` on `Ω` with `sR(Φ₁ (S(x,0))) = (det C₁)^{1/4}`;
* remainders `ρ κ` differentiable on `Ω`, `‖ρ κ‖ → 0` and `‖dρ κ‖ = o(|κ|)` uniformly on compact
  subsets of `Ω` as `κ → ∞` in `ℂ`;
* for all large `κ`, solutions `v κ` on `M` whose real and imaginary parts are smooth
  `C₁`-solutions and which read as `sR⁻¹ e^{κF}(1 + ρ κ)` through `Φ₁` near the face.

`firstSurfaceSegmentData_of_localCGO` : on every nondegenerate segment in a neighbourhood of `x₀`
these give `FirstSurfaceSegmentData` (arc `γ`, its global continuity and the continuity of
`F'(γ) γ'` by clamping, the constant `Mb` by compactness, `σ = sR⁻¹`, the remainder asymptotics
along `κ = εt` by `cgo_remainder_atTop`, and the trivial extension of the solution family to the
finitely many small `t` where Lemma 6 gives no solution).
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

/-- The solution property of Lemma 6 at the parameter `κ`, read through `Φ₁` near the face
parameters `O` of the chart `c k`: real and imaginary parts of `vκ` are smooth `C₁`-solutions, and
`sR⁻¹ e^{κF}(1 + ρκ) ∘ Φ₁ = vκ ∘ coordinates⁻¹` near each face point. -/
def FirstCGOSolutionAt (k : ι) (C₁ : SurfaceConductivityDensity c) (O : Set ℝ) (Φ₁ : E → ℂ)
    (F : ℂ → ℂ) (sR : ℂ → ℝ) (κ : ℂ) (ρκ : ℂ → ℂ) (vκ : M → ℂ) : Prop :=
  ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun p => (vκ p).re) ∧
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun p => (vκ p).im) ∧
    (∀ k', ∀ q ∈ (c k').domain, chartDivergence
      (fun x => C₁.coeff k' x *ᵥ surfaceChartCovector (fun p => (vκ p).re) (c k') x) q = 0) ∧
    (∀ k', ∀ q ∈ (c k').domain, chartDivergence
      (fun x => C₁.coeff k' x *ᵥ surfaceChartCovector (fun p => (vκ p).im) (c k') x) q = 0) ∧
    ∀ x ∈ O, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
      (((sR (Φ₁ y))⁻¹ : ℝ) : ℂ) * cexp (κ * F (Φ₁ y)) * (1 + ρκ (Φ₁ y)) =
        vκ ((c k).coordinates.symm y)

/-- **Surface-1 input of Lemma 9 near the face parameter `x₀` of `c k`: a local CGO family in a
`C¹` complex chart reading.** -/
structure FirstSurfaceLocalCGO (k : ι) (C₁ : SurfaceConductivityDensity c) (f g : M → ℝ)
    (x₀ : ℝ) where
  O : Set ℝ
  hO : IsOpen O
  hx₀ : x₀ ∈ O
  Φ₁ : E → ℂ
  hΦ₁ : ContDiff ℝ 1 Φ₁
  hdet₁ : ∀ x ∈ O, (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det ≠ 0
  hP₁ : ∀ x ∈ O, chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))) *
      normalizedDensity (C₁.coeff k (stripToFace (x, 0))) *
      (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0))))ᵀ =
    (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det • (1 : Mat₂)
  hinj : InjOn (fun x => Φ₁ (stripToFace (x, 0))) O
  Ω : Set ℂ
  hΩ : IsOpen Ω
  hΩc : IsPreconnected Ω
  hOΩ : ∀ x ∈ O, Φ₁ (stripToFace (x, 0)) ∈ Ω
  F : ℂ → ℂ
  hF : AnalyticOnNhd ℂ F Ω
  hnc : ∃ z ∈ Ω, deriv F z ≠ 0
  hFb : ∀ x ∈ O, F (Φ₁ (stripToFace (x, 0))) =
    (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
      I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ)
  sR : ℂ → ℝ
  hsR : ContDiffOn ℝ 1 sR Ω
  hsR0 : ∀ z ∈ Ω, 0 < sR z
  hsγ : ∀ x ∈ O, sR (Φ₁ (stripToFace (x, 0))) =
    Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)
  ρ : ℂ → ℂ → ℂ
  hρd : ∀ κ, ∀ z ∈ Ω, DifferentiableAt ℝ (ρ κ) z
  hρ0 : ∀ K ⊆ Ω, IsCompact K → ∀ δ > 0, ∀ᶠ κ in cobounded ℂ, ∀ z ∈ K, ‖ρ κ z‖ ≤ δ
  hρ1 : ∀ K ⊆ Ω, IsCompact K → ∀ δ > 0, ∀ᶠ κ in cobounded ℂ, ∀ z ∈ K,
    ‖fderiv ℝ (ρ κ) z‖ ≤ δ * ‖κ‖
  v : ℂ → M → ℂ
  hv : ∀ᶠ κ in cobounded ℂ, FirstCGOSolutionAt k C₁ O Φ₁ F sR κ (ρ κ) (v κ)

omit [T2Space M] in
/-- The constant `0` solves every chart divergence equation. -/
theorem chartDivergence_covector_zero (C : SurfaceConductivityDensity c) (k' : ι) (q : E) :
    chartDivergence (fun x => C.coeff k' x *ᵥ
      surfaceChartCovector (fun _ : M => (0 : ℝ)) (c k') x) q = 0 := by
  have h : ∀ x, surfaceChartCovector (fun _ : M => (0 : ℝ)) (c k') x = 0 := fun x =>
    surfaceChartCovector_zero_of_notMem_tsupport _ _ _ (by simp [tsupport])
  simp only [h, Matrix.mulVec_zero]
  unfold chartDivergence
  simp

/-- A nondegenerate chart Jacobian does not kill a nonzero multiple of `e₁`. -/
theorem apply_single_one_ne_zero_of_det {D : E →L[ℝ] ℂ} (h : (chartComplexJacobian D).det ≠ 0)
    (t : ℝ) (ht : t ≠ 0) : D (EuclideanSpace.single 1 t) ≠ 0 := by
  intro h0
  apply h
  have hs : EuclideanSpace.single (1 : Fin 2) t = t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  rw [hs, map_smul] at h0
  have h1 : D (EuclideanSpace.single 1 1) = 0 := by
    rcases smul_eq_zero.1 h0 with h' | h'
    · exact absurd h' ht
    · exact h'
  rw [chartComplexJacobian, Matrix.det_fin_two_of, h1]
  simp

omit [T2Space M] in
/-- **Surface-1 segment data from a local CGO family.** Every nondegenerate segment in some
neighbourhood of `x₀` carries `FirstSurfaceSegmentData`. -/
theorem exists_nhds_firstSurfaceSegmentData {k : ι} {C₁ : SurfaceConductivityDensity c}
    {f g : M → ℝ} {x₀ : ℝ} (L : FirstSurfaceLocalCGO k C₁ f g x₀) :
    ∃ W ∈ 𝓝 x₀, ∀ a b : ℝ, a < b → Icc a b ⊆ W →
      Nonempty (FirstSurfaceSegmentData k C₁ f g a b) := by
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
        simp }⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.chartDivergence_covector_zero
#print axioms PLaplaceGenus.apply_single_one_ne_zero_of_det
#print axioms PLaplaceGenus.exists_nhds_firstSurfaceSegmentData
