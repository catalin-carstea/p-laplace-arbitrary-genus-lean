import HolomorphicTraceLinkedComparison
import WeightedBoundaryReading

/-!
# Lemma 9, linked assembly: the weighted CGO face bound from the local CGO readings

* `linkedFaceWeight` : the weight `e^{-εt g}` at a face point; `InnerFacePoint` : face points of
  the closed half-radius chart balls (they cover `∂M` when the inner sources cover `M`).

* `localCGO_eventually_face_bound` : near a face parameter where the surface-1 CGO family is read
  through a local CGO chart (`FirstSurfaceLocalCGO`), the weighted face bound
  `e^{-εt g} (‖d Re v(εt)‖ + ‖d Im v(εt)‖) ≤ c t` holds for large `t`, uniformly on a closed
  neighbourhood (`cgo_weighted_bound_eventually`, `surfaceChartCovector_norm_le_of_reading`).
* `isCompact_innerFacePoint`, `chart_face_bound_of_localCGO`, `global_face_bound_of_localCGO` :
  the bound uniformly on all inner faces of all charts, by compactness, for a family with local CGO
  readings at every face parameter.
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

/-- The weight `e^{-εt g}` at the face point `(0, y)` of chart `k`. -/
def linkedFaceWeight (c : ι → RelativelyCompactSurfaceChart M) (g : M → ℝ) (ε t : ℝ) (k : ι)
    (y : ℝ) : ℝ :=
  Real.exp (-((ε * t) * g ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))))

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem linkedFaceWeight_nonneg (c : ι → RelativelyCompactSurfaceChart M) (g : M → ℝ)
    (ε t : ℝ) (k : ι) (y : ℝ) : 0 ≤ linkedFaceWeight c g ε t k y :=
  (Real.exp_pos _).le

/-- The face point `(0, y)` of chart `k` lies in the closed half-radius ball (the face of the
inner chart; these faces cover `∂M` when the inner sources cover `M`). -/
def InnerFacePoint (c : ι → RelativelyCompactSurfaceChart M) (k : ι) (y : ℝ) : Prop :=
  chartProductCoordinates.symm (0, y) ∈ closedBall (c k).center.val ((c k).radius / 2)

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem InnerFacePoint.mem_ball {k : ι} {y : ℝ} (h : InnerFacePoint c k y) :
    chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius :=
  closedBall_subset_ball (half_lt_self (c k).radius_pos) h

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)


include hc in
/-- **The weighted CGO face bound near a face parameter.** If the CGO family `L.v` of surface 1 is
read through a local CGO chart near the face parameter `x₀`, then on a closed neighbourhood of
`x₀` the weighted face covectors of `Re L.v (εt)`, `Im L.v (εt)` (face point `(0, -x)` of chart
`k`, weight `e^{-εt g}`) are `≤ c₁ t` for large `t`. -/
theorem localCGO_eventually_face_bound {k : ι} {C₁ : SurfaceConductivityDensity c}
    {f g : M → ℝ} {x₀ : ℝ} (L : FirstSurfaceLocalCGO k C₁ f g x₀)
    (hx₀ : x₀ ∈ stripWindow (c k)) :
    ∃ W ∈ 𝓝 x₀, ∃ c₁ : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ x ∈ W,
      weightedFaceCovector c (linkedFaceWeight c g ε t)
        (fun p => (L.v ((ε * t : ℝ) : ℂ) p).re) (fun p => (L.v ((ε * t : ℝ) : ℂ) p).im) k (-x) ≤
        c₁ * t := by
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1
    ((L.hO.inter (isOpen_stripWindow (c k))).mem_nhds ⟨L.hx₀, hx₀⟩)
  set J : Set ℝ := Icc (x₀ - ε₀ / 2) (x₀ + ε₀ / 2) with hJdef
  have hJ : J ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hJO : ∀ x ∈ J, x ∈ L.O ∩ stripWindow (c k) := fun x hx => hball (by
    rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hJc : IsCompact J := isCompact_Icc
  set qf : ℝ → E := fun x => stripToFace (x, 0)
  have hqc : Continuous qf := contDiff_stripToFace_face.continuous
  set φ : ℝ → ℂ := fun x => L.Φ₁ (qf x)
  have hφc : Continuous φ := L.hΦ₁.continuous.comp hqc
  set K : Set ℂ := φ '' J
  have hK : IsCompact K := hJc.image hφc
  have hKΩ : K ⊆ L.Ω := by rintro _ ⟨x, hx, rfl⟩; exact L.hOΩ x (hJO x hx).1
  have hKne : K.Nonempty := ⟨φ x₀, x₀, ⟨by linarith, by linarith⟩, rfl⟩
  -- regularity of the data on `Ω`
  have hFC : ContDiffOn ℝ 1 L.F L.Ω := (L.hF.contDiffOn (n := 1) L.hΩ.uniqueDiffOn).restrict_scalars ℝ
  have hFd : ∀ z ∈ K, DifferentiableAt ℝ L.F z := fun z hz =>
    (hFC.contDiffAt (L.hΩ.mem_nhds (hKΩ hz))).differentiableAt one_ne_zero
  have hsd : ∀ z ∈ K, DifferentiableAt ℝ L.sR z := fun z hz =>
    (L.hsR.contDiffAt (L.hΩ.mem_nhds (hKΩ hz))).differentiableAt one_ne_zero
  have hs0 : ∀ z ∈ K, 0 < L.sR z := fun z hz => L.hsR0 z (hKΩ hz)
  have hρd : ∀ (ε t : ℝ), ∀ z ∈ K, DifferentiableAt ℝ (L.ρ ((ε * t : ℝ) : ℂ)) z :=
    fun ε t z hz => L.hρd _ z (hKΩ hz)
  -- the bound `B`
  have hcont : ContinuousOn (fun z => ‖fderiv ℝ L.F z‖ + ‖fderiv ℝ L.sR z‖ / L.sR z) K := by
    have h1 := (hFC.continuousOn_fderiv_of_isOpen L.hΩ le_rfl).mono hKΩ
    have h2 := (L.hsR.continuousOn_fderiv_of_isOpen L.hΩ le_rfl).mono hKΩ
    exact h1.norm.add (h2.norm.div (L.hsR.continuousOn.mono hKΩ) fun z hz => (hs0 z hz).ne')
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hcont
  set B := max B₀ 1
  have hB : ∀ z ∈ K, ‖fderiv ℝ L.F z‖ ≤ B ∧ ‖(fun _ : ℂ => (1 : ℂ)) z‖ ≤ B ∧
      ‖fderiv ℝ (fun _ : ℂ => (1 : ℂ)) z‖ ≤ B ∧ ‖fderiv ℝ L.sR z‖ / L.sR z ≤ B := by
    intro z hz
    have h := hB₀ z hz
    have hq : 0 ≤ ‖fderiv ℝ L.sR z‖ / L.sR z := div_nonneg (norm_nonneg _) (hs0 z hz).le
    rw [Real.norm_of_nonneg (by positivity)] at h
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith [le_max_left B₀ 1, norm_nonneg (fderiv ℝ L.F z)]
    · simp [B]
    · simp only [fderiv_const_apply, norm_zero]; positivity
    · linarith [le_max_left B₀ 1, norm_nonneg (fderiv ℝ L.F z)]
  -- the remainder asymptotics on `K`
  have hr0 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ z ∈ K,
      ‖L.ρ ((ε * t : ℝ) : ℂ) z‖ ≤ δ := fun ε hε δ hδ =>
    eventually_atTop_of_cobounded (L.hρ0 K hKΩ hK δ hδ) ε hε
  have hr1 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ z ∈ K,
      ‖fderiv ℝ (L.ρ ((ε * t : ℝ) : ℂ)) z‖ ≤ δ * t := by
    intro ε hε δ hδ
    filter_upwards [eventually_atTop_of_cobounded (L.hρ1 K hKΩ hK δ hδ) ε hε,
      eventually_ge_atTop 0] with t ht ht0 z hz
    have hn : ‖((ε * t : ℝ) : ℂ)‖ = t := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      rcases hε with rfl | rfl <;> simp [abs_of_nonneg ht0]
    have := ht z hz
    rwa [hn] at this
  -- the weighted CGO bounds for the real and imaginary parts
  obtain ⟨cr, hcr⟩ := cgo_weighted_bound_eventually (F := L.F) (a := fun _ => 1) (s := L.sR)
    (ρ := fun ε t => L.ρ ((ε * t : ℝ) : ℂ)) Complex.reCLM (by simp) hFd
    (fun _ _ => differentiableAt_const _) hsd hs0 hρd hB hr0 hr1
  obtain ⟨ci, hci⟩ := cgo_weighted_bound_eventually (F := L.F) (a := fun _ => 1) (s := L.sR)
    (ρ := fun ε t => L.ρ ((ε * t : ℝ) : ℂ)) Complex.imCLM (by simp) hFd
    (fun _ _ => differentiableAt_const _) hsd hs0 hρd hB hr0 hr1
  -- the bound of `DΦ₁` and the lower bound of `sR` on the compact sets
  obtain ⟨D₀, hD₀⟩ := (hJc.image hqc).exists_bound_of_continuousOn
    (L.hΦ₁.continuous_fderiv one_ne_zero).continuousOn
  set D := max D₀ 0
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne (L.hsR.continuousOn.mono hKΩ)
  set m := L.sR z₀
  have hm : 0 < m := hs0 z₀ hz₀
  refine ⟨J, hJ, D * (|cr| + |ci|) / m, fun ε hε => ?_⟩
  filter_upwards [eventually_atTop_of_cobounded L.hv ε hε, hcr ε hε, hci ε hε,
    eventually_ge_atTop 0] with t hP hr hi ht0 x hx
  obtain ⟨hu, hw, -, -, hread⟩ := hP
  set τ : ℝ := ε * t
  set q := qf x
  set z := φ x
  have hzK : z ∈ K := ⟨x, hx, rfl⟩
  have hxO := (hJO x hx).1
  have hqK : q ∈ (c k).coordinateClosure := face_mem_coordinateClosure k (hJO x hx).2
  have hΦq : HasFDerivAt L.Φ₁ (fderiv ℝ L.Φ₁ q) q :=
    (L.hΦ₁.differentiable one_ne_zero q).hasFDerivAt
  have hDq : ‖fderiv ℝ L.Φ₁ q‖ ≤ D := (hD₀ q ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hRe : (L.F z).re = g ((c k).coordinates.symm q) := by
    simp only [z, φ, q, qf]
    rw [L.hFb x hxO]
    simp
  -- one component
  have key : ∀ (Lc : ℂ →L[ℝ] ℝ) (cc : ℝ) (u : M → ℝ), ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u →
      (∀ᶠ y in 𝓝[(c k).coordinateClosure] q,
        Lc (cexp ((τ : ℂ) * L.F (L.Φ₁ y)) * (1 + L.ρ (τ : ℂ) (L.Φ₁ y))) / L.sR (L.Φ₁ y) =
          u ((c k).coordinates.symm y)) →
      Real.exp (-(τ * (L.F z).re)) * (L.sR z * ‖fderiv ℝ (fun w =>
          Lc (cexp ((τ : ℂ) * L.F w) * ((fun _ : ℂ => (1 : ℂ)) w + L.ρ (τ : ℂ) w)) / L.sR w)
          z‖) ≤ cc * t →
      Real.exp (-(τ * g ((c k).coordinates.symm q))) *
          ‖surfaceChartCovector u (c k) q‖ ≤ D * |cc| / m * t := by
    intro Lc cc u hu' hrd hb
    set W : ℂ → ℝ := fun w =>
      Lc (cexp ((τ : ℂ) * L.F w) * ((fun _ : ℂ => (1 : ℂ)) w + L.ρ (τ : ℂ) w)) / L.sR w
    have hWd : DifferentiableAt ℝ W z := by
      have h1 : DifferentiableAt ℝ (fun w => cexp ((τ : ℂ) * L.F w) *
          ((fun _ : ℂ => (1 : ℂ)) w + L.ρ (τ : ℂ) w)) z :=
        (((hFd z hzK).const_mul (τ : ℂ)).cexp).mul
          ((differentiableAt_const _).add (hρd ε t z hzK))
      have h2 := (Lc.differentiableAt.comp z h1).mul ((hsd z hzK).inv (hs0 z hzK).ne')
      convert h2 using 1
      funext w; simp [W, div_eq_mul_inv]
    have hcov := surfaceChartCovector_norm_le_of_reading hc hu' k hqK hΦq hWd hrd
    rw [← hRe]
    have hE : 0 ≤ Real.exp (-(τ * (L.F z).re)) := (Real.exp_pos _).le
    have hsz : m ≤ L.sR z := hmin hzK
    have hbt : 0 ≤ cc * t :=
      le_trans (mul_nonneg hE (mul_nonneg (hs0 z hzK).le (norm_nonneg _))) hb
    have h2 : Real.exp (-(τ * (L.F z).re)) * L.sR z * ‖surfaceChartCovector u (c k) q‖ ≤
        cc * t * D := by
      calc Real.exp (-(τ * (L.F z).re)) * L.sR z * ‖surfaceChartCovector u (c k) q‖
          ≤ Real.exp (-(τ * (L.F z).re)) * L.sR z * (‖fderiv ℝ W z‖ * ‖fderiv ℝ L.Φ₁ q‖) :=
            mul_le_mul_of_nonneg_left hcov (mul_nonneg hE (hs0 z hzK).le)
        _ = (Real.exp (-(τ * (L.F z).re)) * (L.sR z * ‖fderiv ℝ W z‖)) *
            ‖fderiv ℝ L.Φ₁ q‖ := by ring
        _ ≤ cc * t * D := mul_le_mul hb hDq (norm_nonneg _) hbt
    have h3 : Real.exp (-(τ * (L.F z).re)) * ‖surfaceChartCovector u (c k) q‖ * m ≤
        cc * t * D := by
      refine le_trans ?_ h2
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsz hE) (norm_nonneg _)
    have h4 : cc * t * D ≤ |cc| * t * D := by
      have := le_abs_self cc
      have hD0 : 0 ≤ D := le_max_right _ _
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this ht0) hD0
    rw [show D * |cc| / m * t = |cc| * t * D / m by ring, le_div_iff₀ hm]
    exact h3.trans h4
  have hre := key Complex.reCLM cr (fun p => (L.v (τ : ℂ) p).re) hu
    (by
      filter_upwards [hread x hxO] with y hy
      rw [← hy]
      simp only [Complex.reCLM_apply]
      rw [mul_assoc, Complex.re_ofReal_mul, div_eq_inv_mul])
    (hr z hzK)
  have him := key Complex.imCLM ci (fun p => (L.v (τ : ℂ) p).im) hw
    (by
      filter_upwards [hread x hxO] with y hy
      rw [← hy]
      simp only [Complex.imCLM_apply]
      rw [mul_assoc, Complex.im_ofReal_mul, div_eq_inv_mul])
    (hi z hzK)
  have e : q = chartProductCoordinates.symm (0, -x) := rfl
  rw [e] at hre him
  unfold weightedFaceCovector linkedFaceWeight
  calc Real.exp (-((ε * t) * g ((c k).coordinates.symm (chartProductCoordinates.symm (0, -x))))) *
        (‖surfaceChartCovector (fun p => (L.v ((ε * t : ℝ) : ℂ) p).re) (c k)
            (chartProductCoordinates.symm (0, -x))‖ +
          ‖surfaceChartCovector (fun p => (L.v ((ε * t : ℝ) : ℂ) p).im) (c k)
            (chartProductCoordinates.symm (0, -x))‖)
      = Real.exp (-(τ * g ((c k).coordinates.symm (chartProductCoordinates.symm (0, -x))))) *
          ‖surfaceChartCovector (fun p => (L.v (τ : ℂ) p).re) (c k)
            (chartProductCoordinates.symm (0, -x))‖ +
        Real.exp (-(τ * g ((c k).coordinates.symm (chartProductCoordinates.symm (0, -x))))) *
          ‖surfaceChartCovector (fun p => (L.v (τ : ℂ) p).im) (c k)
            (chartProductCoordinates.symm (0, -x))‖ := by ring
    _ ≤ D * |cr| / m * t + D * |ci| / m * t := add_le_add hre him
    _ = D * (|cr| + |ci|) / m * t := by ring

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The inner face parameters of a chart form a compact set. -/
theorem isCompact_innerFacePoint (c : ι → RelativelyCompactSurfaceChart M) (k : ι) :
    IsCompact {y : ℝ | InnerFacePoint c k y} := by
  have hcont : Continuous fun y : ℝ => chartProductCoordinates.symm (0, y) :=
    chartProductCoordinates.symm.continuous.comp (by fun_prop)
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_closedBall.preimage hcont) ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2
    ⟨‖(c k).center.val‖ + (c k).radius / 2, fun y hy => ?_⟩
  have hy' : chartProductCoordinates.symm (0, y) ∈
      closedBall (c k).center.val ((c k).radius / 2) := hy
  rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have h1 : |y| ≤ ‖(chartProductCoordinates.symm (0, y) : E)‖ := by
    have := SurfaceInwardCollar.abs_coord_le (chartProductCoordinates.symm (0, y) : E) 1
    rwa [chartProductCoordinates_symm_apply_one] at this
  have h2 : ‖(chartProductCoordinates.symm (0, y) : E)‖ ≤
      ‖(chartProductCoordinates.symm (0, y) : E) - (c k).center.val‖ + ‖(c k).center.val‖ :=
    norm_le_norm_sub_add _ _
  rw [mem_closedBall, dist_eq_norm] at hy'
  linarith

include hc in
/-- **The weighted CGO face bound on the inner faces of one chart** from local CGO readings of
the family `v` at every face parameter (compactness of the inner face). -/
theorem chart_face_bound_of_localCGO {C₁ : SurfaceConductivityDensity c} {f g : M → ℝ}
    {v : ℂ → M → ℂ}
    (hloc : ∀ k, ∀ x ∈ stripWindow (c k), ∃ L : FirstSurfaceLocalCGO k C₁ f g x, L.v = v)
    (k : ι) :
    ∃ C : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ y, InnerFacePoint c k y →
      weightedFaceCovector c (linkedFaceWeight c g ε t) (fun p => (v ((ε * t : ℝ) : ℂ) p).re)
        (fun p => (v ((ε * t : ℝ) : ℂ) p).im) k y ≤ C * t := by
  set S := {y : ℝ | InnerFacePoint c k y}
  have hloc' : ∀ y ∈ S, ∃ N ∈ 𝓝 y, ∃ c₁ : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop,
      ∀ y' ∈ N, weightedFaceCovector c (linkedFaceWeight c g ε t)
        (fun p => (v ((ε * t : ℝ) : ℂ) p).re) (fun p => (v ((ε * t : ℝ) : ℂ) p).im) k y' ≤
          c₁ * t := by
    intro y hy
    have hyw : -y ∈ stripWindow (c k) := by
      change stripToFace (-y, 0) ∈ ball (c k).center.val (c k).radius
      have h : stripToFace (-y, 0) = chartProductCoordinates.symm (0, y) := by
        simp [stripToFace]
      rw [h]
      exact InnerFacePoint.mem_ball hy
    obtain ⟨L, rfl⟩ := hloc k (-y) hyw
    obtain ⟨W, hW, c₁, hb⟩ := localCGO_eventually_face_bound hc L hyw
    refine ⟨Neg.neg ⁻¹' W, continuous_neg.continuousAt.preimage_mem_nhds (by simpa using hW),
      c₁, fun ε hε => ?_⟩
    filter_upwards [hb ε hε] with t ht y' hy'
    simpa using ht (-y') hy'
  choose! N hN c₁ hc₁ using hloc'
  obtain ⟨T, hTS, hcov⟩ := (isCompact_innerFacePoint c k).elim_nhds_subcover N hN
  refine ⟨∑ y ∈ T, |c₁ y|, fun ε hε => ?_⟩
  filter_upwards [(Filter.eventually_all_finset T).2 fun y hy => hc₁ y (hTS y hy) ε hε,
    eventually_ge_atTop 0] with t ht ht0 y' hy'
  obtain ⟨y, hyT, hy'N⟩ := mem_iUnion₂.1 (hcov hy')
  calc _ ≤ c₁ y * t := ht y hyT y' hy'N
    _ ≤ |c₁ y| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0
    _ ≤ (∑ y ∈ T, |c₁ y|) * t := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun y => |c₁ y|) (fun _ _ => abs_nonneg _) hyT) ht0

include hc in
/-- **The weighted CGO face bound on all inner faces** from local CGO readings of the family `v`
at every face parameter of every chart. -/
theorem global_face_bound_of_localCGO [Fintype ι] {C₁ : SurfaceConductivityDensity c}
    {f g : M → ℝ}
    {v : ℂ → M → ℂ}
    (hloc : ∀ k, ∀ x ∈ stripWindow (c k), ∃ L : FirstSurfaceLocalCGO k C₁ f g x, L.v = v) :
    ∃ c₀ : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ k y, InnerFacePoint c k y →
      weightedFaceCovector c (linkedFaceWeight c g ε t) (fun p => (v ((ε * t : ℝ) : ℂ) p).re)
        (fun p => (v ((ε * t : ℝ) : ℂ) p).im) k y ≤ c₀ * t := by
  choose C hC using chart_face_bound_of_localCGO hc hloc
  refine ⟨∑ k, |C k|, fun ε hε => ?_⟩
  filter_upwards [Filter.eventually_all.2 fun k => hC k ε hε, eventually_ge_atTop 0]
    with t ht ht0 k y hy
  calc _ ≤ C k * t := ht k y hy
    _ ≤ |C k| * t := mul_le_mul_of_nonneg_right (le_abs_self _) ht0
    _ ≤ (∑ k, |C k|) * t := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ k)) ht0

end PLaplaceGenus

#print axioms PLaplaceGenus.localCGO_eventually_face_bound
#print axioms PLaplaceGenus.isCompact_innerFacePoint
#print axioms PLaplaceGenus.chart_face_bound_of_localCGO
#print axioms PLaplaceGenus.global_face_bound_of_localCGO
