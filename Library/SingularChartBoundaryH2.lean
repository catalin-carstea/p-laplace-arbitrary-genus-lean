import RegularizedAmbientRecoveryLocalH2
import RegularizedRecoveryActualH2
import SurfaceBoundaryCompactRecoveryLocalization
import SmoothCoerciveCoefficientExtension
import IsometricCoefficientBounds
import FlatChartRecoveryGeometry
import WeightedPChartNaturalGradient
import WeightedChartFluxFactorBounds

open Filter Set MeasureTheory TopologicalSpace TauCeti Metric Matrix ContinuousLinearMap
open scoped ENNReal NNReal ContDiff Topology Gradient InnerProductSpace Distributions Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev E := ChartPlane
private abbrev F := NormalPlane
private abbrev H := chartNormalHalfSpace
private abbrev HN := normalHalfSpace (E := ℝ) 0
private abbrev i := chartToNormalPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem integral_chart_test_restrict {O D : Opens E} (hDO : D ≤ O)
    {J : E → E}
    (hweak : ∀ φ : 𝓓(O, ℝ), ∫ x in (O : Set E), fderiv ℝ (φ : E → ℝ) x (J x) ∂Vol = 0)
    (φ : 𝓓(D, ℝ)) : ∫ x in (D : Set E), fderiv ℝ (φ : E → ℝ) x (J x) ∂Vol = 0 := by
  let ψ : 𝓓(O, ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hDO⟩
  let f := fun x => fderiv ℝ (φ : E → ℝ) x (J x)
  have hz (x : E) (hx : x ∉ D) : f x = 0 := by
    unfold f
    rw [fderiv_of_notMem_tsupport ℝ (fun hh => hx (φ.tsupport_subset hh)), zero_apply]
  have h := hweak ψ
  change (∫ x in (O : Set E), f x ∂Vol) = 0 at h
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hz x (fun hh => hx (hDO hh)))] at h
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans h

private theorem isFiniteMeasure_flatChartHalfBall (z : E) (r : ℝ) :
    IsFiniteMeasure ((Vol).restrict (flatChartHalfBall z r : Set E)) := by
  have h : (flatChartHalfBall z r : Set E) ⊆ closedBall z r :=
    fun _ hx => ball_subset_closedBall hx.2
  exact isFiniteMeasure_restrict.2 ((measure_mono h).trans_lt (isCompact_closedBall z r).measure_lt_top).ne

set_option maxHeartbeats 10500000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The actual singular-range weak p-potential with smooth Dirichlet
trace has an H² jet on a half-ball that reaches the flat boundary. -/
theorem exists_chart_boundary_H2_of_smooth_trace_subquadratic
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2) [Fact (1 ≤ ENNReal.ofReal p)]
    {O : Opens E} (hCO : closedBall c.center.val (c.radius / 2) ⊆ O)
    {A : E → Mat₂} (hA : ContDiffOn ℝ ∞ A O) (hpos : ∀ x ∈ O, (A x).PosDef)
    (u : W1p Vol c.domain (ENNReal.ofReal p)) {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂((volume : Measure ℝ).restrict c.innerBoundaryWindow),
      (c.chartFractionalTraceL
        (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp)
        ENNReal.ofReal_ne_top u).1.1 y = f (i.symm (WithLp.toLp 2 (0, y))))
    (hweak : ∀ φ : 𝓓(c.domain, ℝ), ∫ x in (c.domain : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) ∂Vol = 0) :
    let U := flatChartHalfBall c.center.val (c.radius / 32)
    ∃ w : Wkp Vol U 2 2,
      (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] W1p.value u ∧
      (W1p.gradient (Wkp.firstOrder 1 w) : E → E) =ᵐ[(Vol).restrict (U : Set E)] W1p.gradient u := by
  intro U
  let P := ENNReal.ofReal p
  let z := c.center.val
  let r := c.radius
  have hr : 0 < r := c.radius_pos
  let D := flatChartHalfBall z (r / 4)
  let V := flatChartHalfBall z (r / 2)
  have hDV : D ≤ V := flatChartHalfBall_mono z (by linarith)
  have hVH : V ≤ H := inf_le_left
  have hDH : D ≤ H := inf_le_left
  have hDc : D ≤ c.domain := fun x hx => ⟨ball_subset_ball (by linarith) hx.2, hx.1⟩
  have hUD : U ≤ D := flatChartHalfBall_mono z (by linarith)
  have hUc : U ≤ c.domain := hUD.trans hDc
  let _ := isFiniteMeasure_flatChartHalfBall z (r / 2)
  let _ := isFiniteMeasure_flatChartHalfBall z (r / 4)
  let _ := isFiniteMeasure_flatChartHalfBall z (r / 32)
  have hpP : 1 < P := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one).2 hp
  have hpq : P ≤ 2 := by rw [← ENNReal.ofReal_ofNat 2]; exact ENNReal.ofReal_le_ofReal hp₂.le
  obtain ⟨w, lift, hw, ⟨g, hg, hgc, hgRead⟩, hSupp, hLoc⟩ :=
    c.exists_chartHalfSpace_compact_recovery_localization hpP ENNReal.ofReal_ne_top u hf htrace
  let w₁ := W1p.restrictL hVH (w - lift)
  let g₁ := W1p.restrictL hVH lift
  have hw₁ : w₁ ∈ w1p0Submodule Vol V P :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact (V := ⟨ball z (r / 2), isOpen_ball⟩)
      (isCompact_closedBall z (3 * r / 8)) (closedBall_subset_ball (by linarith)) hw hSupp
  have huD : W1p.restrictL hDV (g₁ + w₁) = W1p.restrictL hDc u := by
    have h : W1p.restrictL hDV (g₁ + w₁) = W1p.restrictL hDH w := by
      dsimp only [g₁, w₁]
      rw [← map_add, show lift + (w - lift) = w by abel, W1p.restrictL_restrictL]
    exact h.trans (hLoc hDH hDc)
  obtain ⟨gTop, hgTop, _, _, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := Vol) (p := 2)
      (hg.of_le (by norm_num)) hgc
  let g₂ := W1p.restrictL (le_top : H ≤ ⊤) gTop
  have hg₂ : (W1p.value g₂ : E → ℝ) =ᵐ[(Vol).restrict (H : Set E)] g :=
    (W1p.value_restrictL_ae (le_top : H ≤ ⊤) gTop).trans (ae_restrict_of_ae hgTop)
  have hgD : W1p.ofExponentLEL hpq (W1p.restrictL (hDV.trans hVH) g₂) =
      W1p.restrictL hDV g₁ := by
    change W1p.ofExponentLEL hpq (W1p.restrictL (hDV.trans hVH) g₂) =
      W1p.restrictL hDV (W1p.restrictL hVH lift)
    rw [W1p.restrictL_restrictL hVH hDV lift]
    apply W1p.ext_value
    apply Lp.ext
    rw [W1p.value_ofExponentLEL, Lp.coeFn_ofExponentLEL]
    have h₁ := (W1p.value_restrictL_ae hDH g₂).trans (ae_restrict_of_ae_restrict_of_subset hDH hg₂)
    have h₂ := (W1p.value_restrictL_ae hDH lift).trans (ae_restrict_of_ae_restrict_of_subset hDH hgRead)
    exact h₁.trans h₂.symm
  let L₀ := pChartFluxFactor ∘ A
  have hL₀ : ContDiffOn ℝ ∞ L₀ O :=
    contDiffOn_pChartFluxFactor.comp hA (fun x hx => ⟨(hpos x hx).diag_pos, (hpos x hx).det_pos⟩)
  have hLi : ∀ x ∈ O, Function.Injective (L₀ x) := by
    intro x hx
    obtain ⟨m, M, hm, _, hM⟩ :=
      exists_pChartFluxFactor_positive_bounds (K := {x}) (isCompact_singleton) (singleton_nonempty x)
        (hA.continuousOn.mono (singleton_subset_iff.2 hx)) (fun y hy => hpos y ((singleton_subset_iff.2 hx) hy))
    intro v w h
    have h' := (hM x (mem_singleton x)).2 (v - w)
    change m * ‖v - w‖ ≤ ‖L₀ x (v - w)‖ at h'
    rw [map_sub, h, sub_self, norm_zero] at h'
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h' hm) (norm_nonneg _)))
  obtain ⟨L, m, M', Λ, hL, hLread, hm, hM, hΛ, hUpper, hLower, hDer⟩ :=
    exists_smooth_coercive_factor_extension (e 1) (e.norm_eq_one 1)
      (show 0 < r / 4 by positivity) (show r / 4 < r / 2 by linarith) hCO hL₀ hLi
  let q := ENNReal.ofReal (p / (p - 1))
  have hqc := (Real.HolderConjugate.conjExponent hp).symm
  let _ : q.HolderConjugate P := hqc.ennrealOfReal
  let _ : Fact (1 ≤ q) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hqc.lt.le⟩
  let uD := W1p.restrictL hDV (g₁ + w₁)
  let JD := fun x => factoredGradientFlux (p - 2) (L x) (W1p.gradient uD x)
  let Ju := fun x => WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))
  have hJ : MemLp JD q ((Vol).restrict (D : Set E)) :=
    memLp_factoredGradientFlux_of_le hp (Lp.memLp (W1p.gradient uD))
      hL.continuous.aestronglyMeasurable hM (Eventually.of_forall hUpper)
  have hG : (W1p.gradient uD : E → E) =ᵐ[(Vol).restrict (D : Set E)] W1p.gradient u := by
    change (W1p.gradient (W1p.restrictL hDV (g₁ + w₁)) : E → E) =ᵐ[_] _
    rw [huD]
    exact W1p.gradient_restrictL_ae hDc u
  have hF : JD =ᵐ[(Vol).restrict (D : Set E)] Ju := by
    filter_upwards [hG, ae_restrict_mem (μ := Vol) D.isOpen.measurableSet] with x hx hxD
    dsimp only [JD, Ju]
    have hxB : x ∈ ball z (r / 4) := hxD.2
    have hxO : x ∈ O := hCO (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hxB))
    rw [hx, hLread hxB]
    exact factoredGradientFlux_pChartFluxFactor p (hpos x hxO) _
  have hLaw (φ : 𝓓(D, ℝ)) :
      ∫ x in (D : Set E), ⟪JD x, ∇ (φ : E → ℝ) x⟫_ℝ ∂Vol = 0 := by
    refine (integral_congr_ae ?_).trans (integral_chart_test_restrict hDc hweak φ)
    filter_upwards [hF] with x hx
    rw [hx, real_inner_comm]
    exact congrArg (fun F : E →L[ℝ] ℝ => F (Ju x))
      ((InnerProductSpace.toDual ℝ E).apply_symm_apply (fderiv ℝ (φ : E → ℝ) x))
  let m' : ℝ≥0 := ⟨M', hM⟩
  let n' : ℝ≥0 := ⟨m⁻¹, inv_nonneg.mpr hm.le⟩
  have hN : ∀ᵐ x ∂(Vol).restrict (D : Set E), ∀ v : E, ‖v‖ ≤ (n' : ℝ) * ‖L x v‖ :=
    Eventually.of_forall fun x v => by
      change ‖v‖ ≤ m⁻¹ * ‖L x v‖
      rw [le_inv_mul_iff₀ hm]
      simpa only [mul_comm] using hLower x v
  obtain ⟨rec⟩ := exists_ambient_regularized_recovery hDV hVH
    (isBounded_ball.subset (show (V : Set E) ⊆ ball z (r / 2) from fun _ hx => hx.2))
    (c := z) (R := ⟨r / 4, by positivity⟩) (fun _ hx => hx.2)
    hp hp₂ hpq g₁ w₁ hw₁ g₂ hgD L m' n' hL.continuous.aestronglyMeasurable hUpper hN hJ hLaw
  let T := flatChartHalfBall z (r / 8)
  let K := flatChartHalfBall z (3 * r / 32)
  let W := flatChartHalfBall z (r / 16)
  let _ := isFiniteMeasure_flatChartHalfBall z (r / 16)
  have hKD : K ≤ D := flatChartHalfBall_mono z (by linarith)
  have hWK : W ≤ K := flatChartHalfBall_mono z (by linarith)
  have hUW : U ≤ W := flatChartHalfBall_mono z (by linarith)
  have hTD : T ≤ D := flatChartHalfBall_mono z (by linarith)
  let η : ContDiffBump z := ⟨3 * r / 32, 7 * r / 64, by positivity, by linarith⟩
  let ξ : ContDiffBump z := ⟨r / 16, 5 * r / 64, by positivity, by linarith⟩
  have hηT : tsupport (η : E → ℝ) ∩ (H : Set E) ⊆ T := by
    rw [η.tsupport_eq]
    exact fun _ hx => ⟨hx.2, closedBall_subset_ball (by dsimp [η]; linarith) hx.1⟩
  have hξK : tsupport (ξ : E → ℝ) ∩ (H : Set E) ⊆ K := by
    rw [ξ.tsupport_eq]
    exact fun _ hx => ⟨hx.2, closedBall_subset_ball (by dsimp [ξ]; linarith) hx.1⟩
  obtain ⟨B, hB, _, hgB⟩ := ((η.contDiff (n := 1)).exists_abs_le_and_norm_gradient_le η.hasCompactSupport)
  have hLip x y : ‖L y - L x‖ ≤ Λ * ‖y - x‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun a _ => (hL.differentiable (by simp)) a) (fun a _ => hDer a) (mem_univ _) (mem_univ _)
  obtain ⟨j, hj⟩ := rec.exists_local_H2 hDH hKD hWK hTD hp hp₂.le hpq hg hgc hg₂
    (fun t x hx => (flatChartHalfBall_tangential_shift x t).2 hx)
    (fun t x hx => (flatChartHalfBall_tangential_shift x t).1 hx)
    hM hΛ hL.continuous hUpper hLip η.contDiff η.hasCompactSupport
    (fun x => ⟨η.nonneg, η.le_one⟩)
    (fun _ hx => η.one_of_mem_closedBall (ball_subset_closedBall hx.2)) hB hgB hηT
    (flatChartHalfBall_eventually_tangential_shift z (show r / 8 < r / 4 by linarith))
    ξ.contDiff ξ.hasCompactSupport hξK
    (fun _ hx => ξ.one_of_mem_closedBall (ball_subset_closedBall hx.2))
  obtain ⟨gW, hgW⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := Vol) (Omega := W) (p := 2) 2 isOpen_univ hg.contDiffOn (isCompact_closedBall z (r / 16))
    (fun _ hx => ball_subset_closedBall hx.2) (subset_univ _)
  have hWH : W ≤ H := hWK.trans (hKD.trans hDH)
  have hgW' : Wkp.firstOrder 1 gW = W1p.restrictL hWH g₂ := by
    apply W1p.ext_value
    apply Lp.ext
    rw [Wkp.value_firstOrder]
    exact hgW.trans (((W1p.value_restrictL_ae hWH g₂).trans
      (ae_restrict_of_ae_restrict_of_subset hWH hg₂))).symm
  obtain ⟨hLN, hUpN, hLowN, hDerN⟩ := isometric_coefficient_bounds i hL hΛ hUpper hLower hDer
  let WN : Opens F := ⟨ball (i z) (r / 16), isOpen_ball⟩ ⊓ HN
  let χ : ContDiffBump (i z) := ⟨r / 32, 3 * r / 64, by positivity, by linarith⟩
  have hχW : tsupport (χ : F → ℝ) ∩ (HN : Set F) ⊆ WN := by
    rw [χ.tsupport_eq]
    exact fun _ hx => ⟨closedBall_subset_ball (by dsimp [χ]; linarith) hx.1, hx.2⟩
  have hχU : EqOn ((χ : F → ℝ) ∘ i) 1 U := by
    intro x hx
    apply χ.one_of_mem_closedBall
    rw [mem_closedBall, i.dist_map]
    exact (mem_ball.mp hx.2).le
  obtain ⟨C, C₂, hC, hC₂, hχGrad, hχHess⟩ :=
    exists_cutoff_gradient_squaredHessian_bounds χ.contDiff χ.hasCompactSupport
  obtain ⟨t, ht⟩ := rec.exists_actual_local_H2 hDH (hWK.trans hKD) hUW hp hp₂.le hpq
    j hj gW hgW' hm hM hΛ hC hC₂ hLN hUpN hLowN hDerN (show WN ≤ HN from inf_le_right)
    (flatNormalHalfBall_preimage z (r / 16)) χ.contDiff χ.hasCompactSupport hχW hχU
    (fun x => (abs_of_nonneg (χ.nonneg (x := x))).trans_le χ.le_one) hχGrad hχHess
  rw [huD, W1p.restrictL_restrictL] at ht
  have htV : (W1p.value (W1p.ofExponentLEL hpq (Wkp.firstOrder 1 t)) : E → ℝ) =ᵐ[
      (Vol).restrict (U : Set E)] Wkp.value 2 t := by
    rw [← Wkp.value_firstOrder 1 t]
    exact (Filter.EventuallyEq.of_eq (W1p.coeFn_value_ofExponentLE hpq (Wkp.firstOrder 1 t)))
  have htG : (W1p.gradient (W1p.ofExponentLEL hpq (Wkp.firstOrder 1 t)) : E → E) =ᵐ[
      (Vol).restrict (U : Set E)] W1p.gradient (Wkp.firstOrder 1 t) :=
    (Filter.EventuallyEq.of_eq (W1p.coeFn_gradient_ofExponentLE hpq (Wkp.firstOrder 1 t)))
  rw [ht] at htV htG
  exact ⟨t, htV.symm.trans (W1p.value_restrictL_ae hUc u), htG.symm.trans (W1p.gradient_restrictL_ae hUc u)⟩

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_chart_boundary_H2_of_smooth_trace_subquadratic
