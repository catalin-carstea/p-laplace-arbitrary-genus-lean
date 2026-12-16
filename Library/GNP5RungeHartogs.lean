import GNP5RungePlanar
import TauCeti.Analysis.Complex.Pompeiu.Basic
import TauCeti.Analysis.Complex.Runge.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Hartogs–Rosenthal: polynomial density on null planar sets without holes

`polyDense_of_volume_eq_zero`: if `L ⊆ ℂ` is compact, has Lebesgue measure zero and is filled in
`ℂ` (no bounded complementary component), then complex polynomials are dense in `C(L)`. This
covers every finite union of segments without holes, in particular the planar stars
`⋃_{c ∈ s} [c₀, c]` and trees of segments used by the loops side.

Proof (Hartogs–Rosenthal): approximate `g` on `L` by a compactly supported `C¹` function `u`
(mollification). By Cauchy–Pompeiu (Tau Ceti), `u = T (∂̄u)` with the Cauchy transform
`T f w = π⁻¹ ∫ (w - z)⁻¹ f z`. Split the source along the `η`-thickening `N` of `L`. The part of
the source outside `N` has a transform holomorphic on `N ⊇ L`, which Runge's theorem (Tau Ceti,
`IsFilledIn.exists_polynomial_norm_sub_lt`) approximates by polynomials on `L`. The part inside
`N` contributes at most `π⁻¹ ‖∂̄u‖_∞ ∫_N |w - z|⁻¹ dz ≤ π⁻¹ ‖∂̄u‖_∞ (I(r) + |N| / r)`, where
`I(r) = ∫_{|z| < r} |z|⁻¹ → 0` and `|N| → |L| = 0` as `η → 0`.
-/

noncomputable section
open Set Function Filter Topology Polynomial MeasureTheory Metric TauCeti
open scoped Convolution

namespace PLaplaceGenus.GNIntegrate.RungeFiber

/-- **Smooth compactly supported approximation on a compact set.** -/
theorem exists_contDiff_hasCompactSupport_near {L : Set ℂ} (hL : IsCompact L) {g : ℂ → ℂ}
    (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : ℂ → ℂ, ContDiff ℝ 1 u ∧ HasCompactSupport u ∧ ∀ z ∈ L, ‖u z - g z‖ ≤ ε := by
  have hK : IsCompact (cthickening 1 L) := hL.cthickening
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous hg.continuousOn) ε hε
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  let φ : ContDiffBump (0 : ℂ) := ⟨δ' / 2, δ', by positivity, by linarith⟩
  set v : ℂ → ℂ := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hv : ContDiff ℝ 1 v :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      hg.locallyIntegrable
  have hvg : ∀ z ∈ L, ‖v z - g z‖ ≤ ε := by
    intro z hz
    rw [← dist_eq_norm]
    refine ContDiffBump.dist_normed_convolution_le hg.aestronglyMeasurable fun x hx => ?_
    have hx' : dist x z < δ' := hx
    refine (hδg x ?_ z ?_ (lt_of_lt_of_le hx' (min_le_left _ _))).le
    · exact mem_cthickening_of_dist_le x z 1 L hz (le_trans hx'.le (min_le_right _ _))
    · exact self_subset_cthickening L hz
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  set R' := max R 1
  let χ : ContDiffBump (0 : ℂ) := ⟨R', R' + 1, by positivity, by linarith⟩
  refine ⟨fun z => (χ z) • v z, χ.contDiff.smul hv, χ.hasCompactSupport.smul_right, ?_⟩
  intro z hz
  have h1 : χ z = 1 := χ.one_of_mem_closedBall
    (closedBall_subset_closedBall (le_max_left R 1) (hR hz))
  simp only [h1, one_smul]
  exact hvg z hz

/-- The integral of the Cauchy kernel over a ball about its pole does not depend on the pole. -/
theorem setIntegral_ball_norm_sub_inv (w : ℂ) (r : ℝ) :
    ∫ z in ball w r, ‖w - z‖⁻¹ = ∫ z in ball (0 : ℂ) r, ‖z‖⁻¹ := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_sub_left_eq_self _ volume w]
  congr 1
  ext z
  simp only [indicator, mem_ball, dist_eq_norm, sub_sub_cancel, sub_zero, sub_sub_cancel_left,
    norm_neg]

theorem integrableOn_norm_inv_ball (r : ℝ) :
    IntegrableOn (fun z : ℂ => ‖z‖⁻¹) (ball 0 r) := by
  have h := (Complex.locallyIntegrable_sub_inv 0).integrableOn_isCompact
    (isCompact_closedBall (0 : ℂ) r)
  refine IntegrableOn.congr_fun (IntegrableOn.mono_set h.norm ball_subset_closedBall)
    (fun z _ => ?_) measurableSet_ball
  simp [norm_inv]

/-- `∫_{|z| < r} |z|⁻¹ → 0` as `r → 0` (along `r = 1 / (n + 1)`). -/
theorem tendsto_setIntegral_ball_norm_inv :
    Tendsto (fun n : ℕ => ∫ z in ball (0 : ℂ) (1 / (n + 1 : ℝ)), ‖z‖⁻¹) atTop (𝓝 0) := by
  have hanti : Antitone fun n : ℕ => ball (0 : ℂ) (1 / (n + 1 : ℝ)) := by
    intro m n hmn
    refine ball_subset_ball ?_
    gcongr
  have h := tendsto_setIntegral_of_antitone (μ := volume) (f := fun z : ℂ => ‖z‖⁻¹)
    (fun _ => measurableSet_ball) hanti ⟨0, integrableOn_norm_inv_ball _⟩
  have hI : (⋂ n : ℕ, ball (0 : ℂ) (1 / (n + 1 : ℝ))) ⊆ {0} := by
    intro z hz
    simp only [mem_iInter, mem_ball, dist_zero_right] at hz
    by_contra h0
    have hpos : 0 < ‖z‖ := norm_pos_iff.2 h0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    exact lt_asymm (hz n) hn
  have h0 : volume (⋂ n : ℕ, ball (0 : ℂ) (1 / (n + 1 : ℝ))) = 0 :=
    measure_mono_null hI (measure_singleton 0)
  rwa [setIntegral_measure_zero _ h0] at h

/-- **Kernel bound on a set of small measure.** -/
theorem setIntegral_norm_sub_inv_le {E : Set ℂ} (hE : MeasurableSet E) (hEf : volume E < ⊤)
    (w : ℂ) {r : ℝ} (hr : 0 < r) :
    ∫ z in E, ‖w - z‖⁻¹ ≤ (∫ z in ball (0 : ℂ) r, ‖z‖⁻¹) + (volume E).toReal / r := by
  have hball : IntegrableOn (fun z : ℂ => ‖w - z‖⁻¹) (ball w r) := by
    have h := (Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
      (isCompact_closedBall w r)
    refine IntegrableOn.congr_fun (IntegrableOn.mono_set h.norm ball_subset_closedBall)
      (fun z _ => ?_) measurableSet_ball
    simp [norm_inv]
  have hout : ∀ z ∈ E \ ball w r, ‖w - z‖⁻¹ ≤ r⁻¹ := by
    intro z hz
    have : r ≤ ‖w - z‖ := by
      have := hz.2
      rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at this
      exact this
    exact inv_anti₀ hr this
  have hdiffm : MeasurableSet (E \ ball w r) := hE.diff measurableSet_ball
  have hdiff_fin : volume (E \ ball w r) < ⊤ := lt_of_le_of_lt (measure_mono sdiff_subset) hEf
  have hint_out : IntegrableOn (fun z : ℂ => ‖w - z‖⁻¹) (E \ ball w r) := by
    refine Measure.integrableOn_of_bounded (M := r⁻¹) hdiff_fin.ne ?_ ?_
    · exact ((continuous_const.sub continuous_id).norm.measurable.inv).aestronglyMeasurable
    · refine (ae_restrict_iff' hdiffm).2 (Eventually.of_forall fun z hz => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (norm_nonneg _))]
      exact hout z hz
  have hint_in : IntegrableOn (fun z : ℂ => ‖w - z‖⁻¹) (E ∩ ball w r) :=
    hball.mono_set inter_subset_right
  rw [← integral_inter_add_sdiff measurableSet_ball (hint_in.union hint_out |>.mono_set
    (fun z hz => by
      by_cases h : z ∈ ball w r
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩))]
  refine add_le_add ?_ ?_
  · rw [← setIntegral_ball_norm_sub_inv w r]
    exact setIntegral_mono_set hball (Eventually.of_forall fun z => inv_nonneg.2 (norm_nonneg _))
      (Eventually.of_forall inter_subset_right)
  · calc ∫ z in E \ ball w r, ‖w - z‖⁻¹ ≤ ∫ _ in E \ ball w r, r⁻¹ :=
          setIntegral_mono_on hint_out (integrableOn_const hdiff_fin.ne) hdiffm hout
      _ = (volume (E \ ball w r)).toReal * r⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def]
      _ ≤ (volume E).toReal * r⁻¹ := by
          gcongr
          · exact hEf.ne
          · exact sdiff_subset
      _ = (volume E).toReal / r := by rw [div_eq_mul_inv]

/-- **Hartogs–Rosenthal.** Complex polynomials are dense in `C(L)` for every compact `L ⊆ ℂ` of
Lebesgue measure zero that is filled in `ℂ`. -/
theorem polyDense_of_volume_eq_zero {L : Set ℂ} (hL : IsCompact L) (h0 : volume L = 0)
    (hfill : IsFilledIn L univ) : PolyDense L := by
  intro g hg ε hε
  obtain ⟨u, hu1, huc, hug⟩ := exists_contDiff_hasCompactSupport_near hL hg (ε := ε / 3)
    (by positivity)
  set h : ℂ → ℂ := fun z => conjWirtingerDeriv u z 1 with hh_def
  have hrep : ∀ w, cauchyTransform h w = u w := huc.cauchyTransform_conjWirtingerDeriv hu1
  have hhc : Continuous h := hu1.continuous_conjWirtingerDeriv_apply 1
  have hhs : HasCompactSupport h := by
    refine HasCompactSupport.intro' huc (isClosed_tsupport u) fun z hz => ?_
    simp [h, conjWirtingerDeriv_of_notMem_tsupport hz]
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, ‖h z‖ ≤ M := hhc.bounded_above_of_compact_support hhs
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
  set M' := M + 1
  have hM'0 : 0 < M' := by positivity
  -- the target bound for the kernel integral
  set τ : ℝ := ε / 3 * Real.pi / M' with hτ
  have hτ0 : 0 < τ := by positivity
  obtain ⟨n, hn⟩ := (tendsto_setIntegral_ball_norm_inv.eventually
    (gt_mem_nhds (half_pos hτ0))).exists
  set r : ℝ := 1 / (n + 1 : ℝ)
  have hr : 0 < r := by positivity
  have hvol : Tendsto (fun η => volume (cthickening η L)) (𝓝 0) (𝓝 0) := by
    simpa [h0] using tendsto_measure_cthickening_of_isCompact (μ := volume) hL
  have hsmall : (ENNReal.ofReal (τ / 2 * r)) > 0 := by
    rw [gt_iff_lt, ENNReal.ofReal_pos]; positivity
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, volume (cthickening η L) < ENNReal.ofReal (τ / 2 * r) := by
    have hev := hvol.eventually (gt_mem_nhds hsmall)
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨δ / 2, by positivity, hδP ?_⟩
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  set N : Set ℂ := thickening η L
  have hNo : IsOpen N := isOpen_thickening
  have hNm : MeasurableSet N := hNo.measurableSet
  have hLN : L ⊆ N := self_subset_thickening hη0 L
  have hNvol : volume N ≤ volume (cthickening η L) := measure_mono (thickening_subset_cthickening η L)
  have hNfin : volume N < ⊤ := lt_of_le_of_lt hNvol (lt_trans hη ENNReal.ofReal_lt_top)
  have hNreal : (volume N).toReal ≤ τ / 2 * r := by
    have := lt_of_le_of_lt hNvol hη
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) this.le
  -- the far part of the source and its transform
  set h₁ : ℂ → ℂ := Nᶜ.indicator h
  have hh₁i : Integrable h₁ :=
    (hhc.integrable_of_hasCompactSupport hhs).indicator hNo.isClosed_compl.measurableSet
  have hts : tsupport h₁ ⊆ Nᶜ :=
    (closure_mono (support_indicator_subset)).trans hNo.isClosed_compl.closure_subset
  have hT₁ : DifferentiableOn ℂ (cauchyTransform h₁) N :=
    (differentiableOn_cauchyTransform_compl_tsupport hh₁i).mono fun z hz hz' =>
      hts hz' hz
  obtain ⟨P, hP⟩ := hfill.exists_polynomial_norm_sub_lt hL hNo hLN hT₁ (ε := ε / 3)
    (by positivity)
  refine ⟨P, fun w hw => ?_⟩
  -- the near part
  have hker : Integrable (fun z => (w - z)⁻¹ • h z) :=
    (Complex.locallyIntegrable_sub_inv w).integrable_smul_right_of_hasCompactSupport hhc hhs
  have hsplit : u w - cauchyTransform h₁ w =
      (Real.pi : ℂ)⁻¹ • ∫ z in N, (w - z)⁻¹ • h z := by
    rw [← hrep w, cauchyTransform_apply, cauchyTransform_apply, ← smul_sub]
    congr 1
    have e1 : ∫ z, (w - z)⁻¹ • h₁ z = ∫ z in Nᶜ, (w - z)⁻¹ • h z := by
      rw [← integral_indicator hNo.isClosed_compl.measurableSet]
      congr 1
      ext z
      simp only [h₁, indicator]
      split_ifs <;> simp
    rw [e1, ← integral_add_compl hNm hker]
    ring
  have hnear : ‖u w - cauchyTransform h₁ w‖ ≤ ε / 3 := by
    rw [hsplit, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have hb : ‖∫ z in N, (w - z)⁻¹ • h z‖ ≤ ∫ z in N, M' * ‖w - z‖⁻¹ := by
      refine norm_integral_le_of_norm_le ?_ (Eventually.of_forall fun z => ?_)
      · refine Integrable.const_mul ?_ M'
        have := (setIntegral_norm_sub_inv_le hNm hNfin w hr)
        exact IntegrableOn.congr_fun (IntegrableOn.mono_set
          ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
          (hL.cthickening (r := η))).norm (thickening_subset_cthickening η L))
          (fun z _ => by simp [norm_inv]) hNm
      · rw [norm_smul, norm_inv]
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM z).trans (by linarith)) (inv_nonneg.2 (norm_nonneg _))
    have hk := setIntegral_norm_sub_inv_le hNm hNfin w hr
    rw [integral_const_mul] at hb
    have hn' : ∫ z in ball (0 : ℂ) r, ‖z‖⁻¹ < τ / 2 := hn
    have hfrac : (volume N).toReal / r ≤ τ / 2 := by
      rw [div_le_iff₀ hr]; exact hNreal
    have hkey : ∫ z in N, ‖w - z‖⁻¹ ≤ τ := by linarith
    calc Real.pi⁻¹ * ‖∫ z in N, (w - z)⁻¹ • h z‖ ≤ Real.pi⁻¹ * (M' * τ) := by
          gcongr
          exact hb.trans (by gcongr)
      _ = ε / 3 := by
          rw [hτ]; field_simp
  have hfar : ‖cauchyTransform h₁ w - P.eval w‖ < ε / 3 := hP w hw
  have hug' := hug w hw
  have e : P.eval w - g w =
      -(cauchyTransform h₁ w - P.eval w) - (u w - cauchyTransform h₁ w) + (u w - g w) := by ring
  rw [e]
  have t1 := norm_add_le (-(cauchyTransform h₁ w - P.eval w) - (u w - cauchyTransform h₁ w))
    (u w - g w)
  have t2 := norm_sub_le (-(cauchyTransform h₁ w - P.eval w)) (u w - cauchyTransform h₁ w)
  rw [norm_neg] at t2
  linarith

end PLaplaceGenus.GNIntegrate.RungeFiber

#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.exists_contDiff_hasCompactSupport_near
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.setIntegral_ball_norm_sub_inv
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.integrableOn_norm_inv_ball
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.tendsto_setIntegral_ball_norm_inv
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.setIntegral_norm_sub_inv_le
#print axioms PLaplaceGenus.GNIntegrate.RungeFiber.polyDense_of_volume_eq_zero
