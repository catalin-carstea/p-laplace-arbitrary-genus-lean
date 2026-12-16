import NormalTraceLimit
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory Set
open scoped Topology ContDiff

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := ℝ × ℝ

/-- The first coordinate is the inward normal coordinate. -/
def positiveHalfPlane : Set Plane := {z | 0 < z.1}

private def halfPlaneVolume : Measure Plane :=
  ((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod volume

private theorem halfPlaneVolume_eq : halfPlaneVolume = (volume : Measure Plane).restrict positiveHalfPlane := by
  have hs : positiveHalfPlane = Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
    ext z
    simp [positiveHalfPlane]
  rw [hs, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  rfl

private def stripBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private theorem stripBump_eq_one {t : ℝ} (h : |t| ≤ 1 / 2) : stripBump t = 1 := by
  apply stripBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, stripBump] using h

private theorem stripBump_zero {t : ℝ} (h : 1 ≤ t) : stripBump t = 0 := by
  apply stripBump.zero_of_le_dist
  simpa [Real.dist_eq, abs_of_nonneg (zero_le_one.trans h), stripBump] using h

private theorem stripBump_deriv_zero {t : ℝ} (h : 1 < t) : deriv stripBump t = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro ht
  have hmem := tsupport_deriv_subset ht
  rw [stripBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_pos (zero_lt_one.trans h)] at hmem
  exact (not_le_of_gt h) hmem

private def interiorCutoff (t : ℝ) : ℝ := if 0 < t then 1 - stripBump t else 0

private theorem interiorCutoff_zero {t : ℝ} (h : t ≤ 1 / 2) : interiorCutoff t = 0 := by
  by_cases ht : 0 < t
  · simp only [interiorCutoff, ite_eq_left ht, stripBump_eq_one (by rwa [abs_of_pos ht]), sub_self]
  · simp [interiorCutoff, ht]

private theorem interiorCutoff_smooth : ContDiff ℝ ∞ interiorCutoff := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases ht : t ≤ 0
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (ht.trans_lt (by norm_num : (0 : ℝ) < 1 / 2))] with u hu
    exact interiorCutoff_zero hu.le
  · have ht' := lt_of_not_ge ht
    apply (contDiff_const.sub stripBump.contDiff :
      ContDiff ℝ ∞ (fun u : ℝ => (1 : ℝ) - stripBump u)).contDiffAt.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht'] with u hu
    exact ite_eq_left hu

private theorem interiorCutoff_deriv {t : ℝ} (ht : 0 < t) :
    deriv interiorCutoff t = -deriv stripBump t := by
  have heq : interiorCutoff =ᶠ[𝓝 t] fun u => 1 - stripBump u := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact ite_eq_left hu
  rw [heq.deriv_eq]
  exact ((hasDerivAt_const t (1 : ℝ)).sub
    (stripBump.contDiff.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) t).hasDerivAt).deriv.trans
    (zero_sub _)

private theorem continuous_integral_slices {F : Plane → ℝ} (hF : Continuous F)
    (hFc : HasCompactSupport F) : Continuous fun t : ℝ => ∫ y : ℝ, F (t, y) := by
  classical
  let K := Prod.snd '' tsupport F
  have hK : IsCompact K := hFc.image continuous_snd
  obtain ⟨C, hC⟩ := hFc.bddAbove_image hF.norm.continuousOn
  let B : ℝ → ℝ := K.indicator (fun _ => max C 0)
  have hB : Integrable B volume := (integrable_indicator_iff hK.isClosed.measurableSet).mpr
    (integrableOn_const hK.measure_lt_top.ne)
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply tendsto_integral_filter_of_dominated_convergence B
  · exact Eventually.of_forall fun r =>
      (hF.comp (continuous_const.prodMk continuous_id : Continuous (fun y : ℝ => (r, y)))).aestronglyMeasurable
  · exact Eventually.of_forall fun r => Eventually.of_forall fun y => by
      by_cases hy : y ∈ K
      · rw [show B y = max C 0 from indicator_of_mem hy _]
        by_cases hz : (r, y) ∈ tsupport F
        · exact (hC ⟨(r, y), hz, rfl⟩).trans (le_max_left _ _)
        · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
          exact le_max_right _ _
      · have hz : (r, y) ∉ tsupport F := fun h => hy ⟨(r, y), h, rfl⟩
        rw [show B y = 0 from indicator_of_notMem hy _,
          image_eq_zero_of_notMem_tsupport hz, norm_zero]
  · exact hB
  · exact Eventually.of_forall fun y =>
      (hF.comp (continuous_id.prodMk continuous_const : Continuous (fun r : ℝ => (r, y)))).continuousAt

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A continuous planar density with zero interior weak divergence pairs
with the boundary value of a test through its outward normal component.
The outward normal on the boundary of the positive half-plane is `(-1, 0)`. -/
theorem halfPlane_green_of_weak_divergence_zero_on
    (U : Set Plane) (J : Plane → Plane) (hJ : Continuous J)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ positiveHalfPlane ∩ U →
      (∫ z in positiveHalfPlane, fderiv ℝ ψ z (J z) ∂volume) = 0)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) :
    (∫ z in positiveHalfPlane, fderiv ℝ φ z (J z) ∂volume) =
      -(∫ y : ℝ, φ (0, y) * (J (0, y)).1) := by
  let μ := halfPlaneVolume
  let a (n : ℕ) : ℝ := (n : ℝ) + 1
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  let b (n : ℕ) (z : Plane) : ℝ := stripBump (a n * z.1)
  let k (n : ℕ) (z : Plane) : ℝ := a n * deriv stripBump (a n * z.1)
  let ψ (n : ℕ) (z : Plane) : ℝ := interiorCutoff (a n * z.1) * φ z
  let g (z : Plane) : ℝ := fderiv ℝ φ z (J z)
  let F (z : Plane) : ℝ := φ z * (J z).1
  let G (t : ℝ) : ℝ := ∫ y : ℝ, F (t, y)
  let A (n : ℕ) : ℝ := ∫ z, k n z * F z ∂μ
  let B (n : ℕ) : ℝ := ∫ z, b n z * g z ∂μ
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hc : ContDiff ℝ 1 (stripBump : ℝ → ℝ) := stripBump.contDiff
  have hFc : HasCompactSupport F := hφc.mono (Function.support_mul_subset_left _ _)
  have hF : Continuous F := hφ.continuous.mul (continuous_fst.comp hJ)
  have hg : Continuous g := (hφ₁.continuous_fderiv one_ne_zero).clm_apply hJ
  have hgc : HasCompactSupport g := HasCompactSupport.intro hφc fun z hz => by
    change fderiv ℝ φ z (J z) = 0
    rw [fderiv_of_notMem_tsupport ℝ hz, _root_.zero_apply]
  have hμ : μ = (volume : Measure Plane).restrict positiveHalfPlane := halfPlaneVolume_eq
  have hBint (n : ℕ) : Integrable (fun z => b n z * g z) μ := by
    have hb : Continuous (b n) := hc.continuous.comp (continuous_const.mul continuous_fst)
    rw [hμ]
    exact ((hb.mul hg).integrable_of_hasCompactSupport
      (hgc.mono (Function.support_mul_subset_right _ _))).integrableOn
  have hAint (n : ℕ) : Integrable (fun z => k n z * F z) μ := by
    have hk : Continuous (k n) :=
      continuous_const.mul (hc.continuous_deriv_one.comp (continuous_const.mul continuous_fst))
    rw [hμ]
    exact ((hk.mul hF).integrable_of_hasCompactSupport
      (hFc.mono (Function.support_mul_subset_right _ _))).integrableOn
  have hgint : Integrable g μ := by
    rw [hμ]
    exact (hg.integrable_of_hasCompactSupport hgc).integrableOn
  have hae : ∀ᵐ z ∂μ, 0 < z.1 := by
    rw [hμ]
    exact ae_restrict_mem (measurableSet_lt measurable_const measurable_fst)
  have heq (n : ℕ) : (∫ z, g z ∂μ) - B n - A n = 0 := by
    have hψ : ContDiff ℝ ∞ (ψ n) :=
      (interiorCutoff_smooth.comp (contDiff_const.mul contDiff_fst)).mul hφ
    have hψc : HasCompactSupport (ψ n) := hφc.mono (Function.support_mul_subset_right _ _)
    have hψs : tsupport (ψ n) ⊆ positiveHalfPlane := by
      have hsub : Function.support (ψ n) ⊆ {z : Plane | 1 / 2 ≤ a n * z.1} := by
        intro z hz
        by_contra h
        apply hz
        simp only [ψ, interiorCutoff_zero (le_of_not_ge h), zero_mul]
      have hs : tsupport (ψ n) ⊆ {z : Plane | 1 / 2 ≤ a n * z.1} :=
        closure_minimal hsub (isClosed_le continuous_const (continuous_const.mul continuous_fst))
      intro z hz
      have hn : 1 / 2 ≤ a n * z.1 := hs hz
      exact pos_of_mul_pos_right ((show (0 : ℝ) < 1 / 2 by norm_num).trans_le hn) (ha n).le
    have hlocal : tsupport (ψ n) ⊆ U := tsupport_mul_subset_right.trans hφs
    have hzero := hdiv (ψ n) hψ hψc (subset_inter hψs hlocal)
    rw [← hμ] at hzero
    have hderiv : (fun z => fderiv ℝ (ψ n) z (J z)) =ᵐ[μ]
        (fun z => g z - b n z * g z - k n z * F z) := by
      filter_upwards [hae] with z hz
      let A₀ := (a n) • ContinuousLinearMap.fst ℝ ℝ ℝ
      have hA₀ : HasFDerivAt (fun q : Plane => a n * q.1) A₀ z := A₀.hasFDerivAt
      have hη := ((interiorCutoff_smooth.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0))
        (a n * z.1)).hasDerivAt.hasFDerivAt.comp z hA₀
      have hD := (hη.mul ((hφ.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) z).hasFDerivAt)).fderiv
      change fderiv ℝ (ψ n) z = _ at hD
      rw [hD]
      change interiorCutoff (a n * z.1) * g z +
        φ z * ((a n * (J z).1) * deriv interiorCutoff (a n * z.1)) =
          g z - b n z * g z - k n z * F z
      have hz' : 0 < a n * z.1 := mul_pos (ha n) hz
      rw [interiorCutoff_deriv hz', interiorCutoff, ite_eq_left hz']
      dsimp [b, k, F]
      ring
    rw [integral_congr_ae hderiv] at hzero
    have h₁ : (∫ z, g z - b n z * g z ∂μ) = (∫ z, g z ∂μ) - B n :=
      integral_sub hgint (hBint n)
    have h₂ : (∫ z, g z - b n z * g z - k n z * F z ∂μ) =
        (∫ z, g z - b n z * g z ∂μ) - A n :=
      integral_sub (hgint.sub (hBint n)) (hAint n)
    calc
      _ = (∫ z, g z - b n z * g z ∂μ) - A n := congrArg (· - A n) h₁.symm
      _ = (∫ z, g z - b n z * g z - k n z * F z ∂μ) := h₂.symm
      _ = 0 := hzero
  have hG : Continuous G := continuous_integral_slices hF hFc
  have hAeq (n : ℕ) : A n =
      ∫ t in Ioi (0 : ℝ), (a n * deriv stripBump (a n * t)) * G t := by
    change (∫ z, k n z * F z ∂((volume : Measure ℝ).restrict (Ioi 0)).prod volume) = _
    rw [integral_prod _ (hAint n)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    let c := a n * deriv stripBump (a n * t)
    change (∫ y : ℝ, c * F (t, y)) = c * ∫ y : ℝ, F (t, y)
    exact integral_const_mul c _
  have hA : Tendsto A atTop (𝓝 (-(G 0))) := by
    have hki : IntegrableOn (deriv stripBump) (Ioi (0 : ℝ)) :=
      (hc.continuous_deriv_one.integrable_of_hasCompactSupport stripBump.hasCompactSupport.deriv).integrableOn
    have hlim := tendsto_setIntegral_rescaled_normal_kernel hc.continuous_deriv_one.measurable hki
      (fun t ht => stripBump_deriv_zero ht) hG.measurable hG.continuousAt
    have hm : (∫ t in Ioi (0 : ℝ), deriv stripBump t) = -1 :=
      integral_deriv_Ioi_of_zero_after_one hc (fun _ ht => stripBump_deriv_zero ht)
        (stripBump_zero le_rfl) (stripBump_eq_one (by norm_num))
    rw [hm, neg_one_mul] at hlim
    exact hlim.congr (fun n => (hAeq n).symm)
  have hB : Tendsto B atTop (𝓝 0) := by
    apply tendsto_integral_rescaled_height_cutoff hc.continuous.measurable _ _ measurable_fst hae hgint
    · intro t
      rw [Real.norm_eq_abs, abs_of_nonneg (stripBump.nonneg' t)]
      exact stripBump.le_one
    · exact fun _ ht => stripBump_zero ht.le
  have hsum : Tendsto (fun n => B n + A n) atTop (𝓝 (-(G 0))) := by
    simpa only [zero_add] using hB.add hA
  have hconst : Tendsto (fun _ : ℕ => ∫ z, g z ∂μ) atTop (𝓝 (-(G 0))) :=
    hsum.congr fun n => by linarith [heq n]
  have hlim := tendsto_nhds_unique hconst tendsto_const_nhds
  rw [← hμ]
  exact hlim.symm

/-- Green's identity on the full positive half-plane. -/
theorem halfPlane_green_of_weak_divergence_zero
    (J : Plane → Plane) (hJ : Continuous J)
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ positiveHalfPlane →
      (∫ z in positiveHalfPlane, fderiv ℝ ψ z (J z) ∂volume) = 0)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ z in positiveHalfPlane, fderiv ℝ φ z (J z) ∂volume) =
      -(∫ y : ℝ, φ (0, y) * (J (0, y)).1) := by
  exact halfPlane_green_of_weak_divergence_zero_on univ J hJ
    (fun ψ hψ hψc hs => hdiv ψ hψ hψc (hs.trans inter_subset_left)) φ hφ hφc (subset_univ _)

/-- Continuity only on the closed half-plane suffices for the normal
trace identity. -/
theorem halfPlane_green_of_weak_divergence_zero_continuousOn
    (J : Plane → Plane) (hJ : ContinuousOn J {z | 0 ≤ z.1})
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ positiveHalfPlane →
      (∫ z in positiveHalfPlane, fderiv ℝ ψ z (J z) ∂volume) = 0)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    (∫ z in positiveHalfPlane, fderiv ℝ φ z (J z) ∂volume) =
      -(∫ y : ℝ, φ (0, y) * (J (0, y)).1) := by
  let r : Plane → Plane := fun z => (max 0 z.1, z.2)
  have hr : Continuous r := (continuous_const.max continuous_fst).prodMk continuous_snd
  let J' : Plane → Plane := J ∘ r
  have hmaps : MapsTo r univ {z | 0 ≤ z.1} := by
    intro z _
    change 0 ≤ max 0 z.1
    exact le_max_left _ _
  have hJ' : Continuous J' := continuousOn_univ.mp (hJ.comp hr.continuousOn hmaps)
  have hJeq (z : Plane) (hz : 0 ≤ z.1) : J' z = J z := by
    change J (max 0 z.1, z.2) = J z
    rw [max_eq_right hz]
  have hI (ψ : Plane → ℝ) :
      (∫ z in positiveHalfPlane, fderiv ℝ ψ z (J' z) ∂volume) =
        ∫ z in positiveHalfPlane, fderiv ℝ ψ z (J z) ∂volume := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
      (measurableSet_lt measurable_const measurable_fst)] with z hz
    have hz' : 0 < z.1 := hz
    rw [hJeq z hz'.le]
  have hdiv' (ψ : Plane → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψs : tsupport ψ ⊆ positiveHalfPlane) :
      (∫ z in positiveHalfPlane, fderiv ℝ ψ z (J' z) ∂volume) = 0 :=
    (hI ψ).trans (hdiv ψ hψ hψc hψs)
  have h := halfPlane_green_of_weak_divergence_zero J' hJ' hdiv' φ hφ hφc
  rwa [hI φ, show (fun y : ℝ => φ (0, y) * (J' (0, y)).1) =
    (fun y : ℝ => φ (0, y) * (J (0, y)).1) from funext fun y => by rw [hJeq _ le_rfl]] at h

private theorem le_zero_of_vanishing_smooth_pairings {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ y, ψ y * f y) = 0) : ∀ y, f y ≤ 0 := by
  intro y
  by_contra! hy
  have hopen : IsOpen {z : ℝ | 0 < f z} := isOpen_lt continuous_const hf
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen y hy
  let b : ContDiffBump y := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hnonneg (z : ℝ) : 0 ≤ b z * f z := by
    by_cases hz : z ∈ Metric.ball y r
    · exact mul_nonneg (b.nonneg' z) (show 0 < f z from hball hz).le
    · have hz' : r ≤ dist z y := le_of_not_gt (fun h => hz (Metric.mem_ball.mpr h))
      rw [b.zero_of_le_dist (show b.rOut ≤ dist z y from le_trans (by dsimp [b]; linarith) hz'),
        zero_mul]
  have hby : b y = 1 := b.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]
    dsimp [b]
    positivity)
  have hpos : 0 < ∫ z : ℝ, b z * f z := by
    apply (b.continuous.mul hf).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := y) (b.hasCompactSupport.mono (Function.support_mul_subset_left _ _)) hnonneg
    change b y * f y ≠ 0
    simpa only [hby, one_mul] using hy.ne'
  rw [h b b.contDiff b.hasCompactSupport] at hpos
  exact (lt_irrefl 0) hpos

/-- If the bulk pairing of a weakly divergence-free continuous density
also vanishes for all smooth boundary-reaching tests, the normal
component vanishes pointwise on the boundary. -/
theorem halfPlane_normalComponent_eq_zero_of_vanishing_pairings
    (J : Plane → Plane) (hJ : ContinuousOn J {z | 0 ≤ z.1})
    (hweak : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ z in positiveHalfPlane, fderiv ℝ ψ z (J z) ∂volume) = 0) :
    ∀ y : ℝ, (J (0, y)).1 = 0 := by
  let f : ℝ → ℝ := fun y => (J (0, y)).1
  have hc : Continuous (fun y : ℝ => (0, y) : ℝ → Plane) :=
    continuous_const.prodMk continuous_id
  have hf' : Continuous (fun y : ℝ => J (0, y)) :=
    continuousOn_univ.mp (hJ.comp hc.continuousOn (fun _ _ => by
      change (0 : ℝ) ≤ 0
      exact le_rfl))
  have hf : Continuous f := continuous_fst.comp hf'
  have hp (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
      (∫ y, ψ y * f y) = 0 := by
    let φ : Plane → ℝ := fun z => stripBump z.1 * ψ z.2
    have hφ : ContDiff ℝ ∞ φ :=
      (stripBump.contDiff.comp contDiff_fst).mul (hψ.comp contDiff_snd)
    have hφc : HasCompactSupport φ := HasCompactSupport.intro
      (stripBump.hasCompactSupport.prod hψc) fun z hz => by
        simp only [mem_prod, not_and_or] at hz
        rcases hz with hz | hz
        · change stripBump z.1 * ψ z.2 = 0
          rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
        · change stripBump z.1 * ψ z.2 = 0
          rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
    have h := halfPlane_green_of_weak_divergence_zero_continuousOn J hJ
      (fun ψ hψ hψc _ => hweak ψ hψ hψc) φ hφ hφc
    have hzero : stripBump 0 = 1 := stripBump_eq_one (by norm_num)
    rw [hweak φ hφ hφc] at h
    simp only [φ, hzero, one_mul] at h
    exact neg_eq_zero.mp h.symm
  have hn (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
      (∫ y, ψ y * (-f y)) = 0 := by
    simp only [mul_neg, integral_neg, hp ψ hψ hψc, neg_zero]
  intro y
  exact le_antisymm (le_zero_of_vanishing_smooth_pairings hf hp y)
    (neg_nonpos.mp (le_zero_of_vanishing_smooth_pairings hf.neg hn y))

/-- Green's identity through the flat face of a half-rectangle, for
tests supported away from the three other faces. -/
theorem halfRectangle_green_of_weak_divergence_zero
    {R lo hi : ℝ} (hR : 0 < R) (hlohi : lo < hi)
    (J : Plane → Plane) (hJ : ContinuousOn J (Icc 0 R ×ˢ Icc lo hi))
    (hdiv : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ioo 0 R ×ˢ Ioo lo hi →
      (∫ z in Ioo 0 R ×ˢ Ioo lo hi, fderiv ℝ ψ z (J z) ∂volume) = 0)
    (φ : Plane → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Iio R ×ˢ Ioo lo hi) :
    (∫ z in Ioo 0 R ×ˢ Ioo lo hi, fderiv ℝ φ z (J z) ∂volume) =
      -(∫ y in Ioo lo hi, φ (0, y) * (J (0, y)).1 ∂volume) := by
  let U := Iio R ×ˢ Ioo lo hi
  let V := Ioo 0 R ×ˢ Ioo lo hi
  have hUV : positiveHalfPlane ∩ U = V := by
    ext z
    simp only [positiveHalfPlane, U, V, mem_inter_iff, mem_ofPred_eq, mem_prod, mem_Iio, mem_Ioo,
      and_assoc]
  have hV : MeasurableSet V := measurableSet_Ioo.prod measurableSet_Ioo
  have hH : MeasurableSet positiveHalfPlane := measurableSet_lt measurable_const measurable_fst
  let r : Plane → Plane := fun z => (max 0 (min R z.1), max lo (min hi z.2))
  have hr : Continuous r := (continuous_const.max (continuous_const.min continuous_fst)).prodMk
    (continuous_const.max (continuous_const.min continuous_snd))
  have hmaps : MapsTo r univ (Icc 0 R ×ˢ Icc lo hi) := by
    intro z _
    exact ⟨⟨le_max_left _ _, max_le hR.le (min_le_left _ _)⟩,
      ⟨le_max_left _ _, max_le hlohi.le (min_le_left _ _)⟩⟩
  let J' := J ∘ r
  have hJ' : Continuous J' := continuousOn_univ.mp (hJ.comp hr.continuousOn hmaps)
  have hJeq (z : Plane) (hz : z ∈ Icc 0 R ×ˢ Icc lo hi) : J' z = J z := by
    change J (max 0 (min R z.1), max lo (min hi z.2)) = J z
    rw [min_eq_right hz.1.2, max_eq_right hz.1.1, min_eq_right hz.2.2, max_eq_right hz.2.1]
  have hI (ψ : Plane → ℝ) (hψs : tsupport ψ ⊆ U) :
      (∫ z in positiveHalfPlane, fderiv ℝ ψ z (J' z) ∂volume) =
        ∫ z in V, fderiv ℝ ψ z (J z) ∂volume := by
    let F := fun z => fderiv ℝ ψ z (J' z)
    have hvsub : V ⊆ positiveHalfPlane := hUV ▸ inter_subset_left
    have hzero : ∀ᵐ z ∂(volume : Measure Plane).restrict positiveHalfPlane,
        z ∉ V → F z = 0 := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) hH] with z hz hz'
      have hs : z ∉ tsupport ψ := by
        intro h
        apply hz'
        rw [← hUV]
        exact ⟨hz, hψs h⟩
      simp only [F, fderiv_of_notMem_tsupport ℝ hs, _root_.zero_apply]
    have hrst : ((volume : Measure Plane).restrict positiveHalfPlane).restrict V =
        volume.restrict V := by
      rw [Measure.restrict_restrict hV, inter_eq_left.mpr hvsub]
    calc
      _ = ∫ z in V, F z ∂(volume : Measure Plane).restrict positiveHalfPlane :=
        (setIntegral_eq_integral_of_ae_compl_eq_zero hzero).symm
      _ = _ := by
        rw [hrst]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane)) hV] with z hz
        have hz' : z ∈ Icc 0 R ×ˢ Icc lo hi :=
          ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
        simp only [F, hJeq z hz']
  have hboundary :
      (∫ y : ℝ, φ (0, y) * (J' (0, y)).1) =
        ∫ y in Ioo lo hi, φ (0, y) * (J (0, y)).1 ∂volume := by
    have hzero : ∀ᵐ y : ℝ ∂volume, y ∉ Ioo lo hi → φ (0, y) * (J' (0, y)).1 = 0 :=
      Eventually.of_forall fun y hy => by
        have hs : (0, y) ∉ tsupport φ := fun h => hy (hφs h).2
        rw [image_eq_zero_of_notMem_tsupport hs, zero_mul]
    rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hzero]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
    have hz : (0, y) ∈ Icc 0 R ×ˢ Icc lo hi := ⟨⟨le_rfl, hR.le⟩, ⟨hy.1.le, hy.2.le⟩⟩
    rw [hJeq _ hz]
  have h := halfPlane_green_of_weak_divergence_zero_on U J' hJ'
    (fun ψ hψ hψc hψs => by
      have hs : tsupport ψ ⊆ V := by rwa [← hUV]
      exact (hI ψ (hψs.trans inter_subset_right)).trans (hdiv ψ hψ hψc hs)) φ hφ hφc hφs
  rwa [hI φ hφs, hboundary] at h

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlane_green_of_weak_divergence_zero
#print axioms PLaplaceGenus.halfPlane_green_of_weak_divergence_zero_continuousOn
#print axioms PLaplaceGenus.halfPlane_normalComponent_eq_zero_of_vanishing_pairings
#print axioms PLaplaceGenus.halfPlane_green_of_weak_divergence_zero_on
#print axioms PLaplaceGenus.halfRectangle_green_of_weak_divergence_zero
