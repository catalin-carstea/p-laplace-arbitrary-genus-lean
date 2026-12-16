import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Calculus.RadialPrimitive
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Complex.Isometry
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open MeasureTheory Set Filter Topology Complex InnerProductSpace
open scoped Laplacian

namespace PLaplaceGenus
namespace PlanarPoissonGradient

/-- The point with polar coordinates `(s, θ)`. -/
noncomputable def pt (s θ : ℝ) : ℂ := (s : ℂ) * ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I)

lemma norm_pt (s θ : ℝ) : ‖pt s θ‖ = |s| := by
  have h : ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I) = Complex.exp (θ * I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [pt, h, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma re_pt (s θ : ℝ) : (pt s θ).re = s * Real.cos θ := by
  simp [pt, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma im_pt (s θ : ℝ) : (pt s θ).im = s * Real.sin θ := by
  simp [pt, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma continuous_pt : Continuous (fun p : ℝ × ℝ => pt p.1 p.2) := by
  unfold pt; fun_prop

/-- Polar coordinates for a continuous function vanishing outside the ball of radius `R`. -/
lemma integral_eq_polar {f : ℂ → ℝ} (hf : Continuous f) {R : ℝ} (hR : 0 < R)
    (hfR : ∀ z, R ≤ ‖z‖ → f z = 0) :
    ∫ z, f z = ∫ s in (0)..R, s * ∫ θ in (-Real.pi)..Real.pi, f (pt s θ) := by
  rw [← Complex.integral_comp_polarCoord_symm, polarCoord_target]
  have hsymm : ∀ p : ℝ × ℝ, Complex.polarCoord.symm p = pt p.1 p.2 := fun p => by
    rw [Complex.polarCoord_symm_apply]; rfl
  simp_rw [hsymm]
  have hint : IntegrableOn (fun p : ℝ × ℝ => p.1 • f (pt p.1 p.2))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
    have hc : Continuous (fun p : ℝ × ℝ => p.1 • f (pt p.1 p.2)) :=
      continuous_fst.smul (hf.comp continuous_pt)
    refine IntegrableOn.of_forall_sdiff_eq_zero
      (hc.continuousOn.integrableOn_compact (K := Icc 0 R ×ˢ Icc (-Real.pi) Real.pi)
        (isCompact_Icc.prod isCompact_Icc)) (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    rintro ⟨s, θ⟩ ⟨⟨hs, hθ⟩, hn⟩
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hs hθ hn
    have hRs : R < s := by
      rcases hn with (h | h) | (h | h)
      · exact absurd hs (not_lt.mpr h.le)
      · exact h
      · exact absurd hθ.1 (not_lt.mpr h.le)
      · exact absurd hθ.2 (not_lt.mpr h.le)
    have : f (pt s θ) = 0 := by
      exact hfR (pt s θ) (by rw [norm_pt, abs_of_pos (lt_trans hR hRs)]; exact hRs.le)
    simp [this]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, setIntegral_prod _ hint]
  rw [intervalIntegral.integral_of_le hR.le,
    ← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self]
  · refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp only [smul_eq_mul]
    rw [integral_const_mul, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo]
  · rintro s ⟨hs, hn⟩
    simp only [mem_Ioi, mem_Ioc, not_and, not_le] at hs hn
    have hRs := hn hs
    have h0 : ∀ θ, f (pt s θ) = 0 := fun θ =>
      hfR (pt s θ) (by rw [norm_pt, abs_of_pos hs]; exact hRs.le)
    simp [h0]

lemma fderiv_re_eq : fderiv ℝ (fun y : ℂ => y.re) = fun _ => reCLM := by
  funext z
  exact reCLM.fderiv

lemma laplacian_re (z : ℂ) : Δ (fun y : ℂ => y.re) z = 0 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, fderiv_re_eq]
  simp

lemma fderiv_radial (ρ : ℝ → ℝ) (hρ : Differentiable ℝ ρ) (z v : ℂ) :
    fderiv ℝ (fun y : ℂ => ρ (‖y‖ ^ 2)) z v = deriv ρ (‖z‖ ^ 2) * (2 * inner ℝ z v) := by
  have h := ((hρ (‖z‖ ^ 2)).hasDerivAt.comp_hasFDerivAt z
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt)
  rw [show (fun y : ℂ => ρ (‖y‖ ^ 2)) = ρ ∘ fun x => ‖x‖ ^ 2 from rfl, h.fderiv]
  simp [smul_eq_mul]
  left; ring

lemma laplacian_chi {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 2 ρ) (z : ℂ) :
    Δ (fun y : ℂ => ρ (‖y‖ ^ 2) * y.re) z =
      z.re * (4 * ‖z‖ ^ 2 * deriv (deriv ρ) (‖z‖ ^ 2) + 8 * deriv ρ (‖z‖ ^ 2)) := by
  have hf : ContDiffAt ℝ 2 (fun y : ℂ => ρ (‖y‖ ^ 2)) z :=
    (hρ.comp (contDiff_norm_sq ℝ)).contDiffAt
  have hg : ContDiffAt ℝ 2 (fun y : ℂ => y.re) z := reCLM.contDiff.contDiffAt
  rw [hf.laplacian_fun_mul_complex hg, laplacian_re, hρ.contDiffAt.laplacian_comp_norm_sq,
    fderiv_radial ρ (hρ.differentiable (by norm_num)), fderiv_radial ρ (hρ.differentiable (by norm_num)),
    fderiv_re_eq, Complex.finrank_real_complex]
  simp only [reCLM_apply, one_re, I_re, Complex.inner, mul_one, mul_zero]
  simp
  ring

/-- The first Fourier coefficient (in the direction `1`) of `u` on the circle of radius `s`. -/
noncomputable def Phi (u : ℂ → ℝ) (s : ℝ) : ℝ := ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * u (pt s θ)

/-- The normalized coefficient `Φ(s) / s`. -/
noncomputable def gfun (u : ℂ → ℝ) (s : ℝ) : ℝ := Phi u s / s

lemma continuous_Phi {u : ℂ → ℝ} (hu : Continuous u) : Continuous (Phi u) := by
  unfold Phi
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _
  exact (Real.continuous_cos.comp continuous_snd).mul (hu.comp continuous_pt)

lemma abs_Phi_le {u : ℂ → ℝ} {s M : ℝ} (h : ∀ θ, |u (pt s θ)| ≤ M) :
    |Phi u s| ≤ 2 * Real.pi * M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (h 0)
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ => Real.cos θ * u (pt s θ)) (a := -Real.pi) (b := Real.pi) (C := M)
    (fun θ _ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (Real.abs_cos_le_one θ) (h θ) (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul]))
  rw [Real.norm_eq_abs] at this
  unfold Phi
  refine this.trans (le_of_eq ?_)
  rw [abs_of_pos (by linarith [Real.pi_pos])]
  ring

/-- `ψ'` vanishes off `(0, R)`, so integrals against it reduce to `[0, R]`. -/
lemma integral_deriv_mul_eq {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hψs : tsupport ψ ⊆ Ioo 0 R)
    (h : ℝ → ℝ) : ∫ s, deriv ψ s * h s = ∫ s in (0)..R, deriv ψ s * h s := by
  rw [intervalIntegral.integral_of_le hR.le]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
  have : s ∉ tsupport (deriv ψ) := fun h' =>
    hs (Ioo_subset_Ioc_self (hψs (tsupport_deriv_subset h')))
  rw [image_eq_zero_of_notMem_tsupport this, zero_mul]

open scoped ContDiff Distributions in
/-- **The weak radial identity.** For a test function `ψ` on `(0, R)`, there is a radial
primitive `ρ` with `ψ s = s ^ 4 ρ' (s ^ 2)` such that
`2 ∫ ψ' g = ∫₀ᴿ s² ρ(s²) Φ_{Δu}(s) ds`. -/
lemma weak_identity {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo 0 R) :
    ∃ R', 0 < R' ∧ R' < R ∧ ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ t, R' ^ 2 ≤ t → ρ t = 0) ∧
      ((∀ s, 0 ≤ ψ s) → ∀ t, ρ t ≤ 0) ∧ (∀ s, 0 < s → ψ s = s ^ 4 * deriv ρ (s ^ 2)) ∧
      2 * ∫ s, deriv ψ s * gfun u s =
        ∫ s in (0)..R, s ^ 2 * ρ (s ^ 2) * Phi (Δ u) s := by
  obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, hρn, hψρ, -⟩ := TauCeti.exists_contDiff_eq_pow_mul_deriv 4 hR hψ hψs
  refine ⟨R', hR'0, hR'R, ρ, hρ, hρ0, hρn, hψρ, ?_⟩
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by simp)
  have hσd : Differentiable ℝ (deriv ρ) :=
    (contDiff_infty_iff_deriv.1 hρ).2.differentiable (by simp)
  set χf : ℂ → ℝ := fun y => ρ (‖y‖ ^ 2) * y.re with hχf
  have hχs : ContDiff ℝ ∞ χf := (hρ.comp (contDiff_norm_sq ℝ)).mul reCLM.contDiff
  have hχ0 : ∀ y : ℂ, R' ≤ ‖y‖ → χf y = 0 := fun y hy => by
    simp only [hχf, hρ0 _ (pow_le_pow_left₀ hR'0.le hy 2), zero_mul]
  have hχsupp : tsupport χf ⊆ Metric.closedBall (0 : ℂ) R' := by
    refine (closure_mono fun x hx => ?_).trans Metric.closure_ball_subset_closedBall
    rw [mem_ball_zero_iff]
    by_contra h
    exact hx (hχ0 x (not_lt.mp h))
  let χ : 𝓓((⊤ : TopologicalSpace.Opens ℂ), ℝ) := ⟨χf, hχs,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχsupp,
    by simp⟩
  have hu' : ContDiffOn ℝ 2 u ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ) := hu.contDiffOn
  have hG := hu'.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) χ
  change ∫ x, Δ χf x • u x = ∫ x, χf x • Δ u x at hG
  simp only [smul_eq_mul] at hG
  have hΔχ0 : ∀ y : ℂ, R ≤ ‖y‖ → Δ χf y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h =>
      (not_le.mpr (hR'R.trans_le hy)) (by simpa using hχsupp (TauCeti.tsupport_laplacian_subset _ h))
  rw [integral_eq_polar (f := fun z => Δ χf z * u z) ((hχs.of_le (by simp)).continuous_laplacian.mul hu.continuous) hR
      (fun y hy => by rw [hΔχ0 y hy, zero_mul]),
    integral_eq_polar (f := fun z => χf z * Δ u z) (hχs.continuous.mul hu.continuous_laplacian) hR
      (fun y hy => by rw [hχ0 y (hR'R.le.trans hy), zero_mul])] at hG
  have hpt : ∀ s θ, ‖pt s θ‖ ^ 2 = s ^ 2 := fun s θ => by rw [norm_pt, sq_abs]
  rw [integral_deriv_mul_eq hR hψs, ← intervalIntegral.integral_const_mul]
  refine Eq.trans ?_ (hG.trans ?_)
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hR.le] at hs
    simp only [hχf, laplacian_chi hρ2, hpt, re_pt]
    rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0; simp [gfun]
    have e1 : ∫ θ in (-Real.pi)..Real.pi, s * Real.cos θ *
          (4 * s ^ 2 * deriv (deriv ρ) (s ^ 2) + 8 * deriv ρ (s ^ 2)) * u (pt s θ) =
        (s * (4 * s ^ 2 * deriv (deriv ρ) (s ^ 2) + 8 * deriv ρ (s ^ 2))) * Phi u s := by
      rw [Phi, ← intervalIntegral.integral_const_mul]
      congr 1; funext θ; ring
    have hw := TauCeti.pow_mul_add_eq_two_mul_deriv (n := 4) (by norm_num) (hσd (s ^ 2)) hψρ hpos
    rw [e1, gfun]
    field_simp
    rw [← hw]
    push_cast
    ring
  · refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hχf, hpt, re_pt]
    have e2 : ∫ θ in (-Real.pi)..Real.pi, ρ (s ^ 2) * (s * Real.cos θ) * Δ u (pt s θ) =
        (s * ρ (s ^ 2)) * Phi (Δ u) s := by
      rw [Phi, ← intervalIntegral.integral_const_mul]
      congr 1; funext θ; ring
    rw [e2]
    ring

open scoped ContDiff in
/-- The radial primitive integrates to `-(2/3) ∫ ψ`. -/
lemma integral_sq_mul_rho {R R' : ℝ} (hR'R : R' < R) {ψ ρ : ℝ → ℝ}
    (hψs : tsupport ψ ⊆ Ioo 0 R) (hρ : ContDiff ℝ ∞ ρ)
    (hρ0 : ∀ t, R' ^ 2 ≤ t → ρ t = 0) (hR'0 : 0 < R')
    (hψρ : ∀ s, 0 < s → ψ s = s ^ 4 * deriv ρ (s ^ 2)) :
    ∫ s in (0)..R, s ^ 2 * ρ (s ^ 2) = -(2 / 3) * ∫ s in (0)..R, ψ s := by
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by simp)
  have hρc : Continuous (deriv ρ) := hρ.continuous_deriv (by simp)
  have hQ : ∀ x, HasDerivAt (fun s : ℝ => s ^ 3 / 3 * ρ (s ^ 2))
      (x ^ 2 * ρ (x ^ 2) + 2 / 3 * (x ^ 4 * deriv ρ (x ^ 2))) x := fun x => by
    have h1 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x).div_const 3
    have h2 : HasDerivAt (fun s : ℝ => ρ (s ^ 2)) (deriv ρ (x ^ 2) * (2 * x)) x := by
      have := (hρd (x ^ 2)).hasDerivAt.comp x (hasDerivAt_pow 2 x)
      convert this using 1
      · rfl
      · simp
    convert h1.fun_mul h2 using 1
    ring
  have hc1 : Continuous fun x : ℝ => x ^ 2 * ρ (x ^ 2) := by
    have := hρ.continuous; fun_prop
  have hc2 : Continuous fun x : ℝ => x ^ 4 * deriv ρ (x ^ 2) := by fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hQ x)
    ((hc1.add (continuous_const.mul hc2)).intervalIntegrable 0 R)
  rw [intervalIntegral.integral_add (f := fun x => x ^ 2 * ρ (x ^ 2))
    (g := fun x => 2 / 3 * (x ^ 4 * deriv ρ (x ^ 2))) (hc1.intervalIntegrable _ _)
    ((continuous_const.mul hc2).intervalIntegrable _ _), intervalIntegral.integral_const_mul] at hftc
  have hRρ : ρ (R ^ 2) = 0 := hρ0 _ (pow_le_pow_left₀ hR'0.le hR'R.le 2)
  have hψ4 : ∫ s in (0)..R, s ^ 4 * deriv ρ (s ^ 2) = ∫ s in (0)..R, ψ s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (hR'0.trans hR'R).le] at hs
    rcases hs.1.eq_or_lt with h0 | hpos
    · subst h0
      have : (0 : ℝ) ∉ tsupport ψ := fun h => (lt_irrefl _ (hψs h).1)
      simp [image_eq_zero_of_notMem_tsupport this]
    · exact (hψρ s hpos).symm
  rw [hψ4, hRρ] at hftc
  simp at hftc
  linarith

open scoped ContDiff in
/-- **The weak bound.** For a nonnegative test function `ψ` on `(0, R)`,
`|∫ ψ' g| ≤ (2π/3) B ∫₀ᴿ ψ`. -/
lemma weak_bound {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo 0 R) (hψn : ∀ s, 0 ≤ ψ s) {B : ℝ}
    (hB : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |Δ u z| ≤ B) :
    |∫ s, deriv ψ s * gfun u s| ≤ 2 * Real.pi / 3 * B * ∫ s in (0)..R, ψ s := by
  obtain ⟨R', hR'0, hR'R, ρ, hρ, hρ0, hρn, hψρ, hid⟩ := weak_identity hu hR hψ hψs
  have hρn' := hρn hψn
  have hΦ : ∀ s ∈ Ioc 0 R, |Phi (Δ u) s| ≤ 2 * Real.pi * B := fun s hs =>
    abs_Phi_le fun θ => hB _ (by
      rw [mem_closedBall_zero_iff, norm_pt, abs_of_pos hs.1]; exact hs.2)
  have hcΔ : Continuous (Phi (Δ u)) := continuous_Phi hu.continuous_laplacian
  have hc1 : Continuous fun x : ℝ => x ^ 2 * ρ (x ^ 2) := by
    have := hρ.continuous; fun_prop
  have h2 : |∫ s in (0)..R, s ^ 2 * ρ (s ^ 2) * Phi (Δ u) s| ≤
      ∫ s in (0)..R, (2 * Real.pi * B) * -(s ^ 2 * ρ (s ^ 2)) := by
    have := intervalIntegral.norm_integral_le_of_norm_le hR.le (μ := volume)
      (f := fun s => s ^ 2 * ρ (s ^ 2) * Phi (Δ u) s)
      (g := fun s => (2 * Real.pi * B) * -(s ^ 2 * ρ (s ^ 2)))
      (ae_of_all _ fun s hs => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
          (sq_nonneg s) (hρn' _)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hΦ s hs)
          (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (hρn' _))))
      ((continuous_const.mul hc1.neg).intervalIntegrable _ _)
    simpa [Real.norm_eq_abs] using this
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    integral_sq_mul_rho hR'R hψs hρ hρ0 hR'0 hψρ, ← hid, abs_mul] at h2
  rw [abs_two] at h2
  nlinarith [Real.pi_pos]

open scoped ContDiff in
lemma integral_deriv_mul_id {ψ : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ Ioo 0 R) :
    ∫ s, deriv ψ s * s = -∫ s in (0)..R, ψ s := by
  rw [integral_deriv_mul_eq hR hψs]
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hψc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hF : ∀ x, HasDerivAt (fun s : ℝ => s * ψ s) (ψ x + deriv ψ x * x) x := fun x => by
    convert (hasDerivAt_id' x).fun_mul (hψd x).hasDerivAt using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    ((hψ.continuous.add (hψc.mul continuous_id)).intervalIntegrable 0 R)
  rw [intervalIntegral.integral_add (f := ψ) (g := fun x => deriv ψ x * x)
    (hψ.continuous.intervalIntegrable _ _) ((hψc.mul continuous_id).intervalIntegrable _ _)] at hftc
  have hRψ : ψ R = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hψs h).2
  rw [hRψ] at hftc
  simp at hftc
  linarith

lemma continuousOn_gfun {u : ℂ → ℝ} (hu : Continuous u) : ContinuousOn (gfun u) (Ioi 0) :=
  (continuous_Phi hu).continuousOn.div continuousOn_id fun _ hx => ne_of_gt hx

open scoped ContDiff in
lemma integrable_deriv_mul_gfun {u : ℂ → ℝ} (hu : Continuous u) {ψ : ℝ → ℝ} {R : ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Ioo 0 R) :
    Integrable (fun s => deriv ψ s * gfun u s) := by
  have hψc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hsub : tsupport (deriv ψ) ⊆ Ioo 0 R := (tsupport_deriv_subset).trans hψs
  have hcont : Continuous (fun s => deriv ψ s * gfun u s) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    by_cases hs : s ∈ tsupport (deriv ψ)
    · exact hψc.continuousAt.mul ((continuousOn_gfun hu).continuousAt
        (Ioi_mem_nhds (hsub hs).1))
    · have hev := notMem_tsupport_iff_eventuallyEq.mp hs
      have : (fun s => deriv ψ s * gfun u s) =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [hev] with x hx
        simp [hx]
      exact continuousAt_const.congr this.symm
  have hcs : HasCompactSupport (deriv ψ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsub.trans Ioo_subset_Icc_self)
  exact hcont.integrable_of_hasCompactSupport hcs.mul_right

open scoped ContDiff in
lemma integrable_deriv_mul_id {ψ : ℝ → ℝ} {R : ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ Ioo 0 R) : Integrable (fun s => deriv ψ s * s) := by
  have hψc : Continuous (deriv ψ) := hψ.continuous_deriv (by simp)
  have hsub : tsupport (deriv ψ) ⊆ Ioo 0 R := (tsupport_deriv_subset).trans hψs
  have hcs : HasCompactSupport (deriv ψ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hsub.trans Ioo_subset_Icc_self)
  exact (hψc.mul continuous_id).integrable_of_hasCompactSupport hcs.mul_right

open scoped ContDiff in
/-- **Lipschitz bound for `g`.** On `(0, R)`, `|g t - g s| ≤ (2π/3) B (t - s)`. -/
lemma gfun_lip {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) {R : ℝ} (hR : 0 < R) {B : ℝ}
    (hB : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |Δ u z| ≤ B) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : t < R) :
    |gfun u t - gfun u s| ≤ 2 * Real.pi / 3 * B * (t - s) := by
  set K := 2 * Real.pi / 3 * B with hK
  have hgc : ContinuousOn (gfun u) (Ioo 0 R) := (continuousOn_gfun hu.continuous).mono
    Ioo_subset_Ioi_self
  have hsplit : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ioo 0 R → ∀ c : ℝ,
      ∫ x, deriv ψ x * (c * gfun u x + K * x) =
        c * (∫ x, deriv ψ x * gfun u x) + K * ∫ x, deriv ψ x * x := fun ψ hψ hψs c => by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((integrable_deriv_mul_gfun hu.continuous hψ hψs).const_mul c)
        ((integrable_deriv_mul_id hψ hψs).const_mul K)]
    congr 1; funext x; ring
  have hm : ∀ c : ℝ, (c = 1 ∨ c = -1) → MonotoneOn (fun x => c * gfun u x + K * x) (Ioo 0 R) := by
    intro c hc
    refine ((continuousOn_const.mul hgc).add
      (continuousOn_const.mul continuousOn_id)).monotoneOn_of_integral_deriv_mul_nonpos
      fun ψ hψ hψs hψn => ?_
    show ∫ x, deriv ψ x * (c * gfun u x + K * x) ≤ 0
    have hb := weak_bound hu hR hψ hψs hψn hB
    have hi := integral_deriv_mul_id hR hψ hψs
    rw [hsplit ψ hψ hψs c, hi]
    have h1 := (abs_le.mp hb).1
    have h2 := (abs_le.mp hb).2
    rw [← hK] at h1 h2
    rcases hc with rfl | rfl <;> simp only [one_mul, neg_one_mul, mul_neg] <;> linarith
  have hsI : s ∈ Ioo 0 R := ⟨hs, hst.trans_lt ht⟩
  have htI : t ∈ Ioo 0 R := ⟨hs.trans_le hst, ht⟩
  have e1 := hm 1 (Or.inl rfl) hsI htI hst
  have e2 := hm (-1) (Or.inr rfl) hsI htI hst
  simp only at e1 e2
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_gfun_le {u : ℂ → ℝ} {R A t : ℝ} (hA : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |u z| ≤ A)
    (ht : 0 < t) (htR : t ≤ R) : |gfun u t| ≤ 2 * Real.pi * A / t := by
  have h := abs_Phi_le (u := u) (s := t) (M := A) fun θ => hA _ (by
    rw [mem_closedBall_zero_iff, norm_pt, abs_of_pos ht]; exact htR)
  rw [gfun, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right h ht.le

lemma pt_eq_smul (s θ : ℝ) :
    pt s θ = (s * Real.cos θ) • (1 : ℂ) + (s * Real.sin θ) • I := by
  apply Complex.ext <;> simp [re_pt, im_pt, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

lemma integral_cos_mul_sin :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ = 0 := by
  have hd : ∀ x, HasDerivAt (fun x => Real.sin x ^ 2 / 2) (Real.cos x * Real.sin x) x := by
    intro x
    convert ((Real.hasDerivAt_sin x).pow 2).div_const 2 using 1
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous fun x => Real.cos x * Real.sin x).intervalIntegrable _ _)]
  simp

/-- **The limit at the origin.** `g(s) → π ∂ₓu(0)` as `s → 0⁺`, quantitatively. -/
lemma gfun_near_zero {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s, 0 < s → s < δ →
      |gfun u s - Real.pi * fderiv ℝ u 0 1| ≤ 2 * Real.pi * ε := by
  set L := fderiv ℝ u 0 with hLdef
  have hL : HasFDerivAt u L 0 := (hu.differentiable (by norm_num) 0).hasFDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hL.isLittleO.def hε)
  refine ⟨δ, hδ, fun s hs hsδ => ?_⟩
  have hcu : Continuous fun θ => u (pt s θ) :=
    hu.continuous.comp (by unfold pt; fun_prop)
  have hrem : ∀ θ, |u (pt s θ) - u 0 - L (pt s θ)| ≤ ε * s := fun θ => by
    have h := hball (y := pt s θ) (by rw [dist_zero_right, norm_pt, abs_of_pos hs]; exact hsδ)
    simpa [norm_pt, abs_of_pos hs] using h
  have hLpt : ∀ θ, L (pt s θ) = s * L 1 * Real.cos θ + s * L I * Real.sin θ := fun θ => by
    rw [pt_eq_smul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hexp : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * (u (pt s θ) - u 0 - L (pt s θ)) =
      Phi u s - s * Real.pi * L 1 := by
    have hfun : (fun θ => Real.cos θ * (u (pt s θ) - u 0 - L (pt s θ))) =
        fun θ => Real.cos θ * u (pt s θ) - (u 0 * Real.cos θ + (s * L 1) * Real.cos θ ^ 2 +
          (s * L I) * (Real.cos θ * Real.sin θ)) := by
      funext θ; rw [hLpt]; ring
    have i1 : IntervalIntegrable (fun θ => Real.cos θ * u (pt s θ)) volume (-Real.pi) Real.pi :=
      (Real.continuous_cos.mul hcu).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_sub i1 (by
        apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, _root_.integral_cos, _root_.integral_cos_sq, integral_cos_mul_sin]
    simp [Phi]
    ring
  have hbnd : |Phi u s - s * Real.pi * L 1| ≤ ε * s * (2 * Real.pi) := by
    rw [← hexp]
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun θ => Real.cos θ * (u (pt s θ) - u 0 - L (pt s θ))) (a := -Real.pi)
      (b := Real.pi) (C := ε * s) (fun θ _ => by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (Real.abs_cos_le_one θ) (hrem θ) (abs_nonneg _) zero_le_one).trans
          (by rw [one_mul]))
    rw [Real.norm_eq_abs] at this
    refine this.trans (le_of_eq ?_)
    rw [abs_of_pos (by linarith [Real.pi_pos])]
    ring
  have : gfun u s - Real.pi * L 1 = (Phi u s - s * Real.pi * L 1) / s := by
    rw [gfun]; field_simp
  rw [this, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  linarith

/-- **Core estimate**, real-valued, centre `0`, direction `1`. -/
theorem abs_fderiv_apply_one_le {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) {R A B : ℝ} (hR : 0 < R)
    (hA : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |u z| ≤ A)
    (hB : ∀ z ∈ Metric.closedBall (0 : ℂ) R, |Δ u z| ≤ B) :
    |fderiv ℝ u 0 1| ≤ 2 * A / R + 2 / 3 * B * R := by
  set L1 := fderiv ℝ u 0 1 with hL1
  set K := 2 * Real.pi / 3 * B with hK
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 (Metric.mem_closedBall_self hR.le))
  have hK0 : 0 ≤ K := by positivity
  have key : ∀ t, 0 < t → t < R → Real.pi * |L1| ≤ 2 * Real.pi * A / t + K * t := by
    intro t ht htR
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨δ, hδ, hnear⟩ := gfun_near_zero hu (ε := η / (2 * Real.pi)) (by positivity)
    set s := min δ t / 2 with hs_def
    have hs0 : 0 < s := by positivity
    have hsδ : s < δ := by
      have := min_le_left δ t; rw [hs_def]; linarith
    have hst : s ≤ t := by
      have := min_le_right δ t; rw [hs_def]; linarith
    have h1 := hnear s hs0 hsδ
    rw [show 2 * Real.pi * (η / (2 * Real.pi)) = η by field_simp] at h1
    have h2 := gfun_lip hu hR hB hs0 hst htR
    rw [← hK] at h2
    have h3 := abs_gfun_le hA ht htR.le
    have hKs : 0 ≤ K * s := mul_nonneg hK0 hs0.le
    have : |Real.pi * L1| ≤ 2 * Real.pi * A / t + K * t + η := by
      rw [abs_le] at h1 h2 h3 ⊢
      constructor <;> nlinarith
    rwa [abs_mul, abs_of_pos Real.pi_pos] at this
  have hlim : Real.pi * |L1| ≤ 2 * Real.pi * A / R + K * R := by
    have ht : Tendsto (fun t => 2 * Real.pi * A / t + K * t) (𝓝[<] R)
        (𝓝 (2 * Real.pi * A / R + K * R)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (tendsto_const_nhds.div tendsto_id hR.ne').add (tendsto_const_nhds.mul tendsto_id)
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hR] with t htI
    exact key t htI.1 htI.2
  have : 2 * Real.pi * A / R + K * R = Real.pi * (2 * A / R + 2 / 3 * B * R) := by
    rw [hK]; field_simp
  rw [this] at hlim
  exact le_of_mul_le_mul_left hlim Real.pi_pos

end PlanarPoissonGradient

open PlanarPoissonGradient

/-- **Scale-invariant interior gradient estimate for the planar Poisson equation** (sharp-constant
form). If `w : ℂ → F` is `C²`, `‖w‖ ≤ A` and `‖Δ w‖ ≤ B` on `closedBall z₀ R`, then
`‖Dw(z₀)‖ ≤ 2 A / R + (2/3) B R`. -/
theorem norm_fderiv_le_of_laplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℂ → F} (hw : ContDiff ℝ 2 w) {z₀ : ℂ} {R A B : ℝ} (hR : 0 < R)
    (hA : ∀ z ∈ Metric.closedBall z₀ R, ‖w z‖ ≤ A)
    (hB : ∀ z ∈ Metric.closedBall z₀ R, ‖Δ w z‖ ≤ B) :
    ‖fderiv ℝ w z₀‖ ≤ 2 * A / R + 2 / 3 * B * R := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA z₀ (Metric.mem_closedBall_self hR.le))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ (Metric.mem_closedBall_self hR.le))
  set L := fderiv ℝ w z₀ with hLdef
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  set a : Circle := Circle.exp (Complex.arg v) with ha
  have hva : v = (‖v‖ : ℝ) • (a : ℂ) := by
    rw [ha, Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  obtain ⟨ℓ, hℓ1, hℓ⟩ := exists_dual_vector'' ℝ (L a)
  set ρa : ℂ ≃ₗᵢ[ℝ] ℂ := rotation a with hρa
  set f1 : ℂ → F := fun y => w (y + z₀) with hf1
  set u : ℂ → ℝ := fun z => ℓ (w (ρa z + z₀)) with hu_def
  have hf1c : ContDiff ℝ 2 f1 := hw.comp (contDiff_id.add contDiff_const)
  have hf2c : ContDiff ℝ 2 (f1 ∘ ρa) := hf1c.comp ρa.contDiff
  have huc : ContDiff ℝ 2 u := ℓ.contDiff.comp hf2c
  have hΔu : ∀ z, Δ u z = ℓ (Δ w (ρa z + z₀)) := fun z => by
    have h1 : u = ℓ ∘ (f1 ∘ ρa) := rfl
    rw [h1, hf2c.contDiffAt.laplacian_CLM_comp_left, Function.comp_apply,
      TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply, hf1,
      TauCeti.laplacian_comp_add_right]
  have hmem : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ρa z + z₀ ∈ Metric.closedBall z₀ R :=
    fun z hz => by
      rw [mem_closedBall_iff_norm, add_sub_cancel_right, LinearIsometryEquiv.norm_map]
      simpa using hz
  have hℓle : ∀ x : F, |ℓ x| ≤ ‖x‖ := fun x => by
    have := ℓ.le_opNorm x
    rw [Real.norm_eq_abs] at this
    exact this.trans (mul_le_of_le_one_left (norm_nonneg _) hℓ1)
  have hcore := abs_fderiv_apply_one_le huc hR
    (fun z hz => (hℓle _).trans (hA _ (hmem z hz)))
    (fun z hz => by rw [hΔu]; exact (hℓle _).trans (hB _ (hmem z hz)))
  have hderiv : fderiv ℝ u 0 1 = ℓ (L a) := by
    have hin : HasFDerivAt (fun z => ρa z + z₀)
        (ρa.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) 0 :=
      (ρa.toContinuousLinearEquiv.hasFDerivAt).add_const z₀
    have hw0 : HasFDerivAt w L (ρa 0 + z₀) := by
      rw [map_zero, zero_add]
      exact (hw.differentiable (by norm_num) z₀).hasFDerivAt
    have := ℓ.hasFDerivAt.comp (0 : ℂ) (hw0.comp (0 : ℂ) hin)
    rw [show u = ℓ ∘ (w ∘ fun z => ρa z + z₀) from rfl, this.fderiv]
    simp [hρa, rotation_apply]
  rw [hderiv, hℓ] at hcore
  simp only [RCLike.ofReal_real_eq_id, id, abs_norm] at hcore
  calc ‖L v‖ = ‖v‖ * ‖L a‖ := by
        conv_lhs => rw [hva]
        rw [map_smul, norm_smul, norm_norm]
    _ ≤ ‖v‖ * (2 * A / R + 2 / 3 * B * R) := mul_le_mul_of_nonneg_left hcore (norm_nonneg _)
    _ = (2 * A / R + 2 / 3 * B * R) * ‖v‖ := mul_comm _ _

/-- **Local version.** It suffices that `w` be `C²` on a ball `ball z₀ R'` with `R < R'`. -/
theorem norm_fderiv_le_of_laplacian_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : ℂ → F} {z₀ : ℂ} {R R' A B : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hw : ContDiffOn ℝ 2 w (Metric.ball z₀ R'))
    (hA : ∀ z ∈ Metric.closedBall z₀ R, ‖w z‖ ≤ A)
    (hB : ∀ z ∈ Metric.closedBall z₀ R, ‖Δ w z‖ ≤ B) :
    ‖fderiv ℝ w z₀‖ ≤ 2 * A / R + 2 / 3 * B * R := by
  let φ : ContDiffBump z₀ := ⟨R + (R' - R) / 3, R + 2 * (R' - R) / 3, by linarith, by linarith⟩
  have hφ1 : ∀ z ∈ Metric.ball z₀ (R + (R' - R) / 3), φ z = 1 := fun z hz =>
    φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
  set w' : ℂ → F := fun z => φ z • w z with hw'
  have hw'c : ContDiff ℝ 2 w' := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hz : z ∈ Metric.ball z₀ R'
    · exact (φ.contDiff.contDiffAt).smul (hw.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    · have hnt : z ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro h
        apply hz
        exact Metric.closedBall_subset_ball (by show R + 2 * (R' - R) / 3 < R'; linarith) h
      have hev := notMem_tsupport_iff_eventuallyEq.mp hnt
      refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with x hx
      simp [hw', hx]
  have heq : ∀ z ∈ Metric.closedBall z₀ R, w' =ᶠ[𝓝 z] w := fun z hz => by
    have : Metric.ball z₀ (R + (R' - R) / 3) ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz)
        (by linarith)))
    filter_upwards [this] with x hx
    simp [hw', hφ1 x hx]
  have hmain := norm_fderiv_le_of_laplacian hw'c hR (z₀ := z₀) (A := A) (B := B)
    (fun z hz => by rw [(heq z hz).eq_of_nhds]; exact hA z hz)
    (fun z hz => by
      rw [(InnerProductSpace.laplacian_congr_nhds (heq z hz)).eq_of_nhds]; exact hB z hz)
  rwa [(heq z₀ (Metric.mem_closedBall_self hR.le)).fderiv_eq] at hmain

/-- **The estimate with constant `c = 2`:** `‖Dw(z₀)‖ ≤ 2 (A / R + R B)`. -/
theorem norm_fderiv_le_two_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : ℂ → F} {z₀ : ℂ} {R R' A B : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hw : ContDiffOn ℝ 2 w (Metric.ball z₀ R'))
    (hA : ∀ z ∈ Metric.closedBall z₀ R, ‖w z‖ ≤ A)
    (hB : ∀ z ∈ Metric.closedBall z₀ R, ‖Δ w z‖ ≤ B) :
    ‖fderiv ℝ w z₀‖ ≤ 2 * (A / R + R * B) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ (Metric.mem_closedBall_self hR.le))
  refine (norm_fderiv_le_of_laplacian_of_contDiffOn hR hRR' hw hA hB).trans ?_
  have : 2 / 3 * B * R ≤ 2 * (R * B) := by nlinarith
  linarith [show 2 * A / R = 2 * (A / R) by ring]

/-- **Existence of an absolute constant** (namely `c = 2`) for globally `C²` functions. -/
theorem exists_const_norm_fderiv_le :
    ∃ c : ℝ, 0 < c ∧ ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (w : ℂ → F)
      (z₀ : ℂ) (R A B : ℝ), ContDiff ℝ 2 w → 0 < R →
      (∀ z ∈ Metric.closedBall z₀ R, ‖w z‖ ≤ A) →
      (∀ z ∈ Metric.closedBall z₀ R, ‖Δ w z‖ ≤ B) →
      ‖fderiv ℝ w z₀‖ ≤ c * (A / R + R * B) :=
  ⟨2, two_pos, fun _ _ R _ _ hw hR hA hB =>
    norm_fderiv_le_two_mul hR (lt_add_one R) hw.contDiffOn hA hB⟩

/-- **Harmonic case:** if `Δ w = 0` on `closedBall z₀ R` and `‖w‖ ≤ A` there, then
`‖Dw(z₀)‖ ≤ 2 A / R`. -/
theorem norm_fderiv_le_of_laplacian_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {w : ℂ → F} {z₀ : ℂ} {R R' A : ℝ} (hR : 0 < R) (hRR' : R < R')
    (hw : ContDiffOn ℝ 2 w (Metric.ball z₀ R'))
    (hA : ∀ z ∈ Metric.closedBall z₀ R, ‖w z‖ ≤ A)
    (hΔ : ∀ z ∈ Metric.closedBall z₀ R, Δ w z = 0) :
    ‖fderiv ℝ w z₀‖ ≤ 2 * A / R := by
  have := norm_fderiv_le_of_laplacian_of_contDiffOn (B := 0) hR hRR' hw hA
    (fun z hz => by rw [hΔ z hz, norm_zero])
  simpa using this

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_fderiv_le_of_laplacian
#print axioms PLaplaceGenus.norm_fderiv_le_of_laplacian_of_contDiffOn
#print axioms PLaplaceGenus.norm_fderiv_le_two_mul
#print axioms PLaplaceGenus.exists_const_norm_fderiv_le
#print axioms PLaplaceGenus.norm_fderiv_le_of_laplacian_eq_zero
#print axioms PLaplaceGenus.PlanarPoissonGradient.abs_fderiv_apply_one_le
