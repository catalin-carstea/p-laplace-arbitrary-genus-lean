import ExponentialSolutionsEquation
import PlanarPoissonGradient
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lemma "Existence and differentiated leading term", part 3: the derivative estimate

With the fixed points `r k` of part 1 and the global representatives
`σ_k = expRem hX Φ RS RT Qc a k (r k)` of part 2, and assuming the `C²` regularity of `σ_k` over
`interior X` for large `|k|` (`hreg`), we prove, in every chart `j` and on every compact `K` of
coordinates over `interior X`,

  `|k|⁻¹ ‖dσ_k‖_{C(K)} → 0` as `k → ∞` in `cobounded ℂ` (`eventually_norm_fderiv_expRem_le`).

Proof (as in the paper): at `z₀ ∈ K` put `t = |k|` and
`w = e^{-kΦ(z₀)} (u_k - e^{kΦ} a) = e^{k(Φ - Φ(z₀))} σ_k`. On `closedBall z₀ (1/t)` the
exponential ratio is at most `e^L` (`L` a bound for `Φ'` near `K`), so `‖w‖ ≤ e^L ‖r_k‖`, and
`Δ w = 4 ∂∂̄ w = 4 e^{k(Φ - Φ(z₀))} Qc (a + σ_k) = O(1)` (part 2). The scaled Poisson gradient
estimate (`norm_fderiv_le_of_laplacian_of_contDiffOn`, radius `1/t`) and
`dσ_k(z₀) = dw(z₀) - σ_k(z₀) k Φ'(z₀)` give the claim.

* `four_dz_dzbar_eq_laplacian` : `4 ∂ ∂̄ G = Δ G` for `G` of class `C²`.
-/

open Set Filter Function Complex Metric Bornology TauCeti
open scoped Manifold ContDiff Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

theorem dz_eq_half_fderiv' (G : ℂ → ℂ) (w : ℂ) :
    dz G w = (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 - I * fderiv ℝ G w I) := by
  simp [dz, wirtingerDeriv_apply]

theorem dzbar_eq_half_fderiv' (G : ℂ → ℂ) (w : ℂ) :
    dzbar G w = (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 + I * fderiv ℝ G w I) := by
  simp [dzbar, conjWirtingerDeriv_apply]

/-- **`Δ = 4 ∂ ∂̄`**: for `G` of class `C²` at `z`, `4 ∂(∂̄G) = ΔG`. -/
theorem four_dz_dzbar_eq_laplacian {G : ℂ → ℂ} {z : ℂ} (hG : ContDiffAt ℝ 2 G z) :
    4 * dz (dzbar G) z = Δ G z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : ∀ u : ℂ, HasFDerivAt (fun w => fderiv ℝ G w u)
      ((fderiv ℝ (fderiv ℝ G) z).flip u) z := fun u => by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have hdG : dzbar G = fun w => (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 + I * fderiv ℝ G w I) := by
    funext w; exact dzbar_eq_half_fderiv' G w
  have hH : HasFDerivAt (fun w => (2 : ℂ)⁻¹ * (fderiv ℝ G w 1 + I * fderiv ℝ G w I))
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ G) z).flip 1 + I • (fderiv ℝ (fderiv ℝ G) z).flip I)) z :=
    (((hA 1).add ((hA I).const_mul I)).const_mul (2 : ℂ)⁻¹)
  have hsym := hG.isSymmSndFDerivAt (by simp) 1 I
  rw [hdG, dz_eq_half_fderiv', hH.fderiv,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply,
    ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hsym]
  ring_nf
  rw [Complex.I_sq]
  ring

namespace HolChartFamily

namespace ParametrixData

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} {F : HolChartFamily Y ι}
  [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {X : Set Y} {D D' : F.ParametrixData X}

/-- Norm of the real derivative of a complex differentiable function. -/
theorem norm_fderiv_le_of_hasDerivAt {G : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt G d z) :
    ‖fderiv ℝ G z‖ ≤ ‖d‖ := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp [mul_comm]

/-- **Lemma "Existence and differentiated leading term", part 3 (differentiated leading term).**
Under the `C²` regularity of the global representatives `σ_k` over `interior X` (for large `|k|`),
in every chart `j` and on every compact set `K` of coordinates over `interior X`,
`‖dσ_k‖ ≤ ε |k|` on `K` for all large `|k|`, i.e. `|k|⁻¹ ‖dr_k‖_{C(K)} → 0`, uniformly in the
direction of `k`. -/
theorem eventually_norm_fderiv_expRem_le (hX : IsCompact X) (hF : F.covers X) {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) {Qc a : ι → ℂ → ℂ} (hQf : Qc ∈ F.formSpace 1 1)
    (hQ : ∀ i, ContDiffOn ℝ ∞ (Qc i) (F.chart i).target) (haf : a ∈ F.formSpace 0 0)
    (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target) {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ,
      r k = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r k))
    (hr0 : Tendsto (fun k => ‖r k‖) (cobounded ℂ) (𝓝 0))
    (hreg : ∀ᶠ k in cobounded ℂ, ∀ i,
      ContDiffOn ℝ 2 (expRem hX Φ RS RT Qc a k (r k) i) (F.interiorSlice X i))
    (j : ι) {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ F.interiorSlice X j) :
    ∀ ε > 0, ∀ᶠ k in cobounded ℂ, ∀ z ∈ K,
      ‖fderiv ℝ (expRem hX Φ RS RT Qc a k (r k) j) z‖ ≤ ε * ‖k‖ := by
  intro ε hε
  set U := F.interiorSlice X j with hUdef
  have hUo : IsOpen U := F.isOpen_interiorSlice X j
  have hUt : U ⊆ (F.chart j).target := inter_subset_left
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hUo hKU
  set K' := cthickening δ K with hK'def
  have hK'c : IsCompact K' := hK.cthickening
  have hK't : K' ⊆ (F.chart j).target := hδU.trans hUt
  have hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target := fun i => (hQ i).continuousOn
  have hac : ∀ i, ContinuousOn (a i) (F.chart i).target := fun i => (ha i).continuousOn
  -- bounds on `K'`
  have hdΦ : ContinuousOn (deriv (F.phaseChart Φ j)) (F.chart j).target :=
    ((hΦ.holo j).deriv (F.chart j).open_target).continuousOn
  obtain ⟨L0, hL0⟩ := hK'c.exists_bound_of_continuousOn (hdΦ.mono hK't)
  obtain ⟨CQ0, hCQ0⟩ := hK'c.exists_bound_of_continuousOn ((hQc j).mono hK't)
  obtain ⟨Ca0, hCa0⟩ := hK'c.exists_bound_of_continuousOn ((hac j).mono hK't)
  set L := max L0 0
  set CQ := max CQ0 0
  set Ca := max Ca0 0
  have hL : ∀ z ∈ K', ‖deriv (F.phaseChart Φ j) z‖ ≤ L := fun z hz =>
    (hL0 z hz).trans (le_max_left _ _)
  have hCQ : ∀ z ∈ K', ‖Qc j z‖ ≤ CQ := fun z hz => (hCQ0 z hz).trans (le_max_left _ _)
  have hCa : ∀ z ∈ K', ‖a j z‖ ≤ Ca := fun z hz => (hCa0 z hz).trans (le_max_left _ _)
  have hL0' : 0 ≤ L := le_max_right _ _
  have hCQ0' : 0 ≤ CQ := le_max_right _ _
  have hCa0' : 0 ≤ Ca := le_max_right _ _
  set eL := Real.exp L
  have heL : 0 < eL := Real.exp_pos L
  set B' : ℝ := 2 / 3 * (4 * (eL * (CQ * (Ca + 1))))
  have hB' : 0 ≤ B' := by positivity
  set η : ℝ := ε / (2 * (2 * eL + L) + 1)
  have hη : 0 < η := by positivity
  set T : ℝ := max (max (2 / δ) 1) (2 * B' / ε + 1)
  have hT := (tendsto_norm_cobounded_atTop :
    Tendsto (norm : ℂ → ℝ) (cobounded ℂ) atTop).eventually (eventually_ge_atTop T)
  have hrη : ∀ᶠ k in cobounded ℂ, ‖r k‖ ≤ min η 1 := by
    have := hr0.eventually (ge_mem_nhds (lt_min hη one_pos))
    exact this
  filter_upwards [hr, hreg, hT, hrη] with k hrk hregk hTk hrk1 z₀ hz₀
  -- notation
  set t := ‖k‖ with htdef
  have ht1 : 1 ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTk
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht1
  have htδ : 2 / t ≤ δ := by
    rw [div_le_iff₀ ht0]
    have : 2 / δ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTk
    rw [div_le_iff₀ hδ] at this
    linarith
  have hrk_le1 : ‖r k‖ ≤ 1 := hrk1.trans (min_le_right _ _)
  have hrk_leη : ‖r k‖ ≤ η := hrk1.trans (min_le_left _ _)
  set σ := expRem hX Φ RS RT Qc a k (r k) j with hσdef
  set Φj := F.phaseChart Φ j with hΦjdef
  set c : ℂ := cexp (-(k * Φj z₀)) with hcdef
  set G : ℂ → ℂ := fun z => c * cexp (k * Φj z) with hGdef
  set w : ℂ → ℂ := fun z => c * cexp (k * Φj z) * σ z with hwdef
  have hball : closedBall z₀ (2 / t) ⊆ K' := closedBall_subset_cthickening hz₀ _ |>.trans
    (cthickening_mono htδ K)
  have hball1 : closedBall z₀ (1 / t) ⊆ closedBall z₀ (2 / t) :=
    closedBall_subset_closedBall (by gcongr; norm_num)
  have hΦhol : ∀ z ∈ (F.chart j).target, DifferentiableAt ℂ Φj z := fun z hz =>
    (hΦ.holo j).differentiableAt ((F.chart j).open_target.mem_nhds hz)
  -- the exponential ratio
  have hratio : ∀ z ∈ closedBall z₀ (1 / t), ‖G z‖ ≤ eL := by
    intro z hz
    have hzK : z ∈ K' := hball (hball1 hz)
    have hlip : ‖Φj z - Φj z₀‖ ≤ L * ‖z - z₀‖ :=
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x hx => hΦhol x (hK't (hball (hball1 hx))))
        (fun x hx => hL x (hball (hball1 hx))) (convex_closedBall z₀ (1 / t))
        (mem_closedBall_self (by positivity)) hz
    have hzz : ‖z - z₀‖ ≤ 1 / t := by rw [← dist_eq_norm]; exact hz
    have hGz : G z = cexp (k * (Φj z - Φj z₀)) := by
      simp only [hGdef, hcdef, ← Complex.exp_add]
      congr 1; ring
    rw [hGz, Complex.norm_exp]
    refine Real.exp_le_exp.2 ((Complex.re_le_norm _).trans ?_)
    rw [norm_mul]
    calc t * ‖Φj z - Φj z₀‖ ≤ t * (L * (1 / t)) := by
          gcongr; exact hlip.trans (mul_le_mul_of_nonneg_left hzz hL0')
      _ = L := by field_simp
  -- regularity of `w`
  have hregk1 : ∀ i, ContDiffOn ℝ 1 (expRem hX Φ RS RT Qc a k (r k) i) (F.interiorSlice X i) :=
    fun i => (hregk i).of_le (by norm_num)
  have hGs : ContDiffOn ℝ 2 G (F.chart j).target :=
    contDiffOn_const.mul (contDiffOn_const.mul (hΦ.contDiffOn_phaseChart j)).cexp
  have hw : ContDiffOn ℝ 2 w (ball z₀ (2 / t)) :=
    (hGs.mono (ball_subset_closedBall.trans (hball.trans hK't))).mul
      ((hregk j).mono (ball_subset_closedBall.trans (hball.trans hδU)))
  -- the bounds
  have hσle : ∀ z ∈ K', ‖σ z‖ ≤ ‖r k‖ := fun z hz =>
    norm_expRem_le hF hΦ hQc hac hrk (hK't hz) (interior_subset (hδU hz).2)
  have hA : ∀ z ∈ closedBall z₀ (1 / t), ‖w z‖ ≤ eL * ‖r k‖ := by
    intro z hz
    rw [show w z = G z * σ z from rfl, norm_mul]
    exact mul_le_mul (hratio z hz) (hσle z (hball (hball1 hz))) (norm_nonneg _) heL.le
  have hB : ∀ z ∈ closedBall z₀ (1 / t), ‖Δ w z‖ ≤ 4 * (eL * (CQ * (Ca + 1))) := by
    intro z hz
    have hzK : z ∈ K' := hball (hball1 hz)
    have hzb : z ∈ ball z₀ (2 / t) := by
      rw [mem_ball]
      exact lt_of_le_of_lt (mem_closedBall.1 hz) (by gcongr; norm_num)
    have hw2 : ContDiffAt ℝ 2 w z := hw.contDiffAt (isOpen_ball.mem_nhds hzb)
    rw [← four_dz_dzbar_eq_laplacian hw2, hwdef,
      dz_dzbar_const_mul_exp_mul_expRem hΦ hQf hQ haf ha hrk hregk1 c (hK't hzK)
        (hδU hzK).2]
    rw [norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
    gcongr
    rw [show c * cexp (k * F.phaseChart Φ j z) * (Qc j z * (a j z + σ z)) =
      G z * (Qc j z * (a j z + σ z)) from rfl, norm_mul (G z)]
    refine mul_le_mul (hratio z hz) ?_ (by positivity) heL.le
    rw [norm_mul]
    refine mul_le_mul (hCQ z hzK) ((norm_add_le _ _).trans ?_) (norm_nonneg _) hCQ0'
    exact add_le_add (hCa z hzK) ((hσle z hzK).trans hrk_le1)
  have key := norm_fderiv_le_of_laplacian_of_contDiffOn (by positivity : (0 : ℝ) < 1 / t)
    (by gcongr; norm_num : 1 / t < 2 / t) hw hA hB
  -- `dσ(z₀) = dw(z₀) - σ(z₀) dG(z₀)`
  have hz₀t : z₀ ∈ (F.chart j).target := hK't (self_subset_cthickening _ hz₀)
  have hz₀U : z₀ ∈ U := hδU (self_subset_cthickening _ hz₀)
  have hGd : HasDerivAt G (c * (cexp (k * Φj z₀) * (k * deriv Φj z₀))) z₀ :=
    ((((hΦhol z₀ hz₀t).hasDerivAt).const_mul k).cexp).const_mul c
  have hGz₀ : G z₀ = 1 := by
    simp only [hGdef, hcdef, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hσd : DifferentiableAt ℝ σ z₀ :=
    ((hregk1 j).differentiableOn one_ne_zero z₀ hz₀U).differentiableAt (hUo.mem_nhds hz₀U)
  have hwd : HasFDerivAt w (G z₀ • fderiv ℝ σ z₀ + σ z₀ • fderiv ℝ G z₀) z₀ :=
    (hGd.hasFDerivAt.restrictScalars ℝ).differentiableAt.hasFDerivAt.mul hσd.hasFDerivAt
  have hdσ : fderiv ℝ σ z₀ = fderiv ℝ w z₀ - σ z₀ • fderiv ℝ G z₀ := by
    rw [hwd.fderiv, hGz₀, one_smul]
    abel
  have hdG : ‖fderiv ℝ G z₀‖ ≤ t * L := by
    refine (norm_fderiv_le_of_hasDerivAt hGd).trans ?_
    have h1 : c * (cexp (k * Φj z₀) * (k * deriv Φj z₀)) = G z₀ * (k * deriv Φj z₀) := by
      simp only [hGdef]; ring
    rw [h1, hGz₀, one_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hL z₀ (self_subset_cthickening _ hz₀)) (norm_nonneg _)
  have hσz₀ : ‖σ z₀‖ ≤ ‖r k‖ := hσle z₀ (self_subset_cthickening _ hz₀)
  have hmain : ‖fderiv ℝ σ z₀‖ ≤ ‖fderiv ℝ w z₀‖ + ‖r k‖ * (t * L) := by
    rw [hdσ]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_mul hσz₀ hdG (norm_nonneg _) (norm_nonneg _)
  -- the arithmetic
  have e1 : 2 * (eL * ‖r k‖) / (1 / t) = 2 * eL * ‖r k‖ * t := by field_simp
  have e2 : 2 / 3 * (4 * (eL * (CQ * (Ca + 1)))) * (1 / t) ≤ ε / 2 * t := by
    have hTB : 2 * B' / ε + 1 ≤ t := le_trans (le_max_right _ _) hTk
    have hBt : B' ≤ ε / 2 * t := by
      have : 2 * B' / ε ≤ t := by linarith
      rw [div_le_iff₀ hε] at this
      linarith
    rw [mul_one_div, div_le_iff₀ ht0]
    calc 2 / 3 * (4 * (eL * (CQ * (Ca + 1)))) = B' := rfl
      _ ≤ ε / 2 * t := hBt
      _ ≤ ε / 2 * t * t := le_mul_of_one_le_right (by positivity) ht1
  have e3 : 2 * eL * ‖r k‖ * t + ‖r k‖ * (t * L) ≤ ε / 2 * t := by
    have h1 : (2 * eL + L) * ‖r k‖ ≤ ε / 2 := by
      calc (2 * eL + L) * ‖r k‖ ≤ (2 * eL + L) * η :=
            mul_le_mul_of_nonneg_left hrk_leη (by positivity)
        _ ≤ ε / 2 := by
            rw [show η = ε / (2 * (2 * eL + L) + 1) from rfl, mul_div_assoc',
              div_le_iff₀ (by positivity)]
            nlinarith
    nlinarith
  rw [e1] at key
  linarith

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.four_dz_dzbar_eq_laplacian
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.eventually_norm_fderiv_expRem_le
