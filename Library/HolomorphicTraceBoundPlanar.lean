import HolomorphicInterpolationBasic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Lemma 9: uniform bounds for the strip coefficients of `B_t`

Chart-level core of the bound `|B_t| + |dB_t| ≤ c` in Lemma 9 of `inverse-uniqueness.tex`
(`B_t = (εt)⁻¹ e^{-εtH} A₂`, `A₂ = s₂ ∂v₂`), feeding the field `hbound` of
`HolomorphicTraceCGOSegment`.

* `strip_curl_pullback` : for `B = Ã dz` pulled back by `Z : ℝ² → ℂ`,
  `∂_x(Ã(Z) Z_y) - ∂_y(Ã(Z) Z_x) = ∂̄Ã(Z) (conj Z_x Z_y - conj Z_y Z_x)`.
* `dzbar_sqConductivityField` : for `div (s² ∇v) = 0` (complex `v`), `∂̄(s v_z) = -s_z v_{z̄}`;
  `sq_conductivity_div` rewrites the `σ = s²` divergence form into the hypothesis used.
* `dzbar_twistedField` : `dH ∧ A = 0`: `∂̄(e^{-kH} s v_z) = -e^{-kH} s_z v_{z̄}` for holomorphic `H`.
* `strip_coeff_bounds` : pointwise bounds of `β` and of `∂_x(βμ) - ∂_y β` by the weighted
  gradient `e^{-k Re H} s |Dv|`.
* `strip_hbound_of_weighted` : the `hbound` statement, eventually in `t`, from the weighted
  gradient bound `≤ C₀ t` of Lemma 7.
-/

open Set Filter Function TauCeti Complex
open scoped Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

/-! ### Wirtinger helpers

These restate facts of `WeightedGradientBoundPlanar` (not imported here: it clashes with
`HolomorphicInterpolationBasic`, which `HolomorphicTraceClaimCGO` needs, on `dzbar_cexp_comp`). -/

theorem htb_dz_eq_half_fderiv (F : ℂ → ℂ) (w : ℂ) :
    dz F w = (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 - I * fderiv ℝ F w I) := by
  simp [dz, wirtingerDeriv_apply]

theorem htb_dzbar_eq_half_fderiv (F : ℂ → ℂ) (w : ℂ) :
    dzbar F w = (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 + I * fderiv ℝ F w I) := by
  simp [dzbar, conjWirtingerDeriv_apply]

/-- `4 ∂̄∂F = ΔF` for `F` of class `C²` at `z`. -/
theorem htb_four_dzbar_dz_eq_laplacian {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    4 * dzbar (dz F) z = Δ F z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : ∀ u : ℂ, HasFDerivAt (fun w => fderiv ℝ F w u)
      ((fderiv ℝ (fderiv ℝ F) z).flip u) z := fun u => by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have hdzF : dz F = fun w => (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 - I * fderiv ℝ F w I) := by
    funext w; exact htb_dz_eq_half_fderiv F w
  have hG : HasFDerivAt (fun w => (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 - I * fderiv ℝ F w I))
      ((2 : ℂ)⁻¹ • ((fderiv ℝ (fderiv ℝ F) z).flip 1 - I • (fderiv ℝ (fderiv ℝ F) z).flip I)) z :=
    (((hA 1).sub ((hA I).const_mul I)).const_mul (2 : ℂ)⁻¹)
  have hsym := hF.isSymmSndFDerivAt (by simp) 1 I
  rw [hdzF, htb_dzbar_eq_half_fderiv, hG.fderiv,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_apply, sub_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
  rw [hsym]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem htb_fderiv_ofReal_comp_apply {f : ℂ → ℝ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (u : ℂ) : fderiv ℝ (fun w => (f w : ℂ)) z u = (fderiv ℝ f z u : ℂ) := by
  have h : HasFDerivAt (fun w => (f w : ℂ)) (ofRealCLM.comp (fderiv ℝ f z)) z :=
    ofRealCLM.hasFDerivAt.comp z hf.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem htb_differentiableAt_dz {F : ℂ → ℂ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z) :
    DifferentiableAt ℝ (dz F) z := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdzF : dz F = fun w => (2 : ℂ)⁻¹ * (fderiv ℝ F w 1 - I * fderiv ℝ F w I) := by
    funext w; exact htb_dz_eq_half_fderiv F w
  rw [hdzF]
  exact ((hD.clm_apply (differentiableAt_const _)).sub
    ((hD.clm_apply (differentiableAt_const _)).const_mul I)).const_mul _

/-- The real derivative in Wirtinger form. -/
theorem fderiv_apply_eq_dz_dzbar (f : ℂ → ℂ) (z w : ℂ) :
    fderiv ℝ f z w = dz f z * w + dzbar f z * conj w := by
  rw [fderiv_eq_wirtingerPartsCLM_dz_dzbar, wirtingerPartsCLM_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Exterior derivative of a pulled-back `(1,0)`-form.** For `B = Ã dz` pulled back by
`Z : ℝ² → ℂ`, i.e. `Z^*B = Ã(Z) Z_x dx + Ã(Z) Z_y dy`,
`∂_x (Ã(Z) Z_y) - ∂_y (Ã(Z) Z_x) = ∂̄Ã(Z) · (conj Z_x · Z_y - conj Z_y · Z_x)`. -/
theorem strip_curl_pullback {A : ℂ → ℂ} {Z : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ A (Z p)) (hZ : ContDiffAt ℝ 2 Z p) :
    fderiv ℝ (fun q => A (Z q) * fderiv ℝ Z q (0, 1)) p (1, 0) -
        fderiv ℝ (fun q => A (Z q) * fderiv ℝ Z q (1, 0)) p (0, 1) =
      dzbar A (Z p) * (conj (fderiv ℝ Z p (1, 0)) * fderiv ℝ Z p (0, 1) -
        conj (fderiv ℝ Z p (0, 1)) * fderiv ℝ Z p (1, 0)) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ Z) p :=
    (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hZd : DifferentiableAt ℝ Z p := hZ.differentiableAt (by norm_num)
  have hcol : ∀ u : ℝ × ℝ, HasFDerivAt (fun q => fderiv ℝ Z q u)
      ((fderiv ℝ (fderiv ℝ Z) p).flip u) p := fun u => by
    simpa using hD.hasFDerivAt.clm_apply (hasFDerivAt_const u p)
  have hAZ : HasFDerivAt (fun q => A (Z q)) ((fderiv ℝ A (Z p)).comp (fderiv ℝ Z p)) p :=
    hA.hasFDerivAt.comp p hZd.hasFDerivAt
  have h1 : HasFDerivAt (fun q => A (Z q) * fderiv ℝ Z q (0, 1)) _ p := hAZ.mul (hcol (0, 1))
  have h2 : HasFDerivAt (fun q => A (Z q) * fderiv ℝ Z q (1, 0)) _ p := hAZ.mul (hcol (1, 0))
  have hsym := hZ.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)
  rw [h1.fderiv, h2.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_apply_eq_dz_dzbar A]
  rw [hsym]
  ring


theorem norm_dz_le_norm_fderiv (f : ℂ → ℂ) (z : ℂ) : ‖dz f z‖ ≤ ‖fderiv ℝ f z‖ := by
  rw [htb_dz_eq_half_fderiv]
  have h1 : ‖fderiv ℝ f z 1‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm 1
  have hI : ‖fderiv ℝ f z I‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm I
  calc ‖(2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I)‖
      ≤ 2⁻¹ * (‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖) := by
        rw [norm_mul]
        simp only [norm_inv, Complex.norm_ofNat]
        gcongr
        refine (norm_sub_le _ _).trans ?_
        simp
    _ ≤ ‖fderiv ℝ f z‖ := by linarith

theorem norm_dzbar_le_norm_fderiv (f : ℂ → ℂ) (z : ℂ) : ‖dzbar f z‖ ≤ ‖fderiv ℝ f z‖ := by
  rw [htb_dzbar_eq_half_fderiv]
  have h1 : ‖fderiv ℝ f z 1‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm 1
  have hI : ‖fderiv ℝ f z I‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm I
  calc ‖(2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I)‖
      ≤ 2⁻¹ * (‖fderiv ℝ f z 1‖ + ‖fderiv ℝ f z I‖) := by
        rw [norm_mul]
        simp only [norm_inv, Complex.norm_ofNat]
        gcongr
        refine (norm_add_le _ _).trans ?_
        simp
    _ ≤ ‖fderiv ℝ f z‖ := by linarith

theorem norm_dz_ofReal_le {s : ℂ → ℝ} {z : ℂ} (hs : DifferentiableAt ℝ s z) :
    ‖dz (fun w => (s w : ℂ)) z‖ ≤ ‖fderiv ℝ s z‖ := by
  refine (norm_dz_le_norm_fderiv _ z).trans ?_
  have h : HasFDerivAt (fun w => (s w : ℂ)) (ofRealCLM.comp (fderiv ℝ s z)) z :=
    ofRealCLM.hasFDerivAt.comp z hs.hasFDerivAt
  rw [h.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have : ‖(ofRealCLM : ℝ →L[ℝ] ℂ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  nlinarith [norm_nonneg (fderiv ℝ s z)]

/-- **The field `s ∂v` for the conductivity `σ = s²`.** If `s` is real, `v` complex of class `C²`
at `z`, and `div (s² ∇v) = 0` at `z` in the form `s Δv + 2 ∇s · ∇v = 0`, then
`∂̄(s v_z) = -s_z v_{z̄}`. -/
theorem dzbar_sqConductivityField {s : ℂ → ℝ} {v : ℂ → ℂ} {z : ℂ}
    (hs : DifferentiableAt ℝ s z) (hv : ContDiffAt ℝ 2 v z)
    (hdiv : (s z : ℂ) * Δ v z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ v z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ v z I) = 0) :
    dzbar (fun w => (s w : ℂ) * dz v w) z = -(dz (fun w => (s w : ℂ)) z * dzbar v z) := by
  have hS : DifferentiableAt ℝ (fun w => (s w : ℂ)) z := ofRealCLM.differentiableAt.comp z hs
  have hV : DifferentiableAt ℝ (dz v) z := htb_differentiableAt_dz hv
  have h4 := htb_four_dzbar_dz_eq_laplacian hv
  rw [dzbar_mul hS hV]
  have hdV : dzbar (dz v) z = Δ v z / 4 := by linear_combination h4 / 4
  rw [hdV]
  simp only [htb_dz_eq_half_fderiv, htb_dzbar_eq_half_fderiv, htb_fderiv_ofReal_comp_apply hs]
  linear_combination (1 / 4 : ℂ) * hdiv -
    (1 / 2 : ℂ) * ((fderiv ℝ s z I : ℂ) * fderiv ℝ v z I) * Complex.I_sq

/-- **The conductivity `σ = s²`.** `σ Δv + ∇σ · ∇v = 0` (`div (σ ∇v) = 0`) with `s ≠ 0` gives
the form `s Δv + 2 ∇s · ∇v = 0` used in `dzbar_sqConductivityField`. -/
theorem sq_conductivity_div {s : ℂ → ℝ} {v : ℂ → ℂ} {z : ℂ} (hs : DifferentiableAt ℝ s z)
    (hs0 : s z ≠ 0)
    (h : ((s z ^ 2 : ℝ) : ℂ) * Δ v z + ((fderiv ℝ (fun w => s w ^ 2) z 1 : ℂ) * fderiv ℝ v z 1 +
      (fderiv ℝ (fun w => s w ^ 2) z I : ℂ) * fderiv ℝ v z I) = 0) :
    (s z : ℂ) * Δ v z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ v z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ v z I) = 0 := by
  have hd : ∀ u, fderiv ℝ (fun w => s w ^ 2) z u = 2 * s z * fderiv ℝ s z u := fun u => by
    rw [(hs.hasFDerivAt.pow 2).fderiv]
    simp [smul_eq_mul]
  rw [hd, hd] at h
  have hS : (s z : ℂ) ≠ 0 := by exact_mod_cast hs0
  apply mul_left_cancel₀ hS
  push_cast at h
  linear_combination h

/-- The twisted field `e^{-kH} s v_z` (the coefficient of `e^{-kH} A₂`, `A₂ = s ∂v`). -/
def twistedField (k : ℝ) (H : ℂ → ℂ) (s : ℂ → ℝ) (v : ℂ → ℂ) (z : ℂ) : ℂ :=
  cexp (-((k : ℂ) * H z)) * ((s z : ℂ) * dz v z)

/-- **`dH ∧ A = 0`:** for holomorphic `H`, `∂̄(e^{-kH} s v_z) = -e^{-kH} s_z v_{z̄}`. -/
theorem dzbar_twistedField {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {z : ℂ}
    (hH : DifferentiableAt ℂ H z) (hs : DifferentiableAt ℝ s z) (hv : ContDiffAt ℝ 2 v z)
    (hdiv : (s z : ℂ) * Δ v z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ v z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ v z I) = 0) :
    dzbar (twistedField k H s v) z =
      -(cexp (-((k : ℂ) * H z)) * (dz (fun w => (s w : ℂ)) z * dzbar v z)) := by
  have hS : DifferentiableAt ℝ (fun w => (s w : ℂ)) z := ofRealCLM.differentiableAt.comp z hs
  have hV : DifferentiableAt ℝ (dz v) z := htb_differentiableAt_dz hv
  have hA : DifferentiableAt ℝ (fun w => (s w : ℂ) * dz v w) z := hS.mul hV
  have hkH : DifferentiableAt ℝ (fun w => (k : ℂ) * H w) z :=
    (hH.restrictScalars ℝ).const_mul _
  have hkH0 : dzbar (fun w => (k : ℂ) * H w) z = 0 := by
    have : DifferentiableAt ℂ (fun w => (k : ℂ) * H w) z := hH.const_mul _
    exact (differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hkH).1 this
  have hE : DifferentiableAt ℝ (fun w => cexp (-((k : ℂ) * H w))) z := hkH.neg.cexp
  have hEd : dzbar (fun w => cexp (-((k : ℂ) * H w))) z = 0 := by
    rw [dzbar_cexp_comp (g := fun w => -((k : ℂ) * H w)) hkH.neg]
    have : dzbar (fun w => -((k : ℂ) * H w)) z = 0 := by
      have : DifferentiableAt ℂ (fun w => -((k : ℂ) * H w)) z := (hH.const_mul _).neg
      exact dzbar_eq_zero_of_differentiableAt this
    rw [this, mul_zero]
  unfold twistedField
  rw [dzbar_mul hE hA, hEd, dzbar_sqConductivityField hs hv hdiv]
  ring

theorem differentiableAt_twistedField {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {z : ℂ}
    (hH : DifferentiableAt ℂ H z) (hs : DifferentiableAt ℝ s z) (hv : ContDiffAt ℝ 2 v z) :
    DifferentiableAt ℝ (twistedField k H s v) z := by
  have hS : DifferentiableAt ℝ (fun w => (s w : ℂ)) z := ofRealCLM.differentiableAt.comp z hs
  have hV : DifferentiableAt ℝ (dz v) z := htb_differentiableAt_dz hv
  have hkH : DifferentiableAt ℝ (fun w => (k : ℂ) * H w) z :=
    (hH.restrictScalars ℝ).const_mul _
  exact hkH.neg.cexp.mul (hS.mul hV)

theorem norm_cexp_neg_ofReal_mul (k : ℝ) (w : ℂ) :
    ‖cexp (-((k : ℂ) * w))‖ = Real.exp (-(k * w.re)) := by
  rw [Complex.norm_exp]
  congr 1
  simp


/-- **Lemma 9, pointwise strip bounds for `B_t`.** Let `Z : ℝ² → ℂ` be the strip
parametrization of a complex chart of surface 2 (`C²` at `p`), `β, μ` the strip coefficients of
`B = k⁻¹ e^{-kH} s ∂v` (near `p`, `β = k⁻¹ Ã(Z) Z_x` and `β μ = k⁻¹ Ã(Z) Z_y`,
`Ã = twistedField k H s v`), with `H` holomorphic and `div (s² ∇v) = 0` at `Z p`. If the
weighted gradient `e^{-k Re H} s |Dv|` is at most `W` at `Z p` (Lemma 7), `|∇s| ≤ Cs s` and
`‖DZ‖ ≤ CZ`, then
`‖β p‖ ≤ |k|⁻¹ W CZ` and `‖∂_x(βμ) - ∂_y β‖ ≤ |k|⁻¹ (Cs W) (2 CZ²)` at `p`. -/
theorem strip_coeff_bounds {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {Z : ℝ × ℝ → ℂ}
    {β μ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hZ : ContDiffAt ℝ 2 Z p) (hH : DifferentiableAt ℂ H (Z p))
    (hs : DifferentiableAt ℝ s (Z p)) (hs0 : 0 ≤ s (Z p)) (hv : ContDiffAt ℝ 2 v (Z p))
    (hdiv : (s (Z p) : ℂ) * Δ v (Z p) + 2 * ((fderiv ℝ s (Z p) 1 : ℂ) * fderiv ℝ v (Z p) 1 +
      (fderiv ℝ s (Z p) I : ℂ) * fderiv ℝ v (Z p) I) = 0)
    (hβ : β =ᶠ[𝓝 p] fun q => (k : ℂ)⁻¹ * (twistedField k H s v (Z q) * fderiv ℝ Z q (1, 0)))
    (hβμ : (fun q => β q * μ q) =ᶠ[𝓝 p]
      fun q => (k : ℂ)⁻¹ * (twistedField k H s v (Z q) * fderiv ℝ Z q (0, 1)))
    {W Cs CZ : ℝ} (hCs : 0 ≤ Cs) (hCZ : 0 ≤ CZ)
    (hW : Real.exp (-(k * (H (Z p)).re)) * (s (Z p) * ‖fderiv ℝ v (Z p)‖) ≤ W)
    (hsd : ‖fderiv ℝ s (Z p)‖ ≤ Cs * s (Z p)) (hZb : ‖fderiv ℝ Z p‖ ≤ CZ) :
    ‖β p‖ ≤ |k|⁻¹ * W * CZ ∧
      ‖fderiv ℝ (fun q => β q * μ q) p (1, 0) - fderiv ℝ β p (0, 1)‖ ≤
        |k|⁻¹ * (Cs * W) * (2 * CZ ^ 2) := by
  set z := Z p
  have hE : ‖cexp (-((k : ℂ) * H z))‖ = Real.exp (-(k * (H z).re)) :=
    norm_cexp_neg_ofReal_mul k (H z)
  have hk : ‖((k : ℂ))⁻¹‖ = |k|⁻¹ := by simp
  have hZx : ‖fderiv ℝ Z p (1, 0)‖ ≤ CZ :=
    ((fderiv ℝ Z p).le_opNorm _).trans (by simpa using hZb)
  have hZy : ‖fderiv ℝ Z p (0, 1)‖ ≤ CZ :=
    ((fderiv ℝ Z p).le_opNorm _).trans (by simpa using hZb)
  have hWnn : 0 ≤ W := le_trans (by positivity) hW
  -- the twisted field
  have hÃ : ‖twistedField k H s v z‖ ≤ W := by
    unfold twistedField
    rw [norm_mul, norm_mul, hE, Complex.norm_real, Real.norm_of_nonneg hs0]
    refine le_trans ?_ hW
    gcongr
    exact norm_dz_le_norm_fderiv v z
  have hdÃ : ‖dzbar (twistedField k H s v) z‖ ≤ Cs * W := by
    rw [dzbar_twistedField hH hs hv hdiv, norm_neg, norm_mul, norm_mul, hE]
    have h1 := norm_dz_ofReal_le hs
    have h2 := norm_dzbar_le_norm_fderiv v z
    calc Real.exp (-(k * (H z).re)) * (‖dz (fun w => (s w : ℂ)) z‖ * ‖dzbar v z‖)
        ≤ Real.exp (-(k * (H z).re)) * ((Cs * s z) * ‖fderiv ℝ v z‖) := by
          gcongr
          exact h1.trans hsd
      _ = Cs * (Real.exp (-(k * (H z).re)) * (s z * ‖fderiv ℝ v z‖)) := by ring
      _ ≤ Cs * W := by gcongr
  refine ⟨?_, ?_⟩
  · rw [hβ.eq_of_nhds, norm_mul, norm_mul, hk]
    have : 0 ≤ |k|⁻¹ := by positivity
    calc |k|⁻¹ * (‖twistedField k H s v z‖ * ‖fderiv ℝ Z p (1, 0)‖) ≤ |k|⁻¹ * (W * CZ) := by
          gcongr
      _ = _ := by ring
  · have hAd := differentiableAt_twistedField (k := k) hH hs hv
    rw [hβμ.fderiv_eq, hβ.fderiv_eq]
    have hcurl := strip_curl_pullback hAd hZ
    have e1 : (fun q => (k : ℂ)⁻¹ * (twistedField k H s v (Z q) * fderiv ℝ Z q (0, 1))) =
        (k : ℂ)⁻¹ • fun q => twistedField k H s v (Z q) * fderiv ℝ Z q (0, 1) := by
      funext q; simp [smul_eq_mul]
    have e2 : (fun q => (k : ℂ)⁻¹ * (twistedField k H s v (Z q) * fderiv ℝ Z q (1, 0))) =
        (k : ℂ)⁻¹ • fun q => twistedField k H s v (Z q) * fderiv ℝ Z q (1, 0) := by
      funext q; simp [smul_eq_mul]
    have hD : DifferentiableAt ℝ (fderiv ℝ Z) p :=
      (hZ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hAZ : DifferentiableAt ℝ (fun q => twistedField k H s v (Z q)) p :=
      hAd.comp p (hZ.differentiableAt (by norm_num))
    have d1 : DifferentiableAt ℝ (fun q => twistedField k H s v (Z q) * fderiv ℝ Z q (0, 1)) p :=
      hAZ.mul (hD.clm_apply (differentiableAt_const _))
    have d2 : DifferentiableAt ℝ (fun q => twistedField k H s v (Z q) * fderiv ℝ Z q (1, 0)) p :=
      hAZ.mul (hD.clm_apply (differentiableAt_const _))
    rw [e1, e2, fderiv_const_smul d1, fderiv_const_smul d2]
    simp only [smul_apply, smul_eq_mul]
    rw [← mul_sub, hcurl, norm_mul, hk, norm_mul]
    have hcross : ‖conj (fderiv ℝ Z p (1, 0)) * fderiv ℝ Z p (0, 1) -
        conj (fderiv ℝ Z p (0, 1)) * fderiv ℝ Z p (1, 0)‖ ≤ 2 * CZ ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_conj]
      nlinarith [norm_nonneg (fderiv ℝ Z p (1, 0)), norm_nonneg (fderiv ℝ Z p (0, 1))]
    have : 0 ≤ |k|⁻¹ := by positivity
    calc |k|⁻¹ * (‖dzbar (twistedField k H s v) z‖ * _) ≤ |k|⁻¹ * ((Cs * W) * (2 * CZ ^ 2)) := by
          gcongr
      _ = _ := by ring


/-- **`hbound` for the strip coefficients of `B_t` (Lemma 9), from the weighted gradient bound.**
On a set `R` of the strip, let `Z` be the strip parametrization of a complex chart of surface 2,
`μ` the strip Beltrami coefficient of `Z` (`Z_x μ = Z_y` near `R`), `H` holomorphic, `s > 0`
with `|∇s| ≤ Cs s`, `‖DZ‖ ≤ CZ`, and for `ε = ±1` the solutions `v ε t` of `div (s² ∇v) = 0`.
If `β ε t = (εt)⁻¹ e^{-εtH(Z)} s(Z) v_z(Z) Z_x` near `R` and Lemma 7 gives
`e^{-εt Re H} s |Dv| ≤ C₀ t` on `Z(R)` eventually in `t`, then eventually
`‖β‖ ≤ Cb` and `‖∂_x(βμ) - ∂_y β‖ ≤ Cb` on `R`, with `Cb = max (C₀ CZ) (Cs C₀ (2 CZ²))`. -/
theorem strip_hbound_of_weighted {R : Set (ℝ × ℝ)} {Z : ℝ × ℝ → ℂ} {μ : ℝ × ℝ → ℂ}
    {H : ℂ → ℂ} {s : ℂ → ℝ} {v : ℝ → ℝ → ℂ → ℂ} {β : ℝ → ℝ → ℝ × ℝ → ℂ}
    (hZ : ∀ p ∈ R, ContDiffAt ℝ 2 Z p) (hH : ∀ p ∈ R, DifferentiableAt ℂ H (Z p))
    (hs : ∀ p ∈ R, DifferentiableAt ℝ s (Z p)) (hs0 : ∀ p ∈ R, 0 ≤ s (Z p))
    (hv : ∀ ε t, ∀ p ∈ R, ContDiffAt ℝ 2 (v ε t) (Z p))
    (hdiv : ∀ ε t, ∀ p ∈ R, (s (Z p) : ℂ) * Δ (v ε t) (Z p) +
      2 * ((fderiv ℝ s (Z p) 1 : ℂ) * fderiv ℝ (v ε t) (Z p) 1 +
        (fderiv ℝ s (Z p) I : ℂ) * fderiv ℝ (v ε t) (Z p) I) = 0)
    (hβ : ∀ ε t, ∀ p ∈ R, β ε t =ᶠ[𝓝 p] fun q => ((ε * t : ℝ) : ℂ)⁻¹ *
      (twistedField (ε * t) H s (v ε t) (Z q) * fderiv ℝ Z q (1, 0)))
    (hμ : ∀ p ∈ R, ∀ᶠ q in 𝓝 p, fderiv ℝ Z q (1, 0) * μ q = fderiv ℝ Z q (0, 1))
    {Cs CZ C₀ : ℝ} (hCs : 0 ≤ Cs) (hCZ : 0 ≤ CZ)
    (hsd : ∀ p ∈ R, ‖fderiv ℝ s (Z p)‖ ≤ Cs * s (Z p)) (hZb : ∀ p ∈ R, ‖fderiv ℝ Z p‖ ≤ CZ)
    (hW : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ R,
      Real.exp (-((ε * t) * (H (Z p)).re)) * (s (Z p) * ‖fderiv ℝ (v ε t) (Z p)‖) ≤ C₀ * t) :
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ R,
      ‖β ε t p‖ ≤ max (C₀ * CZ) (Cs * C₀ * (2 * CZ ^ 2)) ∧
        ‖fderiv ℝ (fun q => β ε t q * μ q) p (1, 0) - fderiv ℝ (β ε t) p (0, 1)‖ ≤
          max (C₀ * CZ) (Cs * C₀ * (2 * CZ ^ 2)) := by
  intro ε hε
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  filter_upwards [hW ε hε, eventually_gt_atTop (0 : ℝ)] with t ht htpos p hp
  have hβμ : (fun q => β ε t q * μ q) =ᶠ[𝓝 p] fun q => ((ε * t : ℝ) : ℂ)⁻¹ *
      (twistedField (ε * t) H s (v ε t) (Z q) * fderiv ℝ Z q (0, 1)) := by
    filter_upwards [hβ ε t p hp, hμ p hp] with q hq1 hq2
    rw [hq1, ← hq2]; ring
  obtain ⟨h1, h2⟩ := strip_coeff_bounds (hZ p hp) (hH p hp) (hs p hp) (hs0 p hp)
    (hv ε t p hp) (hdiv ε t p hp) (hβ ε t p hp) hβμ hCs hCZ (ht p hp) (hsd p hp) (hZb p hp)
  have hk : |ε * t|⁻¹ * t = 1 := by
    rw [abs_mul, hεa, one_mul, abs_of_pos htpos, inv_mul_cancel₀ htpos.ne']
  refine ⟨h1.trans (le_of_eq_of_le ?_ (le_max_left _ _)),
    h2.trans (le_of_eq_of_le ?_ (le_max_right _ _))⟩
  · calc |ε * t|⁻¹ * (C₀ * t) * CZ = (|ε * t|⁻¹ * t) * C₀ * CZ := by ring
      _ = _ := by rw [hk, one_mul]
  · calc |ε * t|⁻¹ * (Cs * (C₀ * t)) * (2 * CZ ^ 2) = (|ε * t|⁻¹ * t) * Cs * C₀ * (2 * CZ ^ 2) := by
          ring
      _ = _ := by rw [hk, one_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.htb_four_dzbar_dz_eq_laplacian
#print axioms PLaplaceGenus.strip_curl_pullback
#print axioms PLaplaceGenus.dzbar_sqConductivityField
#print axioms PLaplaceGenus.sq_conductivity_div
#print axioms PLaplaceGenus.dzbar_twistedField
#print axioms PLaplaceGenus.strip_coeff_bounds
#print axioms PLaplaceGenus.strip_hbound_of_weighted
