import HolomorphicTraceBoundSegment

/-!
# The strip bound `hbound` with `H` holomorphic only on the closed rectangle

`exists_segment_strip_coeff'` (`HolomorphicTraceBoundSegment`) asks for `H` *holomorphic on an
open set* `V ⊇ Z(W)`, which contains points across the boundary arc of surface 2. For
`H = g + i g̃` on surface 2 this would require the harmonic function `g` to extend across `∂M`,
which is not available in general. The proof only uses, at the points `Z p` of the closed strip
rectangle, that `H` is real differentiable with `∂̄H = 0` there; this holds for any `C¹`
extension of a function holomorphic on the interior side and `C¹` up to the boundary.

* `dzbar_twistedField'`, `differentiableAt_twistedField'`, `strip_coeff_bounds'`,
  `strip_hbound_of_weighted'` : the planar steps with `DifferentiableAt ℝ H` and `∂̄H = 0`.
* `exists_segment_strip_coeff''` : `exists_segment_strip_coeff'` with `H` only `C¹` on `V` and
  `∂̄H = 0` on `Z(R)`.
-/

open Set Filter Metric Topology Complex
open scoped Manifold ContDiff Laplacian ComplexConjugate

noncomputable section

namespace PLaplaceGenus

theorem dzbar_neg_const_mul {H : ℂ → ℂ} {z : ℂ} (hH : DifferentiableAt ℝ H z) (k : ℂ) :
    dzbar (fun w => -(k * H w)) z = -(k * dzbar H z) := by
  have hd : HasFDerivAt (fun w => -(k * H w)) (-(k • fderiv ℝ H z)) z :=
    (hH.hasFDerivAt.const_mul k).neg
  rw [htb_dzbar_eq_half_fderiv, htb_dzbar_eq_half_fderiv, hd.fderiv]
  simp only [neg_apply, smul_apply, smul_eq_mul]
  ring

/-- **`dH ∧ A = 0`** with `∂̄H = 0` at `z` only. -/
theorem dzbar_twistedField' {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {z : ℂ}
    (hHr : DifferentiableAt ℝ H z) (hHz : dzbar H z = 0) (hs : DifferentiableAt ℝ s z)
    (hv : ContDiffAt ℝ 2 v z)
    (hdiv : (s z : ℂ) * Δ v z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ v z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ v z I) = 0) :
    dzbar (twistedField k H s v) z =
      -(cexp (-((k : ℂ) * H z)) * (dz (fun w => (s w : ℂ)) z * dzbar v z)) := by
  have hS : DifferentiableAt ℝ (fun w => (s w : ℂ)) z := ofRealCLM.differentiableAt.comp z hs
  have hV : DifferentiableAt ℝ (dz v) z := htb_differentiableAt_dz hv
  have hA : DifferentiableAt ℝ (fun w => (s w : ℂ) * dz v w) z := hS.mul hV
  have hkH : DifferentiableAt ℝ (fun w => (k : ℂ) * H w) z := hHr.const_mul _
  have hE : DifferentiableAt ℝ (fun w => cexp (-((k : ℂ) * H w))) z := hkH.neg.cexp
  have hEd : dzbar (fun w => cexp (-((k : ℂ) * H w))) z = 0 := by
    rw [dzbar_cexp_comp (g := fun w => -((k : ℂ) * H w)) hkH.neg, dzbar_neg_const_mul hHr,
      hHz]
    simp
  unfold twistedField
  rw [dzbar_mul hE hA, hEd, dzbar_sqConductivityField hs hv hdiv]
  ring

theorem differentiableAt_twistedField' {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {z : ℂ}
    (hHr : DifferentiableAt ℝ H z) (hs : DifferentiableAt ℝ s z) (hv : ContDiffAt ℝ 2 v z) :
    DifferentiableAt ℝ (twistedField k H s v) z := by
  have hS : DifferentiableAt ℝ (fun w => (s w : ℂ)) z := ofRealCLM.differentiableAt.comp z hs
  have hV : DifferentiableAt ℝ (dz v) z := htb_differentiableAt_dz hv
  have hkH : DifferentiableAt ℝ (fun w => (k : ℂ) * H w) z := hHr.const_mul _
  exact hkH.neg.cexp.mul (hS.mul hV)

/-- `strip_coeff_bounds` with `H` real differentiable and `∂̄H = 0` at `Z p`. -/
theorem strip_coeff_bounds' {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {Z : ℝ × ℝ → ℂ}
    {β μ : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hZ : ContDiffAt ℝ 2 Z p) (hHr : DifferentiableAt ℝ H (Z p)) (hHz : dzbar H (Z p) = 0)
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
  have hÃ : ‖twistedField k H s v z‖ ≤ W := by
    unfold twistedField
    rw [norm_mul, norm_mul, hE, Complex.norm_real, Real.norm_of_nonneg hs0]
    refine le_trans ?_ hW
    gcongr
    exact norm_dz_le_norm_fderiv v z
  have hdÃ : ‖dzbar (twistedField k H s v) z‖ ≤ Cs * W := by
    rw [dzbar_twistedField' hHr hHz hs hv hdiv, norm_neg, norm_mul, norm_mul, hE]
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
  · have hAd := differentiableAt_twistedField' (k := k) hHr hs hv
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

/-- `strip_hbound_of_weighted` with `H` real differentiable and `∂̄H = 0` on `Z(R)`. -/
theorem strip_hbound_of_weighted' {R : Set (ℝ × ℝ)} {Z : ℝ × ℝ → ℂ} {μ : ℝ × ℝ → ℂ}
    {H : ℂ → ℂ} {s : ℂ → ℝ} {v : ℝ → ℝ → ℂ → ℂ} {β : ℝ → ℝ → ℝ × ℝ → ℂ}
    (hZ : ∀ p ∈ R, ContDiffAt ℝ 2 Z p) (hHr : ∀ p ∈ R, DifferentiableAt ℝ H (Z p))
    (hHz : ∀ p ∈ R, dzbar H (Z p) = 0)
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
  obtain ⟨h1, h2⟩ := strip_coeff_bounds' (hZ p hp) (hHr p hp) (hHz p hp) (hs p hp) (hs0 p hp)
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

theorem contDiffOn_twistedField' {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hH : ContDiffOn ℝ 1 H V) (hs : ContDiffOn ℝ 1 s V) (hv : ContDiffOn ℝ 2 v V) :
    ContDiffOn ℝ 1 (twistedField k H s v) V := by
  have hS : ContDiffOn ℝ 1 (fun w => (s w : ℂ)) V := Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  have hE : ContDiffOn ℝ 1 (fun w => cexp (-((k : ℂ) * H w))) V :=
    Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hH).neg
  exact hE.mul (hS.mul (htb_contDiffOn_dz hV hv))

theorem contDiffOn_stripTwistedCoeff' {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {Z : ℝ × ℝ → ℂ}
    {W : Set (ℝ × ℝ)} {V : Set ℂ} (hW : IsOpen W) (hV : IsOpen V) (hZ : ContDiffOn ℝ 2 Z W)
    (hZV : MapsTo Z W V) (hH : ContDiffOn ℝ 1 H V) (hs : ContDiffOn ℝ 1 s V)
    (hv : ContDiffOn ℝ 2 v V) : ContDiffOn ℝ 1 (stripTwistedCoeff k H s v Z) W := by
  have hD : ContDiffOn ℝ 1 (fun q => fderiv ℝ Z q) W := hZ.fderiv_of_isOpen hW (by norm_num)
  have hA : ContDiffOn ℝ 1 (fun q => twistedField k H s v (Z q)) W :=
    (contDiffOn_twistedField' hV hH hs hv).comp (hZ.of_le (by norm_num)) hZV
  exact contDiffOn_const.mul (hA.mul (hD.clm_apply contDiffOn_const))

universe u

variable {M : Type u} [TopologicalSpace M]

/-- **`exists_segment_strip_coeff'` with `H` only `C¹` on `V` and `∂̄H = 0` on `Z(R)`.** -/
theorem exists_segment_strip_coeff'' {d : RelativelyCompactSurfaceChart M} {g : M → ℝ}
    {ht : ℝ → ℝ} {a b η : ℝ} (hη : 0 ≤ η) {s₂ : ℝ → ℝ} {γ₂ γ₂' : ℝ → ℂ}
    {v₂ : ℝ → ℝ → ℂ → ℂ} {Z : ℝ × ℝ → ℂ} {μ : ℝ × ℝ → ℂ} {H : ℂ → ℂ} {s : ℂ → ℝ}
    {W : Set (ℝ × ℝ)} {V : Set ℂ} (hW : IsOpen W) (hV : IsOpen V)
    (hRW : Icc a b ×ˢ Icc 0 η ⊆ W) (hZ : ContDiffOn ℝ 2 Z W) (hZV : MapsTo Z W V)
    (hH : ContDiffOn ℝ 1 H V) (hHz : ∀ p ∈ Icc a b ×ˢ Icc 0 η, dzbar H (Z p) = 0)
    (hs : ContDiffOn ℝ 1 s V)
    (hv : ∀ ε t, ContDiffOn ℝ 2 (v₂ ε t) V)
    (hs0 : ∀ p ∈ Icc a b ×ˢ Icc 0 η, 0 < s (Z p))
    (hdiv : ∀ ε t, ∀ p ∈ Icc a b ×ˢ Icc 0 η, (s (Z p) : ℂ) * Δ (v₂ ε t) (Z p) +
      2 * ((fderiv ℝ s (Z p) 1 : ℂ) * fderiv ℝ (v₂ ε t) (Z p) 1 +
        (fderiv ℝ s (Z p) I : ℂ) * fderiv ℝ (v₂ ε t) (Z p) I) = 0)
    (hμ : ∀ p ∈ Icc a b ×ˢ Icc 0 η, ∀ᶠ q in 𝓝 p,
      fderiv ℝ Z q (1, 0) * μ q = fderiv ℝ Z q (0, 1))
    (hZ0 : ∀ x ∈ Icc a b, Z (x, 0) = γ₂ x) (hZx : ∀ x ∈ Icc a b, fderiv ℝ Z (x, 0) (1, 0) = γ₂' x)
    (hsγ : ∀ x ∈ Icc a b, s (γ₂ x) = s₂ x)
    (hHγ : ∀ x ∈ Icc a b, H (γ₂ x) =
      (g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ))
    {C₀ : ℝ}
    (hWb : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
      Real.exp (-((ε * t) * (H (Z p)).re)) * (s (Z p) * ‖fderiv ℝ (v₂ ε t) (Z p)‖) ≤ C₀ * t) :
    ∃ Cb : ℝ, ∃ β : ℝ → ℝ → ℝ × ℝ → ℂ, (∀ ε t, ContDiff ℝ 1 (β ε t)) ∧
      (∀ ε t, ∀ x ∈ Icc a b, β ε t (x, 0) = ((ε * t : ℝ) : ℂ)⁻¹ *
        cexp (-((ε * t : ℝ) : ℂ) *
          ((g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ))) *
        ((s₂ x : ℂ) * wirtD (fderiv ℝ (v₂ ε t) (γ₂ x)) * γ₂' x)) ∧
      (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
        ‖β ε t p‖ ≤ Cb ∧
          ‖fderiv ℝ (fun q => β ε t q * μ q) p (1, 0) - fderiv ℝ (β ε t) p (0, 1)‖ ≤ Cb) := by
  obtain ⟨CZ, Cs, hCZ, hCs, hZb, hsd⟩ := exists_strip_constants
    (isCompact_Icc.prod isCompact_Icc) hW hV hRW hZ hZV hs hs0
  set R := Icc a b ×ˢ Icc 0 η
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨χ, K', hχ, hK'c, hK'W, hχ1, hχ0⟩ := exists_strip_cutoff hRc hW hRW
  have hf : ∀ ε t, ContDiffOn ℝ 1 (stripTwistedCoeff (ε * t) H s (v₂ ε t) Z) W := fun ε t =>
    contDiffOn_stripTwistedCoeff' hW hV hZ hZV hH hs (hv ε t)
  have hglob := fun ε t => contDiff_cutoff_mul hW hχ hK'c hK'W hχ0 hχ1 (hf ε t)
  refine ⟨max (C₀ * CZ) (Cs * C₀ * (2 * CZ ^ 2)), fun ε t q => (χ q : ℂ) * stripTwistedCoeff (ε * t) H s (v₂ ε t) Z q,
    fun ε t => (hglob ε t).1, ?_, ?_⟩
  · refine segment_hβ_of_chart (v₂ := v₂)
      (β := fun ε t q => (χ q : ℂ) * stripTwistedCoeff (ε * t) H s (v₂ ε t) Z q)
      hZ0 hZx hsγ hHγ fun ε t x hx => ?_
    exact ((hglob ε t).2 (x, 0) ⟨hx, ⟨le_rfl, hη⟩⟩).eq_of_nhds
  · have hWo : ∀ p ∈ R, W ∈ 𝓝 p := fun p hp => hW.mem_nhds (hRW hp)
    have hVo : ∀ p ∈ R, V ∈ 𝓝 (Z p) := fun p hp => hV.mem_nhds (hZV (hRW hp))
    exact strip_hbound_of_weighted' (fun p hp => hZ.contDiffAt (hWo p hp))
      (fun p hp => (hH.contDiffAt (hVo p hp)).differentiableAt (by norm_num)) hHz
      (fun p hp => (hs.contDiffAt (hVo p hp)).differentiableAt (by norm_num))
      (fun p hp => (hs0 p hp).le)
      (fun ε t p hp => (hv ε t).contDiffAt (hVo p hp)) hdiv
      (fun ε t p hp => (hglob ε t).2 p hp) hμ hCs hCZ hsd hZb hWb

end PLaplaceGenus

#print axioms PLaplaceGenus.dzbar_neg_const_mul
#print axioms PLaplaceGenus.dzbar_twistedField'
#print axioms PLaplaceGenus.strip_coeff_bounds'
#print axioms PLaplaceGenus.strip_hbound_of_weighted'
#print axioms PLaplaceGenus.exists_segment_strip_coeff''
