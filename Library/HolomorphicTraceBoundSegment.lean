import HolomorphicTraceBoundPlanar
import HolomorphicTraceClaimCGO
import HolomorphicTraceBoundCutoff

/-!
# The field `hbound` of `HolomorphicTraceCGOSegment` from chart data and Lemma 7

* `segment_hβ_of_chart` : the face values `hβ` of the strip coefficient
  `stripTwistedCoeff (εt) H s v₂ Z` of `B_t = (εt)⁻¹ e^{-εtH} s₂ ∂v₂`.
* `exists_segment_strip_coeff` (`'`: constants by compactness) : a globally `C¹` strip
  coefficient `β` (cutoff) with the fields `hβC`, `hβ`, `hbound`, from the chart data of surface 2,
  `div (s² ∇v₂) = 0` and the weighted bound `e^{-εt Re H} s |Dv₂| ≤ C₀ t`.
* `weighted_strip_bound_of_lemma7` : that weighted bound from the conclusion of Lemma 7
  (`weighted_gradient_bound`) and a boundary bound `≤ Cbd t`.
-/

open Set Filter Metric Topology Complex
open scoped Manifold ContDiff Laplacian

noncomputable section

namespace PLaplaceGenus

theorem wirtD_fderiv_eq_dz (f : ℂ → ℂ) (z : ℂ) : wirtD (fderiv ℝ f z) = dz f z := by
  rw [wirtD, htb_dz_eq_half_fderiv]; ring

/-- The strip coefficient of `B_t = k⁻¹ e^{-kH} s ∂v` pulled back by the strip
parametrization `Z`. -/
def stripTwistedCoeff (k : ℝ) (H : ℂ → ℂ) (s : ℂ → ℝ) (v : ℂ → ℂ) (Z : ℝ × ℝ → ℂ)
    (q : ℝ × ℝ) : ℂ :=
  (k : ℂ)⁻¹ * (twistedField k H s v (Z q) * fderiv ℝ Z q (1, 0))

theorem htb_contDiffOn_dz {v : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hv : ContDiffOn ℝ 2 v V) :
    ContDiffOn ℝ 1 (dz v) V := by
  have hD : ContDiffOn ℝ 1 (fun w => fderiv ℝ v w) V := hv.fderiv_of_isOpen hV (by norm_num)
  have e : dz v = fun w => (2 : ℂ)⁻¹ * (fderiv ℝ v w 1 - I * fderiv ℝ v w I) := by
    funext w; exact htb_dz_eq_half_fderiv v w
  rw [e]
  exact contDiffOn_const.mul ((hD.clm_apply contDiffOn_const).sub
    (contDiffOn_const.mul (hD.clm_apply contDiffOn_const)))

theorem contDiffOn_twistedField {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {V : Set ℂ} (hV : IsOpen V)
    (hH : DifferentiableOn ℂ H V) (hs : ContDiffOn ℝ 1 s V) (hv : ContDiffOn ℝ 2 v V) :
    ContDiffOn ℝ 1 (twistedField k H s v) V := by
  have hHR : ContDiffOn ℝ 1 H V := (hH.contDiffOn hV).restrict_scalars ℝ
  have hS : ContDiffOn ℝ 1 (fun w => (s w : ℂ)) V := Complex.ofRealCLM.contDiff.comp_contDiffOn hs
  have hE : ContDiffOn ℝ 1 (fun w => cexp (-((k : ℂ) * H w))) V :=
    Complex.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hHR).neg
  exact hE.mul (hS.mul (htb_contDiffOn_dz hV hv))

/-- `stripTwistedCoeff` is `C¹` where `Z` is `C²` and the chart data are regular. -/
theorem contDiffOn_stripTwistedCoeff {k : ℝ} {H v : ℂ → ℂ} {s : ℂ → ℝ} {Z : ℝ × ℝ → ℂ}
    {W : Set (ℝ × ℝ)} {V : Set ℂ} (hW : IsOpen W) (hV : IsOpen V) (hZ : ContDiffOn ℝ 2 Z W)
    (hZV : MapsTo Z W V) (hH : DifferentiableOn ℂ H V) (hs : ContDiffOn ℝ 1 s V)
    (hv : ContDiffOn ℝ 2 v V) : ContDiffOn ℝ 1 (stripTwistedCoeff k H s v Z) W := by
  have hD : ContDiffOn ℝ 1 (fun q => fderiv ℝ Z q) W := hZ.fderiv_of_isOpen hW (by norm_num)
  have hA : ContDiffOn ℝ 1 (fun q => twistedField k H s v (Z q)) W :=
    (contDiffOn_twistedField hV hH hs hv).comp (hZ.of_le (by norm_num)) hZV
  exact contDiffOn_const.mul (hA.mul (hD.clm_apply contDiffOn_const))

universe u

variable {M : Type u} [TopologicalSpace M]

/-- **The field `hβ` of `HolomorphicTraceCGOSegment` from the chart data.** If on the face
`Z(x,0) = γ₂ x`, `Z_x(x,0) = γ₂' x`, `s(γ₂ x) = s₂ x` and `H(γ₂ x) = g(S(x,0)) + i h̃(x)`, then
`β ε t = stripTwistedCoeff (εt) H s (v₂ ε t) Z` on the face has the form required by `hβ`. -/
theorem segment_hβ_of_chart {d : RelativelyCompactSurfaceChart M} {g : M → ℝ} {ht : ℝ → ℝ}
    {a b : ℝ} {s₂ : ℝ → ℝ} {γ₂ γ₂' : ℝ → ℂ} {v₂ : ℝ → ℝ → ℂ → ℂ} {Z : ℝ × ℝ → ℂ}
    {H : ℂ → ℂ} {s : ℂ → ℝ} {β : ℝ → ℝ → ℝ × ℝ → ℂ}
    (hZ0 : ∀ x ∈ Icc a b, Z (x, 0) = γ₂ x) (hZx : ∀ x ∈ Icc a b, fderiv ℝ Z (x, 0) (1, 0) = γ₂' x)
    (hs : ∀ x ∈ Icc a b, s (γ₂ x) = s₂ x)
    (hH : ∀ x ∈ Icc a b, H (γ₂ x) =
      (g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ))
    (hβ : ∀ ε t, ∀ x ∈ Icc a b, β ε t (x, 0) = stripTwistedCoeff (ε * t) H s (v₂ ε t) Z (x, 0)) :
    ∀ ε t, ∀ x ∈ Icc a b, β ε t (x, 0) = ((ε * t : ℝ) : ℂ)⁻¹ *
      cexp (-((ε * t : ℝ) : ℂ) *
        ((g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ))) *
      ((s₂ x : ℂ) * wirtD (fderiv ℝ (v₂ ε t) (γ₂ x)) * γ₂' x) := by
  intro ε t x hx
  rw [hβ ε t x hx, stripTwistedCoeff, twistedField, hZ0 x hx, hZx x hx, hs x hx, hH x hx,
    wirtD_fderiv_eq_dz]
  ring_nf


/-- **The strip coefficients of `B_t` with the fields `hβC`, `hβ`, `hbound` of
`HolomorphicTraceCGOSegment` (Lemma 9 via Lemma 7).**

Chart data of surface 2 near the face segment: an open `W ⊇ Icc a b ×ˢ Icc 0 η` of the strip, a
`C²` parametrization `Z : W → V` of an open set `V` of a complex chart of surface 2 with strip
Beltrami coefficient `μ` (`Z_x μ = Z_y`), with `Z(x,0) = γ₂ x`, `Z_x(x,0) = γ₂' x` on the face;
`H` holomorphic on `V` with `H(γ₂ x) = g(S(x,0)) + i h̃(x)`; the chart reading `s` of `s₂`
(`C¹`, `s(γ₂ x) = s₂ x`, `0 ≤ s` and `|∇s| ≤ Cs s` on `Z(R)`); the solutions `v₂ ε t` (`C²` on
`V`) of `div (s² ∇v) = 0` on `Z(R)`; `‖DZ‖ ≤ CZ` on `R`; and the weighted gradient bound of
Lemma 7 on `Z(R)`: eventually `e^{-εt Re H} s |Dv₂| ≤ C₀ t`.

Then the cutoff strip coefficients `β ε t = χ · (εt)⁻¹ e^{-εtH(Z)} s(Z) ∂v₂(Z) Z_x` are globally
`C¹`, have the face values `hβ`, and satisfy `hbound` with `Cb = max (C₀ CZ) (Cs C₀ (2 CZ²))`. -/
theorem exists_segment_strip_coeff {d : RelativelyCompactSurfaceChart M} {g : M → ℝ}
    {ht : ℝ → ℝ} {a b η : ℝ} (hη : 0 ≤ η) {s₂ : ℝ → ℝ} {γ₂ γ₂' : ℝ → ℂ}
    {v₂ : ℝ → ℝ → ℂ → ℂ} {Z : ℝ × ℝ → ℂ} {μ : ℝ × ℝ → ℂ} {H : ℂ → ℂ} {s : ℂ → ℝ}
    {W : Set (ℝ × ℝ)} {V : Set ℂ} (hW : IsOpen W) (hV : IsOpen V)
    (hRW : Icc a b ×ˢ Icc 0 η ⊆ W) (hZ : ContDiffOn ℝ 2 Z W) (hZV : MapsTo Z W V)
    (hH : DifferentiableOn ℂ H V) (hs : ContDiffOn ℝ 1 s V)
    (hv : ∀ ε t, ContDiffOn ℝ 2 (v₂ ε t) V)
    (hs0 : ∀ p ∈ Icc a b ×ˢ Icc 0 η, 0 ≤ s (Z p))
    (hdiv : ∀ ε t, ∀ p ∈ Icc a b ×ˢ Icc 0 η, (s (Z p) : ℂ) * Δ (v₂ ε t) (Z p) +
      2 * ((fderiv ℝ s (Z p) 1 : ℂ) * fderiv ℝ (v₂ ε t) (Z p) 1 +
        (fderiv ℝ s (Z p) I : ℂ) * fderiv ℝ (v₂ ε t) (Z p) I) = 0)
    (hμ : ∀ p ∈ Icc a b ×ˢ Icc 0 η, ∀ᶠ q in 𝓝 p,
      fderiv ℝ Z q (1, 0) * μ q = fderiv ℝ Z q (0, 1))
    (hZ0 : ∀ x ∈ Icc a b, Z (x, 0) = γ₂ x) (hZx : ∀ x ∈ Icc a b, fderiv ℝ Z (x, 0) (1, 0) = γ₂' x)
    (hsγ : ∀ x ∈ Icc a b, s (γ₂ x) = s₂ x)
    (hHγ : ∀ x ∈ Icc a b, H (γ₂ x) =
      (g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ))
    {Cs CZ C₀ : ℝ} (hCs : 0 ≤ Cs) (hCZ : 0 ≤ CZ)
    (hsd : ∀ p ∈ Icc a b ×ˢ Icc 0 η, ‖fderiv ℝ s (Z p)‖ ≤ Cs * s (Z p))
    (hZb : ∀ p ∈ Icc a b ×ˢ Icc 0 η, ‖fderiv ℝ Z p‖ ≤ CZ)
    (hWb : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
      Real.exp (-((ε * t) * (H (Z p)).re)) * (s (Z p) * ‖fderiv ℝ (v₂ ε t) (Z p)‖) ≤ C₀ * t) :
    ∃ β : ℝ → ℝ → ℝ × ℝ → ℂ, (∀ ε t, ContDiff ℝ 1 (β ε t)) ∧
      (∀ ε t, ∀ x ∈ Icc a b, β ε t (x, 0) = ((ε * t : ℝ) : ℂ)⁻¹ *
        cexp (-((ε * t : ℝ) : ℂ) *
          ((g (d.coordinates.symm (stripToFace (x, 0))) : ℂ) + I * (ht x : ℂ))) *
        ((s₂ x : ℂ) * wirtD (fderiv ℝ (v₂ ε t) (γ₂ x)) * γ₂' x)) ∧
      (∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ Icc a b ×ˢ Icc 0 η,
        ‖β ε t p‖ ≤ max (C₀ * CZ) (Cs * C₀ * (2 * CZ ^ 2)) ∧
          ‖fderiv ℝ (fun q => β ε t q * μ q) p (1, 0) - fderiv ℝ (β ε t) p (0, 1)‖ ≤
            max (C₀ * CZ) (Cs * C₀ * (2 * CZ ^ 2))) := by
  set R := Icc a b ×ˢ Icc 0 η
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  obtain ⟨χ, K', hχ, hK'c, hK'W, hχ1, hχ0⟩ := exists_strip_cutoff hRc hW hRW
  have hf : ∀ ε t, ContDiffOn ℝ 1 (stripTwistedCoeff (ε * t) H s (v₂ ε t) Z) W := fun ε t =>
    contDiffOn_stripTwistedCoeff hW hV hZ hZV hH hs (hv ε t)
  have hglob := fun ε t => contDiff_cutoff_mul hW hχ hK'c hK'W hχ0 hχ1 (hf ε t)
  refine ⟨fun ε t q => (χ q : ℂ) * stripTwistedCoeff (ε * t) H s (v₂ ε t) Z q,
    fun ε t => (hglob ε t).1, ?_, ?_⟩
  · refine segment_hβ_of_chart (v₂ := v₂)
      (β := fun ε t q => (χ q : ℂ) * stripTwistedCoeff (ε * t) H s (v₂ ε t) Z q)
      hZ0 hZx hsγ hHγ fun ε t x hx => ?_
    exact ((hglob ε t).2 (x, 0) ⟨hx, ⟨le_rfl, hη⟩⟩).eq_of_nhds
  · have hWo : ∀ p ∈ R, W ∈ 𝓝 p := fun p hp => hW.mem_nhds (hRW hp)
    have hVo : ∀ p ∈ R, V ∈ 𝓝 (Z p) := fun p hp => hV.mem_nhds (hZV (hRW hp))
    exact strip_hbound_of_weighted (fun p hp => hZ.contDiffAt (hWo p hp))
      (fun p hp => hH.differentiableAt (hVo p hp))
      (fun p hp => (hs.contDiffAt (hVo p hp)).differentiableAt (by norm_num)) hs0
      (fun ε t p hp => (hv ε t).contDiffAt (hVo p hp)) hdiv
      (fun ε t p hp => (hglob ε t).2 p hp) hμ hCs hCZ hsd hZb hWb

/-- **From Lemma 7 to the chart weighted bound `hWb`.** Let `Φ ε t` (on surface 2,
`Φ = e^{-εt h}|s₂ dv₂|_{g₂}`) satisfy the conclusion of Lemma 7 on `M`
(`weighted_gradient_bound`, `weighted_gradient_bound_complex`: frontier bound `S` ⇒ bound `E S`
on `M`) and the boundary estimate `Φ ≤ Cbd t` on the frontier (from the measured identity and
the CGO asymptotics). If the strip points `ψ p` lie in `M` and the chart reading is dominated,
`e^{-εt Re H(Z p)} s(Z p) |Dv(Z p)| ≤ Cg Φ(ψ p)` (`Cg` bounds the conformal factor of `g₂` in the
chart), then `hWb` holds with `C₀ = Cg (E Cbd)`. -/
theorem weighted_strip_bound_of_lemma7 {Y : Type*} {MY : Set Y} (fr : Set Y)
    {Φ : ℝ → ℝ → Y → ℝ} {E Cbd Cg : ℝ} (hCg : 0 ≤ Cg)
    (hL7 : ∀ ε t S, (∀ q ∈ fr, Φ ε t q ≤ S) → ∀ p ∈ MY, Φ ε t p ≤ E * S)
    (hbd : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ q ∈ fr, Φ ε t q ≤ Cbd * t)
    {R : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → Y} (hψ : ∀ p ∈ R, ψ p ∈ MY)
    {Z : ℝ × ℝ → ℂ} {H : ℂ → ℂ} {s : ℂ → ℝ} {v : ℝ → ℝ → ℂ → ℂ}
    (hread : ∀ ε t, ∀ p ∈ R, Real.exp (-((ε * t) * (H (Z p)).re)) *
      (s (Z p) * ‖fderiv ℝ (v ε t) (Z p)‖) ≤ Cg * Φ ε t (ψ p)) :
    ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ p ∈ R,
      Real.exp (-((ε * t) * (H (Z p)).re)) * (s (Z p) * ‖fderiv ℝ (v ε t) (Z p)‖) ≤
        Cg * (E * Cbd) * t := by
  intro ε hε
  filter_upwards [hbd ε hε] with t ht p hp
  have h := hL7 ε t (Cbd * t) ht (ψ p) (hψ p hp)
  calc _ ≤ Cg * Φ ε t (ψ p) := hread ε t p hp
    _ ≤ Cg * (E * (Cbd * t)) := by gcongr
    _ = Cg * (E * Cbd) * t := by ring

/-- **Constants by compactness.** For `Z` `C²` on an open `W ⊇ R`, `R` compact, and `s` `C¹`
on an open `V ⊇ Z(W)` with `s > 0` on `Z(R)`: bounds `‖DZ‖ ≤ CZ` and `|∇s| ≤ Cs s` on `R`. -/
theorem exists_strip_constants {R W : Set (ℝ × ℝ)} {V : Set ℂ} (hR : IsCompact R)
    (hW : IsOpen W) (hV : IsOpen V) (hRW : R ⊆ W) {Z : ℝ × ℝ → ℂ} (hZ : ContDiffOn ℝ 2 Z W)
    (hZV : MapsTo Z W V) {s : ℂ → ℝ} (hs : ContDiffOn ℝ 1 s V) (hs0 : ∀ p ∈ R, 0 < s (Z p)) :
    ∃ CZ Cs : ℝ, 0 ≤ CZ ∧ 0 ≤ Cs ∧ (∀ p ∈ R, ‖fderiv ℝ Z p‖ ≤ CZ) ∧
      ∀ p ∈ R, ‖fderiv ℝ s (Z p)‖ ≤ Cs * s (Z p) := by
  have hDZ : ContinuousOn (fun p => fderiv ℝ Z p) R :=
    ((hZ.fderiv_of_isOpen hW (m := 1) (by norm_num)).continuousOn).mono hRW
  have hZc : ContinuousOn Z R := hZ.continuousOn.mono hRW
  have hDs : ContinuousOn (fun z => fderiv ℝ s z) V :=
    (hs.fderiv_of_isOpen hV (m := 0) (by norm_num)).continuousOn
  have hq : ContinuousOn (fun p => ‖fderiv ℝ s (Z p)‖ / s (Z p)) R := by
    refine ContinuousOn.div ?_ ?_ fun p hp => (hs0 p hp).ne'
    · exact (hDs.comp hZc fun p hp => hZV (hRW hp)).norm
    · exact hs.continuousOn.comp hZc fun p hp => hZV (hRW hp)
  obtain ⟨C1, hC1⟩ := hR.exists_bound_of_continuousOn hDZ
  obtain ⟨C2, hC2⟩ := hR.exists_bound_of_continuousOn hq
  refine ⟨max C1 0, max C2 0, le_max_right _ _, le_max_right _ _,
    fun p hp => (hC1 p hp).trans (le_max_left _ _), fun p hp => ?_⟩
  have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC2 p hp))
  have hpos := hs0 p hp
  rw [div_le_iff₀ hpos] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos.le)

/-- **`exists_segment_strip_coeff` with the constants `CZ`, `Cs` discharged by compactness**
(`s > 0` on `Z(R)`). The bound `Cb` is existential, as in the structure field. -/
theorem exists_segment_strip_coeff' {d : RelativelyCompactSurfaceChart M} {g : M → ℝ}
    {ht : ℝ → ℝ} {a b η : ℝ} (hη : 0 ≤ η) {s₂ : ℝ → ℝ} {γ₂ γ₂' : ℝ → ℂ}
    {v₂ : ℝ → ℝ → ℂ → ℂ} {Z : ℝ × ℝ → ℂ} {μ : ℝ × ℝ → ℂ} {H : ℂ → ℂ} {s : ℂ → ℝ}
    {W : Set (ℝ × ℝ)} {V : Set ℂ} (hW : IsOpen W) (hV : IsOpen V)
    (hRW : Icc a b ×ˢ Icc 0 η ⊆ W) (hZ : ContDiffOn ℝ 2 Z W) (hZV : MapsTo Z W V)
    (hH : DifferentiableOn ℂ H V) (hs : ContDiffOn ℝ 1 s V)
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
  exact ⟨_, exists_segment_strip_coeff hη hW hV hRW hZ hZV hH hs hv (fun p hp => (hs0 p hp).le)
    hdiv hμ hZ0 hZx hsγ hHγ hCs hCZ hsd hZb hWb⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.wirtD_fderiv_eq_dz
#print axioms PLaplaceGenus.contDiffOn_stripTwistedCoeff
#print axioms PLaplaceGenus.segment_hβ_of_chart
#print axioms PLaplaceGenus.exists_segment_strip_coeff
#print axioms PLaplaceGenus.weighted_strip_bound_of_lemma7
#print axioms PLaplaceGenus.exists_strip_constants
#print axioms PLaplaceGenus.exists_segment_strip_coeff'
