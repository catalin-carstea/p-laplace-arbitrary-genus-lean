import HolomorphicTraceClaimSegment

/-!
# Lemma 9, boundary step: the weighted CGO bound `e^{-εth} s |dv₁| ≤ c t`

Step 2 of the boundary estimate of Lemma 9 (`inverse-uniqueness.tex`): for the first solution
`v₁ = L(e^{τF}(a + ρ)) / s` (`L = Re` or `Im`, `τ = εt`, the CGO of `exists_surfaceCGO_of_flowRep`
read in a complex chart, with weight `h = Re F`), the weighted gradient is `O(|τ|)`:

* `cgo_weighted_deriv_le` : pointwise,
  `e^{-τ Re F} s ‖Dv₁‖ ≤ (|τ| ‖DF‖ + ‖Ds‖/s)(‖a‖ + ‖ρ‖) + ‖Da‖ + ‖Dρ‖`;
* `cgo_weighted_bound_eventually` : on a set `K` where `‖DF‖, ‖a‖, ‖Da‖, ‖Ds‖/s ≤ B`, and for
  remainders `ρ ε t` with `‖ρ‖ ≤ δ`, `‖Dρ‖ ≤ δ t` eventually (the form produced by
  `cgo_remainder_atTop`), `e^{-εt Re F} s ‖Dv₁‖ ≤ c t` on `K` for large `t`, `ε = ±1`.
-/

open Complex Filter
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- **The pointwise weighted CGO derivative bound.** For `U = e^{τF}(a + ρ)`, a real-linear
`L` with `‖L‖ ≤ 1` and `s > 0`:
`e^{-τ Re F} s ‖D(L U / s)‖ ≤ (|τ| ‖DF‖ + ‖Ds‖/s)(‖a‖ + ‖ρ‖) + ‖Da‖ + ‖Dρ‖`. -/
theorem cgo_weighted_deriv_le {F a ρ : ℂ → ℂ} {s : ℂ → ℝ} (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {τ : ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z) (ha : DifferentiableAt ℝ a z)
    (hρ : DifferentiableAt ℝ ρ z) (hs : DifferentiableAt ℝ s z) (hs0 : 0 < s z) :
    Real.exp (-(τ * (F z).re)) *
        (s z * ‖fderiv ℝ (fun w => L (cexp ((τ : ℂ) * F w) * (a w + ρ w)) / s w) z‖) ≤
      (|τ| * ‖fderiv ℝ F z‖ + ‖fderiv ℝ s z‖ / s z) * (‖a z‖ + ‖ρ z‖) +
        (‖fderiv ℝ a z‖ + ‖fderiv ℝ ρ z‖) := by
  set e : ℂ → ℂ := fun w => cexp ((τ : ℂ) * F w)
  set G : ℂ → ℂ := fun w => a w + ρ w
  set U : ℂ → ℂ := fun w => e w * G w
  set v : ℂ → ℝ := fun w => L (U w) / s w
  have hE : HasFDerivAt e (e z • ((τ : ℂ) • fderiv ℝ F z)) z :=
    (hF.hasFDerivAt.const_mul (τ : ℂ)).cexp
  have hG : HasFDerivAt G (fderiv ℝ a z + fderiv ℝ ρ z) z := ha.hasFDerivAt.add hρ.hasFDerivAt
  have hU : HasFDerivAt U (e z • (fderiv ℝ a z + fderiv ℝ ρ z) +
      G z • (e z • ((τ : ℂ) • fderiv ℝ F z))) z := hE.mul hG
  have hLU : HasFDerivAt (fun w => L (U w)) (L.comp (e z • (fderiv ℝ a z + fderiv ℝ ρ z) +
      G z • (e z • ((τ : ℂ) • fderiv ℝ F z)))) z := L.hasFDerivAt.comp z hU
  have hv : DifferentiableAt ℝ v z := by
    have h := hLU.differentiableAt.mul (hs.inv hs0.ne')
    convert h using 1
    funext w; simp [v, div_eq_mul_inv]
  have hvs : HasFDerivAt (fun w => v w * s w) (v z • fderiv ℝ s z + s z • fderiv ℝ v z) z := by
    have := hv.hasFDerivAt.mul hs.hasFDerivAt
    convert this using 1
  have hev : (fun w => v w * s w) =ᶠ[𝓝 z] fun w => L (U w) := by
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hs0)] with w hw
    simp only [v]; field_simp
  have heq := (hvs.congr_of_eventuallyEq hev.symm).unique hLU
  have hEn : ‖e z‖ = Real.exp (τ * (F z).re) := by
    simp only [e, Complex.norm_exp]; simp
  have hsv : s z • fderiv ℝ v z = L.comp (e z • (fderiv ℝ a z + fderiv ℝ ρ z) +
      G z • (e z • ((τ : ℂ) • fderiv ℝ F z))) - v z • fderiv ℝ s z := by
    rw [← heq]; abel
  have hnorm : s z * ‖fderiv ℝ v z‖ ≤ ‖e z‖ * (‖fderiv ℝ a z‖ + ‖fderiv ℝ ρ z‖) +
      ‖G z‖ * (‖e z‖ * (|τ| * ‖fderiv ℝ F z‖)) + |v z| * ‖fderiv ℝ s z‖ := by
    have h1 : s z * ‖fderiv ℝ v z‖ = ‖s z • fderiv ℝ v z‖ := by
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
    rw [h1, hsv]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (L.opNorm_comp_le _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul]; gcongr; exact norm_add_le _ _
      · rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs]
  have hvz : |v z| * s z ≤ ‖e z‖ * ‖G z‖ := by
    have : |v z| * s z = |L (U z)| := by
      simp only [v, abs_div, abs_of_pos hs0]; field_simp
    rw [this]
    calc |L (U z)| = ‖L (U z)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L‖ * ‖U z‖ := L.le_opNorm _
      _ ≤ 1 * ‖U z‖ := by gcongr
      _ = ‖e z‖ * ‖G z‖ := by simp [U]
  have hGn : ‖G z‖ ≤ ‖a z‖ + ‖ρ z‖ := norm_add_le _ _
  have hX : Real.exp (-(τ * (F z).re)) * ‖e z‖ = 1 := by
    rw [hEn, ← Real.exp_add]; simp
  have hvs' : |v z| * ‖fderiv ℝ s z‖ ≤ ‖e z‖ * ‖G z‖ * (‖fderiv ℝ s z‖ / s z) := by
    rw [mul_div_assoc', le_div_iff₀ hs0]
    calc |v z| * ‖fderiv ℝ s z‖ * s z = (|v z| * s z) * ‖fderiv ℝ s z‖ := by ring
      _ ≤ ‖e z‖ * ‖G z‖ * ‖fderiv ℝ s z‖ := by gcongr
  have hpos : 0 ≤ Real.exp (-(τ * (F z).re)) := (Real.exp_pos _).le
  calc Real.exp (-(τ * (F z).re)) * (s z * ‖fderiv ℝ v z‖)
      ≤ Real.exp (-(τ * (F z).re)) * (‖e z‖ * (‖fderiv ℝ a z‖ + ‖fderiv ℝ ρ z‖) +
        ‖G z‖ * (‖e z‖ * (|τ| * ‖fderiv ℝ F z‖)) +
        ‖e z‖ * ‖G z‖ * (‖fderiv ℝ s z‖ / s z)) := by
        gcongr
        linarith
    _ = (Real.exp (-(τ * (F z).re)) * ‖e z‖) * ((|τ| * ‖fderiv ℝ F z‖ + ‖fderiv ℝ s z‖ / s z) *
        ‖G z‖ + (‖fderiv ℝ a z‖ + ‖fderiv ℝ ρ z‖)) := by ring
    _ ≤ _ := by
        rw [hX, one_mul]
        gcongr
/-- **Step 2: the weighted CGO bound, eventually in `t`.** On a set `K` where
`‖DF‖, ‖a‖, ‖Da‖, ‖Ds‖/s ≤ B` (`s > 0`), for remainders with `‖ρ ε t‖ ≤ δ` and
`‖Dρ ε t‖ ≤ δ t` on `K` eventually (each `δ > 0`, `ε = ±1`), the first solutions
`v₁ = L(e^{εtF}(a + ρ ε t)) / s` satisfy `e^{-εt Re F} s ‖Dv₁‖ ≤ c t` on `K` for large `t`. -/
theorem cgo_weighted_bound_eventually {F a : ℂ → ℂ} {s : ℂ → ℝ} {ρ : ℝ → ℝ → ℂ → ℂ}
    (L : ℂ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) {K : Set ℂ} {B : ℝ}
    (hF : ∀ z ∈ K, DifferentiableAt ℝ F z) (ha : ∀ z ∈ K, DifferentiableAt ℝ a z)
    (hs : ∀ z ∈ K, DifferentiableAt ℝ s z) (hs0 : ∀ z ∈ K, 0 < s z)
    (hρ : ∀ ε t, ∀ z ∈ K, DifferentiableAt ℝ (ρ ε t) z)
    (hB : ∀ z ∈ K, ‖fderiv ℝ F z‖ ≤ B ∧ ‖a z‖ ≤ B ∧ ‖fderiv ℝ a z‖ ≤ B ∧
      ‖fderiv ℝ s z‖ / s z ≤ B)
    (hr0 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ z ∈ K, ‖ρ ε t z‖ ≤ δ)
    (hr1 : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ δ > 0, ∀ᶠ t in atTop, ∀ z ∈ K,
      ‖fderiv ℝ (ρ ε t) z‖ ≤ δ * t) :
    ∃ c : ℝ, ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ᶠ t in atTop, ∀ z ∈ K,
      Real.exp (-((ε * t) * (F z).re)) *
        (s z * ‖fderiv ℝ (fun w => L (cexp (((ε * t : ℝ) : ℂ) * F w) * (a w + ρ ε t w)) / s w)
          z‖) ≤ c * t := by
  set B' := max B 0
  refine ⟨2 * B' * (B' + 1) + B' + 1, fun ε hε => ?_⟩
  filter_upwards [hr0 ε hε 1 one_pos, hr1 ε hε 1 one_pos, eventually_ge_atTop 1]
    with t h0 h1 ht z hz
  have hτ : |ε * t| = t := by
    rw [abs_mul]; rcases hε with rfl | rfl <;> simp [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t)]
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hB z hz
  have hB1' : ‖fderiv ℝ F z‖ ≤ B' := hB1.trans (le_max_left _ _)
  have hB2' : ‖a z‖ ≤ B' := hB2.trans (le_max_left _ _)
  have hB3' : ‖fderiv ℝ a z‖ ≤ B' := hB3.trans (le_max_left _ _)
  have hB4' : ‖fderiv ℝ s z‖ / s z ≤ B' := hB4.trans (le_max_left _ _)
  have hB0 : 0 ≤ B' := le_max_right _ _
  have hρ0 := h0 z hz
  have hρ1 : ‖fderiv ℝ (ρ ε t) z‖ ≤ t := by simpa using h1 z hz
  refine (cgo_weighted_deriv_le L hL (hF z hz) (ha z hz) (hρ ε t z hz) (hs z hz)
    (hs0 z hz)).trans ?_
  rw [hτ]
  have hq : 0 ≤ ‖fderiv ℝ s z‖ / s z := div_nonneg (norm_nonneg _) (hs0 z hz).le
  have e1 : t * ‖fderiv ℝ F z‖ + ‖fderiv ℝ s z‖ / s z ≤ t * B' + B' := by gcongr
  have e2 : ‖a z‖ + ‖ρ ε t z‖ ≤ B' + 1 := by linarith
  have e3 : (t * ‖fderiv ℝ F z‖ + ‖fderiv ℝ s z‖ / s z) * (‖a z‖ + ‖ρ ε t z‖) ≤
      (t * B' + B') * (B' + 1) :=
    mul_le_mul e1 e2 (by positivity) (by positivity)
  have e4 : B' * (B' + 1) ≤ t * (B' * (B' + 1)) := le_mul_of_one_le_left (by positivity) ht
  have e5 : B' ≤ t * B' := le_mul_of_one_le_left hB0 ht
  have e6 : (t * B' + B') * (B' + 1) = t * (B' * (B' + 1)) + B' * (B' + 1) := by ring
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.cgo_weighted_deriv_le
#print axioms PLaplaceGenus.cgo_weighted_bound_eventually
