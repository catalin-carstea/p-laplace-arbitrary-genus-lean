import WeightedSecondAlpha
import HolomorphicTraceBoundPlanar

/-!
# Lemma 7 inputs: the conductivity field of a real solution for `σ = s²`

On surface 2 the conductivity is `σ = s²` and the field is `A = s ∂v`. For complex `v` the bound
`|∂̄A| ≤ c |A|` fails (`∂̄A = -s_z v_{z̄}`), so Lemma 7 is applied to the real and imaginary parts.

* `re_sqConductivity_div`, `im_sqConductivity_div` : the equation `s Δv + 2 ∇s · ∇v = 0`
  passes to `Re v` and `Im v`.
* `norm_dzbar_sqConductivityField_real_le` : for real `u` solving it, `A = s u_z` has
  `‖∂̄A‖ ≤ (‖s_z‖ / s) ‖A‖`.
-/

open Set Filter Function TauCeti Complex
open scoped Topology ComplexConjugate Laplacian

noncomputable section

namespace PLaplaceGenus

/-- The `ℝ`-linear map `w ↦ (Re w : ℂ)`. -/
def reToComplexCLM : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

/-- The `ℝ`-linear map `w ↦ (Im w : ℂ)`. -/
def imToComplexCLM : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.imCLM

theorem sqConductivity_div_comp_clm (l : ℂ →L[ℝ] ℂ) (f : ℂ → ℝ)
    (hl : ∀ w, l w = (f w : ℂ)) (hlin : ∀ (r : ℝ) (w : ℂ), f ((r : ℂ) * w) = r * f w)
    (hadd : ∀ w w', f (w + w') = f w + f w') (h0 : f 0 = 0)
    {s : ℂ → ℝ} {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z)
    (hdiv : (s z : ℂ) * Δ v z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ v z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ v z I) = 0) :
    (s z : ℂ) * Δ (l ∘ v) z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ (l ∘ v) z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ (l ∘ v) z I) = 0 := by
  have hΔ : Δ (l ∘ v) z = l (Δ v z) := hv.laplacian_CLM_comp_left
  have hD : ∀ u, fderiv ℝ (l ∘ v) z u = l (fderiv ℝ v z u) := fun u => by
    rw [(l.hasFDerivAt.comp z (hv.differentiableAt (by norm_num)).hasFDerivAt).fderiv]
    rfl
  rw [hΔ, hD, hD, hl, hl, hl]
  have h2 : ∀ w : ℂ, (2 : ℂ) * w = ((2 : ℝ) : ℂ) * w := fun w => by norm_num
  have key := congrArg f hdiv
  rw [hadd, hlin, h2, hlin, hadd, hlin, hlin, h0] at key
  exact_mod_cast key

/-- **The real part of a solution solves the same equation.** -/
theorem re_sqConductivity_div {s : ℂ → ℝ} {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z)
    (hdiv : (s z : ℂ) * Δ v z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ v z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ v z I) = 0) :
    let u : ℂ → ℂ := fun w => ((v w).re : ℂ)
    (s z : ℂ) * Δ u z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ u z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ u z I) = 0 :=
  sqConductivity_div_comp_clm reToComplexCLM Complex.re (fun _ => rfl)
    (fun r w => Complex.re_ofReal_mul r w) Complex.add_re Complex.zero_re hv hdiv

/-- **The imaginary part of a solution solves the same equation.** -/
theorem im_sqConductivity_div {s : ℂ → ℝ} {v : ℂ → ℂ} {z : ℂ} (hv : ContDiffAt ℝ 2 v z)
    (hdiv : (s z : ℂ) * Δ v z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ v z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ v z I) = 0) :
    let u : ℂ → ℂ := fun w => ((v w).im : ℂ)
    (s z : ℂ) * Δ u z + 2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ u z 1 +
      (fderiv ℝ s z I : ℂ) * fderiv ℝ u z I) = 0 :=
  sqConductivity_div_comp_clm imToComplexCLM Complex.im (fun _ => rfl)
    (fun r w => Complex.im_ofReal_mul r w) Complex.add_im Complex.zero_im hv hdiv

/-- **`|∂̄A| ≤ c |A|` for a real solution.** If `u` is real, `C²` at `z`, `s > 0` differentiable
at `z`, and `s Δu + 2 ∇s · ∇u = 0` at `z`, then `A = s u_z` satisfies
`‖∂̄A‖ ≤ (‖s_z‖ / s) ‖A‖` at `z` (with equality). -/
theorem norm_dzbar_sqConductivityField_real_le {s u : ℂ → ℝ} {z : ℂ}
    (hs : DifferentiableAt ℝ s z) (hs0 : 0 < s z)
    (hu : ContDiffAt ℝ 2 (fun w => (u w : ℂ)) z)
    (hdiv : (s z : ℂ) * Δ (fun w => (u w : ℂ)) z +
      2 * ((fderiv ℝ s z 1 : ℂ) * fderiv ℝ (fun w => (u w : ℂ)) z 1 +
        (fderiv ℝ s z I : ℂ) * fderiv ℝ (fun w => (u w : ℂ)) z I) = 0) :
    ‖dzbar (fun w => (s w : ℂ) * dz (fun w => (u w : ℂ)) w) z‖ ≤
      ‖dz (fun w => (s w : ℂ)) z‖ / s z *
        ‖(s z : ℂ) * dz (fun w => (u w : ℂ)) z‖ := by
  rw [dzbar_sqConductivityField hs hu hdiv, dzbar_ofReal_eq_conj_dz, norm_neg, norm_mul,
    Complex.norm_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  rw [div_mul_eq_mul_div, le_div_iff₀ hs0]
  nlinarith [norm_nonneg (dz (fun w => (s w : ℂ)) z), norm_nonneg (dz (fun w => (u w : ℂ)) z)]

end PLaplaceGenus

#print axioms PLaplaceGenus.re_sqConductivity_div
#print axioms PLaplaceGenus.im_sqConductivity_div
#print axioms PLaplaceGenus.norm_dzbar_sqConductivityField_real_le
