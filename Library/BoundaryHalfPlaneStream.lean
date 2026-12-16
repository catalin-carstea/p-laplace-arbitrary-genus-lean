import BoundaryHalfPlaneExtension

open Complex FourierTransform MeasureTheory Filter
open scoped ComplexConjugate

noncomputable section

namespace PLaplaceGenus

private theorem angularSchwartzFourier_neg_frequency (η : SchwartzMap ℝ ℂ)
    (hη : ∀ S, conj (η S) = η S) (ξ : ℝ) :
    angularSchwartzFourier η (-ξ) = conj (angularSchwartzFourier η ξ) := by
  simp only [angularSchwartzFourier_apply, mul_neg, map_mul, map_inv₀, Complex.conj_ofReal]
  apply congrArg (fun z : ℂ => (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ * z)
  let ν := (2 * Real.pi)⁻¹ * ξ
  change (𝓕 η) (-ν) = conj ((𝓕 η) ν)
  have hFourier := SchwartzMap.fourier_coe η
  conv_lhs => change ((𝓕 η : SchwartzMap ℝ ℂ) : ℝ → ℂ) (-ν); rw [hFourier]
  conv_rhs => change conj (((𝓕 η : SchwartzMap ℝ ℂ) : ℝ → ℂ) ν); rw [hFourier]
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  apply integral_congr_ae
  exact Eventually.of_forall fun S => by
    change Complex.exp (((-2 * Real.pi * ((-ν) * S) : ℝ) : ℂ) * Complex.I) * η S =
      conj (Complex.exp (((-2 * Real.pi * (ν * S) : ℝ) : ℂ) * Complex.I) * η S)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I, hη]
    congr 2
    push_cast
    ring

/-- The decaying extension is real for real Schwartz boundary data. -/
theorem halfPlaneExtension_schwartz_conj_eq (a b c : ℝ) (η : SchwartzMap ℝ ℂ)
    (hη : ∀ S, conj (η S) = η S) (S T : ℝ) :
    conj (halfPlaneExtension a b c (angularSchwartzFourier η) S T) =
      halfPlaneExtension a b c (angularSchwartzFourier η) S T :=
  halfPlaneExtension_conj_eq a b c (angularSchwartzFourier_neg_frequency η hη) S T

/-- The physical stream function of the decaying mode. -/
def halfPlaneStreamExtension (a b c : ℝ) (g : ℝ → ℂ) (S T : ℝ) : ℂ :=
  halfPlaneExtension a b c (fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ) S T

theorem halfPlaneStreamExtension_conj_eq (a b c : ℝ) {g : ℝ → ℂ}
    (hg : ∀ ξ, g (-ξ) = conj (g ξ)) (S T : ℝ) :
    conj (halfPlaneStreamExtension a b c g S T) = halfPlaneStreamExtension a b c g S T := by
  apply halfPlaneExtension_conj_eq
  intro ξ
  rw [hg, halfPlaneStreamSymbol_neg_frequency, map_mul]

theorem halfPlaneStreamExtension_schwartz_conj_eq (a b c : ℝ) (η : SchwartzMap ℝ ℂ)
    (hη : ∀ S, conj (η S) = η S) (S T : ℝ) :
    conj (halfPlaneStreamExtension a b c (angularSchwartzFourier η) S T) =
      halfPlaneStreamExtension a b c (angularSchwartzFourier η) S T :=
  halfPlaneStreamExtension_conj_eq a b c (angularSchwartzFourier_neg_frequency η hη) S T

private theorem measurable_halfPlaneStreamSymbol (a b c : ℝ) :
    Measurable (halfPlaneStreamSymbol a b c) := by
  have hsign : Measurable Real.sign := by
    unfold Real.sign
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const)
  exact (Complex.continuous_ofReal.measurable.comp (hsign.const_mul _)).const_mul _

private theorem norm_halfPlaneStreamSymbol_le (a b c ξ : ℝ) :
    ‖halfPlaneStreamSymbol a b c ξ‖ ≤ halfPlaneDetFactor a b c := by
  have hd : 0 ≤ halfPlaneDetFactor a b c := Real.sqrt_nonneg _
  have hs : |Real.sign ξ| ≤ 1 := by
    rcases Real.sign_apply_eq ξ with h | h | h <;> rw [h] <;> norm_num
  rw [halfPlaneStreamSymbol, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hd]
  exact mul_le_of_le_one_right hd hs

private theorem integrable_halfPlaneStreamSymbol_mul (a b c : ℝ) {g : ℝ → ℂ}
    (hg : Integrable g) :
    Integrable (fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ) := by
  refine (hg.norm.const_mul (halfPlaneDetFactor a b c)).mono'
    ((measurable_halfPlaneStreamSymbol a b c).aestronglyMeasurable.mul hg.1)
    (Eventually.of_forall fun ξ => ?_)
  simpa only [Pi.mul_apply, norm_mul] using
    mul_le_mul_of_nonneg_right (norm_halfPlaneStreamSymbol_le a b c ξ) (norm_nonneg (g ξ))

/-- Physical flux in the manuscript coordinates, with tangent first and inward normal second. -/
def halfPlaneExtensionFlux (a b c : ℝ) (g : ℝ → ℂ) (S T : ℝ) : ℂ × ℂ :=
  let dS := deriv (fun s => halfPlaneExtension a b c g s T) S
  let dT := deriv (fun t => halfPlaneExtension a b c g S t) T
  ((a : ℂ) * dS + (b : ℂ) * dT, (b : ℂ) * dS + (c : ℂ) * dT)

theorem halfPlaneExtensionFlux_eq {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (S : ℝ) {T : ℝ} (hT : 0 < T) :
    halfPlaneExtensionFlux a b c g S T =
      (halfPlaneExtension a b c (fun ξ => (halfPlaneFluxSymbol a b c ξ).1 * g ξ) S T,
        halfPlaneExtension a b c (fun ξ => (halfPlaneFluxSymbol a b c ξ).2 * g ξ) S T) := by
  unfold halfPlaneExtensionFlux
  rw [(hasDerivAt_halfPlaneExtension_tangent (a := a) (b := b) hc hg hgS S hT.le).deriv,
    (hasDerivAt_halfPlaneExtension_inward hc hg hgT S hT).deriv]
  have h (u v : ℝ) :
      (u : ℂ) * halfPlaneExtension a b c (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ) S T +
      (v : ℂ) * halfPlaneExtension a b c (fun ξ => -halfPlaneDecay a b c ξ * g ξ) S T =
      halfPlaneExtension a b c (fun ξ : ℝ => ((u : ℂ) * (Complex.I * (ξ : ℂ)) +
        (v : ℂ) * (-halfPlaneDecay a b c ξ)) * g ξ) S T := by
    rw [← halfPlaneExtension_const_mul, ← halfPlaneExtension_const_mul,
      ← halfPlaneExtension_add hc (hgS.const_mul _) (hgT.const_mul _) S hT.le]
    congr 1
    funext ξ
    ring
  exact Prod.ext (h a b) (h b c)

/-- The stream derivatives give the physical flux, with the signs dictated by
the manuscript tangent and inward-normal ordering. -/
theorem halfPlaneStreamExtension_derivatives {a b c : ℝ} (hc : 0 < c)
    (hd : 0 ≤ a * c - b ^ 2) {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (S : ℝ) {T : ℝ} (hT : 0 < T) :
    (deriv (fun t => halfPlaneStreamExtension a b c g S t) T,
      -deriv (fun s => halfPlaneStreamExtension a b c g s T) S) =
      halfPlaneExtensionFlux a b c g S T := by
  let F := fun ξ => halfPlaneStreamSymbol a b c ξ * g ξ
  have hF := integrable_halfPlaneStreamSymbol_mul a b c hg
  have hFS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * F ξ) := by
    simpa only [F, mul_assoc, mul_left_comm] using integrable_halfPlaneStreamSymbol_mul a b c hgS
  have hFT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * F ξ) := by
    simpa only [F, mul_assoc, mul_left_comm] using integrable_halfPlaneStreamSymbol_mul a b c hgT
  change (deriv (fun t => halfPlaneExtension a b c F S t) T,
    -deriv (fun s => halfPlaneExtension a b c F s T) S) = _
  rw [(hasDerivAt_halfPlaneExtension_tangent (a := a) (b := b) hc hF hFS S hT.le).deriv,
    (hasDerivAt_halfPlaneExtension_inward hc hF hFT S hT).deriv, halfPlaneExtensionFlux_eq hc hg hgS hgT S hT]
  refine Prod.ext ?_ ?_
  · change halfPlaneExtension a b c (fun ξ => -halfPlaneDecay a b c ξ * F ξ) S T =
      halfPlaneExtension a b c (fun ξ => (halfPlaneFluxSymbol a b c ξ).1 * g ξ) S T
    congr 1
    funext ξ
    have h := congrArg Prod.fst (halfPlaneStreamSymbol_derivatives a b c ξ hc.ne' hd)
    change -halfPlaneDecay a b c ξ * halfPlaneStreamSymbol a b c ξ =
      (halfPlaneFluxSymbol a b c ξ).1 at h
    change -halfPlaneDecay a b c ξ * (halfPlaneStreamSymbol a b c ξ * g ξ) = _
    rw [← mul_assoc, h]
  · change -halfPlaneExtension a b c (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * F ξ) S T =
      halfPlaneExtension a b c (fun ξ => (halfPlaneFluxSymbol a b c ξ).2 * g ξ) S T
    rw [← neg_one_mul, ← halfPlaneExtension_const_mul]
    congr 1
    funext ξ
    have h := congrArg Prod.snd (halfPlaneStreamSymbol_derivatives a b c ξ hc.ne' hd)
    change _ = (halfPlaneFluxSymbol a b c ξ).2 * g ξ
    change -(Complex.I * (ξ : ℂ)) * halfPlaneStreamSymbol a b c ξ =
      (halfPlaneFluxSymbol a b c ξ).2 at h
    rw [← h]
    dsimp [F]
    ring

theorem halfPlaneExtensionFlux_outward {a b c : ℝ} (hc : 0 < c)
    {g : ℝ → ℂ} (hg : Integrable g)
    (hgS : Integrable (fun ξ : ℝ => (Complex.I * (ξ : ℂ)) * g ξ))
    (hgT : Integrable (fun ξ => -halfPlaneDecay a b c ξ * g ξ))
    (S : ℝ) {T : ℝ} (hT : 0 < T) :
    -(halfPlaneExtensionFlux a b c g S T).2 =
      halfPlaneExtension a b c (fun ξ => ((halfPlaneDetFactor a b c * |ξ| : ℝ) : ℂ) * g ξ) S T := by
  rw [halfPlaneExtensionFlux_eq hc hg hgS hgT S hT]
  simp only [halfPlaneFluxSymbol_normal a b c _ hc.ne']
  rw [← neg_one_mul, ← halfPlaneExtension_const_mul]
  congr 1
  funext ξ
  ring

end PLaplaceGenus

#print axioms PLaplaceGenus.halfPlaneExtension_schwartz_conj_eq
#print axioms PLaplaceGenus.halfPlaneStreamExtension_schwartz_conj_eq
#print axioms PLaplaceGenus.halfPlaneStreamExtension_derivatives
#print axioms PLaplaceGenus.halfPlaneExtensionFlux_outward
