import StoilowCriticalWinding
import RadialGradientSmoothness

open Filter Set Function Metric unitInterval Complex
open scoped Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

/-- Multiplication by a positive real function does not change the
winding of a nonvanishing complex loop. No differentiability is
required of either loop. -/
theorem complexLoopWinding_eq_of_pointwise_positive_scale
    {f g : C(I, ℂ)} (hf : f 0 = f 1) (hg : g 0 = g 1)
    (hf₀ : ∀ t, f t ≠ 0) (hg₀ : ∀ t, g t ≠ 0)
    (h : ∀ t, ∃ a : ℝ, 0 < a ∧ f t = (a : ℂ) * g t) :
    complexLoopWinding f hf hf₀ = complexLoopWinding g hg hg₀ := by
  unfold complexLoopWinding
  apply circleWinding_eq_of_pointwise_eq
  intro t
  obtain ⟨a, ha, haeq⟩ := h t
  apply Subtype.ext
  change f t / (‖f t‖ : ℂ) = g t / (‖g t‖ : ℂ)
  rw [haeq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, Complex.ofReal_mul]
  exact mul_div_mul_left _ _ (by exact_mod_cast ha.ne')

private theorem radialGradientPower_eq_zero_iff_complex (s : ℝ) (v : ℂ) :
    radialGradientPower s v = 0 ↔ v = 0 := by
  by_cases hv : v = 0
  · simp [hv, radialGradientPower]
  · constructor
    · intro h
      exact False.elim ((smul_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) s).ne' hv) h)
    · exact fun hz => (hv hz).elim

/-- A Stoilow factorization for the conjugated natural gradient
detects negative winding of the original gradient. The radial
factor leaves both the zero set and orientation unchanged. -/
theorem exists_isolated_zero_negative_winding_of_radialNaturalGradient_Stoilow
    {U : Set ℂ} (hU : IsOpen U) {G S : ℂ → ℂ} (hG : ContinuousOn G U) (hS : Continuous S)
    (s : ℝ) (E : ℂ ≃ₜ ℂ)
    (hInf : Tendsto (fun z => E z - z) (Bornology.cobounded ℂ) (𝓝 0))
    (hHol : DifferentiableOn ℂ
      ((fun z => Complex.exp (-S z) * radialGradientPower s (G z)) ∘ E.symm) (E.symm ⁻¹' U))
    {x : ℂ} (hx : x ∈ U) (hx₀ : G x = 0) (hnz : ¬ ∀ᶠ z in 𝓝 x, G z = 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ r > 0, closedBall x r ⊆ U ∧
      (∀ z ∈ closedBall x r, G z = 0 ↔ z = x) ∧
      ∀ ρ > 0, ρ ≤ r → ∃ f : C(I, ℂ),
        (∀ t, f t = conj (G (planarCirclePath x ρ t))) ∧
        ∃ hp : f 0 = f 1, ∃ h₀ : ∀ t, f t ≠ 0, complexLoopWinding f hp h₀ = -(m : ℤ) := by
  let F := radialGradientPower s ∘ G
  have hzero (z : ℂ) : F z = 0 ↔ G z = 0 := radialGradientPower_eq_zero_iff_complex s _
  have hf₀ := (hzero x).2 hx₀
  have hfNonzero : ¬ ∀ᶠ z in 𝓝 x, F z = 0 := fun he => hnz (he.mono fun z hz => (hzero z).1 hz)
  obtain ⟨m, hm, r, hr, hrU, hZeros, hW⟩ :=
    exists_isolated_zero_negative_winding_of_Stoilow hU hS E hInf hHol hx hf₀ hfNonzero
  refine ⟨m, hm, r, hr, hrU, fun z hz => (hzero z).symm.trans (hZeros z hz), ?_⟩
  intro ρ hρ hρr
  have hPath (t : I) : planarCirclePath x ρ t ∈ closedBall x r := by
    rw [mem_closedBall, dist_planarCirclePath x hρ.le t]
    exact hρr
  have hGc : Continuous (G ∘ planarCirclePath x ρ) := continuousOn_univ.1
    (hG.comp (planarCirclePath x ρ).continuous.continuousOn (fun t _ => hrU (hPath t)))
  let g : C(I, ℂ) := ⟨fun t => conj (G (planarCirclePath x ρ t)), Complex.continuous_conj.comp hGc⟩
  have hg : g 0 = g 1 := congrArg (fun z => conj (G z)) (planarCirclePath_closed x ρ)
  obtain ⟨f, hf, hfp, hf₀, hWind⟩ := hW ρ hρ hρr
  have hG₀ (t : I) : G (planarCirclePath x ρ t) ≠ 0 := by
    intro hz
    have hFz : radialGradientPower s (G (planarCirclePath x ρ t)) = 0 := (hzero _).2 hz
    exact hf₀ t ((hf t).trans (by rw [hFz, map_zero]))
  have hg₀ (t : I) : g t ≠ 0 := (map_ne_zero_iff _ (starRingEnd ℂ).injective).2 (hG₀ t)
  refine ⟨g, fun _ => rfl, hg, hg₀, ?_⟩
  refine (complexLoopWinding_eq_of_pointwise_positive_scale hfp hg hf₀ hg₀ (fun t => ?_)).symm.trans hWind
  refine ⟨‖G (planarCirclePath x ρ t)‖ ^ s, Real.rpow_pos_of_pos (norm_pos_iff.mpr (hG₀ t)) s, ?_⟩
  rw [hf, radialGradientPower, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rfl

end PLaplaceGenus

#print axioms PLaplaceGenus.complexLoopWinding_eq_of_pointwise_positive_scale
#print axioms PLaplaceGenus.exists_isolated_zero_negative_winding_of_radialNaturalGradient_Stoilow
