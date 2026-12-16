import Proof.ComplexSegmentWinding

open unitInterval

namespace PLaplaceGenus

/-- The antilinear term preserves winding when the complex-linear
term dominates pointwise along the loop. -/
theorem complexWinding_add_antilinear_of_dominance
    (a b f : C(I, ℂ)) (ha : a 0 = a 1) (hb : b 0 = b 1) (hf : f 0 = f 1)
    (hdom : ∀ t, ‖b t‖ < ‖a t‖) (hf0 : ∀ t, f t ≠ 0) :
    let g : C(I, ℂ) :=
      ⟨fun t => a t * f t + b t * star (f t), by fun_prop⟩
    ∃ (z : Circle) (γ : Path z z),
      (∀ t, (γ t : ℂ) = g t / ‖g t‖) ∧
      ∃ ha₀ : ∀ t, a t ≠ 0,
        circleWinding γ = circleWinding (normalizedComplexLoop a ha ha₀) +
          circleWinding (normalizedComplexLoop f hf hf0) := by
  intro g
  let c : C(I, ℂ) := ⟨fun t => a t * f t, a.continuous.mul f.continuous⟩
  have hc : c 0 = c 1 := congrArg₂ (· * ·) ha hf
  have hg : g 0 = g 1 := by
    change a 0 * f 0 + b 0 * star (f 0) = a 1 * f 1 + b 1 * star (f 1)
    rw [ha,hb,hf]
  have ha₀ (t : I) : a t ≠ 0 := norm_pos_iff.mp ((norm_nonneg (b t)).trans_lt (hdom t))
  have hseg (s t : I) : c t + (s : ℝ) • (g t - c t) ≠ 0 := by
    intro h
    have he : a t * f t = -((s : ℝ) • (b t * star (f t))) := by
      apply eq_neg_of_add_eq_zero_left
      change a t * f t + (s : ℝ) • ((a t * f t + b t * star (f t)) - a t * f t) = 0 at h
      simpa only [add_sub_cancel_left] using h
    have hnorm := congrArg norm he
    rw [norm_mul, norm_neg, norm_smul, norm_mul, norm_star, Real.norm_eq_abs,
      abs_of_nonneg s.property.1] at hnorm
    have hprod : ‖b t‖ * ‖f t‖ < ‖a t‖ * ‖f t‖ :=
      mul_lt_mul_of_pos_right (hdom t) (norm_pos_iff.mpr (hf0 t))
    have hle : (s : ℝ) * (‖b t‖ * ‖f t‖) ≤ ‖b t‖ * ‖f t‖ :=
      mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) s.property.2
    exact (not_lt_of_ge (hnorm ▸ hle)) hprod
  obtain ⟨_,z,δ,γ,hδ,hγ,hw⟩ := complex_segment_winding_eq c g hc hg hseg
  have hread (t : I) :
      δ t = ((normalizedComplexLoop a ha ha₀).mul (normalizedComplexLoop f hf hf0)) t := by
    apply Subtype.ext
    rw [hδ]
    change (a t * f t) / ‖a t * f t‖ =
      ((normalizeComplex (a t) (ha₀ t) * normalizeComplex (f t) (hf0 t) : Circle) : ℂ)
    rw [← normalizeComplex_mul]
    exact (coe_normalizeComplex _ (mul_ne_zero (ha₀ t) (hf0 t))).symm
  refine ⟨z,γ,hγ,ha₀,?_⟩
  rw [← hw, circleWinding_eq_of_pointwise_eq _ _ hread, circleWinding_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.complexWinding_add_antilinear_of_dominance
