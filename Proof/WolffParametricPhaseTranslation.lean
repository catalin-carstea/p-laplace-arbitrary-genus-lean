import Proof.WolffParametricTaylorDifference
import Proof.WolffModulatedLeadingProfile

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Changing the two leading modulation parameters at a given order
changes the smooth joint leading profile by that same power. -/
theorem exists_modulatedLeadingProfile_parametric_difference {p : ℝ} (hp : 1 < p)
    (b θ u v : ℝ × P → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v) {j : ℕ} (hj : 0 < j) :
    ∃ W : ℝ × (P × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ t q s,
      Real.exp (b (t,q) + t^j*u (t,q)) * profile hp (s + (θ (t,q) + t^j*v (t,q))) -
        Real.exp (b (t,q)) * profile hp (s+θ (t,q)) = t^j*W (t,q,s) := by
  let Q := ℝ × (P × ℝ)
  let r (z : Q) : ℝ × P := (z.1,z.2.1)
  let x (z : Q) : ℝ × ℝ := (b (r z),θ (r z))
  let d (z : Q) : ℝ × ℝ := (u (r z),v (r z))
  let F (z : Q × (ℝ × ℝ)) := Real.exp z.2.1 * profile hp (z.1.2.2+z.2.2)
  have hr : ContDiff ℝ (⊤ : ℕ∞) r := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hx : ContDiff ℝ (⊤ : ℕ∞) x := (hb.comp hr).prodMk (hθ.comp hr)
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := (hu.comp hr).prodMk (hv.comp hr)
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_fst.comp contDiff_snd).exp.mul (((profile_smooth hp).of_le le_top).comp
      (((contDiff_snd.comp contDiff_snd).comp contDiff_fst).add (contDiff_snd.comp contDiff_snd)))
  obtain ⟨W,hW,he,_⟩ := exists_parametric_scaled_correction_factor F x d hF hx hd hj
  exact ⟨W,hW,fun t q s => he (t,q,s)⟩

/-- A source difference and a shift difference of the same order give
a translated-source difference with that order and a smooth factor. -/
theorem exists_jointCellTranslate_parametric_difference
    (F G A : ℝ × (P × ℝ) → ℝ) (θ δ : ℝ × P → ℝ)
    (hG : ContDiff ℝ (⊤ : ℕ∞) G) (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hδ : ContDiff ℝ (⊤ : ℕ∞) δ) {j : ℕ} (hj : 0 < j)
    (hEq : ∀ t q s, F (t,q,s) - G (t,q,s) = t^j * A (t,q,s)) :
    ∃ W : ℝ × (P × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ t q s,
      F (t,q,s+(θ (t,q)+t^j * δ (t,q))) - G (t,q,s+θ (t,q)) = t^j*W (t,q,s) := by
  let Q := ℝ × (P × ℝ)
  let r (z : Q) : ℝ × P := (z.1,z.2.1)
  let L (z : Q × ℝ) : Q := (z.1.1,z.1.2.1,z.1.2.2+z.2)
  have hr : ContDiff ℝ (⊤ : ℕ∞) r := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L :=
    (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
        ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).add contDiff_snd))
  obtain ⟨W,hW,he,_⟩ := exists_parametric_scaled_correction_factor (G ∘ L)
    (θ ∘ r) (δ ∘ r) (hG.comp hL) (hθ.comp hr) (hδ.comp hr) hj
  let S (z : Q) : Q := (z.1,z.2.1,z.2.2+(θ (r z) + z.1^j*δ (r z)))
  have hS : ContDiff ℝ (⊤ : ℕ∞) S :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add
        ((hθ.comp hr).add ((contDiff_fst.pow j).mul (hδ.comp hr)))))
  refine ⟨A ∘ S + W, (hA.comp hS).add hW, fun t q s => ?_⟩
  have h₀ := he (t,q,s)
  have h₁ := hEq t q (s+(θ (t,q)+t^j*δ (t,q)))
  change G (t,q,s+(θ (t,q)+t^j*δ (t,q))) - G (t,q,s+θ (t,q)) = t^j*W (t,q,s) at h₀
  change _ = t^j*(A (t,q,s+(θ (t,q)+t^j*δ (t,q))) + W (t,q,s))
  linear_combination h₀ + h₁

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_modulatedLeadingProfile_parametric_difference
#print axioms PLaplaceGenus.Wolff.exists_jointCellTranslate_parametric_difference
