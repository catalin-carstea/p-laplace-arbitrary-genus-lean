import Proof.WolffSlowProfileDerivative
import Proof.WolffFirstSourceCoefficient

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*}

section Directions

variable [Zero P]

/-- Extend the two slow coordinate fields to the product with the
phase line, and append the unit phase field. -/
def profileProductDirections (Y : Fin 2 → P → P) : Fin 3 → (P × ℝ) → P × ℝ :=
  ![(fun x => (Y 0 x.1,0)), (fun x => (Y 1 x.1,0)), (fun _ => (0,1))]

theorem profileProductDirections_slow (Y : Fin 2 → P → P) (i : Fin 2) :
    profileProductDirections Y i.castSucc = fun x => (Y i x.1,0) := by
  fin_cases i <;> rfl

theorem profileProductDirections_fast (Y : Fin 2 → P → P) :
    profileProductDirections Y 2 = fun _ => (0,1) := rfl

theorem profileProductDirections_periodic (Y : Fin 2 → P → P) (T : ℝ) (i : Fin 3) (q : P) :
    Periodic (fun s => profileProductDirections Y i (q,s)) T := by
  intro s
  fin_cases i <;> rfl

end Directions

variable [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem profileProductDirections_smooth (Y : Fin 2 → P → P)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i)) (i : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (profileProductDirections Y i) := by
  fin_cases i
  · exact ((hY 0).comp contDiff_fst).prodMk contDiff_const
  · exact ((hY 1).comp contDiff_fst).prodMk contDiff_const
  · exact contDiff_const

theorem profileDirection_productFast (Y : Fin 2 → P → P) {F : P × ℝ → ℝ}
    {q : P} {s : ℝ} (hF : DifferentiableAt ℝ F (q,s)) :
    profileDirection (profileProductDirections Y 2) F (q,s) = deriv (fun t => F (q,t)) s := by
  change fderiv ℝ F (q,s) (0,1) = _
  have h := HasDerivAt.prodMk (hasDerivAt_const s q) (hasDerivAt_id s)
  exact (hF.hasFDerivAt.comp_hasDerivAt s h).deriv.symm

theorem profileDirection_productFast_modulatedLeadingProfile {p : ℝ} (hp : 1 < p)
    (Y : Fin 2 → P → P) {b θ : P → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    profileDirection (profileProductDirections Y 2) (modulatedLeadingProfile hp b θ) =
      fun x => Real.exp (b x.1) * velocity hp (x.2+θ x.1) := by
  funext x
  obtain ⟨q,s⟩ := x
  rw [profileDirection_productFast Y
    ((modulatedLeadingProfile_smooth hp hb hθ).differentiable (by simp) (q,s))]
  have hd := (((profile_hasDerivAt hp (s+θ q)).comp s
    ((hasDerivAt_id s).add_const (θ q))).const_mul (Real.exp (b q))).deriv
  simpa only [Function.comp_apply, id_eq, mul_one, modulatedLeadingProfile] using hd

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.profileDirection_productFast_modulatedLeadingProfile
