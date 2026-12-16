import Proof.WolffComplementaryRecursion
import Proof.WolffParametricProfileResidual
import Proof.WolffParametricScaledCorrector

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "X" => (P × ℝ)

/-- Apply the same finite complementary recursion for each auxiliary
parameter, keeping the slow differentiation on its parameter fiber. -/
noncomputable def parametricComplementaryProfile {p : ℝ} (hp : 1 < p)
    (J : E → E) (ℓ : P → Fin 2 → ℝ) (Y : Fin 3 → X → X)
    (b θ : ℝ × P → ℝ) (n : ℕ) (z : ℝ × (ℝ × X)) : ℝ :=
  complementaryProfileRecursion hp J ℓ Y (b.curry z.1) (θ.curry z.1) n z.2

/-- Every finite correction vanishes at zero wavelength, with the slow
amplitude and phase taken at the independently frozen parameter. -/
theorem parametricComplementaryProfile_wavelength_zero {p : ℝ} (hp : 1 < p)
    (J : E → E) (ℓ : P → Fin 2 → ℝ) (Y : Fin 3 → X → X)
    (b θ : ℝ × P → ℝ) (n : ℕ) (t : ℝ) :
    ((parametricComplementaryProfile hp J ℓ Y b θ n).curry t).curry 0 =
      modulatedLeadingProfile hp (b.curry t) (θ.curry t) := by
  funext z
  induction n with
  | zero => rfl
  | succ n ih =>
    change complementaryProfileRecursion hp J ℓ Y (b.curry t) (θ.curry t) (n + 1) (0,z) = _
    rw [complementaryProfileRecursion, addProfileCorrection,
      zero_pow (Nat.succ_ne_zero n), zero_mul, add_zero]
    exact ih

set_option maxHeartbeats 1000000 in
/-- The deterministic finite recursion is jointly smooth and periodic,
including in a parameter which is frozen during the recursion. -/
theorem parametricComplementaryProfile_regular {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 3 → X → X) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hYper : ∀ i q, Periodic (fun s => Y i (q,s)) (period p))
    (b θ : ℝ × P → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (n : ℕ) :
    let V := parametricComplementaryProfile hp J ℓ Y b θ n
    ContDiff ℝ (⊤ : ℕ∞) V ∧ ∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p) := by
  let L (z : ℝ × (ℝ × X)) : (ℝ × P) × ℝ := ((z.1,z.2.2.1),z.2.2.2)
  have hL : ContDiff ℝ (⊤ : ℕ∞) L := by unfold L; fun_prop
  have hw : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (ℝ × X) => z.2.1) := by fun_prop
  induction n with
  | zero =>
    change ContDiff ℝ (⊤ : ℕ∞) (modulatedLeadingProfile hp b θ ∘ L) ∧ _
    refine ⟨(modulatedLeadingProfile_smooth hp hb hθ).comp hL,?_⟩
    intro t h q
    change Periodic (fun s => modulatedLeadingProfile hp b θ ((t,q),s)) (period p)
    exact modulatedLeadingProfile_periodic hp b θ (t,q)
  | succ n ih =>
    let V := parametricComplementaryProfile hp J ℓ Y b θ n
    let F (z : (ℝ × P) × ℝ) :=
      wavelengthCoefficient ((parametricProfileResidual p J ℓ Y V).curry z.1.1)
        (n+1) (z.1.2,z.2)
    have hF := contDiff_parametric_wavelengthCoefficient _
      (contDiff_parametricProfileResidual p J hJ ℓ hℓ Y hY V ih.1) (n+1)
    have hFp (z : ℝ × P) : Periodic (fun s => F (z,s)) (period p) :=
      wavelengthCoefficient_periodic _ (jointProfileResidual_periodic p (period p) J ℓ Y hYper
        (V.curry z.1) (ih.2 z.1)) (n+1) z.2
    let R := scaledJointCellCorrector hp b θ F
    obtain ⟨hR,hRper⟩ := scaledJointCellCorrector_specification hp b θ F hb hθ hF hFp
    have he : parametricComplementaryProfile hp J ℓ Y b θ (n+1) =
        fun z => V z + z.2.1^(n+1) * R (L z) := rfl
    rw [he]
    refine ⟨?_,?_⟩
    · change ContDiff ℝ (⊤ : ℕ∞)
        (V + (fun z : ℝ × (ℝ × X) => z.2.1 ^ (n+1)) * (R ∘ L))
      have hV : ContDiff ℝ (⊤ : ℕ∞) V := ih.1
      exact hV.add ((hw.pow (n+1)).mul (hR.comp hL))
    intro t h q s
    change V (t,h,q,s+period p) + h^(n+1) * R ((t,q),s+period p) =
      V (t,h,q,s) + h^(n+1) * R ((t,q),s)
    have hv : V (t,h,q,s+period p) = V (t,h,q,s) := ih.2 t h q s
    have hr : R ((t,q),s+period p) = R ((t,q),s) := (hRper (t,q)).1 s
    rw [hv,hr]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.parametricComplementaryProfile_regular
#print axioms PLaplaceGenus.Wolff.parametricComplementaryProfile_wavelength_zero
