import Proof.WolffTime
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Set
open scoped Topology
namespace PLaplaceGenus.Wolff

noncomputable def amplitude {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  Real.exp (((p - 2) / (2 * (p - 1))) * Real.sin (phase hp s) ^ 2)
noncomputable def profile {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  amplitude hp s * Real.cos (phase hp s)
noncomputable def velocity {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  amplitude hp s * Real.sin (phase hp s)

lemma amplitude_pos {p : ℝ} (hp : 1 < p) (s : ℝ) : 0 < amplitude hp s := Real.exp_pos _

lemma amplitude_bounds {p : ℝ} (hp : 1 < p) (s : ℝ) :
    Real.exp (-|(p - 2) / (2 * (p - 1))|) ≤ amplitude hp s ∧
    amplitude hp s ≤ Real.exp |(p - 2) / (2 * (p - 1))| := by
  let k := (p - 2) / (2 * (p - 1))
  have hs : |k * Real.sin (phase hp s) ^ 2| ≤ |k| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Real.sin (phase hp s)))]
    calc
      _ ≤ |k| * 1 := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (abs_nonneg _)
      _ = _ := mul_one _
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp hs).1, Real.exp_le_exp.mpr (abs_le.mp hs).2⟩

lemma amplitude_smooth {p : ℝ} (hp : 1 < p) : ContDiff ℝ ⊤ (amplitude hp) := by
  unfold amplitude
  exact (contDiff_const.mul (((Real.contDiff_sin.comp (phase_smooth hp)).pow 2))).exp
lemma profile_smooth {p : ℝ} (hp : 1 < p) : ContDiff ℝ ⊤ (profile hp) :=
  (amplitude_smooth hp).mul (Real.contDiff_cos.comp (phase_smooth hp))
lemma velocity_smooth {p : ℝ} (hp : 1 < p) : ContDiff ℝ ⊤ (velocity hp) :=
  (amplitude_smooth hp).mul (Real.contDiff_sin.comp (phase_smooth hp))

lemma amplitude_periodic {p : ℝ} (hp : 1 < p) (s : ℝ) :
    amplitude hp (s + period p) = amplitude hp s := by
  simp [amplitude, phase_periodic hp, Real.sin_sub_two_pi]
lemma profile_periodic {p : ℝ} (hp : 1 < p) (s : ℝ) :
    profile hp (s + period p) = profile hp s := by
  simp [profile, amplitude_periodic hp, phase_periodic hp, Real.cos_sub_two_pi]
lemma velocity_periodic {p : ℝ} (hp : 1 < p) (s : ℝ) :
    velocity hp (s + period p) = velocity hp s := by
  simp [velocity, amplitude_periodic hp, phase_periodic hp, Real.sin_sub_two_pi]

lemma profile_hasDerivAt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (profile hp) (velocity hp s) s := by
  let φ := phase hp s
  let d := denom p φ
  let k := (p - 2) / (2 * (p - 1))
  have hφ := phase_hasDerivAt hp s
  have hr := (((hφ.sin.pow 2).const_mul k).exp)
  have hw := hr.mul hφ.cos
  have hn : p - 1 ≠ 0 := by linarith
  have hd : d ≠ 0 := (denom_pos hp φ).ne'
  have hs := Real.sin_sq_add_cos_sq φ
  have halg : k * (2 * Real.sin φ * (Real.cos φ * (-(p - 1) / d))) * Real.cos φ +
       (-Real.sin φ * (-(p - 1) / d)) = Real.sin φ := by
    dsimp [k]
    field_simp [hn, hd]
    dsimp [d, denom]
    linear_combination -(p - 1) * Real.sin φ * hs
  have hf : profile hp = ((fun x => Real.exp (k * (Real.sin (phase hp x)) ^ 2)) *
      (fun x => Real.cos (phase hp x))) := by
    funext x
    rfl
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one] at hw
  rw [← hf] at hw
  have he : Real.exp (k * Real.sin φ ^ 2) *
      (k * (2 * Real.sin φ * (Real.cos φ * (-(p - 1) / d)))) * Real.cos φ +
      Real.exp (k * Real.sin φ ^ 2) * (-Real.sin φ * (-(p - 1) / d)) = velocity hp s := by
    rw [mul_assoc, ← mul_add, halg]
    rfl
  change HasDerivAt (profile hp)
    (Real.exp (k * Real.sin φ ^ 2) * (k * (2 * Real.sin φ * (Real.cos φ * (-(p - 1) / d)))) * Real.cos φ +
      Real.exp (k * Real.sin φ ^ 2) * (-Real.sin φ * (-(p - 1) / d))) s at hw
  rw [he] at hw
  exact hw

lemma phase_zero {p : ℝ} (hp : 1 < p) : phase hp 0 = 0 := by
  have h := phase_time hp 0
  simpa [time] using h

lemma profile_initial {p : ℝ} (hp : 1 < p) : profile hp 0 = 1 ∧ velocity hp 0 = 0 := by
  simp [profile, velocity, amplitude, phase_zero hp]

lemma profile_squared_norm {p : ℝ} (hp : 1 < p) (s : ℝ) :
    profile hp s ^ 2 + velocity hp s ^ 2 = amplitude hp s ^ 2 := by
  dsimp [profile, velocity]
  have ht := Real.sin_sq_add_cos_sq (phase hp s)
  nlinarith [sq_nonneg (amplitude hp s)]

lemma profile_positive_bounds {p : ℝ} (hp : 1 < p) (s : ℝ) :
    (Real.exp (-|(p - 2) / (2 * (p - 1))|)) ^ 2 ≤ profile hp s ^ 2 + velocity hp s ^ 2 ∧
    profile hp s ^ 2 + velocity hp s ^ 2 ≤ (Real.exp |(p - 2) / (2 * (p - 1))|) ^ 2 := by
  rw [profile_squared_norm hp]
  obtain ⟨hlo, hhi⟩ := amplitude_bounds hp s
  constructor <;> nlinarith [Real.exp_pos (-|(p - 2) / (2 * (p - 1))|),
    Real.exp_pos |(p - 2) / (2 * (p - 1))|, amplitude_pos hp s]

noncomputable def acceleration {p : ℝ} (hp : 1 < p) (s : ℝ) : ℝ :=
  -amplitude hp s * Real.cos (phase hp s) *
    ((p - 1) * Real.cos (phase hp s) ^ 2 + (2 * p - 3) * Real.sin (phase hp s) ^ 2) /
      denom p (phase hp s)

lemma velocity_hasDerivAt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (velocity hp) (acceleration hp s) s := by
  let φ := phase hp s
  let d := denom p φ
  let k := (p - 2) / (2 * (p - 1))
  have hφ := phase_hasDerivAt hp s
  have hr := (((hφ.sin.pow 2).const_mul k).exp)
  have hv := hr.mul hφ.sin
  have hn : p - 1 ≠ 0 := by linarith
  have hd : d ≠ 0 := (denom_pos hp φ).ne'
  have hs := Real.sin_sq_add_cos_sq φ
  have halg : k * (2 * Real.sin φ * (Real.cos φ * (-(p - 1) / d))) * Real.sin φ +
       Real.cos φ * (-(p - 1) / d) =
      -Real.cos φ * ((p - 1) * Real.cos φ ^ 2 + (2 * p - 3) * Real.sin φ ^ 2) / d := by
    dsimp [k]
    field_simp [hn, hd]
    linear_combination (p - 1) * Real.cos φ * hs
  have hf : velocity hp = ((fun x => Real.exp (k * (Real.sin (phase hp x)) ^ 2)) *
      (fun x => Real.sin (phase hp x))) := by
    funext x
    rfl
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one] at hv
  rw [← hf] at hv
  have he : Real.exp (k * Real.sin φ ^ 2) *
      (k * (2 * Real.sin φ * (Real.cos φ * (-(p - 1) / d)))) * Real.sin φ +
      Real.exp (k * Real.sin φ ^ 2) * (Real.cos φ * (-(p - 1) / d)) = acceleration hp s := by
    rw [mul_assoc, ← mul_add, halg]
    dsimp [acceleration, amplitude, φ, d, k]
    ring
  change HasDerivAt (velocity hp)
    (Real.exp (k * Real.sin φ ^ 2) * (k * (2 * Real.sin φ * (Real.cos φ * (-(p - 1) / d)))) * Real.sin φ +
      Real.exp (k * Real.sin φ ^ 2) * (Real.cos φ * (-(p - 1) / d))) s at hv
  rw [he] at hv
  exact hv

lemma amplitude_hasDerivAt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (amplitude hp)
      (-(p - 2) * Real.cos (phase hp s) * Real.sin (phase hp s) * amplitude hp s /
        denom p (phase hp s)) s := by
  let φ := phase hp s
  let d := denom p φ
  let k := (p - 2) / (2 * (p - 1))
  have hφ := phase_hasDerivAt hp s
  have hr := (((hφ.sin.pow 2).const_mul k).exp)
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one] at hr
  have hn : p - 1 ≠ 0 := by linarith
  have hd : d ≠ 0 := (denom_pos hp φ).ne'
  have he : Real.exp (k * Real.sin φ ^ 2) *
      (k * (2 * Real.sin φ * (Real.cos φ * (-(p - 1) / d)))) =
      -(p - 2) * Real.cos φ * Real.sin φ * Real.exp (k * Real.sin φ ^ 2) / d := by
    dsimp [k]
    field_simp
  change HasDerivAt (amplitude hp) (Real.exp (k * Real.sin φ ^ 2) *
      (k * (2 * Real.sin φ * (Real.cos φ * (-(p - 1) / d))))) s at hr
  rw [he] at hr
  exact hr

/-- The nonlinear profile equation in the manuscript normalization. -/
theorem profile_ode {p : ℝ} (hp : 1 < p) (s : ℝ) :
    (profile hp s ^ 2 + (p - 1) * velocity hp s ^ 2) * acceleration hp s +
      ((p - 1) * profile hp s ^ 2 + (2 * p - 3) * velocity hp s ^ 2) * profile hp s = 0 := by
  have hd : denom p (phase hp s) ≠ 0 := (denom_pos hp _).ne'
  dsimp [profile, velocity, acceleration]
  field_simp
  dsimp [denom]
  ring

/-- The nonzero Wronskian from the polar construction. -/
theorem profile_wronskian {p : ℝ} (hp : 1 < p) (s : ℝ) :
    profile hp s * acceleration hp s - velocity hp s ^ 2 =
      -(p - 1) * amplitude hp s ^ 2 / denom p (phase hp s) := by
  have hd : denom p (phase hp s) ≠ 0 := (denom_pos hp _).ne'
  have ht := Real.sin_sq_add_cos_sq (phase hp s)
  dsimp [profile, velocity, acceleration]
  field_simp
  dsimp [denom]
  linear_combination -(p - 1) * amplitude hp s ^ 2 * (Real.sin (phase hp s) ^ 2 + Real.cos (phase hp s) ^ 2 + 1) * ht

#print axioms amplitude_hasDerivAt
#print axioms profile_ode
#print axioms profile_wronskian
#print axioms velocity_hasDerivAt
#print axioms profile_positive_bounds
#print axioms profile_hasDerivAt
#print axioms profile_periodic
#print axioms amplitude_bounds
end PLaplaceGenus.Wolff
