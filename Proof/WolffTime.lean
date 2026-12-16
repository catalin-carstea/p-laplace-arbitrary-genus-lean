import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter Set
open scoped Topology
namespace PLaplaceGenus.Wolff

noncomputable def time (p φ : ℝ) : ℝ :=
  -(p / (2 * (p - 1))) * φ + ((p - 2) / (4 * (p - 1))) * Real.sin (2 * φ)
noncomputable def denom (p φ : ℝ) : ℝ := Real.cos φ ^ 2 + (p - 1) * Real.sin φ ^ 2

lemma denom_pos {p : ℝ} (hp : 1 < p) (φ : ℝ) : 0 < denom p φ := by
  have hs := Real.sin_sq_add_cos_sq φ
  have hp' : 0 < p - 1 := by linarith
  dsimp [denom]
  nlinarith [sq_nonneg (Real.sin φ), sq_nonneg (Real.cos φ), mul_nonneg hp'.le (sq_nonneg (Real.sin φ))]

lemma denom_bounds {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    0 < min 1 (p - 1) ∧ min 1 (p - 1) ≤ denom p φ ∧ denom p φ ≤ max 1 (p - 1) := by
  have hm : 0 < min 1 (p - 1) := lt_min zero_lt_one (by linarith)
  have hs := Real.sin_sq_add_cos_sq φ
  have hl1 := mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) (p - 1)) (sq_nonneg (Real.cos φ))
  have hl2 := mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) (p - 1)) (sq_nonneg (Real.sin φ))
  have hu1 := mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) (p - 1)) (sq_nonneg (Real.cos φ))
  have hu2 := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (p - 1)) (sq_nonneg (Real.sin φ))
  refine ⟨hm, ?_, ?_⟩ <;> dsimp [denom] <;> nlinarith [mul_nonneg hm.le (sq_nonneg (Real.sin φ))]

lemma time_hasDerivAt {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    HasDerivAt (time p) (-(denom p φ) / (p - 1)) φ := by
  have hn : p - 1 ≠ 0 := by linarith
  have h := ((hasDerivAt_id φ).const_mul (-(p / (2 * (p - 1))))).add
    (((hasDerivAt_id φ).const_mul 2).sin.const_mul ((p - 2) / (4 * (p - 1))))
  have hd : -(denom p φ) / (p - 1) =
      -(p / (2 * (p - 1))) * 1 + (p - 2) / (4 * (p - 1)) * (Real.cos (2 * id φ) * (2 * 1)) := by
    simp only [id_eq, mul_one, Real.cos_two_mul]
    have hs := Real.sin_sq_add_cos_sq φ
    dsimp [denom]
    field_simp
    nlinarith
  rw [hd]
  exact h

lemma time_strictAnti {p : ℝ} (hp : 1 < p) : StrictAnti (time p) :=
  strictAnti_of_hasDerivAt_neg (time_hasDerivAt hp) fun φ =>
    div_neg_of_neg_of_pos (neg_neg_of_pos (denom_pos hp φ)) (by linarith)

lemma time_smooth (p : ℝ) : ContDiff ℝ ⊤ (time p) := by
  unfold time
  fun_prop

lemma time_surjective {p : ℝ} (hp : 1 < p) : Function.Surjective (time p) := by
  let a := -(p / (2 * (p - 1)))
  let b := (p - 2) / (4 * (p - 1))
  have ha : a < 0 := by dsimp [a]; apply neg_neg_of_pos; positivity
  have hb (x : ℝ) : |b * Real.sin (2 * x)| ≤ |b| := by
    rw [abs_mul]
    calc
      _ ≤ |b| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) (abs_nonneg _)
      _ = _ := mul_one _
  have hbot : Tendsto (time p) atTop atBot := by
    apply tendsto_atBot_mono (f := fun x : ℝ => a * x + |b|) (fun x => ?_)
      (tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atTop_of_neg ha))
    have hx := (abs_le.mp (hb x)).2
    change a * x + b * Real.sin (2 * x) ≤ a * x + |b|
    linarith
  have htop : Tendsto (time p) atBot atTop := by
    apply tendsto_atTop_mono (f := fun x : ℝ => a * x - |b|) (fun x => ?_)
      (tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atBot_of_neg ha))
    have hx := (abs_le.mp (hb x)).1
    change a * x - |b| ≤ a * x + b * Real.sin (2 * x)
    linarith
  exact (time_smooth p).continuous.surjective' htop hbot

noncomputable def timeHomeomorph {p : ℝ} (hp : 1 < p) : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝᵒᵈ => time p (OrderDual.ofDual x))
    (fun _ _ h => time_strictAnti hp (OrderDual.ofDual_lt_ofDual.mpr h)) (time_surjective hp)).toHomeomorph

noncomputable def phase {p : ℝ} (hp : 1 < p) : ℝ → ℝ := (timeHomeomorph hp).symm

lemma phase_smooth {p : ℝ} (hp : 1 < p) : ContDiff ℝ ⊤ (phase hp) := by
  apply Homeomorph.contDiff_symm_deriv (timeHomeomorph hp)
    (f' := fun φ => -(denom p φ) / (p - 1))
  · intro φ
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (denom_pos hp φ)) (by linarith)).ne
  · exact time_hasDerivAt hp
  · exact time_smooth p

lemma time_phase {p : ℝ} (hp : 1 < p) (s : ℝ) : time p (phase hp s) = s :=
  (timeHomeomorph hp).apply_symm_apply s

lemma phase_time {p : ℝ} (hp : 1 < p) (φ : ℝ) : phase hp (time p φ) = φ :=
  (timeHomeomorph hp).symm_apply_apply φ

lemma phase_hasDerivAt {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (phase hp) (-(p - 1) / denom p (phase hp s)) s := by
  have hnonzero : -(denom p (phase hp s)) / (p - 1) ≠ 0 :=
    (div_neg_of_neg_of_pos (neg_neg_of_pos (denom_pos hp _)) (by linarith)).ne
  have h := HasDerivAt.of_local_left_inverse (phase_smooth hp).continuous.continuousAt
    (time_hasDerivAt hp (phase hp s)) hnonzero (Filter.Eventually.of_forall (time_phase hp))
  have hi : (-(denom p (phase hp s)) / (p - 1))⁻¹ = -(p - 1) / denom p (phase hp s) := by
    simp [div_eq_mul_inv, mul_inv_rev]; ring
  rwa [hi] at h

noncomputable def period (p : ℝ) : ℝ := Real.pi * p / (p - 1)

lemma period_pos {p : ℝ} (hp : 1 < p) : 0 < period p := by
  dsimp [period]
  positivity

lemma time_derivative_uniform_neg {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    -(denom p φ) / (p - 1) ≤ -(min 1 (p - 1) / (p - 1)) := by
  have h := (denom_bounds hp φ).2.1
  have hp' : 0 ≤ p - 1 := by linarith
  have hdiv := div_le_div_of_nonneg_right h hp'
  simpa only [neg_div] using neg_le_neg hdiv

lemma time_sub_two_pi {p : ℝ} (hp : 1 < p) (φ : ℝ) :
    time p (φ - 2 * Real.pi) = time p φ + period p := by
  have hs : Real.sin (2 * (φ - 2 * Real.pi)) = Real.sin (2 * φ) := by
    convert Real.sin_sub_int_mul_two_pi (2 * φ) 2 using 1; ring
  dsimp [time, period]
  rw [hs]
  have hn : p - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma phase_periodic {p : ℝ} (hp : 1 < p) (s : ℝ) :
    phase hp (s + period p) = phase hp s - 2 * Real.pi := by
  have h := congrArg (phase hp) (time_sub_two_pi hp (phase hp s))
  rw [phase_time, time_phase] at h
  exact h.symm

#print axioms denom_bounds
#print axioms period_pos
#print axioms time_derivative_uniform_neg
#print axioms phase_hasDerivAt
#print axioms phase_periodic
#print axioms phase_smooth
#print axioms time_surjective
#print axioms time_strictAnti
#print axioms time_smooth
end PLaplaceGenus.Wolff
