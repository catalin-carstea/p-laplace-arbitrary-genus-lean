import Proof.WolffFastResidualBase
import Proof.WolffResidualPhaseJet
import Proof.WolffCellLinearization
import Proof.WolffSmoothFlux

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The leading Wolff profile with slow logarithmic amplitude and phase. -/
noncomputable def modulatedLeadingProfile {p : ℝ} (hp : 1 < p) (b θ : P → ℝ)
    (x : P × ℝ) : ℝ :=
  Real.exp (b x.1) * profile hp (x.2 + θ x.1)

theorem modulatedLeadingProfile_smooth {p : ℝ} (hp : 1 < p) {b θ : P → ℝ}
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    ContDiff ℝ (⊤ : ℕ∞) (modulatedLeadingProfile hp b θ) :=
  (hb.exp.comp contDiff_fst).mul (((profile_smooth hp).of_le le_top).comp
    (contDiff_snd.add (hθ.comp contDiff_fst)))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem modulatedLeadingProfile_periodic {p : ℝ} (hp : 1 < p) (b θ : P → ℝ) (q : P) :
    Periodic (fun s => modulatedLeadingProfile hp b θ (q,s)) (period p) := by
  intro s
  change Real.exp (b q) * profile hp (s + period p + θ q) =
    Real.exp (b q) * profile hp (s + θ q)
  rw [add_right_comm s (period p) (θ q), profile_periodic hp]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem phaseCovector_modulatedLeadingProfile {p : ℝ} (hp : 1 < p) (b θ : P → ℝ) (q : P) :
    phaseCovector (modulatedLeadingProfile hp b θ) q =
      fun s => Real.exp (b q) • fastProfileVector hp (s + θ q) := by
  funext s
  have hd := (((profile_hasDerivAt hp (s + θ q)).comp s
    ((hasDerivAt_id s).add_const (θ q))).const_mul (Real.exp (b q))).deriv
  change deriv (fun t => modulatedLeadingProfile hp b θ (q,t)) s =
    Real.exp (b q) * (velocity hp (s + θ q) * 1) at hd
  ext i
  fin_cases i
  · rfl
  · change deriv (fun t => modulatedLeadingProfile hp b θ (q,t)) s =
      Real.exp (b q) * velocity hp (s + θ q)
    simpa only [mul_one] using hd

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem phaseCovector_eq_fastVariationVector (U : P × ℝ → ℝ) (q : P) :
    phaseCovector U q = fastVariationVector (fun s => U (q,s)) := rfl

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- One smooth flux extension works at every leading covector whenever
the slow logarithmic amplitude has a uniform lower bound. -/
theorem exists_smoothFlux_near_modulatedLeadingProfile {p : ℝ} (hp : 1 < p)
    (b θ : P → ℝ) {B : ℝ} (hb : ∀ q, B ≤ b q) :
    ∃ J : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ (⊤ : ℕ∞) J ∧
      ∀ q s, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (s+θ q))] radialPFlux p := by
  let m := Real.exp B * Real.exp (-|(p - 2) / (2 * (p - 1))|)
  have hm : 0 < m := mul_pos (Real.exp_pos _) (Real.exp_pos _)
  obtain ⟨J,hJ,hagree⟩ := exists_smooth_radialPFlux_extension (E := EuclideanSpace ℝ (Fin 2)) p
    (r := m/2) (by positivity)
  refine ⟨J,hJ,fun q s => hagree _ ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_fastProfileVector]
  have hlow : m ≤ Real.exp (b q) * amplitude hp (s+θ q) :=
    mul_le_mul (Real.exp_le_exp.mpr (hb q)) (amplitude_bounds hp (s+θ q)).1
      (Real.exp_pos _).le (Real.exp_pos _).le
  linarith

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.phaseCovector_modulatedLeadingProfile
#print axioms PLaplaceGenus.Wolff.exists_smoothFlux_near_modulatedLeadingProfile
