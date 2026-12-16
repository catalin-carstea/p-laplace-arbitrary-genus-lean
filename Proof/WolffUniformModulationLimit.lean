import Proof.WolffCellFluxDerivative
import Proof.WolffSmoothFlux

noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*}

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Uniform continuity at auxiliary time zero, with a fixed initial
log-amplitude on the whole extended slow-coordinate space. -/
def UniformModulationLimit (b : ℝ × P → ℝ) (b₀ : P → ℝ) : Prop :=
  ∀ ε, 0 < ε → ∀ᶠ t : ℝ in 𝓝 0, ∀ q, |b (t,q) - b₀ q| ≤ ε

theorem UniformModulationLimit.add_wavelengthPower {b : ℝ × P → ℝ} {b₀ u : P → ℝ}
    (hb : UniformModulationLimit b b₀) {j : ℕ} (hj : 0 < j)
    {M : ℝ} (hu : ∀ q, |u q| ≤ M) :
    UniformModulationLimit (fun z => b z + z.1^j * u z.2) b₀ := by
  intro ε hε
  have hcont : ContinuousAt (fun t : ℝ => |t|^j * M) 0 :=
    (continuous_abs.pow j |>.mul continuous_const).continuousAt
  have hzero : |(0 : ℝ)|^j * M = 0 := by simp [zero_pow hj.ne']
  have hsmall := hcont.tendsto.eventually (gt_mem_nhds (show |(0 : ℝ)|^j * M < ε/2 by
    rw [hzero]; positivity))
  filter_upwards [hb (ε/2) (half_pos hε),hsmall] with t ht₁ ht₂
  intro q
  have hterm : |t^j * u q| ≤ ε/2 := by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul_of_nonneg_left (hu q) (pow_nonneg (abs_nonneg t) j)).trans ht₂.le
  calc
    |b (t,q) + t^j*u q - b₀ q| = |(b (t,q) - b₀ q) + t^j*u q| := by
      congr 1
      ring
    _ ≤ ε/2 + ε/2 := (abs_add_le _ _).trans (add_le_add (ht₁ q) hterm)
    _ = ε := by ring

/-- A single smooth radial extension works in every finite perturbation
with the same uniform initial amplitude floor. -/
theorem exists_smooth_flux_for_uniformModulationLimit {p : ℝ} (hp : 1 < p)
    (b₀ : P → ℝ) (L : ℝ) (hL : ∀ q, L ≤ b₀ q) :
    ∃ J : Plane → Plane, ContDiff ℝ (⊤ : ℕ∞) J ∧
      ∀ (b θ : ℝ × P → ℝ), UniformModulationLimit b b₀ →
      ∀ᶠ t : ℝ in 𝓝 0, ∀ q s,
        J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p := by
  let r₀ := Real.exp (L-1) * Real.exp (-|(p-2)/(2*(p-1))|)
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  obtain ⟨J,hJ,hAgree⟩ := exists_smooth_radialPFlux_extension (E := Plane) p (r := r₀/2) (half_pos hr₀)
  refine ⟨J,hJ,fun b θ hb => ?_⟩
  filter_upwards [hb 1 zero_lt_one] with t ht
  intro q s
  apply hAgree
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_fastProfileVector]
  have hLower : L-1 ≤ b (t,q) := by linarith [(abs_le.mp (ht q)).1, hL q]
  have h := mul_le_mul (Real.exp_le_exp.mpr hLower) (amplitude_bounds hp (s+θ (t,q))).1
    (Real.exp_pos _).le (Real.exp_pos _).le
  exact (half_lt_self hr₀).trans_le h

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smooth_flux_for_uniformModulationLimit
