import TauCeti.Analysis.Complex.Pompeiu.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# The Cauchy kernel against a cutoff derivative, as a family of bounded continuous functions

For `ψ : ℂ → ℂ` continuous with compact support and vanishing on `ball c ρ`, the functions
`z ↦ ψ z * ((z - w)⁻¹) ^ n` are bounded continuous for `w ∈ ball c ρ`. We package them as
`annKer ψ n w : ℂ →ᵇ ℂ` and prove that `w ↦ annKer ψ 1 w` is complex differentiable on
`ball c ρ` in the sup norm, with derivative `annKer ψ 2 w`.
-/

open MeasureTheory Set Metric Function Filter Topology Asymptotics
open scoped BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

/-- A continuous compactly supported function as a bounded continuous function. -/
def annBCF (g : ℂ → ℂ) (hg : Continuous g) (hc : HasCompactSupport g) : ℂ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup g hg
    (Classical.choose (hg.bounded_above_of_compact_support hc))
    (Classical.choose_spec (hg.bounded_above_of_compact_support hc))

@[simp] theorem annBCF_apply (g : ℂ → ℂ) (hg : Continuous g) (hc : HasCompactSupport g) (z : ℂ) :
    annBCF g hg hc z = g z := rfl

open Classical in
/-- The kernel `z ↦ ψ z * ((z - w)⁻¹) ^ n` as a bounded continuous function (junk `0` when it is
not continuous with compact support). -/
def annKer (ψ : ℂ → ℂ) (n : ℕ) (w : ℂ) : ℂ →ᵇ ℂ :=
  if h : Continuous (fun z => ψ z * ((z - w)⁻¹) ^ n) ∧
      HasCompactSupport (fun z => ψ z * ((z - w)⁻¹) ^ n) then
    annBCF _ h.1 h.2
  else 0

section Kernel

variable {ψ : ℂ → ℂ} {c : ℂ} {ρ : ℝ}

theorem continuous_annKerFun (hψ : Continuous ψ) (hψ0 : ∀ z ∈ ball c ρ, ψ z = 0) {w : ℂ}
    (hw : w ∈ ball c ρ) (n : ℕ) : Continuous (fun z => ψ z * ((z - w)⁻¹) ^ n) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ ball c ρ
  · have hev : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 z] fun z => ψ z * ((z - w)⁻¹) ^ n := by
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      simp [hψ0 y hy]
    exact continuousAt_const.congr hev
  · have hne : z - w ≠ 0 := by
      intro h
      apply hz
      rwa [sub_eq_zero.1 h]
    exact hψ.continuousAt.mul
      (((continuousAt_id.sub continuousAt_const).inv₀ hne).pow n)

theorem annKer_apply (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hψ0 : ∀ z ∈ ball c ρ, ψ z = 0) {w : ℂ} (hw : w ∈ ball c ρ) (n : ℕ) (z : ℂ) :
    annKer ψ n w z = ψ z * ((z - w)⁻¹) ^ n := by
  have h : Continuous (fun z => ψ z * ((z - w)⁻¹) ^ n) ∧
      HasCompactSupport (fun z => ψ z * ((z - w)⁻¹) ^ n) :=
    ⟨continuous_annKerFun hψ hψ0 hw n, hψs.mul_right⟩
  unfold annKer
  split_ifs
  rfl

/-- Points where `ψ` does not vanish are far from `closedBall c r`. -/
theorem le_norm_sub_of_ne_zero (hψ0 : ∀ z ∈ ball c ρ, ψ z = 0) {r : ℝ} {w z : ℂ}
    (hw : w ∈ closedBall c r) (hz : ψ z ≠ 0) : ρ - r ≤ ‖z - w‖ := by
  have hz' : z ∉ ball c ρ := fun h => hz (hψ0 z h)
  rw [mem_ball, not_lt] at hz'
  rw [mem_closedBall] at hw
  have := dist_triangle z w c
  rw [dist_eq_norm z w] at this
  linarith

theorem sub_inv_expansion {u h : ℂ} (hu : u ≠ 0) (huh : u - h ≠ 0) :
    (u - h)⁻¹ - u⁻¹ - h * (u⁻¹) ^ 2 = h ^ 2 / (u ^ 2 * (u - h)) := by
  field_simp
  ring

theorem hasDerivAt_annKer_of_mem (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hψ0 : ∀ z ∈ ball c ρ, ψ z = 0) {r : ℝ} (hr : r < ρ) {w : ℂ} (hw : w ∈ ball c r) :
    HasDerivAt (annKer ψ 1) (annKer ψ 2 w) w := by
  obtain ⟨B, hB⟩ := hψ.bounded_above_of_compact_support hψs
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  set δ : ℝ := ρ - r with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hball : ∀ y ∈ ball c r, y ∈ ball c ρ := fun y hy => ball_subset_ball hr.le hy
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hO : (fun h : ℂ => annKer ψ 1 (w + h) - annKer ψ 1 w - h • annKer ψ 2 w) =O[𝓝 0]
      (fun h : ℂ => h ^ 2) := by
    apply IsBigO.of_bound (B / δ ^ 3)
    have hev : ∀ᶠ h : ℂ in 𝓝 0, w + h ∈ ball c r := by
      have hc : Continuous fun h : ℂ => w + h := by fun_prop
      have := hc.continuousAt (x := 0) (isOpen_ball.mem_nhds (by simpa using hw))
      exact this
    filter_upwards [hev] with h hh
    rw [BoundedContinuousFunction.norm_le (by positivity)]
    intro z
    rw [sub_apply, sub_apply, smul_apply, annKer_apply hψ hψs hψ0 (hball _ hh),
      annKer_apply hψ hψs hψ0 (hball _ hw), annKer_apply hψ hψs hψ0 (hball _ hw), smul_eq_mul]
    by_cases hz : ψ z = 0
    · simp only [hz, zero_mul, sub_zero, mul_zero, norm_zero]
      positivity
    · have h1 := le_norm_sub_of_ne_zero hψ0 (ball_subset_closedBall hw) hz
      have h2 := le_norm_sub_of_ne_zero hψ0 (ball_subset_closedBall hh) hz
      have hu : z - w ≠ 0 := by
        intro h0; rw [h0, norm_zero] at h1; linarith
      have huh : z - w - h ≠ 0 := by
        intro h0; rw [show z - (w + h) = z - w - h by ring, h0, norm_zero] at h2; linarith
      have hexp : ψ z * ((z - (w + h))⁻¹) ^ 1 - ψ z * ((z - w)⁻¹) ^ 1 -
          h * (ψ z * ((z - w)⁻¹) ^ 2) = ψ z * (h ^ 2 / ((z - w) ^ 2 * (z - w - h))) := by
        rw [← sub_inv_expansion hu huh, show z - (w + h) = z - w - h by ring]
        ring
      rw [hexp, norm_mul, norm_div, norm_mul, norm_pow, norm_pow]
      rw [show z - (w + h) = z - w - h by ring] at h2
      have hden : δ ^ 3 ≤ ‖z - w‖ ^ 2 * ‖z - w - h‖ := by
        rw [pow_succ]
        exact mul_le_mul (pow_le_pow_left₀ hδ0.le h1 2) h2 hδ0.le (by positivity)
      calc ‖ψ z‖ * (‖h‖ ^ 2 / (‖z - w‖ ^ 2 * ‖z - w - h‖))
          ≤ B * (‖h‖ ^ 2 / δ ^ 3) := by
            apply mul_le_mul (hB z) _ (by positivity) hB0
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = B / δ ^ 3 * ‖h‖ ^ 2 := by ring
  exact hO.trans_isLittleO (isLittleO_pow_id (by norm_num))

theorem hasDerivAt_annKer (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hψ0 : ∀ z ∈ ball c ρ, ψ z = 0) {w : ℂ} (hw : w ∈ ball c ρ) :
    HasDerivAt (annKer ψ 1) (annKer ψ 2 w) w := by
  rw [mem_ball] at hw
  exact hasDerivAt_annKer_of_mem hψ hψs hψ0 (r := (dist w c + ρ) / 2) (by linarith)
    (w := w) (by rw [mem_ball]; linarith)

theorem continuousOn_annKer (hψ : Continuous ψ) (hψs : HasCompactSupport ψ)
    (hψ0 : ∀ z ∈ ball c ρ, ψ z = 0) : ContinuousOn (annKer ψ 1) (ball c ρ) :=
  fun _ hw => (hasDerivAt_annKer hψ hψs hψ0 hw).continuousAt.continuousWithinAt

end Kernel

#print axioms hasDerivAt_annKer
#print axioms continuousOn_annKer

end PLaplaceGenus
