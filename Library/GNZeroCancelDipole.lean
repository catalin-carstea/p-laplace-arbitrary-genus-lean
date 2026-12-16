import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Gunning–Narasimhan E3, input T: the planar dipole

For `A, B ∈ ℂ` and radii `‖B - A‖ < r₁ < r₂` there is a function `Φ : ℂ → ℂ` which is
real smooth away from `B`, equals `(w - A)/(w - B)` on the ball `B(A, r₁)`, equals `1` outside
`B(A, r₂)` and vanishes only at `A` (`exists_planar_dipole`).

Construction: `Φ = exp (χ · log ((w - A)/(w - B)))` with a bump function `χ`, equal to `1` on
`B(A, r₁)` and supported in `B(A, r₂)`; off the segment `[A, B]` the ratio lies in the slit
plane (`ratio_mem_slitPlane`), and the segment lies in `B(A, r₁)`. This is the factor which
moves a zero of a divisor function from `B` to `A` inside one coordinate disk.
-/

noncomputable section
open Set Function Filter Topology Metric
open scoped ContDiff Topology

namespace PLaplaceGenus.GNIntegrate.GNZeroCancel

/-- Off the segment `[A, B]`, the ratio `(w - A)/(w - B)` lies in the slit plane. -/
theorem ratio_mem_slitPlane {A B w : ℂ} (hw : w ∉ segment ℝ A B) (hwB : w ≠ B) :
    (w - A) / (w - B) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  simp only [not_or, not_lt, ne_eq, not_not] at h
  obtain ⟨hre, him⟩ := h
  set z := (w - A) / (w - B)
  set t : ℝ := z.re
  have hz : z = (t : ℂ) := Complex.ext (by simp [t]) (by simp [him])
  have hwB' : w - B ≠ 0 := sub_ne_zero.mpr hwB
  have hlin : w - A = (t : ℂ) * (w - B) := by
    rw [← hz]; simp only [z]; field_simp
  have h1t : (0 : ℝ) < 1 - t := by linarith
  apply hw
  rw [segment_eq_image]
  refine ⟨-t / (1 - t), ⟨div_nonneg (by linarith) h1t.le, ?_⟩, ?_⟩
  · rw [div_le_one h1t]; linarith
  · have h1t' : ((1 - t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1t.ne'
    simp only [Complex.real_smul]
    have hw' : w * ((1 - t : ℝ) : ℂ) = A - (t : ℂ) * B := by
      push_cast; linear_combination hlin
    have h1t'' : (1 : ℂ) - (t : ℂ) ≠ 0 := by push_cast at h1t'; exact h1t'
    have : ((1 - -t / (1 - t) : ℝ) : ℂ) = 1 / ((1 - t : ℝ) : ℂ) := by
      push_cast; field_simp; ring
    rw [this]
    have : ((-t / (1 - t) : ℝ) : ℂ) = -(t : ℂ) / ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    field_simp
    linear_combination -hw'

/-- **The planar dipole.** -/
theorem exists_planar_dipole (A B : ℂ) {r₁ r₂ : ℝ} (h1 : ‖B - A‖ < r₁) (h12 : r₁ < r₂) :
    ∃ Φ : ℂ → ℂ, (∀ w, w ≠ B → ContDiffAt ℝ ∞ Φ w) ∧
      (∀ w ∈ ball A r₁, Φ w = (w - A) / (w - B)) ∧
      (∀ w, r₂ ≤ ‖w - A‖ → Φ w = 1) ∧
      (∀ w, w ≠ A → w ≠ B → Φ w ≠ 0) := by
  classical
  have hr₁ : 0 < r₁ := lt_of_le_of_lt (norm_nonneg _) h1
  let χ : ContDiffBump A := ⟨r₁, r₂, hr₁, h12⟩
  set R : ℂ → ℂ := fun w => (w - A) / (w - B)
  set Φ : ℂ → ℂ := fun w => if w ∈ ball A r₁ then R w else
    Complex.exp ((χ w : ℂ) * Complex.log (R w))
  have hB : B ∈ ball A r₁ := by rw [mem_ball, dist_eq_norm]; exact h1
  have hA : A ∈ ball A r₁ := mem_ball_self hr₁
  have hseg : segment ℝ A B ⊆ ball A r₁ := (convex_ball A r₁).segment_subset hA hB
  have hR : ∀ w, w ≠ B → ContDiffAt ℂ ∞ R w := fun w hw =>
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.sub contDiffAt_const)
      (sub_ne_zero.mpr hw)
  have hRne : ∀ w, w ≠ A → w ≠ B → R w ≠ 0 := fun w hA hB =>
    div_ne_zero (sub_ne_zero.mpr hA) (sub_ne_zero.mpr hB)
  -- on the ball, away from `A` and `B`, the two formulas agree
  have hagree : ∀ w ∈ ball A r₁, w ≠ A → w ≠ B →
      R w = Complex.exp ((χ w : ℂ) * Complex.log (R w)) := by
    intro w hw hwA hwB
    have : χ w = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hw)
    rw [this, Complex.ofReal_one, one_mul, Complex.exp_log (hRne w hwA hwB)]
  refine ⟨Φ, fun w hw => ?_, fun w hw => by simp only [Φ, R, hw, ↓reduceIte], fun w hw => ?_, fun w hwA hwB => ?_⟩
  · by_cases hwb : w ∈ ball A r₁
    · have heq : Φ =ᶠ[𝓝 w] R :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hwb) fun w' hw' => by
          simp only [Φ, hw', ↓reduceIte]
      exact ((hR w hw).restrict_scalars ℝ).congr_of_eventuallyEq heq
    · have hwA : w ≠ A := fun h => hwb (h ▸ hA)
      have hns : w ∉ segment ℝ A B := fun h => hwb (hseg h)
      have hopen : IsOpen ({A, B}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
      have hmem : w ∈ ({A, B}ᶜ : Set ℂ) := by simp [hwA, hw]
      have heq : Φ =ᶠ[𝓝 w] fun w => Complex.exp ((χ w : ℂ) * Complex.log (R w)) := by
        refine Filter.eventuallyEq_of_mem (hopen.mem_nhds hmem) fun w' hw' => ?_
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hw'
        by_cases hb' : w' ∈ ball A r₁
        · simp only [Φ, hb', ↓reduceIte]
          exact hagree w' hb' hw'.1 hw'.2
        · simp only [Φ, hb', ↓reduceIte]
      refine ContDiffAt.congr_of_eventuallyEq ?_ heq
      have hlog0 : ContDiffAt ℂ ∞ Complex.log (R w) :=
        Complex.contDiffAt_log (ratio_mem_slitPlane hns hw)
      have hlog : ContDiffAt ℝ ∞ (Complex.log ∘ R) w :=
        (hlog0.comp w (hR w hw)).restrict_scalars ℝ
      have hχ : ContDiffAt ℝ ∞ (fun w => (χ w : ℂ)) w :=
        (Complex.ofRealCLM.contDiff.comp χ.contDiff).contDiffAt
      have hexp : ContDiff ℝ ∞ Complex.exp :=
        (Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ
      exact hexp.contDiffAt.comp w (hχ.mul hlog)
  · have hwb : w ∉ ball A r₁ := by
      rw [mem_ball, dist_eq_norm, not_lt]; linarith
    have hχ0 : χ w = 0 := χ.zero_of_le_dist (by rw [dist_eq_norm]; exact hw)
    simp only [Φ, hwb, ↓reduceIte, hχ0, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  · by_cases hwb : w ∈ ball A r₁
    · simp only [Φ, hwb, ↓reduceIte]
      exact hRne w hwA hwB
    · simp only [Φ, hwb, ↓reduceIte]
      exact Complex.exp_ne_zero _

end PLaplaceGenus.GNIntegrate.GNZeroCancel

#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.ratio_mem_slitPlane
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.exists_planar_dipole
