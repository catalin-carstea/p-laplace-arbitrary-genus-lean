import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped Topology Interval
namespace PLaplaceGenus.Wolff

/-- A real function with zero derivative everywhere is constant. -/
lemma eq_initial_of_hasDerivAt_zero (f : ℝ → ℝ) (hf : ∀ x, HasDerivAt f 0 x) (x : ℝ) : f x = f 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := f) (f' := fun _ => 0) (fun t _ => hf t) (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero] at h
  linarith

/-- A nonvanishing Wronskian makes two solutions a global fundamental pair for
any scalar second-order linear equation. The proof differentiates the inverse
Wronskian coefficients and shows that they are constant. -/
theorem linearODE_fundamental_pair
    (a b y₁ y₂ u y₁' y₂' u' : ℝ → ℝ)
    (hy₁ : ∀ t, HasDerivAt y₁ (y₁' t) t)
    (hy₂ : ∀ t, HasDerivAt y₂ (y₂' t) t)
    (hu : ∀ t, HasDerivAt u (u' t) t)
    (hy₁' : ∀ t, HasDerivAt y₁' (a t * y₁' t + b t * y₁ t) t)
    (hy₂' : ∀ t, HasDerivAt y₂' (a t * y₂' t + b t * y₂ t) t)
    (hu' : ∀ t, HasDerivAt u' (a t * u' t + b t * u t) t)
    (hW : ∀ t, y₁ t * y₂' t - y₁' t * y₂ t ≠ 0) :
    ∃ c₁ c₂ : ℝ, ∀ t, u t = c₁ * y₁ t + c₂ * y₂ t := by
  let W : ℝ → ℝ := fun t => y₁ t * y₂' t - y₁' t * y₂ t
  let N₁ : ℝ → ℝ := fun t => u t * y₂' t - u' t * y₂ t
  let N₂ : ℝ → ℝ := fun t => u' t * y₁ t - u t * y₁' t
  let A₁ : ℝ → ℝ := fun t => N₁ t / W t
  let A₂ : ℝ → ℝ := fun t => N₂ t / W t
  have hWd (t : ℝ) : HasDerivAt W (a t * W t) t := by
    have h := ((hy₁ t).mul (hy₂' t)).sub ((hy₁' t).mul (hy₂ t))
    have he : (y₁' t * y₂' t + y₁ t * (a t * y₂' t + b t * y₂ t)) -
      ((a t * y₁' t + b t * y₁ t) * y₂ t + y₁' t * y₂' t) = a t * W t := by dsimp [W]; ring
    change HasDerivAt W _ t at h
    rwa [he] at h
  have hN₁d (t : ℝ) : HasDerivAt N₁ (a t * N₁ t) t := by
    have h := ((hu t).mul (hy₂' t)).sub ((hu' t).mul (hy₂ t))
    have he : (u' t * y₂' t + u t * (a t * y₂' t + b t * y₂ t)) -
      ((a t * u' t + b t * u t) * y₂ t + u' t * y₂' t) = a t * N₁ t := by dsimp [N₁]; ring
    change HasDerivAt N₁ _ t at h
    rwa [he] at h
  have hN₂d (t : ℝ) : HasDerivAt N₂ (a t * N₂ t) t := by
    have h := ((hu' t).mul (hy₁ t)).sub ((hu t).mul (hy₁' t))
    have he : ((a t * u' t + b t * u t) * y₁ t + u' t * y₁' t) -
      (u' t * y₁' t + u t * (a t * y₁' t + b t * y₁ t)) = a t * N₂ t := by dsimp [N₂]; ring
    change HasDerivAt N₂ _ t at h
    rwa [he] at h
  have hA₁ (t : ℝ) : HasDerivAt A₁ 0 t := by
    have h := (hN₁d t).div (hWd t) (hW t)
    have he : (a t * N₁ t * W t - N₁ t * (a t * W t)) / W t ^ 2 = 0 := by ring
    change HasDerivAt A₁ _ t at h
    rwa [he] at h
  have hA₂ (t : ℝ) : HasDerivAt A₂ 0 t := by
    have h := (hN₂d t).div (hWd t) (hW t)
    have he : (a t * N₂ t * W t - N₂ t * (a t * W t)) / W t ^ 2 = 0 := by ring
    change HasDerivAt A₂ _ t at h
    rwa [he] at h
  refine ⟨A₁ 0, A₂ 0, fun t => ?_⟩
  rw [← eq_initial_of_hasDerivAt_zero A₁ hA₁ t, ← eq_initial_of_hasDerivAt_zero A₂ hA₂ t]
  dsimp [A₁, A₂, N₁, N₂, W]
  have hW' : y₂' t * y₁ t - y₂ t * y₁' t ≠ 0 := by simpa [mul_comm] using hW t
  field_simp [hW']
  ring

#print axioms linearODE_fundamental_pair
end PLaplaceGenus.Wolff
