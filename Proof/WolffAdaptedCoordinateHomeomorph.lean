import Proof.WolffAdaptedMatrix

noncomputable section

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

/-- The inverse of the oscillatory triangular coordinate map, using the
original time parametrization of its angle. -/
def inverseAdaptedCoordinates {p : ℝ} (hp : 1 < p) (h : ℝ) (w : Covector) : Covector :=
  let s := time p (-(Real.sqrt (p-1) * w 1) / h)
  ![w 0 - h * Real.log (amplitude hp s), h*s]

theorem adaptedCoordinates_leftInverse {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0) :
    LeftInverse (inverseAdaptedCoordinates hp h) (adaptedCoordinates hp h) := by
  intro z
  let k := Real.sqrt (p-1)
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne'
  have hφ : -(k * (-(h) / k * phase hp (z 1 / h))) / h = phase hp (z 1 / h) := by
    field_simp
  ext i
  fin_cases i <;>
    simp only [inverseAdaptedCoordinates, adaptedCoordinates, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · change z 0 + _ - h * Real.log (amplitude hp (time p
        (-(k * (-h / k * phase hp (z 1 / h))) / h))) = z 0
    rw [hφ, time_phase, add_sub_cancel_right]
  · change h * time p (-(k * (-h / k * phase hp (z 1 / h))) / h) = z 1
    rw [hφ, time_phase, mul_comm h, div_mul_cancel₀ _ hh]

theorem adaptedCoordinates_rightInverse {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0) :
    RightInverse (inverseAdaptedCoordinates hp h) (adaptedCoordinates hp h) := by
  intro w
  let k := Real.sqrt (p-1)
  let φ := -(k * w 1) / h
  let s := time p φ
  have hk : k ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne'
  have hs : h*s/h = s := mul_comm h s ▸ mul_div_cancel_right₀ s hh
  ext i
  fin_cases i
  · change w 0 - h * Real.log (amplitude hp s) + h * Real.log (amplitude hp (h*s/h)) = w 0
    rw [hs, sub_add_cancel]
  · change -h / k * phase hp (h*s/h) = w 1
    rw [hs, show phase hp s = φ from phase_time hp φ]
    dsimp only [φ]
    field_simp

theorem contDiff_adaptedCoordinates {p : ℝ} (hp : 1 < p) (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (adaptedCoordinates hp h) := by
  apply contDiff_pi.mpr
  intro i
  let s (z : Covector) := z 1 / h
  have hcoord (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z : Covector => z j) := by fun_prop
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := (hcoord 1).div_const h
  fin_cases i
  · change ContDiff ℝ _ (fun z : Covector => z 0 + h * Real.log (amplitude hp (s z)))
    exact (hcoord 0).add (contDiff_const.mul
      ((((amplitude_smooth hp).of_le le_top).comp hs).log (fun z => (amplitude_pos hp _).ne')))
  · change ContDiff ℝ _ (fun z => (-h / Real.sqrt (p-1)) * phase hp (s z))
    exact contDiff_const.mul (((phase_smooth hp).of_le le_top).comp hs)

theorem contDiff_inverseAdaptedCoordinates {p : ℝ} (hp : 1 < p) (h : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (inverseAdaptedCoordinates hp h) := by
  apply contDiff_pi.mpr
  intro i
  let s (z : Covector) := time p (-(Real.sqrt (p-1) * z 1) / h)
  have hcoord (j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z : Covector => z j) := by fun_prop
  have hs : ContDiff ℝ (⊤ : ℕ∞) s := ((time_smooth p).of_le le_top).comp
    (((contDiff_const.mul (hcoord 1)).neg).div_const h)
  fin_cases i
  · change ContDiff ℝ _ (fun z : Covector => z 0 - h * Real.log (amplitude hp (s z)))
    exact (hcoord 0).sub (contDiff_const.mul
      ((((amplitude_smooth hp).of_le le_top).comp hs).log (fun z => (amplitude_pos hp _).ne')))
  · change ContDiff ℝ _ (fun z => h * s z)
    exact contDiff_const.mul hs

/-- For every nonzero wavelength, the oscillatory map is a global smooth
homeomorphism with a smooth explicit inverse. -/
def adaptedCoordinateHomeomorph {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0) : Covector ≃ₜ Covector where
  toFun := adaptedCoordinates hp h
  invFun := inverseAdaptedCoordinates hp h
  left_inv := adaptedCoordinates_leftInverse hp hh
  right_inv := adaptedCoordinates_rightInverse hp hh
  continuous_toFun := (contDiff_adaptedCoordinates hp h).continuous
  continuous_invFun := (contDiff_inverseAdaptedCoordinates hp h).continuous

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.adaptedCoordinateHomeomorph
