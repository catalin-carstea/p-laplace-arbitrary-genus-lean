import Proof.CriticalIndexModel
import Mathlib.Analysis.Normed.Group.Bounded

open Filter Function Set Metric unitInterval
open scoped Topology

noncomputable section

namespace PLaplaceGenus

/-- A positively oriented circle in the ordered complex plane. -/
def planarCirclePath (z : ℂ) (r : ℝ) : C(I, ℂ) :=
  ⟨fun t => z + (r : ℂ) * (circleTurn 1 t : ℂ),
    continuous_const.add (continuous_const.mul (continuous_subtype_val.comp (circleTurn 1).continuous))⟩

theorem planarCirclePath_closed (z : ℂ) (r : ℝ) : planarCirclePath z r 0 = planarCirclePath z r 1 := by
  change z + (r : ℂ) * (circleTurn 1 0 : ℂ) = z + (r : ℂ) * (circleTurn 1 1 : ℂ)
  rw [Path.source, Path.target]

theorem dist_planarCirclePath (z : ℂ) {r : ℝ} (hr : 0 ≤ r) (t : I) :
    dist (planarCirclePath z r t) z = r := by
  change dist (z + (r : ℂ) * (circleTurn 1 t : ℂ)) z = r
  rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hr, Circle.norm_coe, mul_one]

private theorem planarCirclePath_ne_center (z : ℂ) {r : ℝ} (hr : 0 < r) (t : I) :
    planarCirclePath z r t ≠ z := by
  intro h
  have hd := dist_planarCirclePath z hr.le t
  rw [h, dist_self] at hd
  exact hr.ne' hd.symm

/-- The centered image of a positively oriented source circle. -/
def centeredHomeomorphCircle (E : ℂ ≃ₜ ℂ) (z : ℂ) (r : ℝ) : C(I, ℂ) :=
  ⟨fun t => E (planarCirclePath z r t) - E z, (E.continuous.comp (planarCirclePath z r).continuous).sub continuous_const⟩

theorem centeredHomeomorphCircle_closed (E : ℂ ≃ₜ ℂ) (z : ℂ) (r : ℝ) :
    centeredHomeomorphCircle E z r 0 = centeredHomeomorphCircle E z r 1 :=
  congrArg (fun y => E y - E z) (planarCirclePath_closed z r)

theorem centeredHomeomorphCircle_ne_zero (E : ℂ ≃ₜ ℂ) (z : ℂ) {r : ℝ} (hr : 0 < r) (t : I) :
    centeredHomeomorphCircle E z r t ≠ 0 := by
  intro h
  exact planarCirclePath_ne_center z hr t (E.injective (sub_eq_zero.1 h))

/-- A normalized planar homeomorphism preserves the positive local
winding at every point, by radial expansion to infinity. -/
theorem winding_of_normalized_planar_homeomorph
    (E : ℂ ≃ₜ ℂ)
    (hInf : Tendsto (fun z => E z - z) (Bornology.cobounded ℂ) (𝓝 0))
    (z : ℂ) {r : ℝ} (hr : 0 < r) :
    circleWinding (normalizedComplexLoop (centeredHomeomorphCircle E z r)
      (centeredHomeomorphCircle_closed E z r) (centeredHomeomorphCircle_ne_zero E z hr)) = 1 := by
  have hnear : ∀ᶠ y in Bornology.cobounded ℂ, ‖E y - y‖ < 1 := by
    have h := Metric.tendsto_nhds.1 hInf 1 (by norm_num)
    simpa only [dist_eq_norm, sub_zero] using h
  obtain ⟨C, _, hC⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 hnear
  let R := |C| + ‖z‖ + ‖z - E z‖ + 2
  have hR : 0 < R := by dsimp only [R]; positivity
  have hApprox (t : I) :
      ‖centeredHomeomorphCircle E z R t -
        (R : ℂ) * ((Path.refl (1 : Circle)).mul (circleTurn 1) t : ℂ)‖ < R := by
    let y := planarCirclePath z R t
    have hC' : C ≤ ‖y‖ := by
      have h := norm_sub_le y z
      rw [← dist_eq_norm, dist_planarCirclePath z hR.le t] at h
      exact (le_abs_self C).trans (by dsimp only [R] at h; linarith [norm_nonneg (z - E z)])
    have hE := hC hC'
    have hEq : centeredHomeomorphCircle E z R t -
        (R : ℂ) * ((Path.refl (1 : Circle)).mul (circleTurn 1) t : ℂ) =
        (E y - y) + (z - E z) := by
      simp only [Path.mul_apply, Path.refl_apply, one_mul]
      change E y - E z - (R : ℂ) * (circleTurn 1 t : ℂ) = _
      change E y - E z - (R : ℂ) * (circleTurn 1 t : ℂ) =
        (E y - (z + (R : ℂ) * (circleTurn 1 t : ℂ))) + (z - E z)
      ring
    rw [hEq]
    exact (norm_add_le _ _).trans_lt (by dsimp only [R]; linarith [abs_nonneg C, norm_nonneg z])
  obtain ⟨_, hLarge⟩ := winding_complex_loop_of_approximating_turn hR 1 1
    (centeredHomeomorphCircle E z R) (centeredHomeomorphCircle_closed E z R) hApprox
  let radius := fun s : I => (1 - (s : ℝ)) * r + (s : ℝ) * R
  have hPos (s : I) : 0 < radius s := by
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left r R) (sub_nonneg.mpr s.2.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right r R) s.2.1
    have hmin : min r R ≤ radius s := by dsimp only [radius]; nlinarith
    exact (lt_min hr hR).trans_le hmin
  let H₀ := fun st : I × I => centeredHomeomorphCircle E z (radius st.1) st.2
  have hH₀ : Continuous H₀ := by
    have hrad : Continuous radius := by dsimp only [radius]; fun_prop
    have hu : Continuous (fun st : I × I => (circleTurn 1 st.2 : ℂ)) :=
      (continuous_subtype_val.comp (circleTurn 1).continuous).comp continuous_snd
    change Continuous (fun st : I × I => E (z + (radius st.1 : ℂ) * (circleTurn 1 st.2 : ℂ)) - E z)
    exact (E.continuous.comp (continuous_const.add
      ((Complex.continuous_ofReal.comp (hrad.comp continuous_fst)).mul hu))).sub continuous_const
  have hHn (st : I × I) : H₀ st ≠ 0 := centeredHomeomorphCircle_ne_zero E z (hPos st.1) st.2
  let H : C(I × I, Circle) :=
    ⟨fun st => normalizeComplex (H₀ st) (hHn st), continuous_normalizeComplex H₀ hH₀ hHn⟩
  let γ := normalizedComplexLoop (centeredHomeomorphCircle E z r)
    (centeredHomeomorphCircle_closed E z r) (centeredHomeomorphCircle_ne_zero E z hr)
  let η := normalizedComplexLoop (centeredHomeomorphCircle E z R)
    (centeredHomeomorphCircle_closed E z R) (centeredHomeomorphCircle_ne_zero E z hR)
  have h0 (t : I) : H (0, t) = γ t := by
    apply Subtype.ext
    change (normalizeComplex (H₀ (0,t)) (hHn (0,t)) : ℂ) =
      (normalizeComplex (centeredHomeomorphCircle E z r t) (centeredHomeomorphCircle_ne_zero E z hr t) : ℂ)
    simp [H₀, radius]
  have h1 (t : I) : H (1, t) = η t := by
    apply Subtype.ext
    change (normalizeComplex (H₀ (1,t)) (hHn (1,t)) : ℂ) =
      (normalizeComplex (centeredHomeomorphCircle E z R t) (centeredHomeomorphCircle_ne_zero E z hR t) : ℂ)
    simp [H₀, radius]
  have hp (s : I) : H (s, 0) = H (s, 1) := by
    apply Subtype.ext
    change (normalizeComplex (H₀ (s,0)) (hHn (s,0)) : ℂ) =
      (normalizeComplex (H₀ (s,1)) (hHn (s,1)) : ℂ)
    simp [H₀, centeredHomeomorphCircle_closed]
  exact (circleWinding_free_homotopy γ η H h0 h1 hp).trans hLarge

end PLaplaceGenus

#print axioms PLaplaceGenus.winding_of_normalized_planar_homeomorph
