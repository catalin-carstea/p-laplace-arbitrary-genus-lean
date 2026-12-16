import Proof.SurfaceCriticalCounting
import Mathlib.MeasureTheory.Integral.CircleIntegral

noncomputable section

set_option maxHeartbeats 3000000

open unitInterval

namespace PLaplaceGenus

private theorem circleMap_zero_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleMap 0 r θ ≠ 0 := by
  intro h
  have he := congrArg norm h
  rw [norm_circleMap_zero, abs_of_pos hr, norm_zero] at he
  exact hr.ne' he

private def diskCirclePoint {R r : ℝ} (hr : 0 < r) (hrR : r ≤ R) (a : ℝ) (t : I) :
    {q : ℂ | ‖q‖ ≤ R ∧ q ≠ 0} :=
  ⟨circleMap 0 r ((2 * Real.pi) * (t : ℝ) + a),
    ⟨by simpa only [norm_circleMap_zero, abs_of_pos hr] using hrR,
      circleMap_zero_ne_zero hr _⟩⟩

/-- Both the starting angle and the radius may be changed in a punctured
coordinate disk. The two loops are read in the same fixed direction field. -/
theorem circleWinding_eq_puncturedDiskDirectionLoop_of_angle {R r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hrR : r ≤ R) (hsR : s ≤ R) (a : ℝ)
    (F : C({q : ℂ | ‖q‖ ≤ R ∧ q ≠ 0}, Circle)) {z : Circle} (γ : Path z z)
    (hγ : ∀ t : I, γ t = F ⟨circleMap 0 r ((2 * Real.pi) * (t : ℝ) + a),
      ⟨by simpa only [norm_circleMap_zero, abs_of_pos hr] using hrR, circleMap_zero_ne_zero hr _⟩⟩) :
    circleWinding γ = circleWinding (puncturedDiskDirectionLoop hs hsR F) := by
  let β (p : I × I) := (2 * Real.pi) * (p.2 : ℝ) + (1 - (p.1 : ℝ)) * a
  have hβ : Continuous β := by dsimp [β]; fun_prop
  let B (p : I × I) : {q : ℂ | ‖q‖ ≤ R ∧ q ≠ 0} :=
    diskCirclePoint hr hrR ((1 - (p.1 : ℝ)) * a) p.2
  have hB : Continuous B := by
    apply Continuous.subtype_mk
    change Continuous (fun p : I × I => circleMap 0 r (β p))
    exact (continuous_circleMap 0 r).comp hβ
  let H : C(I × I, Circle) := ⟨fun p => F (B p), F.continuous.comp hB⟩
  have hphase : circleWinding γ = circleWinding (puncturedDiskDirectionLoop hr hrR F) := by
    apply circleWinding_free_homotopy γ _ H
    · intro t
      rw [hγ]
      apply congrArg (fun p => F p)
      apply Subtype.ext
      change circleMap 0 r ((2 * Real.pi) * (t : ℝ) + (1 - 0) * a) = _
      simp
    · intro t
      apply congrArg (fun p => F p)
      apply Subtype.ext
      change circleMap 0 r ((2 * Real.pi) * (t : ℝ) + (1 - 1) * a) =
        r • ((circleTurn 1 t : Circle) : ℂ)
      simp [circleMap, circleTurn, Circle.coe_exp, Complex.real_smul]
    · intro v
      apply congrArg (fun p => F p)
      apply Subtype.ext
      change circleMap 0 r ((2 * Real.pi) * 0 + (1 - (v : ℝ)) * a) =
        circleMap 0 r ((2 * Real.pi) * 1 + (1 - (v : ℝ)) * a)
      simp only [mul_zero, zero_add, mul_one]
      rw [add_comm (2 * Real.pi)]
      exact (periodic_circleMap 0 r _).symm
  exact hphase.trans (puncturedDiskDirectionLoop_winding_eq hr hs hrR hsR F)

end PLaplaceGenus

#print axioms PLaplaceGenus.circleWinding_eq_puncturedDiskDirectionLoop_of_angle
