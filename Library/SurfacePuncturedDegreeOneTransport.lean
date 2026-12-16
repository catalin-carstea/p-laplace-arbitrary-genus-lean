import Proof.SurfaceCriticalCounting

noncomputable section

set_option maxHeartbeats 1300000

open Set Function Metric unitInterval
open scoped Topology

namespace PLaplaceGenus

private theorem circleTurn_neg_one_reverse (t : I) :
    circleTurn (-1) t = (circleTurn 1).symm t := by
  change Circle.exp (((-1 : ℤ) : ℝ) * (2 * Real.pi) * (t : ℝ)) =
    Circle.exp (((1 : ℤ) : ℝ) * (2 * Real.pi) * (1 - (t : ℝ)))
  push_cast
  rw [show (1 : ℝ) * (2 * Real.pi) * (1 - (t : ℝ)) =
    (-1) * (2 * Real.pi) * (t : ℝ) + 2 * Real.pi by ring, Circle.exp_add_two_pi]

/-- A degree-one or degree-minus-one loop in a punctured coordinate disk
changes the winding of any continuous direction field by its degree. -/
theorem puncturedDiskDirectionLoop_transport_of_degree_one
    {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    (F : C({z : ℂ | ‖z‖ ≤ R ∧ z ≠ 0}, Circle))
    (w : C(I, ℂ)) (hw : w 0 = w 1) (hw₀ : ∀ t, w t ≠ 0) (hwR : ∀ t, ‖w t‖ ≤ R)
    {m : ℤ} (hm : m = 1 ∨ m = -1) (hwm : circleWinding (normalizedComplexLoop w hw hw₀) = m)
    {z : Circle} (γ : Path z z)
    (hγ : ∀ t : I, γ t = F ⟨w t,hwR t,hw₀ t⟩) :
    circleWinding γ = m * circleWinding (puncturedDiskDirectionLoop hρ hρR F) := by
  let ω := normalizedComplexLoop w hw hw₀
  let α := circleLift ω
  have hinc : α 1 - α 0 = (m : ℝ) * (2 * Real.pi) := by
    rw [show α 1 - α 0 = _ from circleWinding_increment ω,hwm]
  let r (v : I × I) := (1 - (v.1 : ℝ)) * ‖w v.2‖ + (v.1 : ℝ) * ρ
  let θ (v : I × I) := (1 - (v.1 : ℝ)) * α v.2 + (v.1 : ℝ) * ((m : ℝ) * (2 * Real.pi) * (v.2 : ℝ))
  have hr (v : I × I) : 0 < r v := convex_Ioi (0 : ℝ)
    (norm_pos_iff.mpr (hw₀ v.2)) hρ (sub_nonneg.mpr v.1.property.2) v.1.property.1 (sub_add_cancel 1 _)
  have hrR (v : I × I) : r v ≤ R := convex_Iic R
    (hwR v.2) hρR (sub_nonneg.mpr v.1.property.2) v.1.property.1 (sub_add_cancel 1 _)
  let B (v : I × I) : {z : ℂ | ‖z‖ ≤ R ∧ z ≠ 0} :=
    ⟨r v • (Circle.exp (θ v) : ℂ),by
      constructor
      · rw [norm_smul,Real.norm_of_nonneg (hr v).le,Circle.norm_coe,mul_one]
        exact hrR v
      · exact smul_ne_zero (hr v).ne' (Circle.exp (θ v)).coe_ne_zero⟩
  have hB : Continuous B := by
    apply Continuous.subtype_mk
    have hr : Continuous r := by dsimp [r]; fun_prop
    have hθ : Continuous θ := by
      dsimp only [θ]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (α.continuous.comp continuous_snd)).add (by fun_prop)
    exact hr.smul (continuous_subtype_val.comp (Circle.exp.continuous.comp hθ))
  let H : C(I × I, Circle) := ⟨fun v => F (B v),F.continuous.comp hB⟩
  have h0 (t : I) : H (0,t) = γ t := by
    rw [hγ]
    apply congrArg F
    apply Subtype.ext
    change r (0,t) • (Circle.exp (θ (0,t)) : ℂ) = w t
    have he : Circle.exp (α t) = ω t := congrFun (circleLift_spec ω) t
    have hr0 : r (0,t) = ‖w t‖ := by simp [r]
    have hθ0 : θ (0,t) = α t := by simp [θ]
    rw [hr0,hθ0,he]
    change ‖w t‖ • (normalizeComplex (w t) (hw₀ t) : ℂ) = w t
    rw [coe_normalizeComplex,Complex.real_smul]
    exact mul_div_cancel₀ _ (by exact_mod_cast (norm_pos_iff.mpr (hw₀ t)).ne')
  have hloop (s : I) : H (s,0) = H (s,1) := by
    apply congrArg F
    apply Subtype.ext
    change r (s,0) • (Circle.exp (θ (s,0)) : ℂ) =
      r (s,1) • (Circle.exp (θ (s,1)) : ℂ)
    have hr' : r (s,0) = r (s,1) := by simp only [r,hw]
    have hθ' : θ (s,1) = θ (s,0) + (m : ℝ) * (2 * Real.pi) := by
      have he : α 1 = α 0 + (m : ℝ) * (2 * Real.pi) := by linarith
      simp [θ,he]
      ring
    have hexp : Circle.exp (θ (s,1)) = Circle.exp (θ (s,0)) :=
      (congrArg Circle.exp hθ').trans (by rw [Circle.exp_add,Circle.exp_int_mul_two_pi,mul_one])
    rw [hr',hexp]
  let η := puncturedDiskDirectionLoop hρ hρR F
  rcases hm with hm | hm
  · have h1 (t : I) : H (1,t) = η t := by
      apply congrArg F
      apply Subtype.ext
      change r (1,t) • (Circle.exp (θ (1,t)) : ℂ) = ρ • (circleTurn 1 t : ℂ)
      simp [r,θ,hm,circleTurn]
    simpa [hm] using circleWinding_free_homotopy γ η H h0 h1 hloop
  · have h1 (t : I) : H (1,t) = η.symm t := by
      change F (B (1,t)) = F (puncturedDiskCircle hρ hρR (σ t))
      apply congrArg F
      apply Subtype.ext
      change r (1,t) • (Circle.exp (θ (1,t)) : ℂ) = ρ • (circleTurn 1 (σ t) : ℂ)
      have hturn := congrArg (fun c : Circle => (c : ℂ)) (circleTurn_neg_one_reverse t)
      change (circleTurn (-1) t : ℂ) = (circleTurn 1 (σ t) : ℂ) at hturn
      have hr1 : r (1,t) = ρ := by simp [r]
      have hθ1 : θ (1,t) = (((-1 : ℤ) : ℝ) * (2 * Real.pi) * (t : ℝ)) := by simp [θ,hm]
      rw [hr1,hθ1]
      exact congrArg (fun z : ℂ => ρ • z) hturn
    rw [circleWinding_free_homotopy γ η.symm H h0 h1 hloop,circleWinding_reverse,hm,neg_one_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.puncturedDiskDirectionLoop_transport_of_degree_one
