import Proof.WolffModulatedLeadingProfile

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A slow derivative of a translated profile differentiates only the
amplitude and phase at the given slow point. -/
theorem profileDirection_exp_mul_translated {b θ : P → ℝ} {w : ℝ → ℝ}
    (hb : Differentiable ℝ b) (hθ : Differentiable ℝ θ) (hw : Differentiable ℝ w)
    (Y : P → P) (q : P) (s : ℝ) :
    profileDirection (fun (x : P × ℝ) => (Y x.1,0))
      (fun x => Real.exp (b x.1) * w (x.2 + θ x.1)) (q,s) =
    Real.exp (b q) *
      (fderiv ℝ b q (Y q) * w (s+θ q) + fderiv ℝ θ q (Y q) * deriv w (s+θ q)) := by
  let x : P × ℝ := (q,s)
  let fst := ContinuousLinearMap.fst ℝ P ℝ
  let snd := ContinuousLinearMap.snd ℝ P ℝ
  have hB := (hb q).hasFDerivAt.comp x fst.hasFDerivAt
  have hT := snd.hasFDerivAt.add ((hθ q).hasFDerivAt.comp x fst.hasFDerivAt)
  have hW := ((hw (s+θ q)).hasDerivAt.hasFDerivAt).comp x hT
  have hd := hB.exp.mul hW
  change HasFDerivAt (fun x : P × ℝ => Real.exp (b x.1) * w (x.2 + θ x.1)) _ x at hd
  rw [profileDirection, hd.fderiv]
  simp [x, fst, snd, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply]
  ring

theorem profileDirection_modulatedLeadingProfile {p : ℝ} (hp : 1 < p)
    {b θ : P → ℝ} (hb : Differentiable ℝ b) (hθ : Differentiable ℝ θ)
    (Y : P → P) (q : P) (s : ℝ) :
    profileDirection (fun (x : P × ℝ) => (Y x.1,0))
        (modulatedLeadingProfile hp b θ) (q,s) =
      Real.exp (b q) *
        ((fderiv ℝ b q (Y q)) * profile hp (s+θ q) +
          (fderiv ℝ θ q (Y q)) * velocity hp (s+θ q)) := by
  change profileDirection (fun (x : P × ℝ) => (Y x.1,0))
    (fun x => Real.exp (b x.1) * profile hp (x.2 + θ x.1)) (q,s) = _
  rw [profileDirection_exp_mul_translated hb hθ
    ((profile_smooth hp).differentiable (by simp)), (profile_hasDerivAt hp (s+θ q)).deriv]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.profileDirection_modulatedLeadingProfile
