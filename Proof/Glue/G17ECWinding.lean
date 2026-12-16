import Proof.Glue.G17WindingCircle
import Proof.Glue.G17ECWiShift
import Proof.Glue.G17ECWiReparam

/-!
# Endpoint clauses for Theorem 1.7: real-variable winding transfer

Instance-free lemmas used by `G17ECCore`: a lift `φ` of a boundary-circle reparametrisation with
`φ (t + 1) = φ t + ε` (`ε = ±1`) is surjective (`G17ECWiShift`) and has a periodic derivative, and the increment of
an argument of the reparametrised, rescaled boundary vector over one period is `2π` times the
development's `circleWinding`.
-/

noncomputable section

open Set Function Complex

namespace PLaplaceGenus.EndpointClauses17

open Genus17

theorem deriv_periodic {φ φ' : ℝ → ℝ} {ε : ℝ} (hφper : ∀ t, φ (t + 1) = φ t + ε)
    (hφ' : ∀ t, HasDerivAt φ (φ' t) t) (t : ℝ) : φ' (t + 1) = φ' t := by
  have h1 : HasDerivAt (fun s => φ (s + 1)) (φ' (t + 1)) t := by
    have := (hφ' (t + 1)).comp t ((hasDerivAt_id t).add_const 1)
    simp only [mul_one, id] at this
    exact this
  have h2 : HasDerivAt (fun s => φ (s + 1)) (φ' t) t := by
    have : (fun s => φ (s + 1)) = fun s => φ s + ε := funext hφper
    rw [this]
    exact (hφ' t).add_const ε
  exact h1.unique h2

/-- Chain rule in the form used for the tangential component. -/
theorem tangential_eq {f φ φ' : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hφ' : ∀ t, HasDerivAt φ (φ' t) t) (dens density : ℝ → ℝ) (t : ℝ)
    (hd : density (φ t) ≠ 0) :
    deriv (fun s => f (φ s)) t / dens t =
      (φ' t * density (φ t) / dens t) * (deriv f (φ t) / density (φ t)) := by
  have h := ((hf (φ t)).hasDerivAt.comp t (hφ' t)).deriv
  change deriv (f ∘ φ) t / dens t = _
  rw [h]
  field_simp

/-- **Winding transfer to the development's circle winding.** -/
theorem increment_eq_circleWinding {w : ℝ → ℂ} (hwc : Continuous w) (hw0 : ∀ s, w s ≠ 0)
    (hwper : ∀ s, w (s + 1) = w s) {z : Circle} (m : Path z z)
    (hm : ∀ t : unitInterval, (m t : ℂ) = w t / (‖w t‖ : ℂ))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hφper : ∀ t, φ (t + 1) = φ t + ε)
    {lam : ℝ → ℝ} (hlamc : Continuous lam) (hlam : ∀ t, 0 < ε * lam t) (hlamper : lam 1 = lam 0)
    {θ : ℝ → ℝ} (hθ : IsArgLift (fun t => scaleIm (lam t) (w (φ t))) θ) :
    (θ 1 - θ 0) / (2 * Real.pi) = (circleWinding m : ℝ) := by
  obtain ⟨θw, hθw⟩ := exists_isArgLift hwc hw0
  rw [circleWinding_eq_of_isArgLift m hw0 hθw hm,
    increment_eq_of_reparam hwc hw0 hwper hφ hε hφper hlamc hlam hlamper hθw hθ]

theorem scaleIm_eq_zero_iff {lam : ℝ} (hlam : lam ≠ 0) (z : ℂ) : scaleIm lam z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [scaleIm_re, scaleIm_im, zero_re, zero_im, mul_eq_zero, hlam, false_or] at h1 h2
    exact Complex.ext h1 h2
  · rintro rfl
    apply Complex.ext <;> simp [scaleIm]

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.surjective_of_shift
#print axioms PLaplaceGenus.EndpointClauses17.increment_eq_circleWinding
#print axioms PLaplaceGenus.EndpointClauses17.reparam17
