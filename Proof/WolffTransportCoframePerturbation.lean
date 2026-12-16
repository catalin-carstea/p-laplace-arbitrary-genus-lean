import Proof.WolffProductProfileSlowJet

open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The linear coupled transport operator on log amplitude and phase,
in the order of the two projected cell moments. -/
noncomputable def modulationTransport
    (Y : Fin 2 → P → P) (b θ : P → ℝ) (q : P) : ℝ × ℝ :=
  (fderiv ℝ b q (Y 0 q) - fderiv ℝ θ q (Y 1 q),
    fderiv ℝ b q (Y 1 q) + fderiv ℝ θ q (Y 0 q))

/-- The two coframe projections respond exactly to the perturbation of
the two frozen slow fields, with the auxiliary power unchanged. -/
theorem modulationTransport_add_mul
    (Y : Fin 2 → P → P) (b θ u v : P → ℝ) (q : P)
    (hb : DifferentiableAt ℝ b q) (hθ : DifferentiableAt ℝ θ q)
    (hu : DifferentiableAt ℝ u q) (hv : DifferentiableAt ℝ v q) (c : ℝ) :
    modulationTransport Y (fun x => b x + c * u x) (fun x => θ x + c * v x) q -
      modulationTransport Y b θ q = c • modulationTransport Y u v q := by
  have hb' := (hb.hasFDerivAt.add (hu.hasFDerivAt.const_smul c)).fderiv
  have hθ' := (hθ.hasFDerivAt.add (hv.hasFDerivAt.const_smul c)).fderiv
  change fderiv ℝ (fun x => b x + c * u x) q =
    fderiv ℝ b q + c • fderiv ℝ u q at hb'
  change fderiv ℝ (fun x => θ x + c * v x) q =
    fderiv ℝ θ q + c • fderiv ℝ v q at hθ'
  unfold modulationTransport
  rw [hb', hθ']
  have hc (x y : ℝ) : c • (x,y) = (c*x,c*y) := rfl
  rw [hc]
  apply Prod.ext <;> simp <;> ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.modulationTransport_add_mul
