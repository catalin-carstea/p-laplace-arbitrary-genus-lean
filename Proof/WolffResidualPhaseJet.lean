import Proof.WolffProfileResidualJet
import Proof.WolffFastLinearization

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The first two entries of the normalized covector along a phase slice. -/
noncomputable def phaseCovector (U : P × ℝ → ℝ) (q : P) (s : ℝ) : E :=
  WithLp.toLp 2 ![U (q,s), deriv (fun t => U (q,t)) s]

private theorem phaseDerivative (U : P × ℝ → ℝ) {q : P} {s : ℝ}
    (hU : DifferentiableAt ℝ U (q,s)) :
    deriv (fun t => U (q,t)) s = fderiv ℝ U (q,s) (0, 1) := by
  have h := HasDerivAt.prodMk (hasDerivAt_const s q) (hasDerivAt_id s)
  exact (hU.hasFDerivAt.comp_hasDerivAt s h).deriv

private theorem deriv_phaseCovector (U : P × ℝ → ℝ) (q : P) (s : ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) :
    deriv (phaseCovector U q) s =
      WithLp.toLp 2 ![deriv (fun t => U (q,t)) s, deriv (deriv (fun t => U (q,t))) s] := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let f (t : ℝ) := U (q,t)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := hU.comp (contDiff_const.prodMk contDiff_id)
  have hg := (contDiff_infty_iff_deriv.mp hf).2
  have h (i : Fin 2) : HasDerivAt (fun t => (![f t, deriv f t] : Fin 2 → ℝ) i)
      ((![deriv f s, deriv (deriv f) s] : Fin 2 → ℝ) i) s := by
    fin_cases i
    · exact (hf.differentiable (by simp) s).hasDerivAt
    · exact (hg.differentiable (by simp) s).hasDerivAt
  exact (L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_pi.2 h)).deriv

/-- At zero wavelength the two covector jets come from the phase slice. -/
theorem profileJetCovectors_zero_eq_phase {Y : Fin 3 → (P × ℝ) → (P × ℝ)}
    (hY : ∀ x, Y 2 x = (0,1))
    (U : P × ℝ → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U) (q : P) (s : ℝ) :
    profileJetCovector 0 (profileJetOf Y U (q,s)) = phaseCovector U q s ∧
    profileJetCovectorDeriv 0 (profileJetOf Y U (q,s)) 2 = deriv (phaseCovector U q) s := by
  let V := profileDirection (Y 2) U
  have hV : ContDiff ℝ (⊤ : ℕ∞) V := by
    have he : V = fun x => fderiv ℝ U x (0, 1) := by
      funext x
      simp only [V, profileDirection, hY]
    rw [he]
    exact (hU.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hslice : (fun t => V (q,t)) = deriv (fun t => U (q,t)) := by
    funext t
    rw [phaseDerivative U (hU.differentiable (by simp) (q,t))]
    simp only [V, profileDirection, hY]
  have hfirst : V (q,s) = deriv (fun t => U (q,t)) s := congrFun hslice s
  have hsecond : profileDirection (Y 2) V (q,s) = deriv (deriv (fun t => U (q,t))) s := by
    rw [← hslice, phaseDerivative V (hV.differentiable (by simp) (q,s))]
    simp only [profileDirection, hY]
  constructor
  · simp only [profileJetCovector, profileJetOf, zero_mul, add_zero, phaseCovector]
    change (WithLp.toLp 2 ![U (q,s), V (q,s)] : E) = _
    rw [hfirst]
  · rw [deriv_phaseCovector U q s hU]
    simp only [profileJetCovectorDeriv, profileJetOf, zero_mul, add_zero]
    change (WithLp.toLp 2 ![V (q,s), profileDirection (Y 2) V (q,s)] : E) = _
    rw [hsecond, hfirst]

/-- At zero wavelength the residual is the flux divergence along the phase. -/
theorem profileResidualJet_zero_eq_phase {Y : Fin 3 → (P × ℝ) → (P × ℝ)}
    (hY : ∀ x, Y 2 x = (0,1)) (p : ℝ) (J : E → E) (ℓ : Fin 2 → ℝ)
    (U : P × ℝ → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U) (q : P) (s : ℝ) :
    profileResidualJet p J ℓ 0 (profileJetOf Y U (q,s)) =
      fastProfileFluxResidual p J (phaseCovector U q s) (deriv (phaseCovector U q) s) := by
  obtain ⟨hz, hd⟩ := profileJetCovectors_zero_eq_phase hY U hU q s
  simp only [profileResidualJet, zero_mul, add_zero, hz, hd, fastProfileFluxResidual]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.profileResidualJet_zero_eq_phase
#print axioms PLaplaceGenus.Wolff.profileJetCovectors_zero_eq_phase
