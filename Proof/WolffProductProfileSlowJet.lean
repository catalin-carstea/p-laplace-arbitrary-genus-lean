import Proof.WolffProductProfileFields

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The slow components of the normalized gradient in phase-product fields. -/
noncomputable def slowProfileCovector (Y : Fin 2 → P → P) (F : P × ℝ → ℝ) (x : P × ℝ) : E :=
  WithLp.toLp 2 (fun i => profileDirection (profileProductDirections Y i.castSucc) F x)

theorem slowProfileCovector_smooth (Y : Fin 2 → P → P)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i)) (F : P × ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) : ContDiff ℝ (⊤ : ℕ∞) (slowProfileCovector Y F) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  apply L.contDiff.comp
  refine contDiff_pi.2 fun i => ?_
  exact (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    (profileProductDirections_smooth Y hY _)

/-- The two slow covector jets are the wavelength-linear terms in the
normalized covector and its fast derivative. -/
theorem profileJetCovectors_slow_eq_phase (Y : Fin 2 → P → P)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i)) (F : P × ℝ → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (q : P) (s : ℝ) :
    let v := profileJetOf (profileProductDirections Y) F (q,s)
    profileJetCovector 1 v - profileJetCovector 0 v = slowProfileCovector Y F (q,s) ∧
    profileJetCovectorDeriv 1 v 2 - profileJetCovectorDeriv 0 v 2 =
      deriv (fun t => slowProfileCovector Y F (q,t)) s := by
  let d := profileProductDirections Y
  let U (i : Fin 2) := profileDirection (d i.castSucc) F
  have hU (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (U i) :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
      (profileProductDirections_smooth Y hY _)
  let W (t : ℝ) : Fin 2 → ℝ := fun i => U i (q,t)
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  have hW : HasDerivAt W (fun i => profileDirection (d 2) (U i) (q,s)) s := by
    apply hasDerivAt_pi.2
    intro i
    have hslice : ContDiff ℝ (⊤ : ℕ∞) (fun t => U i (q,t)) :=
      (hU i).comp (contDiff_const.prodMk contDiff_id)
    have hi := hslice.differentiable (by simp) s
    change HasDerivAt (fun t => U i (q,t)) (profileDirection (profileProductDirections Y 2) (U i) (q,s)) s
    rw [profileDirection_productFast Y ((hU i).differentiable (by simp) (q,s))]
    exact hi.hasDerivAt
  have hd := (L.hasFDerivAt.comp_hasDerivAt s hW).deriv
  change deriv (fun t => slowProfileCovector Y F (q,t)) s =
    WithLp.toLp 2 (fun i => profileDirection (d 2) (U i) (q,s)) at hd
  constructor
  · ext i
    fin_cases i
    · change F (q,s) + 1 * U 0 (q,s) - (F (q,s) + 0 * U 0 (q,s)) = U 0 (q,s)
      ring
    · change profileDirection (d 2) F (q,s) + 1 * U 1 (q,s) -
        (profileDirection (d 2) F (q,s) + 0 * U 1 (q,s)) = U 1 (q,s)
      ring
  · rw [hd]
    ext i
    fin_cases i
    · change profileDirection (d 2) F (q,s) + 1 * profileDirection (d 2) (U 0) (q,s) -
        (profileDirection (d 2) F (q,s) + 0 * profileDirection (d 2) (U 0) (q,s)) =
        profileDirection (d 2) (U 0) (q,s)
      ring
    · let V := profileDirection (d 2) (profileDirection (d 2) F) (q,s)
      change V + 1 * profileDirection (d 2) (U 1) (q,s) -
        (V + 0 * profileDirection (d 2) (U 1) (q,s)) = profileDirection (d 2) (U 1) (q,s)
      ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.profileJetCovectors_slow_eq_phase
