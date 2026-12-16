import Proof.WolffJointProfileResidual
import Proof.WolffModulatedLeadingProfile
import Proof.WolffProjectedTaylorStep

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

noncomputable def addProfileCorrection (V : ℝ × (P × ℝ) → ℝ)
    (R : P × ℝ → ℝ) (j : ℕ) (z : ℝ × (P × ℝ)) : ℝ :=
  V z + z.1 ^ j * R z.2

theorem addProfileCorrection_smooth (V : ℝ × (P × ℝ) → ℝ)
    (R : P × ℝ → ℝ) (j : ℕ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hR : ContDiff ℝ (⊤ : ℕ∞) R) : ContDiff ℝ (⊤ : ℕ∞) (addProfileCorrection V R j) :=
  hV.add ((contDiff_fst.pow j).mul (hR.comp contDiff_snd))

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem addProfileCorrection_periodic {T : ℝ} (V : ℝ × (P × ℝ) → ℝ)
    (R : P × ℝ → ℝ) (j : ℕ) (hV : ∀ h q, Periodic (fun s => V (h,q,s)) T)
    (hR : ∀ q, Periodic (fun s => R (q,s)) T) (h : ℝ) (q : P) :
    Periodic (fun s => addProfileCorrection V R j (h,q,s)) T := by
  intro s
  simp only [addProfileCorrection, hV h q s, hR q s]

theorem wavelengthCoefficient_zero_of_leading {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : Differentiable ℝ J) (ℓ : P → Fin 2 → ℝ)
    (Y : Fin 3 → (P × ℝ) → P × ℝ) (hphase : ∀ x, Y 2 x = (0,1))
    {b θ : P → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (V : ℝ × (P × ℝ) → ℝ)
    (hV₀ : (fun x => V (0,x)) = modulatedLeadingProfile hp b θ)
    (q : P) (s : ℝ)
    (hJnear : ∀ t, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (t + θ q))] radialPFlux p) :
    wavelengthCoefficient (jointProfileResidual p J ℓ Y V) 0 (q,s) = 0 := by
  simp only [wavelengthCoefficient, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  unfold jointProfileResidual
  rw [hV₀, profileResidualJet_zero_eq_phase hphase p J (ℓ q) _
    (modulatedLeadingProfile_smooth hp hb hθ), phaseCovector_modulatedLeadingProfile]
  exact fastProfileFluxResidual_base_zero hp J hJ (Real.exp (b q)) (θ q)
    (Real.exp_pos _) hJnear s

set_option linter.deprecated false in
/-- This step uses the true slow and phase derivatives of the profile
and computes the normalized Taylor coefficient of the corrected residual. -/
theorem wavelengthCoefficient_addProfileCorrection {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (ℓ : P → Fin 2 → ℝ)
    (Y : Fin 3 → (P × ℝ) → P × ℝ) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hphase : ∀ x, Y 2 x = (0,1))
    {b θ : P → ℝ} (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (V : ℝ × (P × ℝ) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hV₀ : (fun x => V (0,x)) = modulatedLeadingProfile hp b θ)
    (R : P × ℝ → ℝ) (hR : ContDiff ℝ (⊤ : ℕ∞) R) (q : P) (s : ℝ)
    (hJnear : ∀ t, J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (t + θ q))] radialPFlux p)
    {j n : ℕ} (hj : 0 < j) (hn : n ≤ j) :
    wavelengthCoefficient (jointProfileResidual p J ℓ Y (addProfileCorrection V R j)) n (q,s) =
      wavelengthCoefficient (jointProfileResidual p J ℓ Y V) n (q,s) +
        if n = j then Real.exp (b q) ^ (p - 2) *
          shiftedCellOperator hp (θ q) (fun t => R (q,t)) s else 0 := by
  let v (h : ℝ) := profileJetOf Y (fun x => V (h,x)) (q,s)
  let w := profileJetOf Y R (q,s)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v :=
    (contDiff_joint_profileJetOf Y hY V hV).comp (contDiff_id.prodMk contDiff_const)
  have he₀ : v 0 = profileJetOf Y (modulatedLeadingProfile hp b θ) (q,s) := by
    unfold v
    rw [hV₀]
  obtain ⟨hv₀, hv₀'⟩ := profileJetCovectors_zero_eq_phase hphase
    (modulatedLeadingProfile hp b θ) (modulatedLeadingProfile_smooth hp hb hθ) q s
  rw [phaseCovector_modulatedLeadingProfile] at hv₀ hv₀'
  rw [← he₀] at hv₀ hv₀'
  obtain ⟨hw, hw'⟩ := profileJetCovectors_zero_eq_phase hphase R hR q s
  rw [phaseCovector_eq_fastVariationVector] at hw hw'
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t => R (q,t)) :=
    hR.comp (contDiff_const.prodMk contDiff_id)
  have hh := iteratedDeriv_frozenProfileResidual_cell hp J hJ (ℓ q)
    (Real.exp (b q)) (θ q) (Real.exp_pos _) hJnear (fun t => R (q,t)) hs s
    v w hv hv₀ hv₀' hw hw' hj hn
  have he (h : ℝ) : jointProfileResidual p J ℓ Y (addProfileCorrection V R j) (h,q,s) =
      frozenProfileResidual p J (ℓ q) (h, v h + h ^ j • w) := by
    have hVh : ContDiff ℝ (⊤ : ℕ∞) (fun x => V (h,x)) :=
      hV.comp (contDiff_const.prodMk contDiff_id)
    unfold jointProfileResidual frozenProfileResidual
    rw [show (fun x => addProfileCorrection V R j (h,x)) =
      (fun x => V (h,x) + h ^ j * R x) from rfl,
      profileJetOf_affine Y hY hVh hR]
  unfold wavelengthCoefficient
  rw [funext he]
  change _ = iteratedDeriv n (fun h => frozenProfileResidual p J (ℓ q) (h, v h)) 0 / _ + _
  rw [hh, add_div]
  by_cases hnj : n = j
  · subst n
    rw [if_pos rfl, if_pos rfl]
    have hf : (j.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_comm (j.factorial : ℝ), mul_div_cancel_right₀ _ hf]
  · rw [if_neg hnj, if_neg hnj, zero_div]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wavelengthCoefficient_addProfileCorrection
#print axioms PLaplaceGenus.Wolff.wavelengthCoefficient_zero_of_leading
