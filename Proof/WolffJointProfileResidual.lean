import Proof.WolffProfileJetFamilies
import Proof.WolffProfilePeriodicJets
import Proof.WolffUniformTaylor

open Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The residual before fast evaluation, with the profile differentiated
in slow and phase variables at fixed wavelength. -/
noncomputable def jointProfileResidual (p : ℝ) (J : E → E) (ℓ : P → Fin 2 → ℝ)
    (Y : Fin 3 → (P × ℝ) → P × ℝ) (V : ℝ × (P × ℝ) → ℝ)
    (z : ℝ × (P × ℝ)) : ℝ :=
  profileResidualJet p J (ℓ z.2.1) z.1 (profileJetOf Y (fun x => V (z.1,x)) z.2)

set_option maxHeartbeats 3500000 in
private theorem contDiff_profileResidualJet_of_components
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℝ) (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (h : X → ℝ) (ℓ : X → Fin 2 → ℝ) (v : X → ProfileJet)
    (hh : ContDiff ℝ (⊤ : ℕ∞) h) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => profileResidualJet p J (ℓ x) (h x) (v x)) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  let z (x : X) := profileJetCovector (h x) (v x)
  let D (i : Fin 3) (x : X) := profileJetCovectorDeriv (h x) (v x) i
  have hz : ContDiff ℝ (⊤ : ℕ∞) z := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun x => L (![(v x).1 + h x * (v x).2.1 0,
        (v x).2.1 2 + h x * (v x).2.1 1] : Fin 2 → ℝ))
    apply L.contDiff.comp
    apply contDiff_pi.2
    intro i
    fin_cases i
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x => (v x).1 + h x * (v x).2.1 0)
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x => (v x).2.1 2 + h x * (v x).2.1 1)
      fun_prop
  have hD (i : Fin 3) : ContDiff ℝ (⊤ : ℕ∞) (D i) := by
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun x => L (![(v x).2.1 i + h x * (v x).2.2 i 0,
        (v x).2.2 i 2 + h x * (v x).2.2 i 1] : Fin 2 → ℝ))
    apply L.contDiff.comp
    apply contDiff_pi.2
    intro j
    fin_cases j
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x => (v x).2.1 i + h x * (v x).2.2 i 0)
      fun_prop
    · change ContDiff ℝ (⊤ : ℕ∞) (fun x => (v x).2.2 i 2 + h x * (v x).2.2 i 1)
      fun_prop
  have hF (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun x => J (z x) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (hJ.comp hz)
  have hG (i : Fin 3) (j : Fin 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ J (z x) (D i x) j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
      (((hJ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp hz).clm_apply (hD i))
  change ContDiff ℝ (⊤ : ℕ∞) (fun x =>
    (p - 1) * J (z x) 0 + fderiv ℝ J (z x) (D 2 x) 1 +
      h x * (fderiv ℝ J (z x) (D 0 x) 0 + fderiv ℝ J (z x) (D 1 x) 1 +
        ℓ x 0 * J (z x) 0 + ℓ x 1 * J (z x) 1))
  fun_prop

set_option maxHeartbeats 5000000 in
theorem contDiff_jointProfileResidual (p : ℝ) (J : E → E)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) J) (ℓ : P → Fin 2 → ℝ)
    (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ) (Y : Fin 3 → (P × ℝ) → P × ℝ)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (V : ℝ × (P × ℝ) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V) :
    ContDiff ℝ (⊤ : ℕ∞) (jointProfileResidual p J ℓ Y V) := by
  unfold jointProfileResidual
  apply contDiff_profileResidualJet_of_components p J hJ
  · exact contDiff_fst
  · exact hℓ.comp (contDiff_fst.comp contDiff_snd)
  · exact contDiff_joint_profileJetOf Y (fun i => hY i) V hV

theorem jointProfileResidual_periodic (p T : ℝ) (J : E → E) (ℓ : P → Fin 2 → ℝ)
    (Y : Fin 3 → (P × ℝ) → P × ℝ)
    (hY : ∀ i q, Periodic (fun s => Y i (q,s)) T)
    (V : ℝ × (P × ℝ) → ℝ) (hV : ∀ h q, Periodic (fun s => V (h,q,s)) T)
    (h : ℝ) (q : P) :
    Periodic (fun s => jointProfileResidual p J ℓ Y V (h,q,s)) T := by
  intro s
  have he := profileJetOf_phase_periodic Y hY (u := fun x => V (h,x)) (hV h) q s
  simp only [jointProfileResidual, he]

/-- The actual Taylor coefficient, including the factorial normalization. -/
noncomputable def wavelengthCoefficient (f : ℝ × (P × ℝ) → ℝ) (n : ℕ) (x : P × ℝ) : ℝ :=
  iteratedDeriv n (fun h => f (h,x)) 0 / (n.factorial : ℝ)

theorem contDiff_wavelengthCoefficient (f : ℝ × (P × ℝ) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (wavelengthCoefficient f n) :=
  ((contDiff_joint_wavelength_deriv f hf n).comp
    (contDiff_const.prodMk contDiff_id)).div_const _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem wavelengthCoefficient_periodic (f : ℝ × (P × ℝ) → ℝ) {T : ℝ}
    (hf : ∀ h q, Periodic (fun s => f (h,q,s)) T) (n : ℕ) (q : P) :
    Periodic (fun s => wavelengthCoefficient f n (q,s)) T := by
  intro s
  have he : (fun h => f (h,q,s + T)) = fun h => f (h,q,s) := funext fun h => hf h q s
  simp only [wavelengthCoefficient, he]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contDiff_jointProfileResidual
#print axioms PLaplaceGenus.Wolff.wavelengthCoefficient_periodic
