import Proof.WolffModulatedCoordinateJacobian
import Proof.WolffAdaptedJacobianGap

noncomputable section

open Function Set Matrix
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual adapted Jacobian before substituting the fast phase. -/
def modulatedAdaptedJointJacobian {p : ℝ} (hp : 1 < p)
    (θ : E → ℝ) (D : E → Mat₂) (z : ℝ × (E × ℝ)) : Mat₂ :=
  adaptedLeadingJacobian p (phase hp (z.2.2 + θ z.2.1)) * (1 + z.1 • D z.2.1)

theorem contDiff_modulatedAdaptedJointJacobian {p : ℝ} (hp : 1 < p)
    (θ : E → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (D : E → Mat₂) (hD : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun q => D q i j)) (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => modulatedAdaptedJointJacobian hp θ D z i j) := by
  let φ (z : ℝ × (E × ℝ)) := phase hp (z.2.2 + θ z.2.1)
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ :=
    ((phase_smooth hp).of_le le_top).comp (contDiff_snd.snd.add (hθ.comp contDiff_snd.fst))
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fun z => denom p (φ z)) := by
    unfold denom
    exact ((Real.contDiff_cos.comp hφ).pow 2).add
      (contDiff_const.mul ((Real.contDiff_sin.comp hφ).pow 2))
  have hlead (i j : Fin 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun z => adaptedLeadingJacobian p (φ z) i j) := by
    fin_cases i <;> fin_cases j
    · exact contDiff_const
    · exact (((contDiff_const.mul (Real.contDiff_cos.comp hφ)).mul
        (Real.contDiff_sin.comp hφ)).neg).div hd (fun z => (denom_pos hp (φ z)).ne')
    · exact contDiff_const
    · exact contDiff_const.div hd (fun z => (denom_pos hp (φ z)).ne')
  have hright (i j : Fin 2) :
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (E × ℝ) => (1 + z.1 • D z.2.1 : Mat₂) i j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiff_const.add (contDiff_fst.mul ((hD i j).comp contDiff_snd.fst))
  simp only [modulatedAdaptedJointJacobian, Matrix.mul_apply]
  exact ContDiff.sum fun k _ => (hlead i k).mul (hright k j)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem periodic_modulatedAdaptedJointJacobian {p : ℝ} (hp : 1 < p)
    (θ : E → ℝ) (D : E → Mat₂) (h : ℝ) (q : E) :
    Periodic (fun s => modulatedAdaptedJointJacobian hp θ D (h,q,s)) (period p) := by
  intro s
  have h : s + period p + θ q = s + θ q + period p := by ring
  simp only [modulatedAdaptedJointJacobian, h, phase_periodic hp]
  simp [adaptedLeadingJacobian, denom, Real.cos_sub_two_pi, Real.sin_sub_two_pi]

omit [NormedSpace ℝ E] in
theorem exists_det_gap_modulatedAdaptedJointJacobian {p : ℝ} (hp : 1 < p)
    (θ : E → ℝ) (D : E → Mat₂) {K : Set E} (hK : IsCompact K)
    (hD : ContinuousOn D K) :
    ∃ ε a : ℝ, 0 < ε ∧ 0 < a ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ q ∈ K, ∀ s,
      a ≤ (modulatedAdaptedJointJacobian hp θ D (h,q,s)).det := by
  obtain ⟨ε,a,hε,ha,h⟩ := exists_adaptedJacobian_gap hp hK D hD
  exact ⟨ε,a,hε,ha,fun h' hh q hq s => h h' hh q hq (phase hp (s + θ q))⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contDiff_modulatedAdaptedJointJacobian
#print axioms PLaplaceGenus.Wolff.periodic_modulatedAdaptedJointJacobian
#print axioms PLaplaceGenus.Wolff.exists_det_gap_modulatedAdaptedJointJacobian
