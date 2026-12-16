import Proof.WolffModulatedJointJacobian
import Proof.WolffResidualSmoothMultiplier

noncomputable section
open Function Matrix Set
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Read the physical Piola coefficient from a smooth periodic family
using the actual uniform determinant gap. -/
theorem exists_modulatedJointPiolaWeight {p : ℝ} (hp : 1 < p)
    (θ γ : E → ℝ) (D : E → Mat₂)
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hγ : ContDiff ℝ (⊤ : ℕ∞) γ)
    (hD : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun x => D x i j))
    {K : Set E} (hK : IsCompact K) :
    let Q := modulatedAdaptedJointJacobian hp θ D
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℝ × (E × ℝ) → Mat₂,
      (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => G z i j)) ∧
      (∀ h x, Periodic (fun s => G (h,x,s)) (period p)) ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ K, ∀ s i j,
        G (h,x,s) i j = (γ x * (Q (h,x,s)).det⁻¹) * Q (h,x,s) i j := by
  intro Q
  have hDc : Continuous D := continuous_pi fun i => continuous_pi fun j => (hD i j).continuous
  obtain ⟨ε,r,hε,hr,hgap⟩ := exists_det_gap_modulatedAdaptedJointJacobian hp θ D hK hDc.continuousOn
  obtain ⟨c,hc,hcRead⟩ := exists_smooth_reciprocal hr
  let G (z : ℝ × (E × ℝ)) (i j : Fin 2) := γ z.2.1 * c (Q z).det * Q z i j
  have hQ (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z => Q z i j) :=
    contDiff_modulatedAdaptedJointJacobian hp θ hθ D hD i j
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun z => (Q z).det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((hQ 0 0).mul (hQ 1 1)).sub ((hQ 0 1).mul (hQ 1 0))
  refine ⟨ε,hε,G,fun i j => ((hγ.comp contDiff_snd.fst).mul (hc.comp hdet)).mul (hQ i j),?_,?_⟩
  · intro h x s
    have hperiodic : Q (h,x,s + period p) = Q (h,x,s) :=
      periodic_modulatedAdaptedJointJacobian hp θ D h x s
    change G (h,x,s + period p) = G (h,x,s)
    simp only [G,hperiodic]
  · intro h hh x hx s i j
    change γ x * c (Q (h,x,s)).det * Q (h,x,s) i j = _
    have hd : r ≤ ‖(Q (h,x,s)).det‖ := (hgap h hh x hx s).trans
      (by rw [Real.norm_eq_abs]; exact le_abs_self _)
    rw [hcRead _ hd]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_modulatedJointPiolaWeight
