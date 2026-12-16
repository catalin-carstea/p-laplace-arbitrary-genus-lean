import Proof.WolffAdaptedPrincipalDifference
import Proof.WolffJointTaylorExpansion
import Proof.WolffResidualSmoothMultiplier

noncomputable section

open Function Filter Set Matrix
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A periodic joint principal coefficient has a smooth periodic factor
after subtracting the identity. The regularized reciprocal gives a
smooth continuation while retaining exact values wherever the Jacobian
denominator has the chosen gap. -/
theorem exists_smooth_periodic_normalizedPrincipal_difference
    (P A : ℝ × (E × ℝ) → Mat₂) (κ : ℝ) {r T : ℝ} (hr : 0 < r)
    (hP : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => P z i j))
    (hA : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => A z i j))
    (hPper : ∀ h q, Periodic (fun s => P (h,q,s)) T)
    (hAper : ∀ h q, Periodic (fun s => A (h,q,s)) T)
    (hgap : ∀ q s, r ≤ ‖κ * (P (0,q,s)).det‖)
    (hLead : ∀ q s, P (0,q,s) * A (0,q,s) * (P (0,q,s))ᵀ =
      (κ * (P (0,q,s)).det) • (1 : Mat₂)) :
    ∃ C : ℝ × (E × ℝ) → Mat₂,
      (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (fun z => C z i j)) ∧
      (∀ h q, Periodic (fun s => C (h,q,s)) T) ∧
      ∀ h q s, r ≤ ‖κ * (P (h,q,s)).det‖ →
        (κ * (P (h,q,s)).det)⁻¹ • (P (h,q,s) * A (h,q,s) * (P (h,q,s))ᵀ) - 1 =
          h • C (h,q,s) := by
  obtain ⟨v,hv,hvread⟩ := exists_smooth_reciprocal hr
  let B (z : ℝ × (E × ℝ)) := v (κ * (P z).det) • (P z * A z * (P z)ᵀ)
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun z => (P z).det) := by
    simp_rw [Matrix.det_fin_two]
    exact ((hP 0 0).mul (hP 1 1)).sub ((hP 0 1).mul (hP 1 0))
  have hB (i j : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun z => B z i j) := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
    apply (hv.comp (contDiff_const.mul hdet)).mul
    exact ContDiff.sum fun k _ => (ContDiff.sum fun l _ => (hP i l).mul (hA l k)).mul (hP j k)
  have hper (h : ℝ) (q : E) : Periodic (fun s => B (h,q,s)) T := by
    intro s
    simp only [B,hPper h q s,hAper h q s]
  have h0 (q : E) (s : ℝ) : B (0,q,s) = 1 := by
    have hn : κ * (P (0,q,s)).det ≠ 0 := by
      intro he
      exact (not_le_of_gt hr) (by simpa [he] using hgap q s)
    change v (κ * (P (0,q,s)).det) • (P (0,q,s) * A (0,q,s) * (P (0,q,s))ᵀ) = 1
    rw [hvread _ (hgap q s),hLead,smul_smul,inv_mul_cancel₀ hn,one_smul]
  have hfactor (i j : Fin 2) : ∃ c : ℝ × (E × ℝ) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) c ∧ ∀ h q s, B (h,q,s) i j = (1 : Mat₂) i j + h * c (h,q,s) := by
    obtain ⟨c,hc,he⟩ := exists_joint_wavelength_taylor_expansion _ (hB i j) 0
    refine ⟨c,hc,fun h q s => ?_⟩
    simpa only [jointWavelengthTaylor, Finset.sum_range_one, iteratedDeriv_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, one_mul, div_one, Nat.zero_add, pow_one, h0] using he h (q,s)
  choose c hc hread using hfactor
  let C (z : ℝ × (E × ℝ)) : Mat₂ := fun i j => c i j z
  refine ⟨C,hc,?_,?_⟩
  · intro h q s
    ext i j
    have hcont (t : ℝ) : Continuous (fun u => c i j (u,q,t)) :=
      (hc i j).continuous.comp (continuous_id.prodMk continuous_const)
    apply congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (hcont _) (hcont _) ?_) h
    intro u hu
    have hu' : u ≠ 0 := by simpa using hu
    apply mul_left_cancel₀ hu'
    have he := congrArg (fun b : Mat₂ => b i j) (hper u q s)
    change B (u,q,s+T) i j = B (u,q,s) i j at he
    rw [hread,hread] at he
    exact add_left_cancel he
  · intro h q s hg
    rw [← hvread _ hg]
    ext i j
    change B (h,q,s) i j - (1 : Mat₂) i j = h * c i j (h,q,s)
    rw [hread]
    ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_smooth_periodic_normalizedPrincipal_difference
