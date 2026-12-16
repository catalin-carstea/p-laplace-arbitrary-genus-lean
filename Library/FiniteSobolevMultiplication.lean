import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Wkp.Leibniz

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

open Filter Set TopologicalSpace MeasureTheory InnerProductSpace TauCeti
open scoped ContDiff ENNReal

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Finite-order variant of Tau Ceti's Sobolev Leibniz theorem. A Cᵏ scalar factor
on a neighborhood of the compact closure acts on Wᵏ,². -/
theorem exists_wkp_value_mul_of_contDiffOn_nat {Ω : Opens E} {U : Set E}
    (hU : IsOpen U) (hΩ : IsCompact (closure (Ω : Set E)))
    (hΩU : closure (Ω : Set E) ⊆ U) (k : ℕ)
    {ψ : E → ℝ} (hψ : ContDiffOn ℝ k ψ U) (u : Wkp volume Ω 2 k) :
    ∃ w : Wkp volume Ω 2 k, (Wkp.value k w : E → ℝ) =ᵐ[volume.restrict Ω]
      fun x => ψ x * Wkp.value k u x := by
  let μ := (volume : Measure E).restrict (Ω : Set E)
  have hLp : ∀ {φ : E → ℝ}, ContinuousOn φ U → ∀ f : Lp ℝ 2 μ,
      ∃ g : Lp ℝ 2 μ, (g : E → ℝ) =ᵐ[μ] fun x => φ x * f x := fun {φ} hφ f => by
    have h : MemLp (fun x => φ x * f x) 2 μ :=
      ((hφ.mono hΩU).memLp_top_restrict_of_subset_isCompact hΩ Ω.isOpen.measurableSet
        subset_closure).fun_mul (Lp.memLp f)
    exact ⟨h.toLp _, h.coeFn_toLp⟩
  induction k generalizing ψ with
  | zero => simpa only [Wkp.value_zero] using hLp hψ.continuousOn (Wkp.value 0 u)
  | succ k ih =>
    obtain ⟨g, hg⟩ := hLp hψ.continuousOn (Wkp.value (k + 1) u)
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    refine (Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn b g k fun i => ?_).imp
      fun w (hw : Wkp.value (k + 1) w = g) => hw ▸ hg
    obtain ⟨d, hd⟩ := Wkp.exists_hasWeakLineDerivOn_value k u (b i)
    obtain ⟨w₁, hw₁⟩ := ih (hψ.of_le (by exact_mod_cast Nat.le_succ k)) d
    have hψ' : ContDiffOn ℝ k (fun x => fderiv ℝ ψ x (b i)) U :=
      (hψ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
    obtain ⟨w₂, hw₂⟩ := ih hψ' (Wkp.lowerOrder k u)
    refine ⟨w₁ + w₂, (((hd.contDiffOn_smul_of_ne_zero (hψ.mono (subset_closure.trans hΩU))
      (by exact_mod_cast Nat.succ_ne_zero k)).congr_ae ?_).congr_ae_deriv ?_)⟩
    · filter_upwards [hg] with x hx
      rw [hx, smul_eq_mul]
    · filter_upwards [Wkp.value_add k w₁ w₂ ▸ Lp.coeFn_add (Wkp.value k w₁) (Wkp.value k w₂), hw₁, hw₂]
        with x hx h₁ h₂
      rw [hx, Pi.add_apply, h₁, h₂, ← Wkp.value_succ, smul_eq_mul, smul_eq_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_wkp_value_mul_of_contDiffOn_nat
