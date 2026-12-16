import PlanarFiniteDifferentiatedEnergy
import FiniteSobolevMultiplication
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.HigherOrder

noncomputable section

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 175000

open Filter Set TopologicalSpace MeasureTheory Matrix InnerProductSpace LineDeriv
open TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem planar_exists_differentiated_flux_derivatives
    {Ω : Opens E} {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Ω : Set E)))
    (hΩU : closure (Ω : Set E) ⊆ U)
    (m : ℕ) {A : E → Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ (m + 1 : ℕ) (fun x => A x i j) U)
    {u : W1p volume Ω 2}
    (W : Wkp volume Ω 2 (m + 2)) (hW : Wkp.value (m + 2) W = W1p.value u) :
    ∃ G : Fin 2 → Fin 2 → Wkp volume Ω 2 m, ∀ i j, HasWeakLineDerivOn volume Ω
      (fun x => A x i j • innerSL ℝ (W1p.gradient u x) (b j)) (Wkp.value m (G i j)) (b i) := by
  let μ : Measure E := volume.restrict Ω
  have hsub : (Ω : Set E) ⊆ U := subset_closure.trans hΩU
  have hA' (i j : Fin 2) : ContDiffOn ℝ m (fun x => fderiv ℝ (fun y => A y i j) x (b i)) U :=
    ((hA i j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  choose D hD using fun j => Wkp.exists_hasWeakLineDerivOn_value (m + 1) W (b j)
  choose P hP using fun i j => Wkp.exists_hasWeakLineDerivOn_value m (D j) (b i)
  have hD' (j : Fin 2) : HasWeakLineDerivOn volume Ω (W1p.value u)
      (Wkp.value (m + 1) (D j)) (b j) := by
    rw [← hW]
    exact hD j
  have hDa (j : Fin 2) : (Wkp.value (m + 1) (D j) : E → ℝ) =ᵐ[μ]
      fun x => innerSL ℝ (W1p.gradient u x) (b j) :=
    (hD' j).ae_eq ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn _)
  choose G₁ hG₁ using fun i j => exists_wkp_value_mul_of_contDiffOn_nat hU hΩ hΩU m
    ((hA i j).of_le (by exact_mod_cast Nat.le_succ m)) (P i j)
  choose G₂ hG₂ using fun i j => exists_wkp_value_mul_of_contDiffOn_nat hU hΩ hΩU m
    (hA' i j) (Wkp.lowerOrder m (D j))
  let G (i j : Fin 2) := G₁ i j + G₂ i j
  have hG (i j : Fin 2) : HasWeakLineDerivOn volume Ω
      (fun x => A x i j • innerSL ℝ (W1p.gradient u x) (b j)) (Wkp.value m (G i j)) (b i) := by
    have h : ((m + 1 : ℕ) : ℕ∞ω) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hp := ((hP i j).congr_ae (hDa j)).contDiffOn_smul_of_ne_zero ((hA i j).mono hsub) h
    refine hp.congr_ae_deriv ?_
    filter_upwards [hG₁ i j, hG₂ i j, hDa j, Lp.coeFn_add (Wkp.value m (G₁ i j))
      (Wkp.value m (G₂ i j))] with x h₁ h₂ hD h₃
    change _ = Wkp.value m (G₁ i j + G₂ i j) x
    have hv : Wkp.value m (Wkp.lowerOrder m (D j)) x =
        Wkp.value (m + 1) (D j) x := by
      simp only [Wkp.value_succ]
    rw [Wkp.value_add, h₃, Pi.add_apply, h₁, h₂, hv, hD]
    rfl
  exact ⟨G, hG⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_exists_differentiated_flux_derivatives
