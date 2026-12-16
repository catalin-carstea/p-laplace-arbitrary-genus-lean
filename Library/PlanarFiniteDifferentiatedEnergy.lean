import PlanarWeakFluxSplit
import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.HigherOrder

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 175000

open Filter Set TopologicalSpace MeasureTheory Matrix InnerProductSpace LineDeriv
open TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem planar_energyFormH1_transfer_derivative
    {Ω : Opens E} {a : E → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 1 (fun x => a x i j) Ω)
    {u d : W1p volume Ω 2} {e : E}
    (hd : HasWeakLineDerivOn volume Ω (W1p.value u) (W1p.value d) e) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      -energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 (∂_{e} φ)) -
        energyFormH1 (fun x => Matrix.of fun i j => fderiv ℝ (fun y => a y i j) x e) 0 0 u
          (W1p.ofTestFunctionₗ volume Ω 2 φ) := by
  have hΩ : IsLocallyClosed (Ω : Set E) := Ω.isOpen.isLocallyClosed
  have hda : ∀ i j, ContinuousOn (fun x => fderiv ℝ (fun y => a y i j) x e) Ω := fun i j =>
    ((ha i j).continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
  rw [planar_energyFormH1_flux_test (fun i j => (ha i j).continuousOn),
    planar_energyFormH1_flux_test (fun i j => (ha i j).continuousOn),
    planar_energyFormH1_flux_test (fun i j => by simpa using hda i j)]
  simp only [Matrix.of_apply, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  have hcomm : ∀ j, HasWeakLineDerivOn volume Ω (fun x => innerSL ℝ (W1p.gradient u x) (b j))
      (fun x => innerSL ℝ (W1p.gradient d x) (b j)) e := fun j =>
    hd.comm ((W1p.hasWeakFDerivOn d).hasWeakLineDerivOn (b j))
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp := (hcomm j).contDiffOn_smul_of_ne_zero (ha i j) one_ne_zero
  have h := hp.integral_lineDeriv_smul_eq_neg_integral_smul (∂_{b i} φ)
  have hint₁ := TestFunction.integrable_smul (∂_{b i} φ)
    ((hcomm j).locallyIntegrableOn_deriv.continuousOn_smul hΩ (ha i j).continuousOn)
  have hint₂ := TestFunction.integrable_smul (∂_{b i} φ)
    ((hcomm j).locallyIntegrableOn.continuousOn_smul hΩ (hda i j))
  simp only [smul_add] at h
  rw [integral_add hint₁ hint₂] at h
  simp only [TestFunction.lineDerivOp_apply, TestFunction.lineDeriv_lineDerivOp_comm φ (b i) e] at h ⊢
  linarith only [h]

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_energyFormH1_transfer_derivative
