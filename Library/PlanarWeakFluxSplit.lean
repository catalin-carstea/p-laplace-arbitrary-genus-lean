import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
import TauCeti.Analysis.Sobolev.Leibniz

noncomputable section

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 165000

open MeasureTheory Filter Set TopologicalSpace InnerProductSpace Matrix LineDeriv
open TauCeti TauCeti.PDE
open scoped NNReal ENNReal Distributions InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Coordinatewise expression of the variable principal energy against a
smooth compactly supported test function. -/
theorem planar_energyFormH1_flux_test {Ω : Opens E} {a : E → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) Ω) (u : W1p volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∑ i, ∑ j, ∫ x, lineDeriv ℝ (φ : E → ℝ) x (b i) •
        (a x i j • innerSL ℝ (W1p.gradient u x) (b j)) := by
  have hloc : ∀ i j, LocallyIntegrableOn
      (fun x => a x i j • innerSL ℝ (W1p.gradient u x) (b j)) Ω volume := fun i j =>
    ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv.continuousOn_smul
      Ω.isOpen.isLocallyClosed (ha i j)
  have hB : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (η ξ : E), matrixBilinearForm A η ξ =
      ∑ i, ∑ j, ⟪η, b i⟫_ℝ * (A i j * innerSL ℝ ξ (b j)) := fun A η ξ => by
    simp only [innerSL_apply_apply, EuclideanSpace.inner_basisFun_real, matrixBilinearForm_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [energyFormH1_zero_zero_eq_setIntegral]
  calc
    ∫ x in Ω, matrixBilinearForm (a x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x) (W1p.gradient u x)
      = ∫ x in Ω, ∑ i, ∑ j, lineDeriv ℝ (φ : E → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient u x) (b j)) := by
        refine integral_congr_ae ?_
        filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [W1p.gradient_ofTestFunctionₗ, hx, hB]
        simp only [smul_eq_mul, inner_gradient_left,
          (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    _ = ∑ i, ∑ j, ∫ x in Ω, lineDeriv ℝ (φ : E → ℝ) x (b i) •
          (a x i j • innerSL ℝ (W1p.gradient u x) (b j)) := by
        rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict]
        exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ =>
          (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc i j) φ (b i)).restrict
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b i)

/-- The equation determines the derivative of the one remaining flux term
once all terms except the normal-normal term have a weak derivative. -/
theorem planar_hasWeakNormalFluxDerivative {Ω : Opens E} (k : Fin 2)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} (ha : ∀ i j, ContinuousOn (fun x => a x i j) Ω)
    (u : W1p volume Ω 2) (f : E → ℝ) (hf : LocallyIntegrableOn f Ω volume)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • f x)
    (G : (Fin 2 × Fin 2) → E → ℝ)
    (hG : ∀ p, p ≠ (k, k) →
      HasWeakLineDerivOn volume Ω
        (fun x => a x p.1 p.2 • innerSL ℝ (W1p.gradient u x) (b p.2))
        (G p) (b p.1)) :
    HasWeakLineDerivOn volume Ω
      (fun x => a x k k • innerSL ℝ (W1p.gradient u x) (b k))
      (fun x => -(f x + ∑ p ∈ Finset.univ.erase (k, k), G p x)) (b k) := by
  classical
  let S := (Finset.univ : Finset (Fin 2 × Fin 2)).erase (k, k)
  have hlocG (p : Fin 2 × Fin 2) (hp : p ∈ S) : LocallyIntegrableOn (G p) Ω volume :=
    (hG p (Finset.ne_of_mem_erase hp)).locallyIntegrableOn_deriv
  have hlocS : LocallyIntegrableOn (fun x => ∑ p ∈ S, G p x) Ω volume := by
    simpa only [Finset.sum_apply] using
      (locallyIntegrableOn_finsetSum S hlocG)
  refine hasWeakLineDerivOn_iff_testFunction.mpr ⟨inferInstance,
    ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b k)).locallyIntegrableOn_deriv.continuousOn_smul
      Ω.isOpen.isLocallyClosed (ha k k), (hf.add hlocS).neg, ?_⟩
  intro φ
  let B (p : Fin 2 × Fin 2) := ∫ x, lineDeriv ℝ (φ : E → ℝ) x (b p.1) •
    (a x p.1 p.2 • innerSL ℝ (W1p.gradient u x) (b p.2))
  have hI : (∑ p : Fin 2 × Fin 2, B p) = ∫ x, (φ : E → ℝ) x • f x := by
    rw [Fintype.sum_prod_type]
    exact (planar_energyFormH1_flux_test ha u φ).symm.trans (hu φ)
  have hsplit : (∑ p ∈ S, B p) + B (k, k) = ∫ x, (φ : E → ℝ) x • f x :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ _)).trans hI
  have hS : (∑ p ∈ S, B p) = -(∫ x, (φ : E → ℝ) x • ∑ p ∈ S, G p x) := by
    simp_rw [smul_eq_mul, Finset.mul_sum]
    have hi (p : Fin 2 × Fin 2) (hp : p ∈ S) : Integrable (fun x => φ x * G p x) volume := by
      simpa only [smul_eq_mul] using φ.integrable_smul (hlocG p hp)
    rw [integral_finsetSum _ hi, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p hp => by
      simpa only [B, smul_eq_mul] using
        (hG p (Finset.ne_of_mem_erase hp)).integral_lineDeriv_smul_eq_neg_integral_smul φ
  rw [hS] at hsplit
  change B (k, k) = -∫ x, (φ : E → ℝ) x • -(f x + ∑ p ∈ S, G p x)
  rw [show (fun x => (φ : E → ℝ) x • -(f x + ∑ p ∈ S, G p x)) =
    fun x => -((φ : E → ℝ) x • f x + (φ : E → ℝ) x • ∑ p ∈ S, G p x) by
      funext x; rw [smul_neg, smul_add]]
  rw [integral_neg, neg_neg, integral_add (φ.integrable_smul hf) (φ.integrable_smul hlocS)]
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_hasWeakNormalFluxDerivative
