import PlanarWeakEquationRestriction
import BeltramiDensity

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Filter LineDeriv Matrix MeasureTheory Set TopologicalSpace TauCeti TauCeti.PDE
open scoped Distributions ENNReal InnerProductSpace NNReal

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The Cartesian components of the weak gradient, in the orthonormal
coordinate basis of the planar energy form. -/
def planarWeakCovector {Ω : Opens E} (u : W1p volume Ω 2) (q : E) : Covector :=
  fun i => innerSL ℝ (W1p.gradient u q) (b i)

/-- A weak potential with a weak stream satisfies the homogeneous
conductivity equation. The cancellation uses mixed derivatives of the
test function and requires only first derivatives of the potentials. -/
theorem planar_energyFormH1_zero_of_weak_stream
    {Ω : Opens E} {a : E → Mat₂}
    (ha : ∀ i j, ContinuousOn (fun q => a q i j) Ω)
    (u v : W1p volume Ω 2)
    (hstream : ∀ᵐ q ∂volume.restrict Ω,
      planarWeakCovector v q = streamCovector (a q) (planarWeakCovector u q))
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
  let J (q : E) := a q *ᵥ planarWeakCovector u q
  let dφ (i : Fin 2) (q : E) := lineDeriv ℝ (φ : E → ℝ) q (b i)
  have hFlux (i : Fin 2) :
      ∑ j, (∫ q, dφ i q • (a q i j • planarWeakCovector u q j)) =
        ∫ q in Ω, dφ i q • J q i := by
    have hloc (j : Fin 2) : LocallyIntegrableOn
        (fun q => a q i j • planarWeakCovector u q j) Ω volume :=
      ((W1p.hasWeakFDerivOn u).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv
        |>.continuousOn_smul Ω.isOpen.isLocallyClosed (ha i j)
    have hI (j : Fin 2) :
        Integrable (fun q => dφ i q • (a q i j • planarWeakCovector u q j))
          (volume.restrict Ω) :=
      (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc j) φ (b i)).restrict
    calc
      ∑ j, (∫ q, dφ i q • (a q i j • planarWeakCovector u q j))
          = ∑ j, ∫ q in Ω, dφ i q • (a q i j • planarWeakCovector u q j) :=
        Finset.sum_congr rfl fun j _ =>
          (setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b i)).symm
      _ = ∫ q in Ω, dφ i q • J q i := by
        rw [← integral_finsetSum _ fun j _ => hI j]
        congr 1
        funext q
        simp only [J, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  rw [planar_energyFormH1_flux_test ha]
  change (∑ i, ∑ j, ∫ q, dφ i q • (a q i j • planarWeakCovector u q j)) = 0
  simp only [hFlux, Fin.sum_univ_two]
  have h₀ : (∫ q in Ω, dφ 0 q • J q 0) =
      ∫ q in Ω, dφ 0 q • planarWeakCovector v q 1 := by
    apply integral_congr_ae
    filter_upwards [hstream] with q hq
    rw [hq]
    rfl
  have h₁ : (∫ q in Ω, dφ 1 q • J q 1) =
      ∫ q in Ω, dφ 1 q • (-planarWeakCovector v q 0) := by
    apply integral_congr_ae
    filter_upwards [hstream] with q hq
    rw [hq]
    simp [streamCovector, J]
  rw [h₀, h₁, setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b 0),
    setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b 1)]
  have h₀' := ((W1p.hasWeakFDerivOn v).hasWeakLineDerivOn (b 1)).integral_lineDeriv_smul_eq_neg_integral_smul
    (∂_{b 0} φ)
  have h₁' := ((W1p.hasWeakFDerivOn v).hasWeakLineDerivOn (b 0)).integral_lineDeriv_smul_eq_neg_integral_smul
    (∂_{b 1} φ)
  simp only [TestFunction.lineDerivOp_apply, TestFunction.lineDeriv_lineDerivOp_comm φ (b 0) (b 1)]
    at h₀' h₁'
  simpa only [dφ, planarWeakCovector, smul_neg, integral_neg, sub_eq_add_neg]
    using sub_eq_zero.mpr (neg_inj.mp (h₀'.symm.trans h₁'))

#print axioms planar_energyFormH1_zero_of_weak_stream

end PLaplaceGenus
