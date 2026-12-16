import PlanarSobolevFluxBootstrapFinite
import PlanarFiniteDifferentiatedEquation
import FlatHalfBallSobolevFourJet

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 165000

open Filter Set TopologicalSpace MeasureTheory Matrix InnerProductSpace TauCeti TauCeti.PDE
open scoped ContDiff Distributions InnerProductSpace

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Once H² regularity is known for a weak solution and two successive tangential
derivatives on a common smaller patch, finite-order flux recovery gives H⁴.
The second and third fields can be obtained by applying the H² boundary estimate
again to the localized differentiated equations. -/
theorem planar_H4_of_three_tangential_H2_fields
    {Ω : Opens E} {U : Set E} (hU : IsOpen U) (hΩ : IsCompact (closure (Ω : Set E)))
    (hΩU : closure (Ω : Set E) ⊆ U) {a : E → Matrix (Fin 2) (Fin 2) ℝ}
    (ha : ∀ i j, ContDiffOn ℝ 3 (fun x => a x i j) U)
    (j k : Fin 2) (hjk : j ≠ k) (hAk : ∀ x ∈ U, a x k k ≠ 0)
    (u : W1p volume Ω 2) (W T TT F : Wkp volume Ω 2 2) (hW : Wkp.value 2 W = W1p.value u)
    (hT : HasWeakLineDerivOn volume Ω (W1p.value u) (Wkp.value 2 T) (b j))
    (hTT : HasWeakLineDerivOn volume Ω (Wkp.value 2 T) (Wkp.value 2 TT) (b j))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value 2 F x) :
    ∃ V : Wkp volume Ω 2 4, Wkp.value 4 V = W1p.value u := by
  let F₁ := Wkp.lowerOrder 1 F
  have hF₁ (φ : 𝓓(Ω, ℝ)) :
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x, (φ : E → ℝ) x • Wkp.value 1 F₁ x := by simpa only [F₁, Wkp.value_succ] using hu φ
  have ha₂ (i j : Fin 2) : ContDiffOn ℝ 2 (fun x => a x i j) U :=
    (ha i j).of_le (by norm_num)
  obtain ⟨W₃, hW₃⟩ := planar_exists_sobolev_order_of_weak_flux_and_tangent_nat
    hU hΩ hΩU 1 ha₂ j k hjk hAk u W hW T hT F₁ hF₁
  let t := Wkp.firstOrder 1 T
  have htu : HasWeakLineDerivOn volume Ω (W1p.value u) (W1p.value t) (b j) := by
    simpa only [t, Wkp.value_firstOrder] using hT
  obtain ⟨Ft, hFt⟩ := planar_finite_differentiated_equation hU hΩ hΩU 1 ha W₃ hW₃ F htu hu
  have hTval : Wkp.value 2 T = W1p.value t := (Wkp.value_firstOrder 1 T).symm
  have htt : HasWeakLineDerivOn volume Ω (W1p.value t) (Wkp.value 2 TT) (b j) := by
    rw [← hTval]
    exact hTT
  obtain ⟨T₃, hT₃⟩ := planar_exists_sobolev_order_of_weak_flux_and_tangent_nat
    hU hΩ hΩU 1 ha₂ j k hjk hAk t T hTval TT htt Ft hFt
  have hT₃' : HasWeakLineDerivOn volume Ω (W1p.value u) (Wkp.value 3 T₃) (b j) := by
    rw [hT₃]
    exact htu
  exact planar_exists_sobolev_order_of_weak_flux_and_tangent_nat
    hU hΩ hΩU 2 ha j k hjk hAk u W₃ hW₃ T₃ hT₃' F hu

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_H4_of_three_tangential_H2_fields
