import WolffDilatedWeakDriftWitness
import WolffRescaledDriftH4

noncomputable section

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal NNReal ContDiff Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- From the rescaled chart distributional equation to the physical H⁴
estimate. The first-order constant is the quantitative L²-to-H¹ bound.
The higher-order factor is the explicit uniform drift constant. -/
theorem exists_physicalBall_H4_of_dilatedDistribution_uniform
    {V U X Y Z : Opens E} {r R : ℝ}
    (hV : (V : Set E) = ball 0 R) (hU : (U : Set E) = ball 0 r)
    (hrR : r < R) (hV₂ : closure (V : Set E) ⊆ (ballOpens 0 2 : Set E))
    (hX : X ≤ U) (hY : Y ≤ X) (hZ : Z ≤ Y) (hOne : ballOpens 0 1 ≤ Z)
    {lo hi : ℝ} (hlo : 0 < lo)
    (K B : Fin 2 → Fin 2 → ℝ≥0)
    (Czero Cdrift : ℝ) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift) :
    ∃ Cfirst : ℝ, 0 ≤ Cfirst ∧ ∀ (q : E) (h : ℝ) (_hh : 0 < h) {Aₜ : E → G →L[ℝ] E} (_hA : ContDiff ℝ ∞ Aₜ)
      (_hell : UniformlyEllipticOn (V : Set E) (fun x i j => transposeTestCoefficient Aₜ i j x) lo hi)
      (_hK : ∀ i j, LipschitzWith (K i j) (transposeTestCoefficient Aₜ i j))
      (_hB : ∀ i j x, ‖fderiv ℝ (transposeTestCoefficient Aₜ i j) x (e j)‖ ≤ (B i j : ℝ)),
      let a (x : E) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => transposeTestCoefficient Aₜ i j x
      ∀ {b : E → E} {c : E → ℝ},
      ContDiff ℝ ∞ b → ContDiff ℝ ∞ c →
      (∀ x ∈ (ballOpens 0 2 : Set E), |coordinateDivergence b x - c x| ≤ Czero) →
      (∀ i : Fin 2, ∀ x ∈ (ballOpens 0 2 : Set E), |b x i| ≤ Cdrift) →
      MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ ((volume : Measure E).restrict U) →
      ∀ {M D₁ D₂ D₃ : ℝ}, 0 ≤ M → 0 ≤ D₁ → 0 ≤ D₂ → 0 ≤ D₃ →
      (∀ (l i j : Fin 2), let p (x : E) := fderiv ℝ (fun y => a y i j) x (e l)
        let s (x : E) := fderiv ℝ p x (e i)
        ∀ x ∈ U, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |s x| ≤ M ∧ ‖∇ s x‖ ≤ M) →
      (∀ j x, x ∈ U → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
        ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M) →
      (∀ x ∈ U, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
        ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M) →
      W2pInteriorEstimate (μ := (volume : Measure E)) hX a D₁ →
      W2pInteriorEstimate (μ := (volume : Measure E)) hY a D₂ →
      W2pInteriorEstimate (μ := (volume : Measure E)) hZ a D₃ →
      ∀ (w : AffineSobolevSpace (ballOpens q (2 * h)) 0)
        (F : AffineSobolevSpace (ballOpens q (2 * h)) 2),
      (∀ (W : AffineSobolevSpace (ballOpens 0 2) 0)
        (Fhat : AffineSobolevSpace (ballOpens 0 2) 2),
        AffineWkpRead (affineDilation q h) h 0 w W →
        AffineWkpRead (affineDilation q h) h 2 F Fhat →
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens 0 2 →
          (∫ x in ballOpens 0 2, Wkp.value 0 W x * divergenceTestExpression Aₜ b c φ x) =
            ∫ x in ballOpens 0 2, (h ^ 2 * Wkp.value 2 Fhat x) * φ x) →
      ∃ z : AffineSobolevSpace (ballOpens q h) 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens q h)]
          Wkp.value 0 w ∧ semiclassicalWkpNormSq h 4 z ≤
          2 * (weakDriftH4Constant (Fintype.card (Fin 2)) M D₁ D₂ D₃ * (1 + Cfirst)) ^ 2 *
            (semiclassicalWkpNormSq h 0 w + h ^ 4 * semiclassicalWkpNormSq h 2 F) := by
  obtain ⟨C, hC, hFirst⟩ := exists_W1p_weakDrift_of_dilatedDistribution_uniform hV hU hrR hV₂
    (hi := hi) hlo K B Czero Cdrift hZero hDrift
  refine ⟨C, hC, ?_⟩
  intro q h hh Aₜ hA hell hK hB a b c hb hc hD₀ hD₁ hcoeff M D₁ D₂ D₃ hM hD₁' hD₂ hD₃ hJets hbJets hcJets
    h₂₁ h₂₂ h₂₃ w F hDist
  let C₄ := weakDriftH4Constant (Fintype.card (Fin 2)) M D₁ D₂ D₃
  have hC₄ : 0 ≤ C₄ := weakDriftH4Constant_nonneg _ hM hD₁' hD₂ hD₃
  have hHigher (datum : AffineSobolevSpace U 2) (u : AffineSobolevSpace U 1)
      (he : HasWeakDriftEquation a b c u (Wkp.value 2 datum)) :
      ∃ z : AffineSobolevSpace (ballOpens 0 1) 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens 0 1)]
          Wkp.value 1 u ∧ ‖z‖ ≤ C₄ * (‖u‖ + ‖datum‖) := by
    obtain ⟨Z, hZV, hZN⟩ := exists_W4p_norm_of_weakDrift_uniform hX hY hZ
      (contDiff_transposeTestCoefficient hA) hcoeff hb hc hM hD₁' hD₂ hD₃ hJets hbJets hcJets
      h₂₁ h₂₂ h₂₃ datum u he
    refine ⟨Wkp.restrictL hOne 4 Z, ?_, (Wkp.norm_restrictL_le hOne 4 Z).trans hZN⟩
    exact (Wkp.value_restrictL_ae hOne 4 Z).trans
      (hZV.filter_mono (ae_mono (Measure.restrict_mono_set volume hOne)))
  apply exists_physicalBall_H4_of_rescaled_estimate q h hh (C₄ * (1 + C)) (by positivity) w F
  intro W Fhat hW hF
  obtain ⟨hU₂, u, hu, hGN, hWeak⟩ :=
    hFirst h hA hell hK hB hb hc hD₀ hD₁ hcoeff hM hbJets hcJets W Fhat (hDist W Fhat hW hF)
  exact exists_rescaledBall_H4_of_weakDrift_witness hU₂
    (hOne.trans (hZ.trans (hY.trans hX))) h hC₄ hHigher W Fhat u hu hGN hWeak

theorem exists_physicalBall_H4_of_dilatedDistribution
    (q : E) (h : ℝ) (hh : 0 < h)
    {V U X Y Z : Opens E} {r R : ℝ}
    (hV : (V : Set E) = ball 0 R) (hU : (U : Set E) = ball 0 r)
    (hrR : r < R) (hV₂ : closure (V : Set E) ⊆ (ballOpens 0 2 : Set E))
    (hX : X ≤ U) (hY : Y ≤ X) (hZ : Z ≤ Y) (hOne : ballOpens 0 1 ≤ Z)
    {Aₜ : E → G →L[ℝ] E} (hA : ContDiff ℝ ∞ Aₜ)
    {lo hi : ℝ}
    (hell : UniformlyEllipticOn (V : Set E) (fun x i j => transposeTestCoefficient Aₜ i j x) lo hi)
    (K B : Fin 2 → Fin 2 → ℝ≥0)
    (hK : ∀ i j, LipschitzWith (K i j) (transposeTestCoefficient Aₜ i j))
    (hB : ∀ i j x, ‖fderiv ℝ (transposeTestCoefficient Aₜ i j) x (e j)‖ ≤ (B i j : ℝ))
    (Czero Cdrift : ℝ) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift) :
    let a (x : E) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => transposeTestCoefficient Aₜ i j x
    ∃ Cfirst : ℝ, 0 ≤ Cfirst ∧ ∀ {b : E → E} {c : E → ℝ},
      ContDiff ℝ ∞ b → ContDiff ℝ ∞ c →
      (∀ x ∈ (ballOpens 0 2 : Set E), |coordinateDivergence b x - c x| ≤ Czero) →
      (∀ i : Fin 2, ∀ x ∈ (ballOpens 0 2 : Set E), |b x i| ≤ Cdrift) →
      MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ ((volume : Measure E).restrict U) →
      ∀ {M D₁ D₂ D₃ : ℝ}, 0 ≤ M → 0 ≤ D₁ → 0 ≤ D₂ → 0 ≤ D₃ →
      (∀ (l i j : Fin 2), let p (x : E) := fderiv ℝ (fun y => a y i j) x (e l)
        let s (x : E) := fderiv ℝ p x (e i)
        ∀ x ∈ U, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |s x| ≤ M ∧ ‖∇ s x‖ ≤ M) →
      (∀ j x, x ∈ U → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
        ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M) →
      (∀ x ∈ U, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
        ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M) →
      W2pInteriorEstimate (μ := (volume : Measure E)) hX a D₁ →
      W2pInteriorEstimate (μ := (volume : Measure E)) hY a D₂ →
      W2pInteriorEstimate (μ := (volume : Measure E)) hZ a D₃ →
      ∀ (w : AffineSobolevSpace (ballOpens q (2 * h)) 0)
        (F : AffineSobolevSpace (ballOpens q (2 * h)) 2),
      (∀ (W : AffineSobolevSpace (ballOpens 0 2) 0)
        (Fhat : AffineSobolevSpace (ballOpens 0 2) 2),
        AffineWkpRead (affineDilation q h) h 0 w W →
        AffineWkpRead (affineDilation q h) h 2 F Fhat →
        ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens 0 2 →
          (∫ x in ballOpens 0 2, Wkp.value 0 W x * divergenceTestExpression Aₜ b c φ x) =
            ∫ x in ballOpens 0 2, (h ^ 2 * Wkp.value 2 Fhat x) * φ x) →
      ∃ z : AffineSobolevSpace (ballOpens q h) 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens q h)]
          Wkp.value 0 w ∧ semiclassicalWkpNormSq h 4 z ≤
          2 * (weakDriftH4Constant (Fintype.card (Fin 2)) M D₁ D₂ D₃ * (1 + Cfirst)) ^ 2 *
            (semiclassicalWkpNormSq h 0 w + h ^ 4 * semiclassicalWkpNormSq h 2 F) := by
  intro a
  obtain ⟨C, hC, hEst⟩ := exists_physicalBall_H4_of_dilatedDistribution_uniform
    hV hU hrR hV₂ hX hY hZ hOne (hi := hi) hell.pos K B Czero Cdrift hZero hDrift
  exact ⟨C, hC, hEst q h hh hA hell hK hB⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_physicalBall_H4_of_dilatedDistribution_uniform
#print axioms PLaplaceGenus.Wolff.exists_physicalBall_H4_of_dilatedDistribution
