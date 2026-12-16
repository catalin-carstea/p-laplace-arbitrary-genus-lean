import WolffPhysicalBallH4Estimate
import WolffInteriorDriftH4

noncomputable section

set_option maxHeartbeats 7100000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal ContDiff Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Combine the first weak-gradient estimate with the higher drift
estimate on the rescaled balls, keeping the forcing factor h². -/
theorem exists_rescaledBall_H4_of_weakDrift_witness
    {V : Opens E} (hV : V ≤ ballOpens 0 2) (hOne : ballOpens 0 1 ≤ V)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {b : E → E} {c : E → ℝ}
    (h : ℝ) {C₁ C₄ : ℝ} (hC₄ : 0 ≤ C₄)
    (hHigher : ∀ (G : AffineSobolevSpace V 2) (u : AffineSobolevSpace V 1),
      HasWeakDriftEquation a b c u (Wkp.value 2 G) →
      ∃ Z : AffineSobolevSpace (ballOpens 0 1) 4,
        (Wkp.value 4 Z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens 0 1)]
          Wkp.value 1 u ∧ ‖Z‖ ≤ C₄ * (‖u‖ + ‖G‖))
    (W : AffineSobolevSpace (ballOpens 0 2) 0) (Fhat : AffineSobolevSpace (ballOpens 0 2) 2)
    (u : AffineSobolevSpace V 1)
    (hu : (W1p.value u : E → ℝ) =ᵐ[(volume : Measure E).restrict V] Wkp.value 0 W)
    (hGrad : ‖W1p.gradient u‖ ≤ C₁ * (‖W‖ + h ^ 2 * ‖Fhat‖))
    (hWeak : HasWeakDriftEquation a b c u (Wkp.value 2 ((-(h ^ 2)) • Wkp.restrictL hV 2 Fhat))) :
    ∃ Z : AffineSobolevSpace (ballOpens 0 1) 4,
      (Wkp.value 4 Z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens 0 1)]
        Wkp.value 0 W ∧
      ‖Z‖ ≤ (C₄ * (1 + C₁)) * (‖W‖ + h ^ 2 * ‖Fhat‖) := by
  let G := (-(h ^ 2)) • Wkp.restrictL hV 2 Fhat
  obtain ⟨Z, hZ, hZN⟩ := hHigher G u hWeak
  have huW := hu.filter_mono
    (ae_mono (Measure.restrict_mono_set volume hOne))
  rw [Wkp.value_one] at hZ
  have hVnorm : ‖W1p.value u‖ ≤ ‖W‖ := by
    have he : W1p.value u = Wkp.value 0 (Wkp.restrictL hV 0 W) :=
      Lp.ext (hu.trans (Wkp.value_restrictL_ae hV 0 W).symm)
    rw [he, Wkp.value_zero]
    exact Wkp.norm_restrictL_le hV 0 W
  have hGnorm : ‖G‖ ≤ h ^ 2 * ‖Fhat‖ := by
    change ‖(-(h ^ 2)) • Wkp.restrictL hV 2 Fhat‖ ≤ _
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (sq_nonneg h)]
    exact mul_le_mul_of_nonneg_left (Wkp.norm_restrictL_le hV 2 Fhat) (sq_nonneg h)
  refine ⟨Z, hZ.trans huW, hZN.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC₄
  calc
    _ ≤ (‖W‖ + C₁ * (‖W‖ + h ^ 2 * ‖Fhat‖)) + h ^ 2 * ‖Fhat‖ :=
      add_le_add ((W1p.norm_le_norm_value_add_norm_gradient u).trans (add_le_add hVnorm hGrad)) hGnorm
    _ = _ := by ring

/-- Apply the checked quantitative drift H⁴ theorem on three nested
subballs, then transfer the resulting estimate to the physical ball. -/
theorem exists_physicalBall_H4_of_weakDrift_witness
    (q : E) (h : ℝ) (hh : 0 < h)
    {V X Y : Opens E} (hV : V ≤ ballOpens 0 2) (hX : X ≤ V) (hY : Y ≤ X)
    (hOne : ballOpens 0 1 ≤ Y)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (fun x => a x i j))
    (hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ ((volume : Measure E).restrict V))
    {b : E → E} (hb : ContDiff ℝ ∞ b) {c : E → ℝ} (hc : ContDiff ℝ ∞ c)
    {M D₁ D₂ D₃ C₁ : ℝ} (hM : 0 ≤ M) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hD₃ : 0 ≤ D₃)
    (hC₁ : 0 ≤ C₁)
    (hJets : ∀ (l i j : Fin 2), let p (x : E) := fderiv ℝ (fun y => a y i j) x (e l)
      let s (x : E) := fderiv ℝ p x (e i)
      ∀ x ∈ V, |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |s x| ≤ M ∧ ‖∇ s x‖ ≤ M)
    (hB : ∀ j x, x ∈ V → |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
      ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M)
    (hC : ∀ x ∈ V, |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
      ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M)
    {U : Opens E} (hUV : U ≤ V) (hXU : X ≤ U)
    (h₂₁ : W2pInteriorEstimate (μ := (volume : Measure E)) hUV a D₁)
    (h₂₂ : W2pInteriorEstimate (μ := (volume : Measure E)) hXU a D₂)
    (h₂₃ : W2pInteriorEstimate (μ := (volume : Measure E)) hY a D₃) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : AffineSobolevSpace (ballOpens q (2 * h)) 0)
      (F : AffineSobolevSpace (ballOpens q (2 * h)) 2),
      (∀ (W : AffineSobolevSpace (ballOpens 0 2) 0)
        (Fhat : AffineSobolevSpace (ballOpens 0 2) 2),
        AffineWkpRead (affineDilation q h) h 0 w W →
        AffineWkpRead (affineDilation q h) h 2 F Fhat →
        ∃ u : AffineSobolevSpace V 1,
          (W1p.value u : E → ℝ) =ᵐ[(volume : Measure E).restrict V] Wkp.value 0 W ∧
          ‖W1p.gradient u‖ ≤ C₁ * (‖W‖ + h ^ 2 * ‖Fhat‖) ∧
          HasWeakDriftEquation a b c u (Wkp.value 2 ((-(h ^ 2)) • Wkp.restrictL hV 2 Fhat))) →
      ∃ z : AffineSobolevSpace (ballOpens q h) 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens q h)]
          Wkp.value 0 w ∧ semiclassicalWkpNormSq h 4 z ≤
          C * (semiclassicalWkpNormSq h 0 w + h ^ 4 * semiclassicalWkpNormSq h 2 F) := by
  obtain ⟨C₄, hC₄, hHigher⟩ := exists_W4p_norm_of_weakDrift hUV hXU hY ha hcoeff hb hc
    hM hD₁ hD₂ hD₃ hJets hB hC h₂₁ h₂₂ h₂₃
  let C := C₄ * (1 + C₁)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hHigher' (G : AffineSobolevSpace V 2) (u : AffineSobolevSpace V 1)
    (hEq : HasWeakDriftEquation a b c u (Wkp.value 2 G)) :
    ∃ Z : AffineSobolevSpace (ballOpens 0 1) 4,
      (Wkp.value 4 Z : E → ℝ) =ᵐ[(volume : Measure E).restrict (ballOpens 0 1)] Wkp.value 1 u ∧
      ‖Z‖ ≤ C₄ * (‖u‖ + ‖G‖) := by
    obtain ⟨Z, hZ, hn⟩ := hHigher G u hEq
    refine ⟨Wkp.restrictL hOne 4 Z, ?_, (Wkp.norm_restrictL_le hOne 4 Z).trans hn⟩
    exact (Wkp.value_restrictL_ae hOne 4 Z).trans
      (hZ.filter_mono (ae_mono (Measure.restrict_mono_set volume hOne)))
  refine ⟨2 * C ^ 2, by positivity, ?_⟩
  intro w F hFirst
  apply exists_physicalBall_H4_of_rescaled_estimate q h hh C hC w F
  intro W Fhat hW hF
  obtain ⟨u, hu, hGrad, hEq⟩ := hFirst W Fhat hW hF
  exact exists_rescaledBall_H4_of_weakDrift_witness hV
    (hOne.trans (hY.trans hX)) h hC₄ hHigher' W Fhat u hu hGrad hEq

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_rescaledBall_H4_of_weakDrift_witness
#print axioms PLaplaceGenus.Wolff.exists_physicalBall_H4_of_weakDrift_witness
