import WolffDilatedDistributionH4
import WolffUniformBallInteriorH2
import WolffPlanarSobolev

noncomputable section

set_option maxHeartbeats 9500000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false

open Set Filter Metric MeasureTheory TopologicalSpace TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Gradient InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Global smooth extensions of the rescaled coefficients with common bounds.
The distributional equation is only tested on the original radius-two ball. -/
structure RescaledDriftBounds (lo hi M Czero Cdrift : ℝ)
    (K B : Fin 2 → Fin 2 → ℝ≥0) (Kform : ℝ≥0)
    (Aₜ : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ) : Prop where
  principal_smooth : ContDiff ℝ ∞ Aₜ
  drift_smooth : ContDiff ℝ ∞ b
  mass_smooth : ContDiff ℝ ∞ c
  elliptic : UniformlyEllipticOn univ (fun x i j => transposeTestCoefficient Aₜ i j x) lo hi
  principal_lipschitz : LipschitzWith Kform fun x =>
    matrixBilinearForm (fun i j => transposeTestCoefficient Aₜ i j x)
  entry_lipschitz : ∀ i j, LipschitzWith (K i j) (transposeTestCoefficient Aₜ i j)
  diagonal_bound : ∀ i j x, ‖fderiv ℝ (transposeTestCoefficient Aₜ i j) x (e j)‖ ≤ (B i j : ℝ)
  mixed_mass : ∀ x ∈ (ballOpens 0 2 : Set E), |coordinateDivergence b x - c x| ≤ Czero
  mixed_drift : ∀ i : Fin 2, ∀ x ∈ (ballOpens 0 2 : Set E), |b x i| ≤ Cdrift
  principal_jets : ∀ (l i j : Fin 2),
    let p (x : E) := fderiv ℝ (transposeTestCoefficient Aₜ i j) x (e l)
    let s (x : E) := fderiv ℝ p x (e i)
    ∀ x ∈ ballOpens 0 (3 / 2), |p x| ≤ M ∧ ‖∇ p x‖ ≤ M ∧ |s x| ≤ M ∧ ‖∇ s x‖ ≤ M
  drift_jets : ∀ j x, x ∈ ballOpens 0 (3 / 2) →
    |b x j| ≤ M ∧ ‖∇ (fun y => b y j) x‖ ≤ M ∧
      ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ (fun z => b z j) y (e i)) x‖ ≤ M
  mass_jets : ∀ x ∈ ballOpens 0 (3 / 2), |c x| ≤ M ∧ ‖∇ c x‖ ≤ M ∧
    ∀ i : Fin 2, ‖∇ (fun y => fderiv ℝ c y (e i)) x‖ ≤ M

/-- Quantitative H⁴ regularity on a fixed relatively compact subchart from
the actual radius-two distributional equations and common coefficient bounds.
The three H² estimates are supplied by checked fixed-ball cutoffs. -/
theorem exists_chart_H4_of_uniform_dilatedDistribution_of_margin
    {lo hi M Czero Cdrift : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (hM : 0 ≤ M)
    (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift)
    (K B : Fin 2 → Fin 2 → ℝ≥0) (Kform : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Ω V : Opens E} {K₀ : Set E} {δ h : ℝ}, IsCompact K₀ →
        (Ω : Set E) ⊆ K₀ → (∀ q ∈ K₀, closedBall q δ ⊆ V) → 0 < h → 2 * h ≤ δ →
      ∀ (w : AffineSobolevSpace V 0) (F : AffineSobolevSpace V 2),
      (∀ q ∈ K₀, ∀ hq : ballOpens q (2 * h) ≤ V,
        ∃ (Aₜ : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ),
          RescaledDriftBounds lo hi M Czero Cdrift K B Kform Aₜ b c ∧
          ∀ (W : AffineSobolevSpace (ballOpens 0 2) 0)
            (Fhat : AffineSobolevSpace (ballOpens 0 2) 2),
            AffineWkpRead (affineDilation q h) h 0 (Wkp.restrictL hq 0 w) W →
            AffineWkpRead (affineDilation q h) h 2 (Wkp.restrictL hq 2 F) Fhat →
            ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens 0 2 →
              (∫ x in ballOpens 0 2, Wkp.value 0 W x * divergenceTestExpression Aₜ b c φ x) =
                ∫ x in ballOpens 0 2, (h ^ 2 * Wkp.value 2 Fhat x) * φ x) →
      ∃ z : AffineSobolevSpace Ω 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] Wkp.value 0 w ∧
        semiclassicalWkpNormSq h 4 z ≤
          C * (semiclassicalWkpNormSq h 0 w + h ^ 4 * semiclassicalWkpNormSq h 2 F) := by
  let U := ballOpens 0 (3 / 2)
  let X := ballOpens 0 (4 / 3)
  let Y := ballOpens 0 (7 / 6)
  let Z := ballOpens 0 1
  have hX : X ≤ U := ball_subset_ball (by norm_num)
  have hY : Y ≤ X := ball_subset_ball (by norm_num)
  have hZ : Z ≤ Y := ball_subset_ball (by norm_num)
  have hR₂ : closure (ballOpens 0 (7 / 4) : Set E) ⊆ (ballOpens 0 2 : Set E) := by
    change closure (ball (0 : E) (7 / 4)) ⊆ ball 0 2
    rw [closure_ball _ (by norm_num : (7 / 4 : ℝ) ≠ 0)]
    exact closedBall_subset_ball (by norm_num)
  have hhi₀ := hlo.le.trans hhi
  obtain ⟨D₁, hD₁, h₂₁⟩ := exists_W2pInteriorEstimate_ball_uniform
    (μ := (volume : Measure E)) hX (q := 0) (r := 4 / 3) (R := 3 / 2) rfl rfl
    (by norm_num) (by norm_num) (hi := hi) (K := Kform) hlo hhi₀
  obtain ⟨D₂, hD₂, h₂₂⟩ := exists_W2pInteriorEstimate_ball_uniform
    (μ := (volume : Measure E)) hY (q := 0) (r := 7 / 6) (R := 4 / 3) rfl rfl
    (by norm_num) (by norm_num) (hi := hi) (K := Kform) hlo hhi₀
  obtain ⟨D₃, hD₃, h₂₃⟩ := exists_W2pInteriorEstimate_ball_uniform
    (μ := (volume : Measure E)) hZ (q := 0) (r := 1) (R := 7 / 6) rfl rfl
    (by norm_num) (by norm_num) (hi := hi) (K := Kform) hlo hhi₀
  obtain ⟨Cfirst, hCf, hBall⟩ := exists_physicalBall_H4_of_dilatedDistribution_uniform
    (V := ballOpens 0 (7 / 4)) (U := U) (r := 3 / 2) (R := 7 / 4) rfl rfl
    (by norm_num) hR₂ hX hY hZ (show ballOpens 0 1 ≤ Z from le_rfl) (hi := hi) hlo
    K B Czero Cdrift hZero hDrift
  let C := 2 * (weakDriftH4Constant (Fintype.card (Fin 2)) M D₁ D₂ D₃ * (1 + Cfirst)) ^ 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨N, hChart⟩ := exists_chart_H4_of_uniform_ball_estimate_of_margin
  refine ⟨C * (N : ℝ), by positivity, ?_⟩
  intro Ω V K₀ δ h hK₀ hΩK hMargin hh hSmall w F hLocal
  apply hChart hK₀ hΩK hMargin hh hSmall C hC w F
  intro q hq hQV
  obtain ⟨Aₜ, b, c, hA, hEq⟩ := hLocal q hq hQV
  let a (x : E) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => transposeTestCoefficient Aₜ i j x
  have haN (x : E) : ‖matrixBilinearForm (a x)‖ ≤ hi :=
    hA.elliptic.opNorm_matrixBilinearForm_le (mem_univ x)
  have huC : IsCompact (closure (U : Set E)) :=
    (isBounded_ball (r := 3 / 2) (x := (0 : E))).isCompact_closure
  have haRead : Continuous a := continuous_matrix fun i j =>
    (contDiff_transposeTestCoefficient hA.principal_smooth i j).continuous
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ ((volume : Measure E).restrict U) :=
    memLp_energyIntegrand_of_continuousOn (Omega := U) huC haRead.continuousOn
      continuousOn_const continuousOn_const
  have hPhys := hBall q h hh hA.principal_smooth (hA.elliptic.mono_set (subset_univ _))
    hA.entry_lipschitz hA.diagonal_bound hA.drift_smooth hA.mass_smooth hA.mixed_mass
    hA.mixed_drift hcoeff hM hD₁ hD₂ hD₃ hA.principal_jets hA.drift_jets hA.mass_jets
    (h₂₁ hA.elliptic haN hA.principal_lipschitz) (h₂₂ hA.elliptic haN hA.principal_lipschitz)
    (h₂₃ hA.elliptic haN hA.principal_lipschitz) (Wkp.restrictL hQV 0 w) (Wkp.restrictL hQV 2 F) hEq
  obtain ⟨z, hz, hzN⟩ := hPhys
  have hSub : ballOpens q h ≤ ballOpens q (2 * h) := ball_subset_ball (by linarith)
  have hw := (Wkp.value_restrictL_ae hQV 0 w).filter_mono
    (ae_mono (Measure.restrict_mono_set volume hSub))
  exact ⟨z, hz.trans hw, hzN⟩


/-- Quantitative H⁴ regularity on a fixed relatively compact subchart from
the actual radius-two distributional equations and common coefficient bounds.
The three H² estimates are supplied by checked fixed-ball cutoffs. -/
theorem exists_fixedChart_H4_of_uniform_dilatedDistribution
    {Ω V : Opens E} {K₀ : Set E} (hK₀ : IsCompact K₀)
    (hΩK : (Ω : Set E) ⊆ K₀) (hKV : K₀ ⊆ (V : Set E))
    {lo hi M Czero Cdrift : ℝ} (hlo : 0 < lo) (hhi : lo ≤ hi) (hM : 0 ≤ M)
    (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift)
    (K B : Fin 2 → Fin 2 → ℝ≥0) (Kform : ℝ≥0) :
    ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ (w : AffineSobolevSpace V 0) (F : AffineSobolevSpace V 2),
      (∀ q ∈ K₀, ∀ hq : ballOpens q (2 * h) ≤ V,
        ∃ (Aₜ : E → G →L[ℝ] E) (b : E → E) (c : E → ℝ),
          RescaledDriftBounds lo hi M Czero Cdrift K B Kform Aₜ b c ∧
          ∀ (W : AffineSobolevSpace (ballOpens 0 2) 0)
            (Fhat : AffineSobolevSpace (ballOpens 0 2) 2),
            AffineWkpRead (affineDilation q h) h 0 (Wkp.restrictL hq 0 w) W →
            AffineWkpRead (affineDilation q h) h 2 (Wkp.restrictL hq 2 F) Fhat →
            ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ballOpens 0 2 →
              (∫ x in ballOpens 0 2, Wkp.value 0 W x * divergenceTestExpression Aₜ b c φ x) =
                ∫ x in ballOpens 0 2, (h ^ 2 * Wkp.value 2 Fhat x) * φ x) →
      ∃ z : AffineSobolevSpace Ω 4,
        (Wkp.value 4 z : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] Wkp.value 0 w ∧
        semiclassicalWkpNormSq h 4 z ≤
          C * (semiclassicalWkpNormSq h 0 w + h ^ 4 * semiclassicalWkpNormSq h 2 F) := by
  obtain ⟨δ, hδ, hδV⟩ := hK₀.exists_cthickening_subset_open V.isOpen hKV
  have hMargin (q : E) (hq : q ∈ K₀) : closedBall q δ ⊆ V :=
    (closedBall_subset_cthickening hq δ).trans hδV
  have hex := exists_chart_H4_of_uniform_dilatedDistribution_of_margin hlo hhi hM hZero hDrift K B Kform
  refine Exists.elim hex fun C hC => ⟨δ / 2, C, half_pos hδ, hC.1, ?_⟩
  intro h hh hh₀
  exact hC.2 hK₀ hΩK hMargin hh (by linarith)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_fixedChart_H4_of_uniform_dilatedDistribution

#print axioms PLaplaceGenus.Wolff.exists_chart_H4_of_uniform_dilatedDistribution_of_margin
