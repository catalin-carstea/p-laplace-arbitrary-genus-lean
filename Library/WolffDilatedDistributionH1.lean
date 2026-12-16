import WolffZeroExtendedMixedData
import WolffDistributionH1

noncomputable section

set_option maxHeartbeats 6100000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory Metric TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal NNReal BigOperators Distributions

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The chart-dilation distributional equation has a W¹,² witness on an
inner ball, with an explicit dependence on the local L² data and the
bounded scaled lower-order coefficients. -/
theorem exists_W1p_of_dilatedDivergenceEquation_uniform
    {Ω V U : Opens E} {x₀ : E} {r R : ℝ}
    (hV : (V : Set E) = ball x₀ R) (hU : (U : Set E) = ball x₀ r)
    (hrR : r < R) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    {lo hi : ℝ} (hlo : 0 < lo)
    (K B : Fin 2 → Fin 2 → ℝ≥0)
    (Czero Cdrift : ℝ) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift) :
    let ν := (volume : Measure E).restrict Ω
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Aₜ : E → G →L[ℝ] E} (_hA : ContDiff ℝ ∞ Aₜ)
      (_hell : UniformlyEllipticOn (V : Set E) (fun x i j => transposeTestCoefficient Aₜ i j x) lo hi)
      (_hK : ∀ i j, LipschitzWith (K i j) (transposeTestCoefficient Aₜ i j))
      (_hB : ∀ i j x, ‖fderiv ℝ (transposeTestCoefficient Aₜ i j) x (e j)‖ ≤ (B i j : ℝ))
      {b : E → E} {c w H : E → ℝ},
      ContDiff ℝ ∞ b → ContDiff ℝ ∞ c → MemLp w 2 ν → MemLp H 2 ν →
      (∀ x ∈ (Ω : Set E), |coordinateDivergence b x - c x| ≤ Czero) →
      (∀ i : Fin 2, ∀ x ∈ (Ω : Set E), |b x i| ≤ Cdrift) →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω →
        (∫ x in (Ω : Set E), w x * divergenceTestExpression Aₜ b c φ x) =
          ∫ x in (Ω : Set E), H x * φ x) →
      ∃ u : W1p (volume : Measure E) U 2,
        W1p.value u =ᵐ[(volume : Measure E).restrict U] w ∧
        ‖W1p.gradient u‖ ≤ C * ((eLpNorm H 2 ν).toReal +
          (1 + Czero + 2 * Cdrift) * (eLpNorm w 2 ν).toReal) := by
  intro ν
  obtain ⟨C, hC, hWitnessAll⟩ := exists_W1p_of_distributional_mixed_uniform
    (μ := (volume : Measure E)) hV hU hrR hVΩ (Lam := hi) hlo K B
  refine ⟨C, hC, ?_⟩
  intro Aₜ hA hell hK hB
  let a (x : E) : Matrix (Fin 2) (Fin 2) ℝ := fun i j => transposeTestCoefficient Aₜ i j x
  have ha (i j : Fin 2) : ContDiff ℝ 1 (fun x => a x i j) :=
    (contDiff_transposeTestCoefficient hA i j).of_le (by simp)
  have haC : Continuous a := continuous_matrix fun i j => (ha i j).continuous
  have haMeas : AEStronglyMeasurable a ((volume : Measure E).restrict V) := by
    let _ : PseudoMetrizableSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
      inferInstanceAs (PseudoMetrizableSpace (Fin 2 → Fin 2 → ℝ))
    exact haC.aestronglyMeasurable
  have hVc : IsCompact (closure (V : Set E)) := by
    rw [hV]
    exact (isBounded_ball (x := x₀) (r := R)).isCompact_closure
  have hcoeff : MemLp (fun x => energyIntegrand (a x) 0 0) ⊤ ((volume : Measure E).restrict V) :=
    memLp_energyIntegrand_of_continuousOn (Omega := V) hVc haC.continuousOn
      continuousOn_const continuousOn_const
  have hWitness := hWitnessAll hell ha haMeas hcoeff hK hB
  intro b c w H hb hc hW hH hD₀ hD₁ hEquation
  obtain ⟨u, F, P, hu, hF, hP, huNorm, hFNorm, hPNorm⟩ :=
    exists_L2_zeroExtendedMixedData hb hc.continuous hW hH Czero Cdrift hZero hDrift hD₀ hD₁
  let w₀ := (Ω : Set E).indicator w
  let F₀ := (Ω : Set E).indicator (fun x => H x + (coordinateDivergence b x - c x) * w x)
  let G₀ (i : Fin 2) := (Ω : Set E).indicator (fun x => -(b x i) * w x)
  have hMixed (φ : 𝓓(Ω, ℝ)) :
      (∑ i : Fin 2, ∑ j : Fin 2, ∫ y, u y * scalarPartial (e j)
        (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y) =
        (∫ y, F y * φ y) - ∑ i : Fin 2, ∫ y, P i y * scalarPartial (e i) (φ : E → ℝ) y := by
    have hRaw := divergenceTestEquation_to_mollifiedFormat hA hb hc hW hH hEquation
      φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    have hLeft (i j : Fin 2) :
        (∫ y, u y * scalarPartial (e j)
          (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y) =
          ∫ y, w₀ y * scalarPartial (e j)
            (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y :=
      integral_congr_ae (hu.mono fun y hy =>
        congrArg (fun t : ℝ => t * scalarPartial (e j)
          (fun z => a z i j * scalarPartial (e i) (φ : E → ℝ) z) y) hy)
    have hRight : (∫ y, F y * φ y) = ∫ y, F₀ y * φ y :=
      integral_congr_ae (hF.mono fun y hy => congrArg (fun t : ℝ => t * φ y) hy)
    have hVector (i : Fin 2) :
        (∫ y, P i y * scalarPartial (e i) (φ : E → ℝ) y) =
          ∫ y, G₀ i y * scalarPartial (e i) (φ : E → ℝ) y :=
      integral_congr_ae ((hP i).mono fun y hy =>
        congrArg (fun t : ℝ => t * scalarPartial (e i) (φ : E → ℝ) y) hy)
    simp_rw [hLeft, hRight, hVector]
    exact hRaw
  obtain ⟨z, hz, hzd⟩ := hWitness u F P hMixed
  have hUΩ : (U : Set E) ⊆ Ω := by
    have hUV : (U : Set E) ⊆ V := by rw [hU, hV]; exact ball_subset_ball hrR.le
    exact hUV.trans (subset_closure.trans hVΩ)
  have huW : (u : E → ℝ) =ᵐ[(volume : Measure E).restrict U] w := by
    filter_upwards [hu.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
    rw [hx, indicator_of_mem (hUΩ hxU)]
  refine ⟨z, hz.trans huW, hzd.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ hC
  have hPtwo : (∑ i : Fin 2, ‖P i‖) ≤ 2 * Cdrift * (eLpNorm w 2 ν).toReal := by
    rw [Fin.sum_univ_two]
    linarith only [hPNorm 0, hPNorm 1]
  change ‖u‖ + ‖F‖ + (∑ i : Fin 2, ‖P i‖) ≤
    (eLpNorm H 2 ν).toReal + (1 + Czero + 2 * Cdrift) * (eLpNorm w 2 ν).toReal
  nlinarith only [huNorm, hFNorm, hPtwo]

theorem exists_W1p_of_dilatedDivergenceEquation
    {Ω V U : Opens E} {x₀ : E} {r R : ℝ}
    (hV : (V : Set E) = ball x₀ R) (hU : (U : Set E) = ball x₀ r)
    (hrR : r < R) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    {Aₜ : E → G →L[ℝ] E} (hA : ContDiff ℝ ∞ Aₜ)
    {lo hi : ℝ}
    (hell : UniformlyEllipticOn (V : Set E) (fun x i j => transposeTestCoefficient Aₜ i j x) lo hi)
    (K B : Fin 2 → Fin 2 → ℝ≥0)
    (hK : ∀ i j, LipschitzWith (K i j) (transposeTestCoefficient Aₜ i j))
    (hB : ∀ i j x, ‖fderiv ℝ (transposeTestCoefficient Aₜ i j) x (e j)‖ ≤ (B i j : ℝ))
    (Czero Cdrift : ℝ) (hZero : 0 ≤ Czero) (hDrift : 0 ≤ Cdrift) :
    let ν := (volume : Measure E).restrict Ω
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b : E → E} {c w H : E → ℝ},
      ContDiff ℝ ∞ b → ContDiff ℝ ∞ c → MemLp w 2 ν → MemLp H 2 ν →
      (∀ x ∈ (Ω : Set E), |coordinateDivergence b x - c x| ≤ Czero) →
      (∀ i : Fin 2, ∀ x ∈ (Ω : Set E), |b x i| ≤ Cdrift) →
      (∀ φ : E → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω →
        (∫ x in (Ω : Set E), w x * divergenceTestExpression Aₜ b c φ x) =
          ∫ x in (Ω : Set E), H x * φ x) →
      ∃ u : W1p (volume : Measure E) U 2,
        W1p.value u =ᵐ[(volume : Measure E).restrict U] w ∧
        ‖W1p.gradient u‖ ≤ C * ((eLpNorm H 2 ν).toReal +
          (1 + Czero + 2 * Cdrift) * (eLpNorm w 2 ν).toReal) := by
  intro ν
  obtain ⟨C, hC, hEst⟩ := exists_W1p_of_dilatedDivergenceEquation_uniform hV hU hrR hVΩ
    (hi := hi) hell.pos K B Czero Cdrift hZero hDrift
  exact ⟨C, hC, hEst hA hell hK hB⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_W1p_of_dilatedDivergenceEquation_uniform
#print axioms PLaplaceGenus.Wolff.exists_W1p_of_dilatedDivergenceEquation
