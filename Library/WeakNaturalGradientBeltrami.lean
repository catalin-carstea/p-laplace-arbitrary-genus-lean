import InverseNaturalGradientCurl
import NaturalizedWeakPChartFlux
import WeightedChartGradientJetBeltrami
import RadialChartDerivative
import VectorWeakDerivativeLevel
import WeightedChartBeltramiBounds

open Set Filter Function MeasureTheory TopologicalSpace TauCeti Matrix Complex
open scoped ENNReal Distributions ContDiff InnerProductSpace Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := WeakChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev M := E →L[ℝ] E

local notation "Vol" => (volume : Measure E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9000000 in
/-- The actual weak natural gradient of a superquadratic weighted
p-solution satisfies a uniform first-order Beltrami inequality.
The inequality is proved on the critical set as well as off it. -/
theorem ae_weak_naturalGradient_beltrami_inequality
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω W : Opens E} {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty)
    (hΩK : (Ω : Set E) ⊆ K) (hKW : K ⊆ W)
    [IsFiniteMeasure ((Vol).restrict (Ω : Set E))]
    {A : E → Mat₂} (hA : ContDiffOn ℝ 1 A W) (hpos : ∀ x ∈ W, (A x).PosDef)
    (u : W1p Vol Ω (ENNReal.ofReal p))
    (hweak : ∀ φ : 𝓓(Ω, ℝ), ∫ x in (Ω : Set E), fderiv ℝ (φ : E → ℝ) x
      (WithLp.toLp 2 (pChartFlux p (A x) (WithLp.ofLp (W1p.gradient u x)))) = 0)
    {D : E → M}
    (h : HasWeakFDerivOn Vol Ω (radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u) D)
    (hN : MemLp (radialGradientPower ((p - 2) / 2) ∘ W1p.gradient u) 2 ((Vol).restrict (Ω : Set E)))
    (hD : MemLp D 2 ((Vol).restrict (Ω : Set E))) :
    ∃ κ B : ℝ, 0 ≤ κ ∧ κ < 1 ∧ 0 ≤ B ∧
      ∀ᵐ x ∂(Vol).restrict (Ω : Set E), ‖chartDerivativeBarZ (D x)‖ ≤ κ * ‖chartDerivativeZ (D x)‖ +
        B * ‖conjugateChartIso (radialGradientPower ((p - 2) / 2) (W1p.gradient u x))‖ := by
  let a := (W1p.gradient u : E → E)
  let s := (p - 2) / 2
  let N := radialGradientPower s ∘ a
  let b := (s + 1)⁻¹ - 1
  let T := fun x => (fderiv ℝ (radialGradientPower b) (N x)).comp (D x)
  let L := pChartFluxFactor ∘ A
  let dA := fun i : Fin 2 => fun x => fderiv ℝ A x (e i)
  have hs : 0 ≤ s := by dsimp only [s]; linarith
  have hsr : -1 < s := by linarith
  have hpE : 2 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_ofNat (n := 2)]
    exact ENNReal.ofReal_le_ofReal hp
  have dAc (i : Fin 2) : ContinuousOn (dA i) K :=
    (ContinuousLinearMap.apply ℝ Mat₂ (e i)).continuous.comp_continuousOn
      ((hA.continuousOn_fderiv_of_isOpen W.isOpen le_rfl).mono hKW)
  obtain ⟨k, d, hk, hk₁, hd, hBnd⟩ :=
    exists_uniform_weightedChartBeltrami_bounds (by linarith : 1 < p) hK hKn
      (hA.continuousOn.mono hKW) (fun x hx => hpos x (hKW hx)) dAc
  obtain ⟨κ, B, hκ, hκ₁, hB, hI⟩ := exists_radial_wirtinger_ellipticity_constants hs hk hk₁ hd
  have hFlux := hasWeakFDerivOn_naturalized_weightedChartFlux hp hK hΩK hKW hA hpos h hN hD
  have hTr := ae_weakDivergence_eq_zero_of_flux_tests e hFlux hweak
  have hSym := ae_inverse_naturalGradient_differential_is_symmetric hpE u hsr h hN hD
  have hzero := ae_weakFDeriv_zero_on_vector_level e (p := 2) ENNReal.ofNat_ne_top h hN hD 0
  refine ⟨κ, B, hκ, hκ₁, hB, ?_⟩
  filter_upwards [hTr, hSym, hzero, ae_restrict_mem (μ := Vol) Ω.isOpen.measurableSet]
    with x hxTr hxSym hxzero hxΩ
  change ‖chartDerivativeBarZ (D x)‖ ≤ κ * ‖chartDerivativeZ (D x)‖ + B * ‖conjugateChartIso (N x)‖
  by_cases hNx : N x = 0
  · rw [hxzero hNx, hNx]
    simp [chartDerivativeZ, chartDerivativeBarZ]
  have ha₀ : a x ≠ 0 := fun hx => hNx (by simp [N, hx, radialGradientPower])
  have hDx : (fderiv ℝ (radialGradientPower s) (a x)).comp (T x) = D x :=
    fderiv_radialGradientPower_comp_inverse hsr ha₀ (D x)
  have hav : WithLp.ofLp (a x) ≠ 0 := fun hx => ha₀ (WithLp.ofLp_injective 2 hx)
  have hJet := chartGradientJet_beltrami_bound_of_fluxTrace_zero hp W.isOpen hA hpos (hKW (hΩK hxΩ))
    ha₀ (hxSym hNx) hDx hxTr hd (hBnd x (hΩK hxΩ) _ hav)
  have haz : conjugateChartIso (a x) ≠ 0 := fun hx => ha₀
    (conjugateChartIso.injective (hx.trans conjugateChartIso.map_zero.symm))
  have hI₀ := hI (conjugateChartIso (a x)) (chartDerivativeZ (T x)) (chartDerivativeBarZ (T x)) haz hJet
  dsimp only at hI₀
  rw [← chartDerivativeZ_radial_comp s ha₀ (T x),
    ← chartDerivativeBarZ_radial_comp s ha₀ (T x), hDx,
    ← conjugateChartIso_radialGradientPower] at hI₀
  exact hI₀

end PLaplaceGenus

#print axioms PLaplaceGenus.ae_weak_naturalGradient_beltrami_inequality
