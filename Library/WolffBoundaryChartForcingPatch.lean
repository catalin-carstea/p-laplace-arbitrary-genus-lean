import WolffH2ChartMap
import WolffHalfSpaceForcingPatch

noncomputable section

set_option maxHeartbeats 2900000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal Gradient

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- Extend one surface-chart forcing patch by flattening the smaller
domain, applying the fixed 3,-2 reflection and cutoffs, and returning
to the physical coordinates. Both changes of coordinates act on the
same actual patch representatives. -/
theorem exists_boundaryChart_forcingPatch
    {Ω U U₁ V : Opens E} {Φ Ψ : E → E}
    (GΦ : H2ChartMap V Ω Φ) (GΨ : H2ChartMap U ⊤ Ψ)
    (hU₁ : U₁ ≤ U) (hSmall : MapsTo Ψ U₁ V)
    (hInv : ∀ x ∈ U₁, Φ (Ψ x) = x)
    (hV : V ≤ wolffChartHalfPlane)
    {K K' : Set E} (hK : IsClosed K) (hKV : (wolffChartHalfPlane : Set E) ∩ K ⊆ V)
    {χ ψ : E → ℝ} (hχ : ContDiff ℝ ∞ χ) (hψ : ContDiff ℝ ∞ ψ)
    (hχsupp : ∀ x ∉ K, χ x = 0) (hψsupp : ∀ x ∉ K', ψ x = 0)
    (hψone : ∀ x ∈ K, ψ x = 1)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hχA : ∀ x ∈ V, |χ x| ≤ A) (hχG : ∀ x ∈ V, ‖∇ χ x‖ ≤ A)
    (hχH : ∀ i x, x ∈ V → ‖∇ (fun y => fderiv ℝ χ y (e i)) x‖ ≤ A)
    (hψB : ∀ x, |ψ x| ≤ B) (hψG : ∀ x, ‖∇ ψ x‖ ≤ B)
    (hψH : ∀ i x, ‖∇ (fun y => fderiv ℝ ψ y (e i)) x‖ ≤ B) :
    ∃ (C : ℝ) (L : AffineSobolevSpace Ω 2 →L[ℝ] AffineSobolevSpace U 2),
      0 ≤ C ∧
      (∀ u, (Wkp.value 2 (L u) : E → ℝ) =ᵐ[(volume : Measure E).restrict U₁]
        fun x => χ (Ψ x) * Wkp.value 2 u x) ∧
      (∀ u, ∀ᵐ x ∂(volume : Measure E).restrict U,
        Ψ x ∉ K' → Wkp.value 2 (L u) x = 0) ∧
      ∀ (h : ℝ), 0 ≤ h → h ≤ 1 → ∀ u,
        semiclassicalWkpNormSq h 2 (L u) ≤ C * semiclassicalWkpNormSq h 2 u := by
  refine Exists.elim GΦ.exists_pullbackL (fun CΦ hΦ => ?_)
  rcases hΦ with ⟨PΦ, hΦC, hΦvalue, hΦnorm⟩
  refine Exists.elim GΨ.exists_pullbackL (fun CΨ hΨ => ?_)
  rcases hΨ with ⟨PΨ, hΨC, hΨvalue, hΨnorm⟩
  have hPatch := exists_flattened_H2_forcingPatch hV hK hKV hχ hψ hχsupp hψsupp hψone
    hA hB hχA hχG hχH hψB hψG hψH
  refine Exists.elim hPatch (fun P hP => ?_)
  let L : AffineSobolevSpace Ω 2 →L[ℝ] AffineSobolevSpace U 2 := PΨ.comp (P.comp PΦ)
  let D : ℝ := 112 * B ^ 2 * 40 ^ 2 * (112 * A ^ 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨CΨ * D * CΦ, L, mul_nonneg (mul_nonneg hΨC hD) hΦC, ?_, ?_, ?_⟩
  · intro u
    let g := PΦ u
    let w := P g
    have hMap := GΨ.restrict hU₁ hSmall
    have h₁ := (hΨvalue w).filter_mono (ae_mono (Measure.restrict_mono_set volume hU₁))
    have h₂ := hMap.pullback_ae_eq (hP.1 g)
    have h₃ := hMap.pullback_ae_eq (hΦvalue u)
    filter_upwards [h₁, h₂, h₃, ae_restrict_mem U₁.isOpen.measurableSet] with x hx₁ hx₂ hx₃ hx
    change Wkp.value 2 (PΨ w) x = _
    rw [hx₁]
    change Wkp.value 2 w (Ψ x) = χ (Ψ x) * Wkp.value 2 u x
    change Wkp.value 2 w (Ψ x) = χ (Ψ x) * Wkp.value 2 g (Ψ x) at hx₂
    change Wkp.value 2 g (Ψ x) = Wkp.value 2 u (Φ (Ψ x)) at hx₃
    rw [hx₂, hx₃, hInv x hx]
  · intro u
    let w := P (PΦ u)
    have hSupport : (Wkp.value 2 w : E → ℝ) =ᵐ[(volume : Measure E).restrict (⊤ : Opens E)]
        K'.indicator (Wkp.value 2 w : E → ℝ) := by
      filter_upwards [hP.2.1 (PΦ u)] with x hx
      by_cases hK' : x ∈ K'
      · rw [indicator_of_mem hK']
      · rw [indicator_of_notMem hK', hx hK']
    have hPull := GΨ.pullback_ae_eq hSupport
    filter_upwards [hΨvalue w, hPull] with x hx₁ hx₂ hxK
    change Wkp.value 2 (PΨ w) x = 0
    rw [hx₁]
    change Wkp.value 2 w (Ψ x) = K'.indicator (Wkp.value 2 w : E → ℝ) (Ψ x) at hx₂
    rw [Function.comp_apply, hx₂, indicator_of_notMem hxK]
  · intro h hh h₁ u
    let g := PΦ u
    let w := P g
    change semiclassicalWkpNormSq h 2 (PΨ w) ≤ _
    calc
      _ ≤ CΨ * semiclassicalWkpNormSq h 2 w := hΨnorm h hh h₁ w
      _ ≤ CΨ * (D * semiclassicalWkpNormSq h 2 g) :=
        mul_le_mul_of_nonneg_left (hP.2.2 h hh h₁ g) hΨC
      _ ≤ CΨ * (D * (CΦ * semiclassicalWkpNormSq h 2 u)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hΦnorm h hh h₁ u) hD) hΨC
      _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_boundaryChart_forcingPatch
