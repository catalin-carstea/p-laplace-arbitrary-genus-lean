import WolffMetricFluxIntrinsicRead
import WolffDevelopingWeakZeroTrace
import WolffDevelopingAtlasSubdomain

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ContDiff Manifold ENNReal Topology

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- Extend the tangent flux by zero outside the open physical test domain. -/
def developingZeroExtendFlux (D : Opens M) (V : ∀ y : D, TangentSpace I (y : M)) :
    ∀ x : M, TangentSpace I x :=
  by
    classical
    exact fun x => if hx : x ∈ (D : Set M) then V ⟨x, hx⟩ else 0

/-- The intrinsic weak pairing on the subtype is exactly the original-area
pairing with the zero extension of the flux. -/
theorem intrinsicDevelopingPairing_zeroExtend
    (μ : Measure M) (D : Opens M) (V : ∀ y : D, TangentSpace I (y : M)) (φ : M → ℝ)
    (hInt : Integrable (fun y : D => (show ℝ from Dₘ φ (y : M) (V y)))
      (developingSubdomainMeasure μ D)) :
    Integrable (fun x : M => (show ℝ from Dₘ φ x (developingZeroExtendFlux D V x))) μ ∧
      (∫ x : M, (show ℝ from Dₘ φ x (developingZeroExtendFlux D V x)) ∂μ) =
        ∫ y : D, (show ℝ from Dₘ φ (y : M) (V y)) ∂developingSubdomainMeasure μ D := by
  let F : M → ℝ := fun x => Dₘ φ x (developingZeroExtendFlux D V x)
  have hVal : (fun y : D => (show ℝ from Dₘ φ (y : M) (V y))) = F ∘ Subtype.val := by
    funext y
    have hv : developingZeroExtendFlux D V (y : M) = V y := by
      unfold developingZeroExtendFlux
      have hy : (y : M) ∈ (D : Set M) := y.property
      exact dite_eq_left hy
    change (show ℝ from Dₘ φ (y : M) (V y)) = F y
    unfold F
    rw [hv]
  have hMap : Measure.map (Subtype.val : D → M) (developingSubdomainMeasure μ D) =
      μ.restrict (D : Set M) := map_comap_subtype_coe D.isOpen.measurableSet μ
  have hEmb : MeasurableEmbedding (Subtype.val : D → M) :=
    MeasurableEmbedding.subtype_coe D.isOpen.measurableSet
  have hF : IntegrableOn F (D : Set M) μ := by
    rw [hVal] at hInt
    rw [IntegrableOn, ← hMap]
    exact hEmb.integrable_map_iff.mpr hInt
  have hSupp : (D : Set M).indicator F = F := by
    funext x
    by_cases hx : x ∈ (D : Set M)
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx]
      change 0 = (show ℝ from Dₘ φ x (developingZeroExtendFlux D V x))
      have hv : developingZeroExtendFlux D V x = 0 := by
        unfold developingZeroExtendFlux
        rw [dite_eq_right hx]
      rw [hv]
      exact ((Dₘ φ x).map_zero).symm
  refine ⟨?_, ?_⟩
  · change Integrable F μ
    rw [← hSupp]
    exact (integrable_indicator_iff D.isOpen.measurableSet).2 hF
  · calc
      _ = ∫ x, (D : Set M).indicator F x ∂μ := congrArg (fun f : M → ℝ => ∫ x, f x ∂μ) hSupp.symm
      _ = ∫ x in (D : Set M), F x ∂μ := integral_indicator D.isOpen.measurableSet
      _ = ∫ y : D, F (y : M) ∂developingSubdomainMeasure μ D := by
        rw [← hMap]
        exact hEmb.integral_map F
      _ = _ := congrArg (fun f : D → ℝ => ∫ y, f y ∂developingSubdomainMeasure μ D) hVal.symm

#print axioms intrinsicDevelopingPairing_zeroExtend
end PLaplaceGenus.Wolff
