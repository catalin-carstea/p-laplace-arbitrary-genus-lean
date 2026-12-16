import WolffDevelopingRemainderRead
import WolffAdaptedPhysicalFluxSplit

noncomputable section

open Filter Function Matrix Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem chartGraph_zero_component
    {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)} {k : ℕ} (i : ι) :
    (0 : ChartSobolevGraph Ω k J).val.2 i = 0 := rfl

set_option maxHeartbeats 1000000 in
/-- Restrict the rough global remainder to its actual adapted coframe and
postprocessed H² chart value. -/
theorem DevelopingRemainderRead.adapted_read
    {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    {A : DevelopingScalarAtlas μ Ω} {p h κ : ℝ}
    {a : M → E} {c P G : (Fin 2 × Fin 2) → M → ℝ} {q : M → ℝ}
    {r : ChartSobolevGraph Ω 4 J} {v : ChartSobolevGraph Ω 2 J}
    (hN : DevelopingRemainderRead A p h a c P G q r 0 v)
    (i : ι) (C : E → Mat₂) (γ : E → ℝ)
    (hFrame : (fun k => c k ∘ A.read i) = adaptedCoordinateFrame)
    (hCoframe : (fun k => P k ∘ A.read i) = wolffCoframeTranspose C)
    (hPiola : (fun k => G k ∘ A.read i) = wolffPiolaWeight C γ)
    (hPost : q ∘ A.read i = fun x => (κ * γ x)⁻¹) :
    ∃ w : ChartVector (Ω i) 3,
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalWeightedFluxDifference h p (a ∘ A.read i) adaptedCoordinateFrame
          (wolffCoframeTranspose C) (wolffPiolaWeight C γ) (r.val.2 i) 0 j) ∧
      (Wkp.value 2 (v.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalAfterFlux h p adaptedCoordinateFrame (fun x => (κ * γ x)⁻¹) w := by
  simpa only [hFrame, hCoframe, hPiola, hPost, chartGraph_zero_component] using hN i

set_option maxHeartbeats 1800000 in
/-- The local model agrees on the actual forcing window. The
totalized chart read outside that window does not enter these identities. -/
theorem DevelopingRemainderRead.adapted_readOn
    {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    {A : DevelopingScalarAtlas μ Ω} {p h κ : ℝ}
    {a : M → E} {c P G : (Fin 2 × Fin 2) → M → ℝ} {q : M → ℝ}
    {r : ChartSobolevGraph Ω 4 J} {v : ChartSobolevGraph Ω 2 J}
    (hN : DevelopingRemainderRead A p h a c P G q r 0 v)
    (i : ι) (a' : E → E) (C : E → Mat₂) (γ : E → ℝ)
    (hA : EqOn (a ∘ A.read i) a' (Ω i))
    (hFrame : ∀ k, EqOn (c k ∘ A.read i) (adaptedCoordinateFrame k) (Ω i))
    (hCoframe : ∀ k, EqOn (P k ∘ A.read i) (wolffCoframeTranspose C k) (Ω i))
    (hPiola : ∀ k, EqOn (G k ∘ A.read i) (wolffPiolaWeight C γ k) (Ω i))
    (hPost : EqOn (q ∘ A.read i) (fun x => (κ * γ x)⁻¹) (Ω i)) :
    ∃ w : ChartVector (Ω i) 3,
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalWeightedFluxDifference h p a' adaptedCoordinateFrame
          (wolffCoframeTranspose C) (wolffPiolaWeight C γ) (r.val.2 i) 0 j) ∧
      (Wkp.value 2 (v.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalAfterFlux h p adaptedCoordinateFrame (fun x => (κ * γ x)⁻¹) w := by
  let hLocal := hN i
  let w := hLocal.choose
  let hW := hLocal.choose_spec.1
  let hV := hLocal.choose_spec.2
  refine ⟨w,fun j => (hW j).trans ?_,hV.trans ?_⟩
  · filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx
    have ha : a (A.read i x) = a' x := hA hx
    have hc (k : Fin 2 × Fin 2) : c k (A.read i x) = adaptedCoordinateFrame k x := hFrame k hx
    have hP (k : Fin 2 × Fin 2) : P k (A.read i x) = wolffCoframeTranspose C k x := hCoframe k hx
    have hG (k : Fin 2 × Fin 2) : G k (A.read i x) = wolffPiolaWeight C γ k x := hPiola k hx
    simp only [physicalWeightedFluxDifference,physicalRelativeDisplacement,chartGraph_zero_component,
      Function.comp_apply,ha,hc,hP,hG]
  · filter_upwards [ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx
    have hc (k : Fin 2 × Fin 2) : c k (A.read i x) = adaptedCoordinateFrame k x := hFrame k hx
    have hq : q (A.read i x) = (κ * γ x)⁻¹ := hPost hx
    simp only [physicalAfterFlux,Function.comp_apply,hq,hc]
    rfl

#print axioms DevelopingRemainderRead.adapted_readOn
#print axioms DevelopingRemainderRead.adapted_read
end PLaplaceGenus.Wolff
