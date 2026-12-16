import WolffEnlargedSublevelManifold
import WolffCompactDevelopingDeterminant

noncomputable section

open Set Filter Function TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open Wolff
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "I" => (𝓡 2)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Uniform chart orientation and relative area factors on the entire
enlarged carrier, with the actual inclusion into the signed extension. -/
theorem Data.enlargedSublevel_globalModulatedDeveloping_orientation
    (dS : Data M) {δ p : ℝ} (hp : 1 < p)
    (U : Opens dS.Space) (hU : {z | dS.signedDefiningFunction z ≤ δ} ⊆ (U : Set dS.Space))
    (hCompact : IsCompact {z | dS.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff I I ∞ κ) (hImm : ∀ x, Injective (mfderiv I I κ x))
    (b θ : ℝ × U → ℝ) (hb : ContMDiff ((IR).prod I) IR ∞ b)
    (hθ : ContMDiff ((IR).prod I) IR ∞ θ) :
    let S : Set dS.Space := {z | dS.signedDefiningFunction z ≤ δ}
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    let κS := κ ∘ j
    ∃ ε d D : ℝ, 0 < ε ∧ 0 < d ∧ 0 < D ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ (c : E → S) (q : E), ContinuousAt c q →
        DifferentiableAt ℝ (κS ∘ c) q → 0 < (fderiv ℝ (κS ∘ c) q).det →
        let Φ := globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h) ∘ j
        (∃ F : E → E, (Φ ∘ c) =ᶠ[𝓝 q] F ∘ κS ∘ c ∧
          DifferentiableAt ℝ F (κS (c q)) ∧
          d ≤ |(fderiv ℝ F (κS (c q))).det| ∧ |(fderiv ℝ F (κS (c q))).det| ≤ D) ∧
        0 < (euclideanJacobian (fderiv ℝ (Φ ∘ c) q)).det := by
  let S : Set dS.Space := {z | dS.signedDefiningFunction z ≤ δ}
  dsimp only
  let j (x : S) : U := ⟨x.val,hU x.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let : CompactSpace S := isCompact_iff_compactSpace.mp hCompact
  obtain ⟨ε,d,D,hε,hd,hD,hMain⟩ := exists_uniform_globalModulatedDeveloping_chart_ratio
    hp κ hκ b θ hb hθ (isCompact_range hj)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x _ => hImm x)
  exact ⟨ε,d,D,hε,hd,hD,fun h hh c q hc hDiff hPos =>
    hMain h hh (j ∘ c) q (mem_range_self (c q)) (hj.continuousAt.comp hc) hDiff hPos⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_globalModulatedDeveloping_orientation
