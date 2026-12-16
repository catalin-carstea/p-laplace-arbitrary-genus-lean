import WolffActualModulationImmersion
import WolffEnlargedSublevelManifold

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

/-- The full adapted phase restricts to the closed regular sublevel
with injective differential everywhere, including the edge. -/
theorem Data.enlargedSublevel_globalModulatedDeveloping_immersion
    (d : Data M) {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (hCompact : IsCompact {z | d.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff I I ∞ κ) (hκImm : ∀ x, Injective (mfderiv I I κ x))
    (b θ : ℝ × U → ℝ) (hb : ContMDiff ((IR).prod I) IR ∞ b)
    (hθ : ContMDiff ((IR).prod I) IR ∞ θ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo (0 : ℝ) h₀,
      let Φ := globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h) ∘ j
      ContMDiff HS I ∞ Φ ∧ ∀ x : S, Injective (mfderiv HS I Φ x) := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  dsimp only
  let j (x : S) : U := ⟨x.val,hU x.property⟩
  obtain ⟨hMan,_,hD,_,_⟩ := d.enlargedSublevel_geometry hδ
  let : IsManifold HS ∞ S := hMan
  have hj : ContMDiff HS I ∞ j :=
    (d.enlargedSublevel_restrict_immersion hδ U hU κ hκ hκImm).1
  have hval : ContMDiff I I ∞ (Subtype.val : U → d.Space) := contMDiff_subtype_val
  have hjD (x : S) : Injective (mfderiv HS I j x) := by
    have hd : mfderiv HS I (Subtype.val : S → d.Space) x =
        (mfderiv I I (Subtype.val : U → d.Space) (j x)).comp (mfderiv HS I j x) :=
      mfderiv_comp x (hval.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
    intro v w he
    apply (hD x).injective
    rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he]
  let : CompactSpace S := isCompact_iff_compactSpace.mp hCompact
  have hK : IsCompact (range j) := isCompact_range hj.continuous
  obtain ⟨h₀,hh₀,hMain⟩ := exists_uniform_globalModulatedDeveloping_immersion hp κ hκ b θ
    hb hθ hK (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x _ => hκImm x)
  refine ⟨h₀,hh₀,fun h hh => ?_⟩
  obtain ⟨hΦ,hΦD⟩ := hMain h hh
  refine ⟨hΦ.comp hj,fun x => ?_⟩
  rw [mfderiv_comp x (hΦ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
  exact (hΦD (j x) (mem_range_self x)).comp (hjD x)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_globalModulatedDeveloping_immersion
