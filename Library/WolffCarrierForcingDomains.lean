import WolffEnlargedCollarDomain
import WolffEnlargedSublevelManifold

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "I" => 𝓡 2
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The fixed signed defining function on the enlarged carrier remains
regular at every positive interior level. -/
theorem Data.signedDefiningFunction_regular_onCarrier (d : Data M) {δ : ℝ} (hδ : 0 < δ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
    ContMDiff HS IR ∞ f ∧ ∀ x : S, 0 < f x → mfderiv HS IR f x ≠ 0 := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
  obtain ⟨hMan,hval,hDer,_,_⟩ := d.enlargedSublevel_geometry hδ
  let : IsManifold HS ∞ S := hMan
  refine ⟨d.smooth_signedDefiningFunction.comp hval,fun x hx hzero => ?_⟩
  have htime : time (x : d.Space) < d.a := by
    change 0 < -time (x : d.Space) at hx
    linarith [d.width_pos]
  have hD : mfderiv I IR d.signedDefiningFunction x.val ≠ 0 :=
    d.signedDefiningFunction_mfderiv_ne_zero htime
  apply hD
  change mfderiv HS IR (d.signedDefiningFunction ∘ (Subtype.val : S → d.Space)) x = 0 at hzero
  rw [mfderiv_comp x (d.smooth_signedDefiningFunction.mdifferentiableAt (by simp))
    (hval.mdifferentiableAt (by simp))] at hzero
  ext v
  obtain ⟨w,rfl⟩ := (hDer x).surjective v
  exact DFunLike.congr_fun hzero w

variable [CompactSpace M] [ConnectedSpace M]

/-- Choose one compact smooth carrier with two fixed, ordered regular
source domains inside it and room for the chart buffers. -/
theorem Data.exists_wolff_carrierDomains (d : Data M) {U : Set d.Space}
    (hU : IsOpen U) (hFront : range d.inclusion ⊆ U) :
    ∃ δ : ℝ, ∃ hδ : 0 < δ,
      δ < d.a ∧
      let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
      letI := d.enlargedSublevelChartedSpace hδ
      let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
      let D₁ : Set S := {x | f x < δ / 3}
      let D₂ : Set S := {x | f x < 2 * δ / 3}
      let P : Set S := {x | f x ≤ 0}
      IsCompact S ∧ IsConnected S ∧ S ⊆ U ∧
      P ⊆ D₁ ∧ IsOpen D₁ ∧ IsOpen D₂ ∧ IsCompact (closure D₁) ∧
      closure D₁ ⊆ D₂ ∧ IsCompact (closure D₂) ∧ closure D₂ ⊆ (HS).interior S ∧
      ContMDiff HS IR ∞ f ∧
      ∀ x : S, f x = δ/3 → mfderiv HS IR f x ≠ 0 := by
  obtain ⟨δ,hδ,hδa,hS,hSconn,_,hSU,_⟩ := d.exists_compact_enlargedSublevel hU hFront
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
  let D₁ : Set S := {x | f x < δ / 3}
  let D₂ : Set S := {x | f x < 2 * δ / 3}
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hD := d.signedDefiningFunction_regular_onCarrier hδ
  have hf : Continuous f := hD.1.continuous
  have hCl (c : ℝ) : closure {x : S | f x < c} ⊆ {x | f x ≤ c} := by
    apply closure_minimal _ (isClosed_le hf continuous_const)
    intro x hx
    exact (show f x < c from hx).le
  refine ⟨δ,hδ,hδa,hS,hSconn,hSU,?_,isOpen_lt hf continuous_const,isOpen_lt hf continuous_const,
    isClosed_closure.isCompact,?_,isClosed_closure.isCompact,?_,hD.1,?_⟩
  · intro x hx
    change f x < δ / 3
    exact (show f x ≤ 0 from hx).trans_lt (div_pos hδ (by norm_num))
  · intro x hx
    have h := hCl (δ/3) hx
    change f x < 2 * δ / 3
    exact lt_of_le_of_lt h (by linarith)
  · intro x hx
    rw [(d.enlargedSublevel_geometry hδ).2.2.2.1]
    change f x < δ
    exact (hCl (2 * δ/3) hx).trans_lt (by linarith)
  · intro x hx
    exact hD.2 x (hx.symm ▸ (by positivity : 0 < δ / 3))

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.signedDefiningFunction_regular_onCarrier
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_wolff_carrierDomains
