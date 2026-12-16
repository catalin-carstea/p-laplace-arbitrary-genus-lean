import WolffSlowGeometry
import WolffEnlargedSublevelManifold
import WolffAuxiliaryEmbedding

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "SI" => (𝓡 2)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The geometric inputs to the ambient recursion for an open neighborhood
inside the strict enlarged sublevel. Both embeddings use the same ambient
Euclidean coordinates, and the coframe uses the supplied developing map. -/
theorem Data.exists_enlargedSublevel_slowGeometry_with_embedding (d : Data M)
    {δ : ℝ} (hδ : 0 < δ)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (κ : U → E) (hκ : ContMDiff SI SI ∞ κ)
    (hκImm : ∀ x, Injective (mfderiv SI SI κ x))
    (W : Opens d.Space) (hW : (W : Set d.Space) ⊆ {z | d.signedDefiningFunction z < δ}) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    let κS : S → E := κ ∘ fun x => ⟨x.val, hU x.property⟩
    ContMDiff HS SI ∞ κS ∧ (∀ x, Injective (mfderiv HS SI κS x)) ∧
    ∃ (j : W → S) (n : ℕ)
      (e : SmoothEmbedding SI 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ W
        (EuclideanSpace ℝ (Fin n)))
      (e₀ : SmoothEmbedding SI 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ d.Space
        (EuclideanSpace ℝ (Fin n)))
      (v : S → EuclideanSpace ℝ (Fin n))
      (X : (i : Fin 2) → (x : W) → TangentSpace SI x),
      ContMDiff SI HS ∞ j ∧ (∀ x, j x ∈ (HS).interior S) ∧
      (∀ x, (j x).val = x.val) ∧
      (∀ x : W, κS (j x) = κ ⟨x.val, hU (show d.signedDefiningFunction x.val ≤ δ from
        le_of_lt (show d.signedDefiningFunction x.val < δ from hW x.property))⟩) ∧
      v = e₀ ∘ Subtype.val ∧
      ContMDiff HS 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ v ∧
      (∀ x, e x = v (j x)) ∧
      (∀ i x, mfderiv SI SI (κS ∘ j) x (X i x) = EuclideanSpace.basisFun (Fin 2) ℝ i) ∧
      (∀ i, ContMDiff SI (SI).tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle SI W))) := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  let r (x : S) : U := ⟨x.val, hU x.property⟩
  let κS : S → E := κ ∘ r
  obtain ⟨hSMan, hSval, _, _, _⟩ := d.enlargedSublevel_geometry hδ
  let : IsManifold HS ∞ S := hSMan
  obtain ⟨_, hκS, hκSImm⟩ := d.enlargedSublevel_restrict_immersion hδ U hU κ hκ hκImm
  obtain ⟨j, hj, hjInt, hjVal⟩ := d.enlargedSublevel_openLift hδ W hW
  obtain ⟨n, ⟨e₀⟩⟩ := d.exists_smoothEmbedding_extension
  let P := EuclideanSpace ℝ (Fin n)
  let e : SmoothEmbedding SI 𝓘(ℝ, P) ∞ W P := restrictSlowEmbedding e₀ W
  let v : S → P := e₀ ∘ Subtype.val
  have hv : ContMDiff HS 𝓘(ℝ, P) ∞ v := e₀.contMDiff.comp hSval
  have hE (x : W) : e x = v (j x) := by
    change e₀ x.val = e₀ (j x).val
    rw [hjVal x]
  have hWval : Manifold.IsSmoothEmbedding SI SI ∞ (Subtype.val : W → d.Space) :=
    Manifold.IsSmoothEmbedding.of_opens W
  have hjDer (x : W) : Injective (mfderiv SI HS j x) := by
    have heq : (Subtype.val : S → d.Space) ∘ j = (Subtype.val : W → d.Space) := funext hjVal
    have hEqDer :
        (mfderiv SI SI ((Subtype.val : S → d.Space) ∘ j) x : E →L[ℝ] E) =
        (mfderiv SI SI (Subtype.val : W → d.Space) x : E →L[ℝ] E) := by
      rw [heq]
    rw [mfderiv_comp x (hSval.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))] at hEqDer
    have hi := hWval.isImmersion.mfderiv_injective (by simp) x
    rw [← hEqDer] at hi
    exact fun _ _ he => hi (congrArg (mfderiv HS SI (Subtype.val : S → d.Space) (j x)) he)
  have hκj : ContMDiff SI SI ∞ (κS ∘ j) := hκS.comp hj
  have hκjImm (x : W) : Injective (mfderiv SI SI (κS ∘ j) x) := by
    rw [mfderiv_comp x (hκS.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
    exact (hκSImm (j x)).comp (hjDer x)
  obtain ⟨X, hX, hXs⟩ := exists_smooth_inverseDevelopingFrame
    (EuclideanSpace.basisFun (Fin 2) ℝ) (κS ∘ j) hκj hκjImm
  refine ⟨hκS, hκSImm, j, n, e, e₀, v, X, hj, hjInt, hjVal, ?_, rfl, hv, hE, hX, hXs⟩
  intro x
  exact congrArg κ (Subtype.ext (hjVal x))

/-- The geometric inputs to the ambient recursion for an open neighborhood
inside the strict enlarged sublevel. Both embeddings use the same ambient
Euclidean coordinates, and the coframe uses the supplied developing map. -/
theorem Data.exists_enlargedSublevel_slowGeometry (d : Data M)
    {δ : ℝ} (hδ : 0 < δ)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (κ : U → E) (hκ : ContMDiff SI SI ∞ κ)
    (hκImm : ∀ x, Injective (mfderiv SI SI κ x))
    (W : Opens d.Space) (hW : (W : Set d.Space) ⊆ {z | d.signedDefiningFunction z < δ}) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    let κS : S → E := κ ∘ fun x => ⟨x.val, hU x.property⟩
    ContMDiff HS SI ∞ κS ∧ (∀ x, Injective (mfderiv HS SI κS x)) ∧
    ∃ (j : W → S) (n : ℕ)
      (e : SmoothEmbedding SI 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ W
        (EuclideanSpace ℝ (Fin n)))
      (v : S → EuclideanSpace ℝ (Fin n))
      (X : (i : Fin 2) → (x : W) → TangentSpace SI x),
      ContMDiff SI HS ∞ j ∧ (∀ x, j x ∈ (HS).interior S) ∧
      (∀ x, (j x).val = x.val) ∧
      (∀ x : W, κS (j x) = κ ⟨x.val, hU (show d.signedDefiningFunction x.val ≤ δ from
        le_of_lt (show d.signedDefiningFunction x.val < δ from hW x.property))⟩) ∧
      ContMDiff HS 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ v ∧
      (∀ x, e x = v (j x)) ∧
      (∀ i x, mfderiv SI SI (κS ∘ j) x (X i x) = EuclideanSpace.basisFun (Fin 2) ℝ i) ∧
      (∀ i, ContMDiff SI (SI).tangent ∞ (fun x => (⟨x, X i x⟩ : TangentBundle SI W))) := by
  obtain ⟨hκS,hκSImm,j,n,e,e₀,v,X,hj,hjInt,hjVal,hκRead,hvEq,hv,he,hX,hXs⟩ :=
    d.exists_enlargedSublevel_slowGeometry_with_embedding hδ U hU κ hκ hκImm W hW
  exact ⟨hκS,hκSImm,j,n,e,v,X,hj,hjInt,hjVal,hκRead,hv,he,hX,hXs⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_enlargedSublevel_slowGeometry_with_embedding
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_enlargedSublevel_slowGeometry
