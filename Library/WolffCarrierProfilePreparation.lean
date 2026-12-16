import WolffCarrierProtectedRegions
import WolffSignedSlowGeometry
import WolffAmbientProfileOnCarrier

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti PLaplaceGenus.Wolff
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "EP" => EuclideanSpace ℝ

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)]

/-- The ambient recursion on the signed carrier supplies the smooth
profile data on an open region containing the whole inverse domain. -/
theorem Data.exists_wolffCarrierProfile
    (d : Data M) {δ p : ℝ} (hδ : 0 < δ) (hδa : δ < d.a) (hp : 1 < p)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (hS : IsCompact {z | d.signedDefiningFunction z ≤ δ})
    (hConn : IsConnected {z | d.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ x, Injective (mfderiv IA IA κ x))
    (γ : U → ℝ) (hγ : ContMDiff IA IR ∞ γ) (hγpos : ∀ x, 0 < γ x) (N : ℕ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    let r (x : S) : U := ⟨x.val,hU x.property⟩
    let κS := κ ∘ r
    let γS := γ ∘ r
    ∃ (G : Set S) (n : ℕ)
      (e₀ : SmoothEmbedding IA 𝓘(ℝ,EP (Fin n)) ∞ d.Space (EP (Fin n)))
      (Y : Fin 2 → EP (Fin n) → EP (Fin n)) (ℓ : EP (Fin n) → Fin 2 → ℝ)
      (J : E → E) (b θ : ℝ × EP (Fin n) → ℝ),
      let a := e₀ ∘ Subtype.val
      let V := parametricComplementaryProfile hp J ℓ (profileProductDirections Y) b θ N
      IsOpen G ∧ IsCompact (closure G) ∧ closure G ⊆ (HS).interior S ∧
      closure {x : S | d.signedDefiningFunction x.val < 2*δ/3} ⊆ G ∧
      ContMDiff HS IA ∞ κS ∧ (∀ x, Injective (mfderiv HS IA κS x)) ∧
      ContMDiff HS IR ∞ γS ∧ (∀ x, 0 < γS x) ∧ ContMDiff HS 𝓘(ℝ,EP (Fin n)) ∞ a ∧
      (∀ i, ContDiff ℝ ∞ (Y i)) ∧ ContDiff ℝ ∞ ℓ ∧ ContDiff ℝ ∞ J ∧
      ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ θ ∧
      (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ q s,
        J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p) ∧
      (∀ i x, x ∈ G → mfderiv HS 𝓘(ℝ,EP (Fin n)) a x (surfaceDevelopingDualVector κS i x) = Y i (a x)) ∧
      (∀ i x, x ∈ G → surfaceDevelopingDualDerivative κS i (Real.log ∘ γS) x = ℓ (a x) i) ∧
      ContDiff ℝ ∞ V ∧ (∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p)) ∧
      (∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t)) ∧
      ∀ x ∈ G, ∀ s k, k ≤ N → iteratedDeriv k (fun h =>
        jointProfileResidual p J ℓ (profileProductDirections Y) (V.curry h) (h,a x,s)) 0 = 0 := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  dsimp only
  let r (x : S) : U := ⟨x.val,hU x.property⟩
  let : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hConn.isPreconnected
  obtain ⟨W,K,hW,hK,hKupper,hKlower⟩ := d.exists_enlargedSublevel_protectedSlowWindow hδ hS
  have hWsub : (W : Set d.Space) ⊆ {z | d.signedDefiningFunction z < δ} := le_of_eq hW
  obtain ⟨hκS,hImmS,j,n,e,e₀,a,X,hj,hjInt,hjval,_,haEq,ha,he,hX,hXs⟩ :=
    d.exists_enlargedSublevel_slowGeometry_with_embedding hδ U hU κ hκ hImm W hWsub
  obtain ⟨hr,_,_⟩ := d.enlargedSublevel_restrict_immersion hδ U hU κ hκ hImm
  obtain ⟨anchor,hAnchor⟩ := d.enlargedSublevel_exists_boundary hδ hδa
  have hγS : ContMDiff HS IR ∞ (γ ∘ r) := hγ.comp hr
  have hγSpos (x : S) : 0 < (γ ∘ r) x := hγpos (r x)
  obtain ⟨Y,ℓ,J,b,θ,hY,hℓ,hJ,hb,hθ,hNear,hFrame,hLog,hV,hVper,hV₀,hResidual⟩ :=
    exists_ambientRecursiveProfile_on_carrier hp (κ ∘ r) hκS hImmS hAnchor j hj hjInt
      e a ha he (γ ∘ r) hγS hγSpos hK X hX hXs N
  obtain ⟨hG,_,hD₂G⟩ := d.enlargedSublevel_protectedSlowImage hδ W hW K hKlower j hjval hjInt
  obtain ⟨hGc,hGi⟩ := d.enlargedSublevel_protectedSlowImage_closure hδ W K hKupper hS j hjval
  subst a
  refine ⟨j '' interior K,n,e₀,Y,ℓ,J,b,θ,hG,hGc,hGi,hD₂G,hκS,hImmS,hγS,hγSpos,
    ha,hY,hℓ,hJ,hb,hθ,hNear,?_,?_,hV,hVper,hV₀,hResidual⟩
  · exact fun i x hx => hFrame i x (image_mono interior_subset hx)
  · exact fun i x hx => hLog i x (image_mono interior_subset hx)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_wolffCarrierProfile
