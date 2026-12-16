import WolffCarrierProfilePreparation
import WolffCarrierReferenceWindows
import WolffTwoDomainPreparedProfile

noncomputable section

set_option maxHeartbeats 1800000

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "EP" => EuclideanSpace ℝ

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)]

/-- The ambient recursion prepares one actual profile family on the
same signed carrier and the same two sets of buffered reference windows. -/
theorem Data.exists_signedPreparedAtlas
    (d : Data M) {δ p : ℝ} (hδ : 0 < δ) (hδa : δ < d.a) (hp : 1 < p)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (hS : IsCompact {z | d.signedDefiningFunction z ≤ δ})
    (hConn : IsConnected {z | d.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ x, Injective (mfderiv IA IA κ x))
    (γ : U → ℝ) (hγ : ContMDiff IA IR ∞ γ) (hγpos : ∀ x, 0 < γ x) (N : ℕ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
    letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    let κS := κ ∘ j
    let γS := γ ∘ j
    let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
    let D₁ : Set S := {x | f x < δ/3}
    let D₂ : Set S := {x | f x < 2*δ/3}
    ∀ [MeasurableSpace S] [BorelSpace S],
    ∃ (G : Opens S) (n : ℕ)
      (a₀ : SmoothEmbedding IA 𝓘(ℝ,EP (Fin n)) ∞ d.Space (EP (Fin n)))
      (J : E → E) (b θ : ℝ × EP (Fin n) → ℝ)
      (V : ℝ × (ℝ × (EP (Fin n) × ℝ)) → ℝ)
      (s : Finset S) (c : s → RelativelyCompactSurfaceChart S)
      (ρ : SmoothPartitionOfUnity s HS S univ) (e : s → OpenPartialHomeomorph S E)
      (R₁ : ReferenceDevelopingWindows c e D₁ D₂) (R₂ : ReferenceDevelopingWindows c e D₂ G),
      let a := a₀ ∘ Subtype.val
      ContMDiff HS IA ∞ κS ∧ (∀ x, Injective (mfderiv HS IA κS x)) ∧
      ContMDiff HS IR ∞ γS ∧ (∀ x, 0 < γS x) ∧ ContMDiff HS 𝓘(ℝ,EP (Fin n)) ∞ a ∧
      ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ b ∧ ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ V ∧
      (∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ∀ q s,
        J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p) ∧
      (∀ i, (c i).chart ∈ atlas H S) ∧
      (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
        0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
          ((c i).coordinateChange (c j)).source q).det) ∧
      (⋃ i, (c i).innerSource) = univ ∧ ρ.IsSubordinate (fun i => (c i).source) ∧
      (∀ i q, q ∈ (c i).domain → 0 < (euclideanJacobian (fderiv ℝ (κS ∘ (c i).coordinates.symm) q)).det) ∧
      (∀ i, (e i).source = (c i).source ∩ G ∧ EqOn (e i) κS (e i).source) ∧
      closure (G : Set S) ⊆ (HS).interior S ∧ closure D₂ ⊆ G ∧
      Nonempty (∀ i, PreparedProfileData hp (e i) (R₁.L₁ i ∪ R₂.L₁ i) a γS J b θ V N) := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let cs := d.enlargedSublevelChartedSpace hδ
  let : ChartedSpace H S := cs
  let : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
  let j (x : S) : U := ⟨x.val,hU x.property⟩
  let κS := κ ∘ j
  let γS := γ ∘ j
  obtain ⟨G,n,a₀,Y,ℓ,J,b,θ,hG,hGc,hGi,h₂G,hκS,hκI,hγS,hγP,ha,hY,_hℓ,hJ,hb,hθ,hNear,
    hFrame,hLog,hV,hPer,hLead,hRes⟩ := d.exists_wolffCarrierProfile hδ hδa hp U hU hS hConn
      κ hκ hImm γ hγ hγpos N
  let a : S → EP (Fin n) := a₀ ∘ Subtype.val
  let V := parametricComplementaryProfile hp J ℓ (profileProductDirections Y) b θ N
  have hMax : letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
      IsManifold HS ∞ S := surfaceMaximalChartedSpace_isManifold
  let : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
  let : IsManifold HS ∞ S := hMax
  dsimp only
  intro _ _
  have hκ' : ContMDiff HS IA ∞ κS := contMDiff_surfaceMaximalChartedSpace (cs := cs) κS hκS
  have hImm' (x : S) : Injective (mfderiv HS IA κS x) := by
    rw [mfderiv_surfaceMaximalChartedSpace (cs := cs) κS x]
    exact hκI x
  have hγ' : ContMDiff HS IR ∞ γS := contMDiff_surfaceMaximalChartedSpace (cs := cs) γS hγS
  have ha' : ContMDiff HS 𝓘(ℝ,EP (Fin n)) ∞ a := contMDiff_surfaceMaximalChartedSpace (cs := cs) a ha
  obtain ⟨s,c,ρ,e,hc,ho,hCover,hρ,hdet,he,⟨R₁,R₂⟩⟩ :=
    d.exists_enlargedSublevel_referenceWindows hδ hδa U hU hS hConn κ hκ hImm hG hGc hGi h₂G
  have hCov : (univ : Set S) ⊆ ⋃ i, (c i).source := by
    rw [← hCover]
    exact iUnion_mono fun i => (c i).innerSource_subset_source
  have hFrame' (i : Fin 2) (x : S) (hx : x ∈ G) :
      mfderiv HS 𝓘(ℝ,EP (Fin n)) a x (surfaceDevelopingDualVector κS i x) = Y i (a x) := by
    rw [developingDualRead_surfaceMaximalChartedSpace (cs := cs) κS a i x]
    exact hFrame i x hx
  have hLog' (i : Fin 2) (x : S) (hx : x ∈ G) :
      surfaceDevelopingDualDerivative κS i (Real.log ∘ γS) x = ℓ (a x) i := by
    unfold surfaceDevelopingDualDerivative
    rw [developingDualRead_surfaceMaximalChartedSpace (cs := cs) κS (Real.log ∘ γS) i x]
    exact hLog i x hx
  have hSrc (i : s) : (e i).source ⊆ G := (he i).1.symm ▸ inter_subset_right
  have hQ := exists_twoDomain_preparedProfile hp c hc hCov κS hκ' hImm' e (fun i => (he i).2)
    (fun i => (hSrc i).trans (subset_closure.trans hGi)) hSrc R₁ R₂ a ha' γS hγ' hγP
    Y hY ℓ J b θ V hb hθ hV hLead hPer hFrame' hLog' N hRes
  exact ⟨⟨G,hG⟩,n,a₀,J,b,θ,V,s,c,ρ,e,R₁,R₂,hκ',hImm',hγ',hγP,ha',hJ,hb,hθ,hV,hNear,
    hc,ho,hCover,hρ,hdet,he,hGi,h₂G,hQ⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_signedPreparedAtlas
