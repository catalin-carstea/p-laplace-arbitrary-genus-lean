import WolffCarrierReferenceAtlas
import WolffCarrierForcingDomains
import WolffTwoDomainReferenceWindows
import WolffMaximalChartRead

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty (Boundary M)]

/-- The two nested signed sublevels use one oriented carrier atlas,
with the same original developing sheets and protected slow region. -/
theorem Data.exists_enlargedSublevel_referenceWindows
    (d : Data M) {δ : ℝ} (hδ : 0 < δ) (hδa : δ < d.a)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (hC : IsCompact {z | d.signedDefiningFunction z ≤ δ})
    (hConn : IsConnected {z | d.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ x, Injective (mfderiv IA IA κ x)) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
    letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
    let κS : S → E := κ ∘ fun x => ⟨x.val,hU x.property⟩
    let D₁ : Set S := {x | f x < δ/3}
    let D₂ : Set S := {x | f x < 2*δ/3}
    ∀ [MeasurableSpace S] [BorelSpace S] {G : Set S},
      IsOpen G → IsCompact (closure G) → closure G ⊆ (HS).interior S → closure D₂ ⊆ G →
      ∃ (s : Finset S) (c : s → RelativelyCompactSurfaceChart S)
        (ρ : SmoothPartitionOfUnity s HS S univ) (e : s → OpenPartialHomeomorph S E),
        (∀ i, (c i).chart ∈ atlas H S) ∧
        (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
          0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
            ((c i).coordinateChange (c j)).source q).det) ∧
        (⋃ i, (c i).innerSource) = univ ∧ ρ.IsSubordinate (fun i => (c i).source) ∧
        (∀ i q, q ∈ (c i).domain →
          0 < (euclideanJacobian (fderiv ℝ (κS ∘ (c i).coordinates.symm) q)).det) ∧
        (∀ i, (e i).source = (c i).source ∩ G ∧ EqOn (e i) κS (e i).source) ∧
        Nonempty (ReferenceDevelopingWindows c e D₁ D₂ × ReferenceDevelopingWindows c e D₂ G) := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let cs := d.enlargedSublevelChartedSpace hδ
  let : ChartedSpace H S := cs
  let : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
  let : CompactSpace S := isCompact_iff_compactSpace.mp hC
  let : Nonempty S := hConn.nonempty.to_subtype
  let f : S → ℝ := d.signedDefiningFunction ∘ Subtype.val
  let κS : S → E := κ ∘ fun x => ⟨x.val,hU x.property⟩
  obtain ⟨_,hκS,hκI⟩ := d.enlargedSublevel_restrict_immersion hδ U hU κ hκ hImm
  obtain ⟨hf,hReg⟩ := d.signedDefiningFunction_regular_onCarrier hδ
  have hAtlas := d.exists_enlargedSublevel_wolffReferenceAtlas hδ hδa U hU hC κ hκ hImm
  have hMax : letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
      IsManifold HS ∞ S := surfaceMaximalChartedSpace_isManifold
  let : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
  let : IsManifold HS ∞ S := hMax
  dsimp only
  intro _ _ G hG hGc hGi hD₂G
  have hfM : ContMDiff HS IR ∞ f := contMDiff_surfaceMaximalChartedSpace (cs := cs) f hf
  have hκM : ContMDiff HS IA ∞ κS := contMDiff_surfaceMaximalChartedSpace (cs := cs) κS hκS
  have hκIM (x : S) : Injective (mfderiv HS IA κS x) := by
    rw [mfderiv_surfaceMaximalChartedSpace (cs := cs) κS x]
    exact hκI x
  have hRegM (x : S) (hx : 0 < f x) : mfderiv HS IR f x ≠ 0 := by
    rw [mfderiv_surfaceMaximalChartedSpace (cs := cs) f x]
    exact hReg x hx
  obtain ⟨s,c,ρ,hc,horient,hCov,hρ,hdet,hInj⟩ := hAtlas
  have hNested : closure {x : S | f x < δ/3} ⊆ {x : S | f x < 2*δ/3} := by
    have h := closure_minimal
      (show {x : S | f x < δ/3} ⊆ {x | f x ≤ δ/3} from fun x hx => (show f x < δ/3 from hx).le)
      (isClosed_le hfM.continuous continuous_const)
    have hGap : δ/3 < 2*δ/3 := by linarith only [hδ]
    exact fun x hx => (show f x ≤ δ/3 from h hx).trans_lt hGap
  obtain ⟨e,he,hWindows⟩ := exists_twoDomainReferenceWindows c hc horient hCov ρ hρ κS hκM hκIM hInj
    f hfM (δ/3) (2*δ/3) hG hGc hGi hNested hD₂G isClosed_closure.isCompact
    (fun x hx => hRegM x (hx.symm ▸ (by positivity : 0 < δ/3)))
    (fun x hx => hRegM x (hx.symm ▸ (by positivity : 0 < 2*δ/3)))
  exact ⟨s,c,ρ,e,hc,horient,hCov,hρ,hdet,he,hWindows⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_enlargedSublevel_referenceWindows
