import WolffReadoutNeighborhood
import WolffDevelopedCorrectionStrongRead

noncomputable section

set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

open Function Matrix Set Topology TopologicalSpace TauCeti
open scoped ContDiff Gradient Manifold Matrix

namespace PLaplaceGenus.SurfaceExtension

open Wolff RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The exact signed-carrier solution output consumed by the ambient
conformal readout. The charts and developed solution share the original
restricted immersion and effective weight. -/
def Data.SignedCarrierSolution (d : Data M) (p : ℝ) (U : Opens d.Space)
    (κ : U → E) (γ : U → ℝ) : Prop :=
    ∃ (δ : ℝ) (hδ : 0 < δ) (hSU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space)),
      let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
      letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
      letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
      letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
      let jU (x : S) : U := ⟨x.val,hSU x.property⟩
      ∃ (s : Finset S) (c : s → RelativelyCompactSurfaceChart S)
        (sol : DevelopedCorrectionSolution (ι := s) p (κ ∘ jU) (γ ∘ jU)),
        IsCompact S ∧ (∀ i, (c i).chart ∈ atlas H S) ∧ (⋃ i, (c i).innerSource) = univ ∧
        ContMDiff HS IA ∞ (κ ∘ jU) ∧ (∀ x, Injective (mfderiv HS IA (κ ∘ jU) x)) ∧
        ContMDiff HS IR ∞ (γ ∘ jU) ∧ (∀ x, 0 < γ (jU x)) ∧
        range d.inclusion ⊆ Subtype.val '' (sol.regular : Set S)

/-- Given the smooth conformal developing immersion, the Wolff solution
is smooth and noncritical on an actual open ambient neighborhood and
has zero divergence in the original conformal metric. -/
theorem Data.exists_noncritical_conformalNeighborhood_of_signedCarrier
    (d : Data M) {p : ℝ} (hp : 1 < p)
    (U : Opens d.Space) (κ : U → E) (σ logFactor : U → ℝ)
    (hSol : d.SignedCarrierSolution p U κ (fun y => σ y * Real.exp ((2-p) * logFactor y))) :
    ∃ (W : Opens d.Space) (hWU : W ≤ U) (u : W → ℝ),
      range d.inclusion ⊆ W ∧ ContMDiff IA IR ∞ u ∧ (∀ y, mfderiv IA IR u y ≠ 0) ∧
      let l (y : W) : U := ⟨y.val,hWU y.property⟩
      ∀ (O : Opens E) (r : E → W), ContMDiffOn IA IA ∞ r O →
        let P (q : E) := euclideanJacobian (fderiv ℝ (κ ∘ l ∘ r) q)
        (∀ q ∈ O, 0 < (P q).det) →
        let G (q : E) := Real.exp (2 * logFactor (l (r q))) • ((P q)ᵀ * P q)
        ∀ q ∈ O, coordinateDivergence (fun z => WithLp.toLp 2
          (σ (l (r z)) • fluxVector p (G z) (WithLp.ofLp (gradient (u ∘ r) z)))) q = 0 := by
  let γ (y : U) := σ y * Real.exp ((2-p) * logFactor y)
  obtain ⟨δ,hδ,hSU,s,c,sol,hS,hc,hCover,hκS,hκI,hγS,hγSpos,hFront⟩ := hSol
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let cs := d.enlargedSublevelChartedSpace hδ
  let : ChartedSpace H S := cs
  let hBase : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
  let : IsManifold HS ∞ S := hBase
  let csMax := surfaceDevelopingMaximalChartedSpace S
  have hMax : let : ChartedSpace H S := csMax
      IsManifold HS ∞ S := @surfaceMaximalChartedSpace_isManifold S inferInstance cs hBase
  let : ChartedSpace H S := csMax
  let : IsManifold HS ∞ S := hMax
  let jU (z : S) : U := ⟨z.val,hSU z.property⟩
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  obtain ⟨W,j,hW,hWV,hVal,hMem,hj,hu,hNZ⟩ := d.exists_ambientReadoutNeighborhood hδ
    sol.regular (fun _ hz => sol.domain_interior (sol.regular_subset hz)) hFront
    sol.value sol.value_smooth sol.noncritical
  have hWU : W ≤ U := by
    intro y hy
    have hImage : y ∈ Subtype.val '' (sol.regular : Set S) :=
      (congrArg (fun A : Set d.Space => y ∈ A) hWV).mp hy
    obtain ⟨z,_,rfl⟩ := hImage
    exact hSU z.property
  refine ⟨W,hWU,sol.value ∘ j,hW,hu,hNZ,?_⟩
  intro l O r hr P hP G q hq
  have hComm (y : W) : jU (j y) = l y := Subtype.ext (hVal y)
  let r' := j ∘ r
  have hKread : (κ ∘ jU) ∘ r' = κ ∘ l ∘ r := by
    funext x
    exact congrArg κ (hComm (r x))
  have hr' : ContMDiffOn IA HS ∞ r' O := hj.comp_contMDiffOn hr
  obtain ⟨i,hi⟩ := mem_iUnion.mp <| sol.source_cover (sol.regular_subset (hMem (r q)))
  let O' : Opens E := ⟨(O : Set E) ∩ r' ⁻¹' (sol.sheet i).source,
    hr'.continuousOn.isOpen_inter_preimage O.isOpen (sol.sheet i).open_source⟩
  have hMaps : MapsTo r' O' ((sol.sheet i).source ∩ (sol.regular : Set S)) :=
    fun x hx => ⟨hx.2,hMem (r x)⟩
  have hP' (x : E) (hx : x ∈ O') : 0 < (euclideanJacobian (fderiv ℝ ((κ ∘ jU) ∘ r') x)).det := by
    rw [hKread]
    exact hP x hx.1
  have hG' (x : E) (_hx : x ∈ O') :
      let P₀ := euclideanJacobian (fderiv ℝ ((κ ∘ jU) ∘ r') x)
      G x = Real.exp (2 * logFactor (l (r x))) • (P₀ᵀ * P₀) := by
    dsimp only
    rw [hKread]
  have hCov : (univ : Set S) ⊆ ⋃ j, (c j).source := by
    rw [← hCover]
    exact iUnion_mono fun j => (c j).innerSource_subset_source
  have hZero := sol.strong_in_conformal_parametrization hp c hc hCov hκS hκI hγS hγSpos
    i r' (hr'.mono (show (O' : Set E) ⊆ O from inter_subset_left)) hMaps G (σ ∘ l ∘ r) (logFactor ∘ l ∘ r)
    hP' hG' (fun x _ => by
      change γ (jU (j (r x))) = σ (l (r x)) * Real.exp ((2-p) * logFactor (l (r x)))
      rw [hComm])
  exact hZero q ⟨hq,hi⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_noncritical_conformalNeighborhood_of_signedCarrier
