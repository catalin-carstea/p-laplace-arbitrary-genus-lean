import SurfaceExtensionCoordinates
import SurfaceExtensionModels
import TauCeti.Geometry.Manifold.Gluing.Basic

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.EuclideanHalfSpace
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Collar data after shrinking by one positive defining-function level. -/
structure Data (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] where
  f : M → ℝ
  a : ℝ
  ε : ℝ
  e : PartialDiffeomorph BP HS (Boundary M × EuclideanHalfSpace 1) M ∞
  smooth : ContMDiff HS 𝓘(ℝ) ∞ f
  nonneg : ∀ x, 0 ≤ f x
  pos_iff : ∀ x, 0 < f x ↔ x ∈ (𝓡∂ 2).interior M
  width_pos : 0 < a
  width_le : a ≤ ε
  source : e.source = (univ : Set (Boundary M)) ×ˢ normalIio ε
  sublevel : {x | f x < a} ⊆ e.target
  zero : ∀ x : Boundary M, e (x, 0) = (x : M)
  read : ∀ q ∈ e.source, f (e q) = q.2.val 0

variable (d : Data M)

abbrev Data.Space := Ambient d.f d.a

def Data.intMap (x : Interior M) : d.Space := embed d.f d.a x
def Data.cylMap : Cylinder M d.a → d.Space :=
  cylinderMap d.e d.source d.zero d.read d.width_pos d.width_le

theorem Data.int_openEmbedding : IsOpenEmbedding d.intMap :=
  isOpenEmbedding_embedInterior d.smooth.continuous d.pos_iff

theorem Data.cyl_openEmbedding : IsOpenEmbedding d.cylMap :=
  isOpenEmbedding_cylinderMap d.e d.source d.zero d.read d.width_pos d.width_le d.sublevel d.nonneg

theorem Data.int_range : range d.intMap = {q | 0 < time q} :=
  range_embedInterior d.pos_iff

theorem Data.cyl_range : range d.cylMap = {q | time q < d.a} :=
  range_cylinderMap d.e d.source d.zero d.read d.width_pos d.width_le d.sublevel d.nonneg

theorem Data.interior_to_cylinder (x : M) (hx : d.f x < d.a) :
    ∃ T : M → Cylinder M d.a,
      ContMDiffAt HS CP ∞ T x ∧ d.cylMap ∘ T =ᶠ[𝓝 x] embed d.f d.a := by
  let g := toCylinderCoordinates (f := d.f) d.e
  have hg := contMDiffAt_toCylinderCoordinates d.e d.smooth (d.sublevel hx)
  have hgx : g x ∈ Cylinder M d.a :=
    ⟨mem_univ _, (neg_neg_of_pos d.width_pos).trans_le (d.nonneg x), hx⟩
  obtain ⟨T, hT, heq⟩ := exists_openLift hg hgx
  refine ⟨T, hT, ?_⟩
  filter_upwards [heq] with y hy
  exact cylinderMap_coordinates_eq_embed d.e d.source d.zero d.read d.width_pos d.width_le
    d.sublevel y hy

theorem Data.cylinder_to_interior (q : Cylinder M d.a) (hq : 0 < q.val.2) :
    ∃ T : Cylinder M d.a → Interior M,
      ContMDiffAt CP HS ∞ T q ∧ d.intMap ∘ T =ᶠ[𝓝 q] d.cylMap := by
  let g (z : Cylinder M d.a) := d.e (z.val.1, normalRay z.val.2)
  have hg : ContMDiffAt CP HS ∞ g q :=
    contMDiffAt_cylinder_projection d.e d.source d.width_le q hq
  have hpos (z : Cylinder M d.a) (hz : 0 < z.val.2) : d.f (g z) = z.val.2 := by
    have h := (d.cylMap z).property
    rcases h with heq | ⟨_, _, hneg⟩
    · exact heq.symm
    · exact (lt_asymm hz hneg).elim
  have hgm : g q ∈ Interior M := (d.pos_iff _).1 (by rw [hpos q hq]; exact hq)
  obtain ⟨T, hT, heq⟩ := exists_openLift hg hgm
  have hnear : ∀ᶠ z in 𝓝 q, 0 < z.val.2 :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.eventually (lt_mem_nhds hq)
  refine ⟨T, hT, ?_⟩
  filter_upwards [heq, hnear] with z hz ht
  apply Subtype.ext
  change ((T z : M), d.f (T z)) = (g z, z.val.2)
  change (T z : M) = g z at hz
  rw [hz, hpos z ht]


abbrev Data.Piece : Bool → Type _ 
  | false => intCopy M
  | true => cylCopy M d.a

instance (i : Bool) : TopologicalSpace (d.Piece i) := by cases i <;> exact inferInstance

instance (i : Bool) : ChartedSpace E₂ (d.Piece i) := by cases i <;> exact inferInstance

instance (i : Bool) : IsManifold (𝓡 2) ∞ (d.Piece i) := by cases i <;> exact inferInstance

def Data.pieceMap : (i : Bool) → d.Piece i → d.Space
  | false => d.intMap ∘ interiorDiffeomorph.symm
  | true => d.cylMap ∘ cylinderDiffeomorph.symm

theorem Data.pieceOpen (i : Bool) : IsOpenEmbedding (d.pieceMap i) := by
  cases i
  · exact d.int_openEmbedding.comp interiorDiffeomorph.toHomeomorph.symm.isOpenEmbedding
  · exact d.cyl_openEmbedding.comp cylinderDiffeomorph.toHomeomorph.symm.isOpenEmbedding

theorem Data.pieceCover (z : d.Space) : ∃ i q, d.pieceMap i q = z := by
  by_cases hz : 0 < time z
  · obtain ⟨x, h⟩ := (show z ∈ range d.intMap by rw [d.int_range]; exact hz)
    exact ⟨false, interiorDiffeomorph x, by simpa only [Data.pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply] using h⟩
  · obtain ⟨x, h⟩ := (show z ∈ range d.cylMap by
      rw [d.cyl_range]
      exact (le_of_not_gt hz).trans_lt d.width_pos)
    exact ⟨true, cylinderDiffeomorph x, by simpa only [Data.pieceMap, Function.comp_apply, Diffeomorph.symm_apply_apply] using h⟩

theorem Data.pieceDeck (i j : Bool) (x : d.Piece i) (y : d.Piece j)
    (hxy : d.pieceMap i x = d.pieceMap j y) :
    ∃ T : d.Piece i → d.Piece j, ContMDiffAt (𝓡 2) (𝓡 2) ∞ T x ∧
      d.pieceMap j ∘ T =ᶠ[𝓝 x] d.pieceMap i := by
  cases i <;> cases j
  · exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩
  · let p := interiorDiffeomorph.symm x
    have hp : d.f p < d.a := by
      change time (d.pieceMap false x) < d.a
      rw [hxy]
      exact (cylinderDiffeomorph.symm y).property.2.2
    obtain ⟨T, hT, hTφ⟩ := d.interior_to_cylinder p hp
    let G : d.Piece false → M := Subtype.val ∘ interiorDiffeomorph.symm
    have hG : ContMDiff (𝓡 2) HS ∞ G :=
      contMDiff_subtype_val.comp interiorDiffeomorph.symm.contMDiff
    refine ⟨cylinderDiffeomorph ∘ T ∘ G,
      cylinderDiffeomorph.contMDiff.contMDiffAt.comp x (hT.comp x hG.contMDiffAt), ?_⟩
    filter_upwards [hG.continuous.continuousAt.eventually hTφ] with z hz
    simpa [Data.pieceMap, Function.comp_apply, Data.intMap, G] using hz
  · let p := cylinderDiffeomorph.symm x
    have hp : 0 < p.val.2 := by
      change 0 < time (d.pieceMap true x)
      rw [hxy]
      exact (d.pos_iff _).2 (interiorDiffeomorph.symm y).property
    obtain ⟨T, hT, hTφ⟩ := d.cylinder_to_interior p hp
    refine ⟨interiorDiffeomorph ∘ T ∘ cylinderDiffeomorph.symm,
      interiorDiffeomorph.contMDiff.contMDiffAt.comp x
        (hT.comp x cylinderDiffeomorph.symm.contMDiff.contMDiffAt), ?_⟩
    filter_upwards [cylinderDiffeomorph.symm.continuous.continuousAt.eventually hTφ] with z hz
    simpa [Data.pieceMap, Function.comp_apply] using hz
  · exact ⟨id, contMDiffAt_id, Filter.EventuallyEq.rfl⟩

instance Data.ambientChartedSpace : ChartedSpace E₂ d.Space :=
  TauCeti.chartedSpaceOfIsOpenEmbedding d.pieceOpen d.pieceCover

instance Data.ambientIsManifold : IsManifold (𝓡 2) ∞ d.Space :=
  TauCeti.isManifold_chartedSpaceOfIsOpenEmbedding d.pieceOpen d.pieceCover d.pieceDeck

theorem Data.smooth_pieceMap (i : Bool) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (d.pieceMap i) :=
  TauCeti.contMDiff_chartedSpaceOfIsOpenEmbedding d.pieceOpen d.pieceCover d.pieceDeck i

end PLaplaceGenus.SurfaceExtension
