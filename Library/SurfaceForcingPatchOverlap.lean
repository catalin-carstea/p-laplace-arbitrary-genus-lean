import SurfaceDevelopingChartMeasure
import WolffCompactChartMap
import WolffForcingPatchOverlap

noncomputable section

open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart Wolff

local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

theorem isOpen_surfaceCoordinateInverse_image
    (d : RelativelyCompactSurfaceChart M) (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {B : Set E} (hB : IsOpen B) (hBd : B ⊆ d.domain) :
    IsOpen (d.coordinates.symm '' B) := by
  let W := d.source ∩ (𝓡∂ 2).interior M
  let H := d.coordinateInteriorHomeomorph hd
  let A := (Subtype.val : ↥(d.domain : Set E) → E) ⁻¹' B
  have hW : IsOpen W := d.isOpen_source.inter ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp))
  have hA : IsOpen A := hB.preimage continuous_subtype_val
  have heq : d.coordinates.symm '' B = (Subtype.val : W → M) '' (H '' A) := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨H ⟨q, hBd hq⟩, ⟨⟨q, hBd hq⟩, hq, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q.val, hq, rfl⟩
  rw [heq]
  exact hW.isOpenMap_subtype_val _ (H.isOpenMap _ hA)

/-- A relatively compact placement and supported forcing patch determine
the transition and support data used by the physical H² chart-graph writer. -/
theorem surfaceDeveloping_exists_forcingPatch_overlap
    (c d : RelativelyCompactSurfaceChart M)
    (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hd : d.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ q ∈ (c.coordinateChange d).source,
      0 < (fderivWithin ℝ (c.coordinateChange d) (c.coordinateChange d).source q).det)
    (U B : Opens E) {KU KB K₀ : Set E}
    (hKU : IsCompact KU) (hKB : IsCompact KB) (hK₀ : IsCompact K₀)
    (hUK : (U : Set E) ⊆ KU) (hBK : (B : Set E) ⊆ KB)
    (hKUc : KU ⊆ c.domain) (hKBd : KB ⊆ d.domain) (hK₀B : K₀ ⊆ B) :
    ∃ (V : Opens E) (Φ : E → E) (K : Set E),
      V ≤ U ∧ Nonempty (H2ChartMap V B Φ) ∧
      (∀ q ∈ U, q ∈ V ↔ c.coordinates.symm q ∈ d.coordinates.symm '' (B : Set E)) ∧
      (∀ q ∈ V, Φ q = d.coordinates (c.coordinates.symm q)) ∧
      IsClosed K ∧ (U : Set E) ∩ K ⊆ V ∧
      ∀ q ∈ V, q ∉ K → Φ q ∉ K₀ := by
  let W := d.coordinates.symm '' (B : Set E)
  let P := d.coordinates.symm '' K₀
  have hU : (U : Set E) ⊆ c.domain := hUK.trans hKUc
  have hB : (B : Set E) ⊆ d.domain := hBK.trans hKBd
  have hW : IsOpen W := isOpen_surfaceCoordinateInverse_image d hd B.isOpen hB
  have hP : IsCompact P := hK₀.image_of_continuousOn (d.continuousOn_coordinateClosure_inverse.mono
    (hK₀B.trans (hB.trans (d.domain_subset_coordinateClosure hd))))
  have hcU : ContinuousOn c.coordinates.symm U :=
    c.continuousOn_coordinateClosure_inverse.mono (hU.trans (c.domain_subset_coordinateClosure hc))
  obtain ⟨V, K, hVU, hK, hV, hKV, hK_eq⟩ := exists_forcingPatch_overlap_and_support U hcU
    hW hP.isClosed (image_mono hK₀B)
  let φ := c.coordinateChange d
  let A := c.coordinates.symm '' KU
  let A' := d.coordinates.symm '' KB
  let Q := c.coordinates '' (A ∩ A')
  have hA : IsCompact A := hKU.image_of_continuousOn
    (c.continuousOn_coordinateClosure_inverse.mono (hKUc.trans (c.domain_subset_coordinateClosure hc)))
  have hA' : IsCompact A' := hKB.image_of_continuousOn
    (d.continuousOn_coordinateClosure_inverse.mono (hKBd.trans (d.domain_subset_coordinateClosure hd)))
  have hcQ : A ∩ A' ⊆ ((c.source ∩ d.source) ∩ (𝓡∂ 2).interior M) := by
    rintro x ⟨⟨q, hq, hqx⟩, p, hp, hpx⟩
    have hx := ((c.coordinateInteriorHomeomorph hc) ⟨q, hKUc hq⟩).property
    have hx' := ((d.coordinateInteriorHomeomorph hd) ⟨p, hKBd hp⟩).property
    change c.coordinates.symm q ∈ c.source ∩ (𝓡∂ 2).interior M at hx
    change d.coordinates.symm p ∈ d.source ∩ (𝓡∂ 2).interior M at hx'
    exact ⟨⟨hqx ▸ hx.1, hpx ▸ hx'.1⟩, hqx ▸ hx.2⟩
  have hQ : IsCompact Q := (hA.inter_right hA'.isClosed).image_of_continuousOn
    ((c.chart.continuousOn_extend (I := 𝓡∂ 2)).mono fun x hx => by
      simpa only [OpenPartialHomeomorph.extend_source] using c.source_subset (hcQ hx).1.1)
  have hQo : Q ⊆ c.overlapInterior d := image_mono hcQ
  have hO : IsOpen (c.overlapInterior d) := c.isOpen_overlapInterior d hc
  have hOs : c.overlapInterior d ⊆ φ.source := c.overlapInterior_subset_changeSource d
  have hVQ : (V : Set E) ⊆ Q := by
    intro q hq
    have hqU := hVU hq
    have hqW := (hV q hqU).mp hq
    refine ⟨c.coordinates.symm q, ⟨mem_image_of_mem _ (hUK hqU),
      image_mono hBK hqW⟩, ?_⟩
    exact congrArg Subtype.val
      ((c.coordinateInteriorHomeomorph hc).left_inv (⟨q, hU hqU⟩ : (c.domain : Set E)))
  have hMap : MapsTo φ V B := by
    intro q hq
    obtain ⟨p, hp, hpq⟩ := (hV q (hVU hq)).mp hq
    have he := congrArg Subtype.val
      ((d.coordinateInteriorHomeomorph hd).left_inv (⟨p, hB hp⟩ : (d.domain : Set E)))
    change d.coordinates (d.coordinates.symm p) = p at he
    change d.coordinates (c.coordinates.symm q) ∈ B
    rwa [← hpq, he]
  have hSmooth : ContDiffOn ℝ ∞ φ (c.overlapInterior d) :=
    ((𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas hc)
      (IsManifold.subset_maximalAtlas hd)).mono hOs
  have hDet (q : E) (hq : q ∈ Q) : (fderiv ℝ φ q).det ≠ 0 := by
    have hqO := hQo hq
    rw [← fderivWithin_of_mem_nhds (Filter.mem_of_superset (hO.mem_nhds hqO) hOs)]
    exact (horient q (hOs hqO)).ne'
  obtain ⟨Φ, hΦ, hΦeq⟩ := exists_H2ChartMap_of_locally_smooth hQ hO hVQ hQo
    hSmooth (φ.injOn.mono (hVQ.trans (hQo.trans hOs))) hMap hDet
  refine ⟨V, Φ, K, hVU, hΦ, hV, fun q hq => hΦeq (hVQ hq), hK, hKV, ?_⟩
  intro q hq hqK hΦq
  have hΦq₀ : φ q ∈ K₀ := hΦeq (hVQ hq) ▸ hΦq
  have hq₀ : c.coordinates.symm q ∈ P := by
    obtain ⟨p, hp, hpq⟩ := (hV q (hVU hq)).mp hq
    have he := congrArg Subtype.val
      ((d.coordinateInteriorHomeomorph hd).left_inv (⟨p, hB hp⟩ : (d.domain : Set E)))
    change d.coordinates (d.coordinates.symm p) = p at he
    have heq : φ q = p := by
      change d.coordinates (c.coordinates.symm q) = p
      rw [← hpq, he]
    exact ⟨p, heq ▸ hΦq₀, hpq⟩
  exact hqK ((hK_eq q (hVU hq)).mpr hq₀)

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDeveloping_exists_forcingPatch_overlap
