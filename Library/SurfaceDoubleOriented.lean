import SurfaceDoubleOrientationReads
import AreaFormGlue

noncomputable section

open Set Filter Function Topology TopologicalSpace Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [Nonempty (Boundary M)]

local instance : IsManifold (𝓡 1) ∞ (Boundary M) :=
  TauCeti.isManifold_boundary (n := 1) (M := M) (k := ∞)

variable (d : Data M) (A : AreaFormOn HS M univ)

def collarRegionArea : AreaFormOn (𝓡 2) (Space d) (collarRegion d) :=
  (signedCollarArea d A).pullback (isOpen_collarRegion d) isOpen_univ
    (smoothOn_collarCoordinates d) (mapsTo_univ _ _)
    (fun _ h ↦ collarCoordinates_mfderiv_surjective d h)

def sheetRegionArea (sw : Bool) : AreaFormOn (𝓡 2) (Space d) (sheetRegion d sw) :=
  let P := A.pullback (isOpen_sheetRegion d sw) isOpen_univ
    (smoothOn_originalProjection d sw) (mapsTo_univ _ _)
    (fun _ h ↦ originalProjection_mfderiv_surjective d sw h)
  if sw then P.reverse else P

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The actual local area forms on the double agree as positive rays on
each of the two collar overlaps. -/
theorem sheetRegionArea_sameOrientation (sw : Bool) {z : Space d}
    (hs : z ∈ sheetRegion d sw) (hc : z ∈ collarRegion d) :
    SameOrientation ((sheetRegionArea d A sw).form z) ((collarRegionArea d A).form z) := by
  let q := collarCoordinates d z
  have hsign : 0 < sheetTime sw q.2 := by
    change 0 < sheetTime sw (collarCoordinates d z).2
    rw [collarCoordinates_time d hc]
    exact (sheetRegion_sign d sw).mp hs
  have htime : sheetTime sw q.2 < d.a := by
    change sheetTime sw (collarCoordinates d z).2 < d.a
    rw [← abs_time_eq_sheetTime sw hsign, collarCoordinates_time d hc]
    exact (Set.ext_iff.mp (cylinder_range d) z).mp hc
  have hπ : (sheetProjection d sw ∘ collarCoordinates d) =ᶠ[𝓝 z] originalProjection d := by
    filter_upwards [((isOpen_sheetRegion d sw).inter (isOpen_collarRegion d)).mem_nhds ⟨hs,hc⟩]
      with y hy
    exact originalProjection_eq_sheetProjection d hy.1 hy.2
  have hd := hπ.mfderiv_eq (I := (𝓡 2)) (I' := HS)
  have hcs := (smoothOn_collarCoordinates d).contMDiffAt ((isOpen_collarRegion d).mem_nhds hc)
  rw [mfderiv_comp z ((smooth_sheetProjection d hsign htime).mdifferentiableAt (by simp))
    (hcs.mdifferentiableAt (by simp))] at hd
  let D : E₂ →L[ℝ] (E₁ × ℝ) := mfderiv (𝓡 2) CP (collarCoordinates d) z
  let Dproj : (E₁ × ℝ) →L[ℝ] E₂ := mfderiv CP HS (sheetProjection d sw) q
  let L : E₂ →L[ℝ] E₂ := mfderiv (𝓡 2) HS (originalProjection d) z
  have hL : Dproj.comp D = L := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hd v
  let J : BilinearModel E₂ := A.form (sheetProjection d sw q)
  let K : BilinearModel E₂ := A.form (originalProjection d z)
  have hK : J = K := by
    let B (x : M) : BilinearModel E₂ := A.form x
    have hp : sheetProjection d sw q = originalProjection d z := hπ.eq_of_nhds
    change B (sheetProjection d sw q) = B (originalProjection d z)
    rw [hp]
  have hshift := (signedCollarArea_sheetTransition d A hsign htime).pullback D
  let Fs : BilinearModel E₂ := (sheetRegionArea d A sw).form z
  let Fc : BilinearModel E₂ := (collarRegionArea d A).form z
  change SameOrientation Fs Fc
  have hform : Fs = if sw then -pullBilinear L K else pullBilinear L K := by
    cases sw <;> rfl
  rw [hform, ← hL, ← hK]
  cases sw
  · exact hshift
  · exact hshift

def orientationRegion (i : Option Bool) : Set (Space d) :=
  match i with
  | none => collarRegion d
  | some sw => sheetRegion d sw

def orientationRegionArea (i : Option Bool) : AreaFormOn (𝓡 2) (Space d) (orientationRegion d i) :=
  match i with
  | none => collarRegionArea d A
  | some sw => sheetRegionArea d A sw

omit [Nonempty (Boundary M)] in
theorem orientationRegion_cover : (univ : Set (Space d)) ⊆ ⋃ i, orientationRegion d i := by
  intro z _
  obtain ⟨i, q, rfl⟩ := pieceCover d z
  cases i with
  | none => exact mem_iUnion_of_mem none (mem_range_self (cylinderDiffeomorph.symm q))
  | some sw => exact mem_iUnion_of_mem (some sw) (mem_range_self (interiorDiffeomorph.symm q))

omit [Nonempty (Boundary M)] in
theorem orientationRegion_open (i : Option Bool) : IsOpen (orientationRegion d i) := by
  cases i with
  | none => exact isOpen_collarRegion d
  | some sw => exact isOpen_sheetRegion d sw

theorem orientationRegion_compatible (i j : Option Bool) (z : Space d)
    (hi : z ∈ orientationRegion d i) (hj : z ∈ orientationRegion d j) :
    SameOrientation ((orientationRegionArea d A i).form z)
      ((orientationRegionArea d A j).form z) := by
  cases i with
  | none =>
    cases j with
    | none => exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
    | some sw => exact (sheetRegionArea_sameOrientation d A sw hj hi).symm
  | some sw =>
    cases j with
    | none => exact sheetRegionArea_sameOrientation d A sw hi hj
    | some sw' =>
      by_cases he : sw = sw'
      · subst sw'
        exact ⟨1, one_pos, (one_smul ℝ _).symm⟩
      · have hs := (sheetRegion_sign d sw).mp hi
        have hs' := (sheetRegion_sign d sw').mp hj
        cases sw <;> cases sw'
        · exact (he rfl).elim
        · exact (not_lt_of_ge (neg_pos.mp hs').le hs).elim
        · exact (not_lt_of_ge (neg_pos.mp hs).le hs').elim
        · exact (he rfl).elim

/-- The compact smooth double carries a global smooth nonvanishing area
form, agreeing with the original front orientation and reversing it
on the back. Its positive ray on the signed collar is the seam ray. -/
theorem exists_doubleAreaForm [T2Space M] [CompactSpace M] :
    ∃ G : AreaFormOn (𝓡 2) (Space d) univ,
      ∀ i z, z ∈ orientationRegion d i →
        SameOrientation (G.form z) ((orientationRegionArea d A i).form z) :=
  AreaFormOn.glueFinite (orientationRegion d) (orientationRegion_open d)
    (orientationRegion_cover d) (orientationRegionArea d A) (orientationRegion_compatible d A)

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.exists_doubleAreaForm
