import WolffEnlargedSublevelManifold
import WolffMaximalChartRead
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.SurfaceExtension

open Wolff

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

private theorem contMDiff_targetMaximal_from_plane
    {X S : Type*} [TopologicalSpace X] [ChartedSpace ChartPlane X]
    [TopologicalSpace S] [cs : ChartedSpace H S] [IsManifold HS ∞ S]
    (j : X → S) (hj : ContMDiff IA HS ∞ j) :
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    ContMDiff IA HS ∞ j := by
  intro x
  have hx := hj x
  simp only [ContMDiffAt,ContMDiffWithinAt,ChartedSpace.liftPropWithinAt_iff'] at hx ⊢
  exact hx

private theorem mfderiv_targetMaximal_from_plane
    {X S : Type*} [TopologicalSpace X] [ChartedSpace ChartPlane X]
    [TopologicalSpace S] [cs : ChartedSpace H S] [IsManifold HS ∞ S]
    (j : X → S) (x : X) :
    let D := mfderiv IA HS j x
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    mfderiv IA HS j x = D := by
  let D := mfderiv IA HS j x
  let P := MDifferentiableAt IA HS j x
  let : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
  have hP : MDifferentiableAt IA HS j x ↔ P := by
    simp only [P,MDifferentiableAt,ChartedSpace.LiftPropAt,ChartedSpace.liftPropWithinAt_iff']
    rfl
  change mfderiv IA HS j x = D
  unfold D mfderiv
  by_cases hx : P
  · rw [ite_eq_left (hP.mpr hx),ite_eq_left hx]
    rfl
  · rw [ite_eq_right (fun hx' => hx (hP.mp hx')),ite_eq_right hx]
    rfl

/-- Read a smooth correction from the interior of the closed carrier on
an actual ambient open neighborhood of the original surface. Its
values are unchanged and the nonzero differential survives. -/
theorem Data.exists_ambientReadoutNeighborhood (d : Data M) {δ : ℝ} (hδ : 0 < δ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI : ChartedSpace H S := d.enlargedSublevelChartedSpace hδ
    letI : IsManifold HS ∞ S := (d.enlargedSublevel_geometry hδ).1
    letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
    ∀ (V : Opens S), (V : Set S) ⊆ (HS).interior S →
      range d.inclusion ⊆ Subtype.val '' (V : Set S) →
      ∀ (u : S → ℝ), ContMDiffOn HS IR ∞ u V → (∀ x ∈ V, mfderiv HS IR u x ≠ 0) →
        ∃ (W : Opens d.Space) (j : W → S), range d.inclusion ⊆ W ∧
          (W : Set d.Space) = Subtype.val '' (V : Set S) ∧
          (∀ y, (j y).val = y.val) ∧ (∀ y, j y ∈ V) ∧
          ContMDiff IA HS ∞ j ∧ ContMDiff IA IR ∞ (u ∘ j) ∧
          ∀ y, mfderiv IA IR (u ∘ j) y ≠ 0 := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let cs := d.enlargedSublevelChartedSpace hδ
  let : ChartedSpace H S := cs
  obtain ⟨hMan,hVal,_hValI,hSInt,_hBd⟩ := d.enlargedSublevel_geometry hδ
  let : IsManifold HS ∞ S := hMan
  have hMax : letI : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
      IsManifold HS ∞ S := surfaceMaximalChartedSpace_isManifold
  let : ChartedSpace H S := surfaceDevelopingMaximalChartedSpace S
  let : IsManifold HS ∞ S := hMax
  dsimp only
  intro V hV hcover u hu hNZ
  obtain ⟨O,hO,hEq⟩ := isOpen_induced_iff.mp V.isOpen
  let W : Opens d.Space := ⟨O ∩ {z | d.signedDefiningFunction z < δ},
    hO.inter (isOpen_lt d.smooth_signedDefiningFunction.continuous continuous_const)⟩
  have hW : (W : Set d.Space) = Subtype.val '' (V : Set S) := by
    ext x
    constructor
    · intro hx
      have hxlt : d.signedDefiningFunction x < δ := hx.2
      let y : S := ⟨x,hxlt.le⟩
      have hy : y ∈ (V : Set S) := by
        rw [← hEq]
        exact hx.1
      exact ⟨y,hy,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      have hyO : y ∈ (V : Set S) := hy
      rw [← hEq] at hyO
      have hyI := hV hy
      have hyInside : d.signedDefiningFunction y.val < δ :=
        (congrArg (fun A : Set S => y ∈ A) hSInt).mp hyI
      exact ⟨hyO,hyInside⟩
  obtain ⟨j,hj₀,_hjInt,hjVal⟩ := d.enlargedSublevel_openLift hδ W inter_subset_right
  have hj : ContMDiff IA HS ∞ j := contMDiff_targetMaximal_from_plane (cs := cs) j hj₀
  have hMem (y : W) : j y ∈ V := by
    have hy : (j y).val ∈ O := (hjVal y).symm ▸ y.property.1
    change j y ∈ (V : Set S)
    rw [← hEq]
    exact hy
  have hI₀ (y : W) :
      letI : ChartedSpace H S := cs
      Injective (mfderiv IA HS j y) := by
    let : ChartedSpace H S := cs
    have hValW : ContMDiff IA IA ∞ (Subtype.val : W → d.Space) := contMDiff_subtype_val
    have hComp : (Subtype.val : S → d.Space) ∘ j = Subtype.val := funext hjVal
    have hDer := mfderiv_comp (I := IA) (I' := HS) (I'' := IA) y
      (hVal.mdifferentiableAt (by simp)) (hj₀.mdifferentiableAt (by simp))
    rw [hComp] at hDer
    have h' := TauCeti.Manifold.mfderiv_subtype_val_injective (I := IA) y
    rw [hDer] at h'
    exact fun v w he => h' (congrArg (mfderiv HS IA (Subtype.val : S → d.Space) (j y)) he)
  have hI (y : W) : Injective (mfderiv IA HS j y) := by
    rw [mfderiv_targetMaximal_from_plane (cs := cs) j y]
    exact hI₀ y
  have hSmooth : ContMDiff IA IR ∞ (u ∘ j) :=
    contMDiffOn_univ.mp (hu.comp hj.contMDiffOn (fun y _ => hMem y))
  exact ⟨W,j,hW.symm ▸ hcover,hW,hjVal,hMem,hj,hSmooth,fun y => by
    intro hzero
    have hU := ((hu (j y) (hMem y)).contMDiffAt (V.isOpen.mem_nhds (hMem y))).mdifferentiableAt (by simp)
    rw [mfderiv_comp y hU (hj.mdifferentiableAt (by simp))] at hzero
    apply hNZ (j y) (hMem y)
    have hSurj := LinearMap.injective_iff_surjective.1 (hI y)
    ext v
    obtain ⟨w,rfl⟩ := hSurj v
    exact DFunLike.congr_fun hzero w⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_ambientReadoutNeighborhood
