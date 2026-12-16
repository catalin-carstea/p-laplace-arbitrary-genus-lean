import WolffEnlargedCollarDomain
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

noncomputable section

open Function Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)
local notation "I" => (𝓡 2)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- The positive levels of the signed defining function are regular. -/
theorem Data.isRegularValue_signedDefiningFunction (d : Data M) {δ : ℝ}
    (hδ : 0 < δ) : IsRegularValue I IR d.signedDefiningFunction δ := by
  intro x hx
  have hnt : time x < d.a := by
    change -time x = δ at hx
    linarith [d.width_pos]
  have hn := d.signedDefiningFunction_mfderiv_ne_zero hnt
  let L := mfderiv I IR d.signedDefiningFunction x
  change Surjective L.toLinearMap
  rw [← LinearMap.range_eq_top]
  apply Module.Dual.range_eq_top_of_ne_zero
  intro hL
  apply hn
  ext v
  exact LinearMap.congr_fun hL v

private theorem plane_finrank : Module.finrank ℝ E = 1 + 1 := by simp

/-- Use the regular-sublevel atlas on the actual enlarged surface. -/
noncomputable abbrev Data.enlargedSublevelChartedSpace (d : Data M) {δ : ℝ} (hδ : 0 < δ) :
    ChartedSpace H {z | d.signedDefiningFunction z ≤ δ} :=
  scalarRegularSublevelChartedSpace (d.smooth_signedDefiningFunction.of_le (by simp))
    (d.isRegularValue_signedDefiningFunction hδ) plane_finrank

/-- The actual enlarged sublevel is smooth, with the strict sublevel
as its manifold interior. Its inclusion has invertible differential
even on the outer edge. -/
theorem Data.enlargedSublevel_geometry (d : Data M) {δ : ℝ} (hδ : 0 < δ) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    IsManifold HS ∞ S ∧
      ContMDiff HS I ∞ (Subtype.val : S → d.Space) ∧
      (∀ x : S, (mfderiv HS I (Subtype.val : S → d.Space) x).IsInvertible) ∧
      (HS).interior S = {x : S | d.signedDefiningFunction x < δ} ∧
      (HS).boundary S = {x : S | d.signedDefiningFunction x = δ} := by
  let := d.enlargedSublevelChartedSpace hδ
  have hreg := d.isRegularValue_signedDefiningFunction hδ
  have hs := d.smooth_signedDefiningFunction
  have hn : (1 : ℕ∞ω) ≤ ∞ := by simp
  exact ⟨isManifold_scalarRegularSublevel hreg plane_finrank hn hs,
    contMDiff_subtypeVal_scalarRegularSublevel hreg plane_finrank hn hs,
    fun x => isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
      (hs.of_le hn) hreg plane_finrank x,
    interior_scalarRegularSublevel hreg plane_finrank hn hs,
    boundary_scalarRegularSublevel hreg plane_finrank hn hs⟩

/-- The strict ambient sublevel lifts smoothly into the bordered sublevel. -/
theorem Data.enlargedSublevel_openLift (d : Data M) {δ : ℝ} (hδ : 0 < δ)
    (W : Opens d.Space) (hW : (W : Set d.Space) ⊆ {z | d.signedDefiningFunction z < δ}) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    ∃ j : W → S, ContMDiff I HS ∞ j ∧ (∀ x, j x ∈ (HS).interior S) ∧
      ∀ x, (j x).val = x.val := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  let j (x : W) : S := ⟨x.val,le_of_lt (show d.signedDefiningFunction x.val < δ from hW x.property)⟩
  obtain ⟨hMan,hIncl,hDer,hInt,_⟩ := d.enlargedSublevel_geometry hδ
  let : IsManifold HS ∞ S := hMan
  have hjInt (x : W) : j x ∈ (HS).interior S := by
    rw [hInt]
    exact hW x.property
  have hjC : Continuous j := continuous_subtype_val.subtype_mk _
  refine ⟨j,?_,hjInt,fun _ => rfl⟩
  intro x
  let v : S → d.Space := Subtype.val
  have hLocal : IsLocalDiffeomorphAt HS I ∞ v (j x) :=
    isLocalDiffeomorphAt_of_injective_mfderiv hIncl.contMDiffOn isOpen_univ (mem_univ _)
      (hjInt x) (by simp) (hDer (j x)).injective rfl
  let g := hLocal.localInverse
  have hgs : ContMDiffAt I HS ∞ g x.val := hLocal.contMDiffAt_localInverse
  have hval : ContMDiff I I ∞ (Subtype.val : W → d.Space) := contMDiff_subtype_val
  refine ((hgs.comp x hval.contMDiffAt).congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hNear : j ⁻¹' g.target ∈ 𝓝 x :=
    (g.open_target.preimage hjC).mem_nhds hLocal.localInverse_mem_target
  filter_upwards [hNear] with y hy
  exact (hLocal.localInverse_left_inv hy).symm

/-- The exterior collar level contains an actual boundary point. -/
theorem Data.enlargedSublevel_exists_boundary (d : Data M) [Nonempty (Boundary M)]
    {δ : ℝ} (hδ : 0 < δ) (hδa : δ < d.a) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    ∃ x : S, (HS).IsBoundaryPoint x := by
  let := d.enlargedSublevelChartedSpace hδ
  obtain ⟨b⟩ : Nonempty (Boundary M) := inferInstance
  let q : Cylinder M d.a := ⟨(b,-δ),mem_univ _,neg_lt_neg hδa,
    (neg_lt_zero.mpr hδ).trans d.width_pos⟩
  have hq : d.signedDefiningFunction (d.cylMap q) = δ := by
    rw [d.signedDefiningFunction_cylinder]
    exact neg_neg δ
  refine ⟨⟨d.cylMap q,hq.le⟩,?_⟩
  change _ ∈ (HS).boundary _
  rw [(d.enlargedSublevel_geometry hδ).2.2.2.2]
  exact hq

/-- A developing immersion defined on an open conformal neighborhood
restricts to the full enlarged sublevel, including its smooth edge. -/
theorem Data.enlargedSublevel_restrict_immersion (d : Data M) {δ : ℝ} (hδ : 0 < δ)
    (U : Opens d.Space) (hU : {z | d.signedDefiningFunction z ≤ δ} ⊆ (U : Set d.Space))
    (κ : U → E) (hκ : ContMDiff I I ∞ κ) (hκImm : ∀ x, Injective (mfderiv I I κ x)) :
    let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
    letI := d.enlargedSublevelChartedSpace hδ
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    ContMDiff HS I ∞ j ∧ ContMDiff HS I ∞ (κ ∘ j) ∧
      ∀ x : S, Injective (mfderiv HS I (κ ∘ j) x) := by
  let S : Set d.Space := {z | d.signedDefiningFunction z ≤ δ}
  let := d.enlargedSublevelChartedSpace hδ
  dsimp only
  let j (x : S) : U := ⟨x.val,hU x.property⟩
  obtain ⟨hMan,hIncl,hD,_,_⟩ := d.enlargedSublevel_geometry hδ
  let : IsManifold HS ∞ S := hMan
  have hj : ContMDiff HS I ∞ j := (ContMDiff.subtypeVal_comp_iff U j).mp hIncl
  refine ⟨hj,hκ.comp hj,fun x => ?_⟩
  rw [mfderiv_comp x (hκ.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))]
  apply (hκImm (j x)).comp
  have hval : ContMDiff I I ∞ (Subtype.val : U → d.Space) := contMDiff_subtype_val
  have hd : mfderiv HS I (Subtype.val : S → d.Space) x =
      (mfderiv I I (Subtype.val : U → d.Space) (j x)).comp (mfderiv HS I j x) :=
    mfderiv_comp x (hval.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  intro v w hvw
  apply (hD x).injective
  rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  exact congrArg (mfderiv I I (Subtype.val : U → d.Space) (j x)) hvw

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_geometry
#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_openLift
#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_exists_boundary
#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_restrict_immersion
