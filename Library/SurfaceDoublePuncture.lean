import SurfaceDoubleTangent
import SurfacePunctureConnected

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] [T2Space M]
variable (d : Data M)

def backPoint (b : Boundary M) : Space d :=
  cylinder d ⟨(b, -(d.a / 2)), mem_univ _, by linarith [d.width_pos], by linarith [d.width_pos]⟩

omit [T2Space M] in
theorem backPoint_time (b : Boundary M) : signedTime d (backPoint d b) = -(d.a / 2) := rfl

omit [T2Space M] in
theorem backPoint_mem_backInterior (b : Boundary M) : backPoint d b ∈ range (backInterior d) := by
  rw [backInterior_range]
  change signedTime d (backPoint d b) < 0
  rw [backPoint_time]
  linarith [d.width_pos]

def Punctured (b : Boundary M) : Opens (Space d) := ⟨{backPoint d b}ᶜ, isOpen_compl_singleton⟩

instance [ConnectedSpace M] [Nonempty (Boundary M)] (b : Boundary M) :
    ConnectedSpace (Punctured d b) := isConnected_iff_connectedSpace.mp (isConnected_puncture (backPoint d b))

def retainedFront (b : Boundary M) (x : M) : Punctured d b := by
  refine ⟨front d x, ?_⟩
  intro hx
  have hsign := congrArg (signedTime d) (mem_singleton_iff.mp hx)
  change d.f x = signedTime d (backPoint d b) at hsign
  rw [backPoint_time] at hsign
  linarith [d.nonneg x, d.width_pos]

theorem retainedFront_embedding (b : Boundary M) : IsEmbedding (retainedFront d b) :=
  (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp (isEmbedding_front d)

theorem retainedFront_smooth (b : Boundary M) : ContMDiff HS (𝓡 2) ∞ (retainedFront d b) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp (smooth_sheet d false)

theorem retainedFront_mfderiv_injective (b : Boundary M) (x : M) :
    Injective (mfderiv HS (𝓡 2) (retainedFront d b) x) := by
  have hval : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : Punctured d b → Space d) := contMDiff_subtype_val
  have hcomp := mfderiv_comp (I := HS) (I' := (𝓡 2)) (I'' := (𝓡 2)) x
    (hval.mdifferentiableAt (by simp)) ((retainedFront_smooth d b).mdifferentiableAt (by simp))
  have heq : Subtype.val ∘ retainedFront d b = sheet d false := rfl
  rw [heq] at hcomp
  exact Injective.of_comp (show Injective _ from hcomp ▸ sheet_mfderiv_injective d false x)

theorem retainedFront_range (b : Boundary M) :
    range (retainedFront d b) = {z | 0 ≤ signedTime d z.val} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact d.nonneg x
  · intro hz
    obtain ⟨x, hx⟩ := (show z.val ∈ range (front d) by rw [front_range]; exact hz)
    exact ⟨x, Subtype.ext hx⟩

def narrowCylinderLift (q : Cylinder M (d.a / 4)) : Cylinder M d.a :=
  ⟨q.val, mem_univ _, by linarith [q.property.2.1, d.width_pos],
    by linarith [q.property.2.2, d.width_pos]⟩

omit [T2Space M] in
theorem narrowCylinderLift_openEmbedding : IsOpenEmbedding (narrowCylinderLift d) := by
  apply (IsOpenEmbedding.of_comp_iff _ (Cylinder M d.a).isOpen.isOpenEmbedding_subtypeVal).mp
  exact (Cylinder M (d.a / 4)).isOpen.isOpenEmbedding_subtypeVal

omit [T2Space M] in
theorem narrowCylinderLift_smooth : ContMDiff CP CP ∞ (narrowCylinderLift d) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_subtype_val

def retainedCylinder (b : Boundary M) (q : Cylinder M (d.a / 4)) : Punctured d b := by
  refine ⟨cylinder d (narrowCylinderLift d q), ?_⟩
  intro he
  have htime := congrArg (signedTime d) (mem_singleton_iff.mp he)
  change q.val.2 = signedTime d (backPoint d b) at htime
  rw [backPoint_time] at htime
  linarith [q.property.2.1, d.width_pos]

theorem retainedCylinder_openEmbedding (b : Boundary M) : IsOpenEmbedding (retainedCylinder d b) := by
  apply (IsOpenEmbedding.of_comp_iff _ (Punctured d b).isOpen.isOpenEmbedding_subtypeVal).mp
  exact (cylinder_openEmbedding d).comp (narrowCylinderLift_openEmbedding d)

theorem retainedCylinder_smooth (b : Boundary M) : ContMDiff CP (𝓡 2) ∞ (retainedCylinder d b) :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp
    ((smooth_cylinder d).comp (narrowCylinderLift_smooth d))

theorem retainedCylinder_time (b : Boundary M) (q : Cylinder M (d.a / 4)) :
    signedTime d (retainedCylinder d b q).val = q.val.2 := rfl

theorem retainedCylinder_range (b : Boundary M) :
    range (retainedCylinder d b) = {z | |signedTime d z.val| < d.a / 4} := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    exact abs_lt.mpr q.property.2
  · intro hz
    have hz' : |signedTime d z.val| < d.a := lt_trans hz (div_lt_self d.width_pos (show (1 : ℝ) < 4 by norm_num))
    obtain ⟨q, hq⟩ := (show z.val ∈ range (cylinder d) by rw [cylinder_range]; exact hz')
    have hq' : |q.val.2| < d.a / 4 := by
      change |signedTime d (cylinder d q)| < d.a / 4
      rwa [hq]
    let q' : Cylinder M (d.a / 4) := ⟨q.val, mem_univ _, abs_lt.mp hq'⟩
    refine ⟨q', Subtype.ext ?_⟩
    exact hq

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.retainedFront_mfderiv_injective
#print axioms PLaplaceGenus.SurfaceDouble.retainedCylinder_range
