import SurfaceDoubleCylinder

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
variable (d : Data M)

def sheet (sw : Bool) : M → Space d := if sw then back d else front d

def intSheet (sw : Bool) (x : Interior M) := sheet d sw x.val

theorem intSheet_openEmbedding (sw : Bool) : IsOpenEmbedding (intSheet d sw) := by
  cases sw
  · exact frontInterior_openEmbedding d
  · exact backInterior_openEmbedding d

def reflectTime {a : ℝ} (q : Cylinder M a) : Cylinder M a :=
  ⟨(q.val.1, -q.val.2), mem_univ _, neg_lt_neg q.property.2.2,
    by simpa only [neg_neg] using neg_lt_neg q.property.2.1⟩

omit [IsManifold HS ∞ M] in
theorem reflectTime_involutive {a : ℝ} : Involutive (reflectTime (M := M) (a := a)) := by
  intro q
  apply Subtype.ext
  exact Prod.ext rfl (neg_neg _)

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem smooth_reflectTime {a : ℝ} : ContMDiff CP CP ∞ (reflectTime (M := M) (a := a)) := by
  apply (ContMDiff.subtypeVal_comp_iff (Cylinder M a) _).mp
  exact (contMDiff_fst.comp contMDiff_subtype_val).prodMk
    (contMDiff_snd.comp contMDiff_subtype_val).neg

def flipIf {a : ℝ} (sw : Bool) (q : Cylinder M a) : Cylinder M a :=
  if sw then reflectTime q else q

omit [IsManifold (𝓡∂ 2) ∞ M] in
theorem smooth_flipIf {a : ℝ} (sw : Bool) : ContMDiff CP CP ∞ (flipIf (M := M) (a := a) sw) := by
  cases sw
  · exact contMDiff_id
  · exact smooth_reflectTime

omit [IsManifold HS ∞ M] in
@[simp] theorem flipIf_flipIf {a : ℝ} (sw : Bool) (q : Cylinder M a) :
    flipIf sw (flipIf sw q) = q := by
  cases sw
  · rfl
  · exact reflectTime_involutive q

theorem cylinder_eq_sheet {q : Cylinder M d.a} {x : M} (sw : Bool)
    (hq : d.cylMap q = d.inclusion x) :
    cylinder d (flipIf sw q) = sheet d sw x := by
  have ht : q.val.2 = d.f x := congrArg time hq
  have hz : d.e (q.val.1, normalRay q.val.2) = x := congrArg (fun z : d.Space ↦ z.val.1) hq
  have hnon : 0 ≤ q.val.2 := by rw [ht]; exact d.nonneg x
  apply Subtype.ext
  apply Prod.ext
  · cases sw
    · change d.e (q.val.1, normalRay |q.val.2|) = x
      rw [abs_of_nonneg hnon, hz]
    · change d.e (q.val.1, normalRay |-q.val.2|) = x
      rw [abs_neg, abs_of_nonneg hnon, hz]
  · cases sw
    · exact ht
    · exact congrArg Neg.neg ht

theorem oldCylinder_time_positive {q : Cylinder M d.a} {x : Interior M} (sw : Bool)
    (hq : cylinder d q = intSheet d sw x) :
    0 < (flipIf sw q).val.2 := by
  have ht := congrArg (signedTime d) hq
  have hx := (d.pos_iff x.val).2 x.property
  cases sw
  · change q.val.2 = d.f x.val at ht
    change 0 < q.val.2
    rwa [ht]
  · change q.val.2 = -d.f x.val at ht
    change 0 < -q.val.2
    rwa [ht, neg_neg]

theorem sheet_to_cylinder {x : M} (hx : d.f x < d.a) (sw : Bool) :
    ∃ T : M → Cylinder M d.a,
      ContMDiffAt HS CP ∞ T x ∧ cylinder d ∘ T =ᶠ[𝓝 x] sheet d sw := by
  obtain ⟨T, hT, heq⟩ := d.interior_to_cylinder x hx
  refine ⟨flipIf sw ∘ T, (smooth_flipIf sw).contMDiffAt.comp x hT, ?_⟩
  filter_upwards [heq] with y hy
  exact cylinder_eq_sheet d sw hy

theorem cylinder_to_sheet {q : Cylinder M d.a} (sw : Bool) (hq : 0 < (flipIf sw q).val.2) :
    ∃ T : Cylinder M d.a → Interior M,
      ContMDiffAt CP HS ∞ T q ∧ intSheet d sw ∘ T =ᶠ[𝓝 q] cylinder d := by
  obtain ⟨T, hT, heq⟩ := d.cylinder_to_interior (flipIf sw q) hq
  refine ⟨T ∘ flipIf sw, hT.comp q (smooth_flipIf sw).contMDiffAt, ?_⟩
  filter_upwards [(smooth_flipIf sw).continuous.continuousAt.eventually heq] with y hy
  have hy' : d.cylMap (flipIf sw y) = d.inclusion (T (flipIf sw y)) := hy.symm
  have h := cylinder_eq_sheet d sw hy'
  rw [flipIf_flipIf] at h
  exact h.symm

end PLaplaceGenus.SurfaceDouble
