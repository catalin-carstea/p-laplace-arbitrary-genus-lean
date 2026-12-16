import SurfaceSmoothExtension

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Two sheets over the original surface, with equality precisely at the
zero defining level. The subtype topology is Hausdorff. -/
def Space (d : Data M) := {p : M × ℝ // |p.2| = d.f p.1}

instance (d : Data M) : TopologicalSpace (Space d) :=
  inferInstanceAs (TopologicalSpace {p : M × ℝ // |p.2| = d.f p.1})

instance [T2Space M] (d : Data M) : T2Space (Space d) :=
  inferInstanceAs (T2Space {p : M × ℝ // |p.2| = d.f p.1})

variable (d : Data M)

def signedTime (q : Space d) : ℝ := q.val.2

theorem continuous_signedTime : Continuous (signedTime d) :=
  continuous_snd.comp continuous_subtype_val

def front (x : M) : Space d := ⟨(x, d.f x), abs_of_nonneg (d.nonneg x)⟩

def back (x : M) : Space d := ⟨(x, -d.f x), by rw [abs_neg, abs_of_nonneg (d.nonneg x)]⟩

theorem continuous_front : Continuous (front d) :=
  (continuous_id.prodMk d.smooth.continuous).subtype_mk _

theorem continuous_back : Continuous (back d) :=
  (continuous_id.prodMk d.smooth.continuous.neg).subtype_mk _

theorem isEmbedding_front : IsEmbedding (front d) := by
  apply (IsEmbedding.subtypeVal (p := fun p : M × ℝ ↦ |p.2| = d.f p.1)).of_comp_iff.mp
  exact IsEmbedding.of_comp (continuous_id.prodMk d.smooth.continuous) continuous_fst IsEmbedding.id

theorem isEmbedding_back : IsEmbedding (back d) := by
  apply (IsEmbedding.subtypeVal (p := fun p : M × ℝ ↦ |p.2| = d.f p.1)).of_comp_iff.mp
  exact IsEmbedding.of_comp (continuous_id.prodMk d.smooth.continuous.neg) continuous_fst IsEmbedding.id

theorem front_range : range (front d) = {q | 0 ≤ signedTime d q} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact d.nonneg x
  · intro hq
    have h := q.property
    rw [abs_of_nonneg hq] at h
    exact ⟨q.val.1, Subtype.ext (Prod.ext rfl h.symm)⟩

theorem back_range : range (back d) = {q | signedTime d q ≤ 0} := by
  ext q
  constructor
  · rintro ⟨x, rfl⟩
    exact neg_nonpos.mpr (d.nonneg x)
  · intro hq
    have h := q.property
    rw [abs_of_nonpos hq] at h
    refine ⟨q.val.1, Subtype.ext (Prod.ext rfl ?_)⟩
    change -d.f q.val.1 = q.val.2
    linarith

theorem range_union : range (front d) ∪ range (back d) = univ := by
  rw [front_range, back_range]
  exact eq_univ_of_forall fun q ↦ le_total 0 (signedTime d q)

instance [CompactSpace M] : CompactSpace (Space d) := by
  constructor
  rw [← range_union d]
  exact (isCompact_range (continuous_front d)).union (isCompact_range (continuous_back d))

theorem defining_eq_zero (b : Boundary M) : d.f b = 0 := by
  have hb : (b : M) ∉ (𝓡∂ 2).interior M := by
    rw [← mem_compl_iff, ModelWithCorners.compl_interior]
    exact b.property
  exact le_antisymm (le_of_not_gt (fun hp ↦ hb ((d.pos_iff _).1 hp))) (d.nonneg b)

theorem front_eq_back_boundary (b : Boundary M) : front d b = back d b := by
  apply Subtype.ext
  change ((b : M), d.f b) = ((b : M), -d.f b)
  rw [defining_eq_zero d b, neg_zero]

instance [ConnectedSpace M] [Nonempty (Boundary M)] : ConnectedSpace (Space d) := by
  have hf := isConnected_range (continuous_front d)
  have hb := isConnected_range (continuous_back d)
  obtain ⟨b⟩ := ‹Nonempty (Boundary M)›
  have hmeet : (range (front d) ∩ range (back d)).Nonempty :=
    ⟨front d b, mem_range_self b.val, front_eq_back_boundary d b ▸ mem_range_self b.val⟩
  have h := hf.union hmeet hb
  rw [range_union d] at h
  exact connectedSpace_iff_univ.mpr h

def frontInterior (x : Interior M) : Space d := front d x
def backInterior (x : Interior M) : Space d := back d x

theorem frontInterior_range : range (frontInterior d) = {q | 0 < signedTime d q} := by
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    exact (d.pos_iff _).2 y.property
  · intro hq
    change 0 < signedTime d q at hq
    obtain ⟨x, hx⟩ := (show q ∈ range (front d) by rw [front_range]; exact hq.le)
    rw [← hx] at hq
    have hx' : 0 < d.f x := hq
    exact ⟨⟨x, (d.pos_iff _).1 hx'⟩, hx⟩

theorem backInterior_range : range (backInterior d) = {q | signedTime d q < 0} := by
  ext q
  constructor
  · rintro ⟨y, rfl⟩
    exact neg_lt_zero.mpr ((d.pos_iff _).2 y.property)
  · intro hq
    change signedTime d q < 0 at hq
    obtain ⟨x, hx⟩ := (show q ∈ range (back d) by rw [back_range]; exact hq.le)
    rw [← hx] at hq
    have hx' : -(d.f x) < 0 := hq
    exact ⟨⟨x, (d.pos_iff _).1 (neg_lt_zero.mp hx')⟩, hx⟩

theorem frontInterior_openEmbedding : IsOpenEmbedding (frontInterior d) :=
  ⟨(isEmbedding_front d).comp IsEmbedding.subtypeVal,
    by rw [frontInterior_range]; exact isOpen_lt continuous_const (continuous_signedTime d)⟩

theorem backInterior_openEmbedding : IsOpenEmbedding (backInterior d) :=
  ⟨(isEmbedding_back d).comp IsEmbedding.subtypeVal,
    by rw [backInterior_range]; exact isOpen_lt (continuous_signedTime d) continuous_const⟩

end PLaplaceGenus.SurfaceDouble
