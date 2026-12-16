import SurfaceDoubleSmooth
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
variable (d : Data M)

/-- The signed extension occupies the front and an open collar past its seam
in the actual double. The negative coordinates have boundary footpoint and
signed time. -/
def ambientMap (z : d.Space) : Space d := by
  classical
  exact if h : z.val.2 = d.f z.val.1 then front d z.val.1
    else by
      have hn : z.val.1 ∈ (𝓡∂ 2).boundary M ∧ -d.a < z.val.2 ∧ z.val.2 < 0 :=
        z.property.resolve_left h
      exact cylinder d ⟨(⟨z.val.1, hn.1⟩, z.val.2), mem_univ _,
        hn.2.1, hn.2.2.trans d.width_pos⟩

@[simp]
theorem ambientMap_inclusion (x : M) : ambientMap d (d.inclusion x) = front d x := by
  unfold ambientMap
  rw [dite_eq_left (show (d.inclusion x).val.2 = d.f (d.inclusion x).val.1 from rfl)]
  rfl

theorem ambientMap_time (z : d.Space) : signedTime d (ambientMap d z) = time z := by
  unfold ambientMap
  split
  · exact ‹z.val.2 = d.f z.val.1›.symm
  · rfl

@[simp]
theorem ambientMap_cylMap (q : Cylinder M d.a) :
    ambientMap d (d.cylMap q) = cylinder d q := by
  by_cases ht : 0 ≤ q.val.2
  · have heq : abs q.val.2 = q.val.2 := abs_of_nonneg ht
    have hfront : d.cylMap q = d.inclusion (cylinder d q).val.1 := by
      apply Subtype.ext
      apply Prod.ext
      · change d.e (q.val.1, normalRay q.val.2) = d.e (q.val.1, normalRay |q.val.2|)
        rw [heq]
      · exact heq.symm.trans (cylinder d q).property
    rw [hfront, ambientMap_inclusion]
    apply Subtype.ext
    exact Prod.ext rfl ((cylinder d q).property.symm.trans heq)
  · have hn : q.val.2 < 0 := lt_of_not_ge ht
    have hzero : normalRay q.val.2 = 0 :=
      eq_zero_iff.mpr (by rw [normalRay_coe_apply, max_eq_right hn.le])
    have hfirst : (d.cylMap q).val.1 = (q.val.1 : M) := by
      change d.e (q.val.1, normalRay q.val.2) = (q.val.1 : M)
      rw [hzero, d.zero]
    have hne : (d.cylMap q).val.2 ≠ d.f (d.cylMap q).val.1 :=
      (hn.trans_le (d.nonneg _)).ne
    unfold ambientMap
    rw [dite_eq_right hne]
    apply congrArg (cylinder d)
    apply Subtype.ext
    exact Prod.ext (Subtype.ext hfirst) rfl

theorem ambientMap_isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (ambientMap d) := by
  apply (TauCeti.isLocalDiffeomorph_iff_chartedSpaceOfIsOpenEmbedding d.pieceOpen d.pieceCover
    d.pieceDeck).2
  intro i
  cases i
  · have he : ambientMap d ∘ d.pieceMap false = pieceMap d (some false) := by
      funext x
      change ambientMap d (d.inclusion (interiorDiffeomorph.symm x)) =
        front d (interiorDiffeomorph.symm x)
      exact ambientMap_inclusion d _
    rw [he]
    exact TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (pieceOpen d)
      (pieceCover d) (pieceDeck d) _
  · have he : ambientMap d ∘ d.pieceMap true = pieceMap d none := by
      funext x
      exact ambientMap_cylMap d _
    rw [he]
    exact TauCeti.isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (pieceOpen d)
      (pieceCover d) (pieceDeck d) _

theorem ambientMap_injective : Injective (ambientMap d) := by
  intro z w he
  have ht := congrArg (signedTime d) he
  rw [ambientMap_time, ambientMap_time] at ht
  by_cases hn : 0 ≤ time z
  · have hz : z ∈ range d.inclusion := by
      rw [d.inclusion_sublevel]
      exact neg_nonpos.mpr hn
    have hw : w ∈ range d.inclusion := by
      rw [d.inclusion_sublevel]
      exact neg_nonpos.mpr (ht ▸ hn)
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨y, rfl⟩ := hw
    rw [ambientMap_inclusion, ambientMap_inclusion] at he
    rw [(isEmbedding_front d).injective he]
  · have hz : z ∈ range d.cylMap := by
      rw [d.cyl_range]
      exact (lt_of_not_ge hn).trans d.width_pos
    have hw : w ∈ range d.cylMap := by
      rw [d.cyl_range]
      change time w < d.a
      rw [← ht]
      exact (lt_of_not_ge hn).trans d.width_pos
    obtain ⟨p, rfl⟩ := hz
    obtain ⟨q, rfl⟩ := hw
    rw [ambientMap_cylMap, ambientMap_cylMap] at he
    rw [(isEmbedding_cylinder d).injective he]

theorem range_ambientMap : range (ambientMap d) = {z | -d.a < signedTime d z} := by
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    change -d.a < signedTime d (ambientMap d p)
    rw [ambientMap_time]
    rcases p.property with hp | hp
    · change -d.a < p.val.2
      rw [hp]
      exact (neg_neg_of_pos d.width_pos).trans_le (d.nonneg p.val.1)
    · exact hp.2.1
  · intro hz
    by_cases h : 0 ≤ signedTime d z
    · obtain ⟨x, rfl⟩ := (show z ∈ range (front d) by rw [front_range]; exact h)
      exact ⟨d.inclusion x, ambientMap_inclusion d x⟩
    · obtain ⟨q, rfl⟩ := (show z ∈ range (cylinder d) by
        rw [cylinder_range]
        exact abs_lt.mpr ⟨hz, (lt_of_not_ge h).trans d.width_pos⟩)
      exact ⟨d.cylMap q, ambientMap_cylMap d q⟩

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.ambientMap_isLocalDiffeomorph
#print axioms PLaplaceGenus.SurfaceDouble.ambientMap_injective
