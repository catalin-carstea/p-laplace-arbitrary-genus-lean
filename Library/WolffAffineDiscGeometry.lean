import WolffAffineRemainderCover
import WolffAffineBallWkp
import PlanarH3Multiplication
import WolffH3VectorEndpoint

noncomputable section
open Filter Set MeasureTheory TopologicalSpace Metric TauCeti
open scoped ENNReal Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- A physical boundary patch cut out by a coordinate half-space. -/
def physicalHalfBall (k : Fin 2) (c : E) (r : ℝ) : Opens E :=
  ⟨ball c r ∩ {x | 0 < x k}, isOpen_ball.inter
    (isOpen_lt continuous_const ((continuous_apply k).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ))))⟩

/-- Affine rescaling of the planar half-disc uses the same map on the
round and flat parts of the boundary. -/
theorem affineDilation_image_halfBall (k : Fin 2) (c : E) (hc : c k = 0)
    (h : ℝ) (hh : 0 < h) (r : ℝ) :
    affineDilation c h '' (coordinateHalfBall k r : Set E) =
      (physicalHalfBall k c (h * r) : Set E) := by
  rw [coe_coordinateHalfBall]
  have hcoord (x : E) : affineDilation c h x k = h * x k := by
    change c k + h * x k = _
    simp [hc]
  change affineDilation c h '' (ball 0 r ∩ {x | 0 < x k}) =
    ball c (h * r) ∩ {x | 0 < x k}
  apply Set.Subset.antisymm
  · rintro _ ⟨x, ⟨hx, hxk⟩, rfl⟩
    constructor
    · rw [← affineDilation_image_ball_zero c h hh r]
      exact mem_image_of_mem _ hx
    · change 0 < affineDilation c h x k
      rw [hcoord]
      exact mul_pos hh hxk
  · rintro y ⟨hy, hyk⟩
    rw [← affineDilation_image_ball_zero c h hh r] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change 0 < affineDilation c h x k at hyk
    rw [hcoord] at hyk
    exact ⟨x, ⟨hx, pos_of_mul_pos_right hyk hh.le⟩, rfl⟩

/-- The two rescaled shapes in one flattened chart. -/
def discHalfDiscModel (k : Fin 2) (r : ℝ) (boundary : Bool) : Opens E :=
  if boundary then coordinateHalfBall k r else ⟨ball 0 r, isOpen_ball⟩

/-- The physical image of either shape centered on its physical chart. -/
def discHalfDiscPatch (k : Fin 2) (r h : ℝ) (q : E) (boundary : Bool) : Opens E :=
  if boundary then physicalHalfBall k q (h * r) else ⟨ball q (h * r), isOpen_ball⟩

open Classical in
/-- Finite full/half-disc covers supply the exact affine cover data. It
suffices to bound the overlap of their ambient full balls. -/
theorem exists_affineRemainderCover_of_discHalfDisc
    {Ω : Opens E} {ι : Type*} [Fintype ι] (k : Fin 2) (r h : ℝ) (hh : 0 < h)
    (q : ι → E) (boundary : ι → Bool)
    (hface : ∀ i, boundary i = true → q i k = 0)
    (hsub : ∀ i, discHalfDiscPatch k r h (q i) (boundary i) ≤ Ω)
    (hcovers : ∀ x ∈ Ω, ∃ i, x ∈ discHalfDiscPatch k r h (q i) (boundary i))
    (N : ℕ) (hN : ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      (Finset.univ.filter (fun i => x ∈ ball (q i) (h * r))).card ≤ N) :
    ∃ Q : WolffAffineRemainderCover Ω h ι,
      Q.phys = (fun i => discHalfDiscPatch k r h (q i) (boundary i)) ∧
      Q.rescaled = discHalfDiscModel k r ∘ boundary ∧ Q.center = q ∧ Q.overlap = N := by
  let U (i : ι) := discHalfDiscPatch k r h (q i) (boundary i)
  have hcover : (⨆ i, U i) = Ω := by
    apply le_antisymm (iSup_le hsub)
    intro x hx
    change x ∈ (↑(⨆ i, U i) : Set E)
    rw [Opens.coe_iSup]
    exact mem_iUnion.mpr (hcovers x hx)
  have hImage (i : ι) :
      affineDilation (q i) h '' (discHalfDiscModel k r (boundary i) : Set E) = U i := by
    cases hi : boundary i
    · simpa [discHalfDiscModel, U, discHalfDiscPatch, hi] using affineDilation_image_ball_zero (q i) h hh r
    · simpa [discHalfDiscModel, U, discHalfDiscPatch, hi] using
        affineDilation_image_halfBall k (q i) (hface i hi) h hh r
  have hpatch (i : ι) : (U i : Set E) ⊆ ball (q i) (h * r) := by
    cases hi : boundary i
    · simp [U, discHalfDiscPatch, hi]
    · simpa only [U, discHalfDiscPatch, hi, ite_true, physicalHalfBall, Opens.coe_mk] using
        (inter_subset_left : ball (q i) (h * r) ∩ {x : E | 0 < x k} ⊆ ball (q i) (h * r))
  have hMultip : ∀ᵐ x ∂(volume : Measure E).restrict Ω,
      (Finset.univ.filter (fun i => x ∈ U i)).card ≤ N := by
    filter_upwards [hN] with x hx
    exact (Finset.card_le_card (by
      intro i hi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hpatch i (Finset.mem_filter.1 hi).2⟩)).trans hx
  exact ⟨⟨U, discHalfDiscModel k r ∘ boundary, q, hcover, hImage, N, hMultip⟩, rfl, rfl, rfl, rfl⟩

theorem discHalfDiscModel_compact (k : Fin 2) (r : ℝ) (boundary : Bool) :
    IsCompact (closure (discHalfDiscModel k r boundary : Set E)) := by
  have hb : Bornology.IsBounded (ball (0 : E) r) := isBounded_ball
  apply Bornology.IsBounded.isCompact_closure
  cases boundary
  · simpa only [discHalfDiscModel, Bool.false_eq_true, ite_false, Opens.coe_mk] using hb
  · simpa only [discHalfDiscModel, ite_true, coe_coordinateHalfBall] using hb.subset
      (inter_subset_left : ball (0 : E) r ∩ {x : E | 0 < x k} ⊆ ball 0 r)

theorem discHalfDiscModel_hasH3Mul (k : Fin 2) {r : ℝ} (hr : 0 < r) (boundary : Bool) :
    HasH3Mul (discHalfDiscModel k r boundary) := by
  cases boundary
  · exact exists_ball_H3_mul (0 : E) hr
  · exact exists_flatHalfBall_H3_mul k (r := r)

theorem discHalfDiscModel_vector_estimate (k : Fin 2) {r : ℝ} (hr : 0 < r)
    (p A : ℝ) (hA : 0 ≤ A) (boundary : Bool) :
    H3RadialVectorEstimate (discHalfDiscModel k r boundary) (EuclideanSpace.basisFun (Fin 2) ℝ) p A := by
  cases boundary
  · exact h3_radial_vector_estimate_ball (0 : E) hr _ p A hA
  · exact h3_radial_vector_estimate_halfBall k r _ p A hA

#print axioms affineDilation_image_halfBall
#print axioms exists_affineRemainderCover_of_discHalfDisc
end PLaplaceGenus.Wolff
