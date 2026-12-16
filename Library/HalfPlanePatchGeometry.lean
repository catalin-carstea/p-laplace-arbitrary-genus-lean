import FlatBoundaryParity
import Mathlib.Analysis.Convex.Topology

noncomputable section

set_option maxHeartbeats 1300000

open Function Set Metric
open scoped Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem flatHalfBall_interior_nonempty
    (k : Fin 2) {c : E} {R : ℝ} (hR : 0 < R) (hc : 0 ≤ c k) :
    (interior (flatPositive (flatCoordinateL k) (closedBall c R))).Nonempty := by
  let e := EuclideanSpace.single k (1 : ℝ)
  let x := c + (R / 2) • e
  have hx : x ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]
    change ‖c + (R / 2) • e - c‖ < R
    rw [add_sub_cancel_left, norm_smul]
    simpa only [e, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hR)] using
      half_lt_self hR
  have hk : 0 < flatCoordinateL k x := by
    change 0 < x k
    simpa [x, e] using add_pos_of_nonneg_of_pos hc (half_pos hR)
  refine ⟨x, mem_interior_iff_mem_nhds.2 ?_⟩
  exact Filter.mem_of_superset
    ((isOpen_ball.inter (isOpen_lt (continuous_const : Continuous (fun _ : E => (0 : ℝ)))
        (flatCoordinateL k).continuous)).mem_nhds ⟨hx, hk⟩)
    fun y hy => ⟨ball_subset_closedBall hy.1, show 0 ≤ flatCoordinateL k y from (show 0 < flatCoordinateL k y from hy.2).le⟩

private theorem interior_flatHalfSpace (k : Fin 2) :
    interior {x : E | 0 ≤ flatCoordinateL k x} = {x : E | 0 < x k} := by
  apply Subset.antisymm
  · intro x hx
    have hpos : 0 ≤ x k := interior_subset hx
    change 0 < x k
    by_contra! hn
    have hzero : x k = 0 := le_antisymm hn hpos
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    let e := EuclideanSpace.single k (1 : ℝ)
    let y := x - (δ / 2) • e
    have hy : y ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm]
      change ‖x - (δ / 2) • e - x‖ < δ
      rw [show x - (δ / 2) • e - x = -((δ / 2) • e) by abel, norm_neg, norm_smul]
      simpa only [e, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
        using half_lt_self hδ
    have hY : 0 ≤ y k := hball hy
    have he : y k = -(δ / 2) := by simp [y, e, hzero]
    linarith
  · intro x hx
    have he : x ∈ {y : E | 0 < flatCoordinateL k y} := hx
    exact interior_mono (fun y hy => (show 0 < flatCoordinateL k y from hy).le)
      ((isOpen_lt (continuous_const : Continuous (fun _ : E => (0 : ℝ)))
        (flatCoordinateL k).continuous).interior_eq.symm ▸ he)

/-- The relative closed half-ball is the closure of its ordinary interior. -/
theorem closure_strictHalfBall_eq_flatPositive_closedBall
    (k : Fin 2) {c : E} {R : ℝ} (hR : 0 < R) (hc : 0 ≤ c k) :
    closure (ball c R ∩ {x : E | 0 < x k}) =
      flatPositive (flatCoordinateL k) (closedBall c R) := by
  let S := flatPositive (flatCoordinateL k) (closedBall c R)
  have hS : IsClosed S := isClosed_closedBall.inter (isClosed_le continuous_const (flatCoordinateL k).continuous)
  have hf : Convex ℝ S :=
    (convex_closedBall _ _).inter (convex_halfSpace_ge (flatCoordinateL k).toLinearMap.isLinear 0)
  have hi : interior S = ball c R ∩ {x : E | 0 < x k} := by
    change interior (closedBall c R ∩ {x : E | 0 ≤ flatCoordinateL k x}) = _
    rw [interior_inter, interior_closedBall _ hR.ne', interior_flatHalfSpace k]

  rw [← hi, hf.closure_interior_eq_closure_of_nonempty_interior
    (flatHalfBall_interior_nonempty k hR hc), hS.closure_eq]

/-- Move a point normally to the boundary face. -/
def projectFlatFace (k : Fin 2) (x : E) : E :=
  x - x k • EuclideanSpace.single k 1

@[simp] theorem projectFlatFace_same (k : Fin 2) (x : E) :
    projectFlatFace k x k = 0 := by simp [projectFlatFace]

theorem dist_projectFlatFace (k : Fin 2) (x : E) :
    dist x (projectFlatFace k x) = |x k| := by
  rw [dist_eq_norm, projectFlatFace, sub_sub_cancel, norm_smul]
  simp [PiLp.norm_single, Real.norm_eq_abs]

/-- A pair near the inner half of a relative chart ball lies in a full
interior ball or in a smaller half-ball centered on the flat boundary.
Both larger patches needed by the estimates fit in the chart core. -/
theorem close_pair_halfPlane_patch_cases
    (k : Fin 2) {c x y : E} {R t ρ Λ : ℝ} (ht : 0 < t)
    (hρ : 3 * t ≤ ρ) (hroom : Λ + 2 * t ≤ R / 2)
    (hroomInterior : 2 * t ≤ R / 2)
    (hx : x ∈ flatPositive (flatCoordinateL k) (ball c (R / 2)))
    (hy : 0 ≤ y k) (hxy : dist x y ≤ t) :
    (ball x (2 * t) ⊆ flatPositive (flatCoordinateL k) (closedBall c R) ∧
      x ∈ closedBall x t ∧ y ∈ closedBall x t) ∨
    ∃ z : E, z k = 0 ∧
      flatPositive (flatCoordinateL k) (ball z Λ) ⊆ flatPositive (flatCoordinateL k) (closedBall c R) ∧
      x ∈ flatPositive (flatCoordinateL k) (closedBall z ρ) ∧
      y ∈ flatPositive (flatCoordinateL k) (closedBall z ρ) := by
  have hxc : dist x c < R / 2 := mem_ball.mp hx.1
  have hxk : 0 ≤ x k := hx.2
  by_cases hxH : 2 * t ≤ x k
  · refine Or.inl ⟨?_, mem_closedBall_self ht.le, mem_closedBall.mpr (dist_comm x y ▸ hxy)⟩
    intro z hz
    have hzx : dist z x < 2 * t := mem_ball.mp hz
    refine ⟨mem_closedBall.mpr ((dist_triangle z x c).trans (by linarith)), ?_⟩
    change 0 ≤ z k
    have hcoord : |z k - x k| ≤ dist z x := by
      rw [dist_eq_norm]
      exact PiLp.norm_apply_le (p := 2) (z - x) k
    linarith [(abs_le.mp hcoord).1]
  · let z := projectFlatFace k x
    have hxz : dist x z ≤ 2 * t := by
      rw [dist_projectFlatFace, abs_of_nonneg hxk]
      exact (lt_of_not_ge hxH).le
    refine Or.inr ⟨z, projectFlatFace_same k x, ?_, ?_, ?_⟩
    · intro v hv
      have hvz : dist v z < Λ := mem_ball.mp hv.1
      have hzx : dist z x ≤ 2 * t := dist_comm x z ▸ hxz
      exact ⟨mem_closedBall.mpr ((dist_triangle v z c).trans
        (by linarith [dist_triangle z x c])), hv.2⟩
    · exact ⟨mem_closedBall.mpr (hxz.trans (by linarith)), hx.2⟩
    · have hyx : dist y x ≤ t := dist_comm x y ▸ hxy
      exact ⟨mem_closedBall.mpr ((dist_triangle y x z).trans (by linarith)), hy⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.closure_strictHalfBall_eq_flatPositive_closedBall
#print axioms PLaplaceGenus.close_pair_halfPlane_patch_cases
