import FlatFiniteOrderExtension
import HalfBallTrace
import SurfaceCoordinateClosure
import SurfaceBoundaryCoordinates

noncomputable section

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter Function
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane
local notation "X" => ℝ × ℝ

/-- Finite-order extension across the flat face in the Euclidean surface
coordinates. The extension agrees with the field on the entire positive
side of its neighborhood. -/
theorem exists_contDiffOn_flatChartExtension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (q : E) {R : ℝ} (hR : 0 < R) {n : ℕ} {f : E → F}
    (hf : ContDiffOn ℝ n f (closedBall q R ∩ {x | 0 ≤ (x - q) 0})) :
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ U ⊆ ball q R ∧ ∃ g : E → F, ContDiffOn ℝ n g U ∧
      EqOn g f (U ∩ {x | 0 ≤ (x - q) 0}) := by
  let e : E ≃L[ℝ] X := chartToNormalPlane.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)
  have he (x : E) : (e x).1 = x 0 := rfl
  let P (x : E) := e (x - q)
  let Q (y : X) := q + e.symm y
  have hPQ (y : X) : P (Q y) = y := by simp [P, Q]
  have hQP (x : E) : Q (P x) = x := by simp [P, Q]
  have hP₀ : P q = 0 := by simp [P]
  have hQ₀ : Q 0 = q := by simp [Q]
  have hP : ContDiff ℝ n P := e.contDiff.comp (contDiff_id.sub contDiff_const)
  have hQ : ContDiff ℝ n Q := contDiff_const.add e.symm.contDiff
  have hb : Q ⁻¹' ball q R ∈ 𝓝 (0 : X) := by
    apply (isOpen_ball.preimage hQ.continuous).mem_nhds
    change Q 0 ∈ ball q R
    rw [hQ₀]
    exact mem_ball_self hR
  obtain ⟨D, hD, hDQ⟩ := Metric.mem_nhds_iff.mp hb
  let R' := D / 2
  have hR' : 0 < R' := half_pos hD
  have hmap : MapsTo Q (Icc 0 R' ×ˢ Icc (-R') R')
      (closedBall q R ∩ {x | 0 ≤ (x - q) 0}) := by
    intro y hy
    have hy' : y ∈ ball (0 : X) D := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      have hl : -(D / 2) ≤ y.2 := hy.2.1
      exact ⟨abs_lt.mpr ⟨by linarith [hy.1.1], hy.1.2.trans_lt (half_lt_self hD)⟩,
        abs_lt.mpr ⟨by linarith, hy.2.2.trans_lt (half_lt_self hD)⟩⟩
    have hn : (Q y - q) 0 = y.1 := by
      rw [← he, ← show P (Q y) = e (Q y - q) from rfl, hPQ]
    exact ⟨ball_subset_closedBall (hDQ hy'), by simpa only [mem_ofPred_eq, hn] using hy.1.1⟩
  obtain ⟨r, hr, _, v, hv, hvEq⟩ := exists_contDiffOn_flatReflectionExtension hR'
    (hf.comp hQ.contDiffOn hmap)
  let S := Ioo (-r) r ×ˢ Ioo (-r) r
  let U := ball q R ∩ P ⁻¹' S
  have hU : IsOpen U := isOpen_ball.inter ((isOpen_Ioo.prod isOpen_Ioo).preimage hP.continuous)
  have hq : q ∈ U := by
    refine ⟨mem_ball_self hR, ?_⟩
    change P q ∈ S
    rw [hP₀]
    exact ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
  refine ⟨U, hU, hq, inter_subset_left, v ∘ P,
    hv.comp hP.contDiffOn (fun _ hx => hx.2), ?_⟩
  intro x hx
  have hx₁ : P x ∈ S := hx.1.2
  have hx₀ : 0 ≤ (P x).1 := by
    change 0 ≤ (e (x - q)).1
    rw [he]
    exact hx.2
  have hvx := hvEq (show P x ∈ Icc 0 r ×ˢ Icc (-r) r from
    ⟨⟨hx₀, hx₁.1.2.le⟩, ⟨hx₁.2.1.le, hx₁.2.2.le⟩⟩)
  change v (P x) = f (Q (P x)) at hvx
  rw [hQP] at hvx
  exact hvx

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A field smooth within the actual compact core has a finite-order
extension on an ambient neighborhood of each point of the inner physical face. -/
theorem exists_contDiffOn_extension_at_innerBoundary
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (x : M) (hx : x ∈ c.innerSource) (hxB : x ∈ (𝓡∂ 2).boundary M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {f : E → F} (hf : ContDiffOn ℝ n f c.coordinateClosure) :
    let q : E := (c.chart x).val
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∃ g : E → F, ContDiffOn ℝ n g U ∧
      EqOn g f (U ∩ c.coordinateClosure) := by
  intro q
  have hs := (c.mem_innerSource_iff.mp hx).1
  have hx₁ := (c.mem_innerSource_iff.mp hx).2
  have hq₀ : q 0 = 0 := by
    have hB : (𝓡∂ 2).IsBoundaryPoint x := hxB
    exact (surfaceBoundaryPoint_iff_chart_zero hc hs).mp hB
  have hq : q ∈ ball c.center.val c.radius :=
    ball_subset_ball (half_le_self c.radius_pos.le) hx₁
  obtain ⟨R, hR, hRball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hq)
  let B := closedBall c.center.val c.radius ∩ range (𝓡∂ 2)
  have hB : B = c.coordinateClosure := by
    have hBi : interior B = (c.domain : Set E) := by
      dsimp only [B]
      rw [interior_inter, interior_closedBall _ c.radius_pos.ne', interior_range_modelWithCornersEuclideanHalfSpace]
      rfl
    have hBc : Convex ℝ B := (convex_closedBall _ _).inter (𝓡∂ 2).convex_range
    have hBcl : IsClosed B := isClosed_closedBall.inter (𝓡∂ 2).isClosed_range
    rw [c.coordinateClosure_eq_closure_domain hc, ← hBi,
      hBc.closure_interior_eq_closure_of_nonempty_interior (hBi.symm ▸ c.domain_nonempty), hBcl.closure_eq]
  have hsub : closedBall q R ∩ {y | 0 ≤ (y - q) 0} ⊆ c.coordinateClosure := by
    intro y hy
    rw [← hB]
    have hpos : 0 ≤ (y - q) 0 := hy.2
    have hy₀ : 0 ≤ y 0 := by simpa only [PiLp.sub_apply, hq₀, sub_zero] using hpos
    exact ⟨ball_subset_closedBall (hRball hy.1), mem_range_self (⟨y, hy₀⟩ : EuclideanHalfSpace 2)⟩
  obtain ⟨U, hU, hqU, _, g, hg, he⟩ := exists_contDiffOn_flatChartExtension q hR (hf.mono hsub)
  refine ⟨U, hU, hqU, g, hg, fun y hy => he ⟨hy.1, ?_⟩⟩
  have hyB : y ∈ B := hB.symm ▸ hy.2
  obtain ⟨a, rfl⟩ := hyB.2
  change 0 ≤ ((a.val : E) - q) 0
  simpa only [PiLp.sub_apply, hq₀, sub_zero] using a.property

/-- All coefficient entries extend on one common neighborhood of the face. -/
theorem exists_contDiffOn_matrix_extension_at_innerBoundary
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (x : M) (hx : x ∈ c.innerSource) (hxB : x ∈ (𝓡∂ 2).boundary M)
    {n : ℕ} {A : E → Mat₂} (hA : ∀ i j, ContDiffOn ℝ n (fun y => A y i j) c.coordinateClosure) :
    let q : E := (c.chart x).val
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∃ B : E → Mat₂,
      (∀ i j, ContDiffOn ℝ n (fun y => B y i j) U) ∧ EqOn B A (U ∩ c.coordinateClosure) := by
  intro q
  let a (y : E) : Fin 2 → Fin 2 → ℝ := fun i j => A y i j
  have ha : ContDiffOn ℝ n a c.coordinateClosure := contDiffOn_pi.2 fun i => contDiffOn_pi.2 (hA i)
  obtain ⟨U, hU, hq, b, hb, hEq⟩ := c.exists_contDiffOn_extension_at_innerBoundary hc x hx hxB ha
  exact ⟨U, hU, hq, fun y => Matrix.of (b y),
    (fun i j => contDiffOn_pi.1 (contDiffOn_pi.1 hb i) j),
    fun y hy => congrArg Matrix.of (hEq hy)⟩

#print axioms exists_contDiffOn_extension_at_innerBoundary
#print axioms exists_contDiffOn_matrix_extension_at_innerBoundary

end RelativelyCompactSurfaceChart
end PLaplaceGenus
