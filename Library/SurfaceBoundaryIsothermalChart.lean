import SurfaceFlatCoefficientExtension
import FlatSmoothExtension
import SmoothIsothermalChart
import DensityConformal

/-!
# Theorem A.1, step B4b: smooth isothermal coordinates at boundary points

A smooth positive determinant-one density on the closed core of a surface
chart is extended smoothly across the flat face near a boundary point
(Seeley extension, `exists_contDiffOn_smoothFlatExtension`), symmetrized,
restricted to where it stays positive definite and renormalized to determinant
one. The interior smooth isothermal chart (`exists_smooth_normalizedConductivityChart`)
for the extension then normalizes the original density on the closed half
neighborhood of the boundary point.
-/

noncomputable section

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter Function Matrix
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane
local notation "X" => ℝ × ℝ

/-- Smooth extension across the flat face in the Euclidean surface
coordinates. The extension agrees with the field on the entire positive
side of its neighborhood. -/
theorem exists_contDiffOn_flatChartExtension_smooth
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (q : E) {R : ℝ} (hR : 0 < R) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f (closedBall q R ∩ {x | 0 ≤ (x - q) 0})) :
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ U ⊆ ball q R ∧ ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧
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
  have hP : ContDiff ℝ ∞ P := e.contDiff.comp (contDiff_id.sub contDiff_const)
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.add e.symm.contDiff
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
  obtain ⟨r, hr, _, v, hv, hvEq⟩ := exists_contDiffOn_smoothFlatExtension hR'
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

/-- A symmetric `2 × 2` real matrix with positive leading entry and positive
determinant is positive definite. -/
theorem posDef_of_mat₂ {S : Mat₂} (hS : S.IsHermitian) (h0 : 0 < S 0 0) (hd : 0 < S.det) :
    S.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hS fun x hx => ?_
  have hsym : S 1 0 = S 0 1 := by
    have h := congrArg (fun M : Mat₂ => M 1 0) hS
    simpa only [Matrix.conjTranspose_apply, star_trivial] using h.symm
  rw [Matrix.det_fin_two, hsym] at hd
  simp only [dotProduct, mulVec, Fin.sum_univ_two, star_trivial, hsym]
  have key : S 0 0 * (x 0 * (S 0 0 * x 0 + S 0 1 * x 1) + x 1 * (S 0 1 * x 0 + S 1 1 * x 1)) =
      (S 0 0 * x 0 + S 0 1 * x 1) ^ 2 + (S 0 0 * S 1 1 - S 0 1 * S 0 1) * x 1 ^ 2 := by ring
  refine pos_of_mul_pos_right (a := S 0 0) ?_ h0.le
  rw [key]
  by_cases h1 : x 1 = 0
  · have h0' : x 0 ≠ 0 := by
      intro h; apply hx; funext i; fin_cases i
      · exact h
      · exact h1
    have hne : S 0 0 * x 0 ≠ 0 := mul_ne_zero h0.ne' h0'
    have h2 : 0 < (S 0 0 * x 0) ^ 2 := by positivity
    rw [h1]
    simpa using h2
  · have h2 : 0 < x 1 ^ 2 := by positivity
    nlinarith [sq_nonneg (S 0 0 * x 0 + S 0 1 * x 1), mul_pos hd h2]

namespace RelativelyCompactSurfaceChart

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- A field smooth within the actual compact core has a smooth extension on
an ambient neighborhood of each point of the inner physical face. -/
theorem exists_contDiffOn_extension_at_innerBoundary_smooth
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (x : M) (hx : x ∈ c.innerSource) (hxB : x ∈ (𝓡∂ 2).boundary M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} (hf : ContDiffOn ℝ ∞ f c.coordinateClosure) :
    let q : E := (c.chart x).val
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧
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
  obtain ⟨U, hU, hqU, _, g, hg, he⟩ := exists_contDiffOn_flatChartExtension_smooth q hR (hf.mono hsub)
  refine ⟨U, hU, hqU, g, hg, fun y hy => he ⟨hy.1, ?_⟩⟩
  have hyB : y ∈ B := hB.symm ▸ hy.2
  obtain ⟨a, rfl⟩ := hyB.2
  change 0 ≤ ((a.val : E) - q) 0
  simpa only [PiLp.sub_apply, hq₀, sub_zero] using a.property

/-- All coefficient entries extend smoothly on one common neighborhood of the face. -/
theorem exists_contDiffOn_matrix_extension_at_innerBoundary_smooth
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (x : M) (hx : x ∈ c.innerSource) (hxB : x ∈ (𝓡∂ 2).boundary M)
    {A : E → Mat₂} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) c.coordinateClosure) :
    let q : E := (c.chart x).val
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∃ B : E → Mat₂,
      (∀ i j, ContDiffOn ℝ ∞ (fun y => B y i j) U) ∧ EqOn B A (U ∩ c.coordinateClosure) := by
  intro q
  let a (y : E) : Fin 2 → Fin 2 → ℝ := fun i j => A y i j
  have ha : ContDiffOn ℝ ∞ a c.coordinateClosure :=
    contDiffOn_pi.2 fun i => contDiffOn_pi.2 (hA i)
  obtain ⟨U, hU, hq, b, hb, hEq⟩ :=
    c.exists_contDiffOn_extension_at_innerBoundary_smooth hc x hx hxB ha
  exact ⟨U, hU, hq, fun y => Matrix.of (b y),
    (fun i j => contDiffOn_pi.1 (contDiffOn_pi.1 hb i) j),
    fun y hy => congrArg Matrix.of (hEq hy)⟩

/-- **Smooth isothermal coordinates at a boundary point.** A smooth positive
determinant-one density on the closed core of a chart is normalized to the
identity, on the closed half neighborhood of a point of the inner physical face,
by a coordinate that is smooth on a full neighborhood of that point. -/
theorem exists_smooth_isothermalChart_at_innerBoundary
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    (x : M) (hx : x ∈ c.innerSource) (hxB : x ∈ (𝓡∂ 2).boundary M)
    {A : E → Mat₂} (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) c.coordinateClosure)
    (hPos : ∀ y ∈ c.coordinateClosure, (A y).PosDef)
    (hdet : ∀ y ∈ c.coordinateClosure, (A y).det = 1) :
    let q : E := (c.chart x).val
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ ∃ e : ℂ ≃ₜ ℂ, ContDiff ℝ 1 e ∧ ContDiff ℝ 1 e.symm ∧
      ContDiffOn ℝ ∞ (fun y => e (chartComplexIso y)) U ∧
      ∀ y ∈ U ∩ c.coordinateClosure,
        let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
        0 < P.det ∧ P.det⁻¹ • (P * A y * Pᵀ) = 1 := by
  intro q
  obtain ⟨U₀, hU₀, hqU₀, B, hB, hBA⟩ :=
    c.exists_contDiffOn_matrix_extension_at_innerBoundary_smooth hc x hx hxB hA
  have hqC : q ∈ c.coordinateClosure :=
    ⟨x, subset_closure (c.innerSource_subset_source hx), rfl⟩
  have hAsymm : ∀ y ∈ c.coordinateClosure, (A y)ᵀ = A y := fun y hy => by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (hPos y hy).isHermitian
  -- symmetrize the extension
  let S : E → Mat₂ := fun y => (1 / 2 : ℝ) • (B y + (B y)ᵀ)
  have hS : ∀ i j, ContDiffOn ℝ ∞ (fun y => S y i j) U₀ := by
    intro i j
    simp only [S, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    exact contDiffOn_const.mul ((hB i j).add (hB j i))
  have hSA : EqOn S A (U₀ ∩ c.coordinateClosure) := fun y hy => by
    simp only [S, hBA hy, hAsymm y hy.2]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hSsymm : ∀ y, (S y).IsHermitian := fun y => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [S, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hdetS : ContDiffOn ℝ ∞ (fun y => (S y).det) U₀ := by
    simp only [Matrix.det_fin_two]
    exact ((hS 0 0).mul (hS 1 1)).sub ((hS 0 1).mul (hS 1 0))
  -- restrict to where the symmetrization is positive definite
  let U₁ := U₀ ∩ (fun y => (S y 0 0, (S y).det)) ⁻¹' (Ioi 0 ×ˢ Ioi 0)
  have hU₁ : IsOpen U₁ :=
    ((hS 0 0).continuousOn.prodMk hdetS.continuousOn).isOpen_inter_preimage hU₀
      (isOpen_Ioi.prod isOpen_Ioi)
  have hSpos : ∀ y ∈ U₁, (S y).PosDef := fun y hy =>
    posDef_of_mat₂ (hSsymm y) hy.2.1 hy.2.2
  have hqU₁ : q ∈ U₁ := by
    refine ⟨hqU₀, ?_⟩
    change 0 < S q 0 0 ∧ 0 < (S q).det
    rw [hSA ⟨hqU₀, hqC⟩]
    exact ⟨(hPos q hqC).diag_pos, (hPos q hqC).det_pos⟩
  -- renormalize to determinant one
  let N : E → Mat₂ := fun y => normalizedDensity (S y)
  have hN : ∀ i j, ContDiffOn ℝ ∞ (fun y => N y i j) U₁ := by
    intro i j
    simp only [N, normalizedDensity, Matrix.smul_apply, smul_eq_mul]
    exact (((hdetS.mono inter_subset_left).sqrt fun y hy => (hSpos y hy).det_pos.ne').inv
      fun y hy => (Real.sqrt_pos.2 (hSpos y hy).det_pos).ne').mul
        ((hS i j).mono inter_subset_left)
  have hNpos : ∀ y ∈ U₁, (N y).PosDef := fun y hy =>
    (hSpos y hy).smul (inv_pos.2 (Real.sqrt_pos.2 (hSpos y hy).det_pos))
  have hNdet : ∀ y ∈ U₁, (N y).det = 1 := fun y hy => normalizedDensity_det (hSpos y hy)
  have hNA : EqOn N A (U₁ ∩ c.coordinateClosure) := fun y hy => by
    simp only [N, normalizedDensity, hSA ⟨hy.1.1, hy.2⟩, hdet y hy.2, Real.sqrt_one, inv_one,
      one_smul]
  -- move to the complex plane
  let φ := chartComplexIso
  let A' : ℂ → Mat₂ := fun z => N (φ.symm z)
  have hV : φ.symm ⁻¹' U₁ ∈ 𝓝 (φ q) := by
    apply (hU₁.preimage φ.symm.continuous).mem_nhds
    simpa using hqU₁
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  have hA' : ∀ i j, ContDiffOn ℝ ∞ (fun z => A' z i j) (ball (φ q) r) := fun i j =>
    (hN i j).comp φ.symm.contDiff.contDiffOn fun _ hz => hrV hz
  obtain ⟨s, _, _, e, he, he', heS, hE⟩ := exists_smooth_normalizedConductivityChart hr hA'
    (fun z hz => hNpos _ (hrV hz)) (fun z hz => hNdet _ (hrV hz))
  refine ⟨U₁ ∩ φ ⁻¹' ball (φ q) s, hU₁.inter (isOpen_ball.preimage φ.continuous),
    ⟨hqU₁, (mem_ball_self ‹0 < s› : φ q ∈ ball (φ q) s)⟩, e, he, he',
    heS.comp φ.contDiff.contDiffOn fun _ hy => hy.2, ?_⟩
  intro y hy
  have h := hE (φ y) hy.1.2
  simp only [A', φ, LinearIsometryEquiv.symm_apply_apply] at h
  rw [← hNA ⟨hy.1.1, hy.2⟩]
  exact h

end RelativelyCompactSurfaceChart
end PLaplaceGenus

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_smooth_isothermalChart_at_innerBoundary
