import SurfaceLinearizedBoundaryEstimate
import SurfaceLinearizedInteriorEstimate
import HalfPlanePatchGeometry

noncomputable section

set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 175000

open Filter Function Set Matrix TauCeti Metric
open scoped NNReal ContDiff Manifold Matrix BigOperators Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source x).det)

local notation "E" => ChartPlane
local notation "H" => E →L[ℝ] E →L[ℝ] ℝ

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)

local notation "J" => SurfaceJets α c
local notation "D₀" => SurfaceDirichletJets α c
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

local instance : SeminormedAddCommGroup H :=
  (ContinuousLinearMap.toNormedAddCommGroup : NormedAddCommGroup H).toSeminormedAddCommGroup

local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

include hc in
omit [Fintype ι] in
theorem coordinateClosure_eq_flatPositive_closedBall (i : ι) :
    (c i).coordinateClosure = flatPositive (flatCoordinateL 0) (closedBall (c i).center.val (c i).radius) := by
  rw [(c i).coordinateClosure_eq_closure_domain (hc i)]
  exact closure_strictHalfBall_eq_flatPositive_closedBall 0 (c i).radius_pos (c i).center.property

include coeff in
/-- The actual linearized Dirichlet operator controls short Hessian pairs in the inner source
of any chart. The coefficient of the outer Hölder norm can be chosen arbitrarily small. -/
theorem exists_surfaceLinearized_innerChart_shortPair_estimate
    (hα : 0 < α) (hα1 : α < 1) {p : ℝ} (hp : 1 < p)
    (hσ : ∀ x, 0 < σ x) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D₀ →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (w̃ w) hnc) i x)
    (i : ι) {θ : ℝ} (hθ : 0 < θ) :
    ∃ t A : ℝ, 0 < t ∧ 0 ≤ A ∧
      ∀ (w : D₀) (x y : E),
        x ∈ flatPositive (flatCoordinateL 0) (ball (c i).center.val ((c i).radius / 2)) →
        0 ≤ y 0 → dist x y ≤ t →
        dist (surfaceJetSecond c (w̃ w) i x) (surfaceJetSecond c (w̃ w) i y) ≤
          (A * (‖L w‖ + ‖surfaceDirichletContinuousReadingsL c w‖) + θ * ‖w‖) *
            dist x y ^ (α : ℝ) := by
  obtain ⟨Ain, hAin, hinner⟩ := exists_surfaceLinearized_interiorPatch_estimate c hc horient coeff
    hα hα1 hp hσ z₀ hnc L hL i
  obtain ⟨lam, Lam, Ab, ε, hlam, hLam, hNonneg, hlimit, hbound⟩ :=
    exists_surfaceLinearized_boundaryPatch_estimate c hc horient coeff hα hα1 hp hσ z₀ hnc L hL i
  have he : ε ⁻¹' Iio θ ∈ 𝓝 (0 : ℝ) := hlimit (Iio_mem_nhds hθ)
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.1 he
  have hroot : 0 < √Lam := Real.sqrt_pos.2 hLam
  let r := min (δ / 2) (min 1 ((c i).radius / (2 * (4 * √Lam + 2))))
  have hr : 0 < r := lt_min (half_pos hδ) (lt_min zero_lt_one (div_pos (c i).radius_pos (by positivity)))
  have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrr : r ≤ (c i).radius / (2 * (4 * √Lam + 2)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hεr : ε r ≤ θ := by
    have hlt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    exact (hsmall (mem_ball_zero_iff.mpr (by rwa [Real.norm_eq_abs, abs_of_nonneg hr.le]))).le
  let t := min (r / 4) (√lam * r / 4)
  have ht : 0 < t := lt_min (by positivity) (div_pos (mul_pos (Real.sqrt_pos.2 hlam) hr) (by norm_num))
  have htR : t ≤ r := (min_le_left _ _).trans (by linarith)
  have ht1 : t ≤ 1 := htR.trans hr1
  have htρ : 3 * t ≤ √lam * r := by
    have h := min_le_right (r / 4) (√lam * r / 4)
    have hpos : 0 < √lam * r := mul_pos (Real.sqrt_pos.2 hlam) hr
    linarith
  have hroom : √Lam * (4 * r) + 2 * t ≤ (c i).radius / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * (4 * √Lam + 2) by positivity)).1 hrr
    nlinarith
  have hroom' : 2 * t ≤ (c i).radius / 2 := by
    have hpos : 0 ≤ √Lam * (4 * r) := by positivity
    linarith
  let A := max (Ain t) (Ab r)
  refine ⟨t, A, ht, (hAin t ht).trans (le_max_left _ _), ?_⟩
  intro w x y hx hy hxy
  let F := ‖L w‖ + ‖surfaceDirichletContinuousReadingsL c w‖
  have hF : 0 ≤ F := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcoeff₁ : Ain t * F ≤ A * F + θ * ‖w‖ :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hF).trans
      (le_add_of_nonneg_right (mul_nonneg hθ.le (norm_nonneg _)))
  have hcoeff₂ : Ab r * F + ε r * ‖w‖ ≤ A * F + θ * ‖w‖ :=
    add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hF)
      (mul_le_mul_of_nonneg_right hεr (norm_nonneg _))
  have hC : (c i).coordinateClosure = flatPositive (flatCoordinateL 0)
      (closedBall (c i).center.val (c i).radius) := coordinateClosure_eq_flatPositive_closedBall c hc i
  rcases close_pair_halfPlane_patch_cases 0 ht htρ hroom hroom' hx hy hxy with
    ⟨hball, hx₁, hy₁⟩ | ⟨z, hz, hball, hx₁, hy₁⟩
  · have he := (hinner w x t ht ht1 (hball.trans hC.ge)).dist_le hx₁ hy₁
    rw [Real.coe_toNNReal _ (mul_nonneg (hAin t ht) hF)] at he
    exact he.trans (mul_le_mul_of_nonneg_right hcoeff₁ (Real.rpow_nonneg dist_nonneg _))
  · have he := (hbound w z hz r hr (hball.trans hC.ge)).dist_le hx₁ hy₁
    obtain ⟨hA, hε⟩ := hNonneg r hr
    rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg hA hF) (mul_nonneg hε (norm_nonneg _)))] at he
    exact he.trans (mul_le_mul_of_nonneg_right hcoeff₂ (Real.rpow_nonneg dist_nonneg _))

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.coordinateClosure_eq_flatPositive_closedBall
#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceLinearized_innerChart_shortPair_estimate
