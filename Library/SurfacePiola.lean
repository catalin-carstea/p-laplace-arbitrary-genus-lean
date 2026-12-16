import CoordinatePiola
import SurfaceEnergyData
import FluxFrechet
import MetricSupport.FluxCoordinates
import HolderResidualGluing

noncomputable section

open Filter Function Matrix Set
open scoped ContDiff Manifold Matrix Topology NNReal

namespace PLaplaceGenus

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized energy's flux vector is a vector density. This follows
from the checked flux-pairing law by testing against transformed covectors. -/
theorem fluxVector_change_coordinates {p : ℝ} (hp : 1 < p)
    {G P : Mat₂} (hG : G.PosDef) (hP : 0 < P.det) (v : Covector) :
    fluxVector p (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) =
      P.det⁻¹ • (P *ᵥ fluxVector p G v) := by
  have hunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.ne'
  let F := fluxVector p G v
  have h (w : Covector) : w ⬝ᵥ fluxVector p (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) =
      w ⬝ᵥ (P.det⁻¹ • (P *ᵥ F)) := by
    have hcancel : P⁻¹ᵀ *ᵥ (Pᵀ *ᵥ w) = w := by
      rw [mulVec_mulVec, ← transpose_mul, P.mul_nonsing_inv hunit, transpose_one, one_mulVec]
    have he : (Pᵀ *ᵥ w) ⬝ᵥ F = w ⬝ᵥ P *ᵥ F := by
      rw [dotProduct_comm (Pᵀ *ᵥ w), dotProduct_mulVec, ← mulVec_transpose,
        transpose_transpose, dotProduct_comm]
    calc
      _ = fluxPair p (P⁻¹ᵀ * G * P⁻¹) (P⁻¹ᵀ *ᵥ v) w := dotProduct_fluxVector _ _ _ _
      _ = P.det⁻¹ * fluxPair p G v (Pᵀ *ᵥ w) := by
        have hpair := fluxPair_change_coordinates hp hG hP v (Pᵀ *ᵥ w)
        rwa [hcancel] at hpair
      _ = P.det⁻¹ * ((Pᵀ *ᵥ w) ⬝ᵥ F) :=
        congrArg (P.det⁻¹ * ·) (dotProduct_fluxVector p G v (Pᵀ *ᵥ w)).symm
      _ = _ := by rw [he, dotProduct_smul, smul_eq_mul]
  funext i
  simpa [single_dotProduct] using h (Pi.single i 1)

/-- The positive reference volume transforms with the inverse Jacobian. -/
theorem metricVolume_change_coordinates {G P : Mat₂} (hP : 0 < P.det) :
    Real.sqrt (P⁻¹ᵀ * G * P⁻¹).det = P.det⁻¹ * Real.sqrt G.det := by
  have hdet : (P⁻¹ᵀ * G * P⁻¹).det = P.det⁻¹ ^ 2 * G.det := by
    simp only [det_mul, det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]
    ring
  rw [hdet, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hP.le)]

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local notation "a" => toSobolevChartFamily c hc horient

/-- The scalar residual of a chart flux relative to the reference volume. -/
def normalizedChartResidual (reference : SurfaceMetricInCharts c)
    (V : ι → ChartPlane → ChartPlane) (i : ι) (x : ChartPlane) : ℝ :=
  coordinateDivergence (V i) x / Real.sqrt (reference.coeff i x).det

set_option maxHeartbeats 1500000 in
/-- The normalized scalar residual agrees across each open chart overlap if
the chart fluxes obey the vector-density transformation there. -/
theorem normalizedChartResidual_eq_on_overlap
    (reference : SurfaceMetricInCharts c) (V : ι → ChartPlane → ChartPlane)
    (hVd : ∀ i, DifferentiableOn ℝ (V i) (c i).domain)
    (hV : ∀ i j x, x ∈ (c i).overlapInterior (c j) →
      let φ := (a).transition i j
      WithLp.ofLp (V j (φ.toFun x)) =
        (φ.jacobianMatrix x).det⁻¹ • (φ.jacobianMatrix x *ᵥ WithLp.ofLp (V i x)))
    (i j : ι) (x : ChartPlane) (hx : x ∈ (c i).overlapInterior (c j)) :
    normalizedChartResidual c reference V j ((c i).coordinateChange (c j) x) =
      normalizedChartResidual c reference V i x := by
  let φ := (a).transition i j
  have hx' : x ∈ (a).overlapSource i j := hx
  have h₂ : ContDiffAt ℝ 2 φ.toFun x := by
    have h : ContDiffOn ℝ ∞ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source :=
      (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (hc i))
        (IsManifold.subset_maximalAtlas (hc j))
    have hs := (c i).overlapInterior_subset_changeSource (c j)
    have ho := (c i).isOpen_overlapInterior (c j) (hc i)
    exact (((h.mono hs) x hx).contDiffAt (ho.mem_nhds hx)).of_le (by simp)
  have hpos (y : ChartPlane) (hy : y ∈ (a).overlapSource i j) : 0 < (φ.jacobianMatrix y).det := by
    rw [φ.jacobianMatrix_det]
    exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound y hy)
  have hy : φ.toFun x ∈ (c j).domain := (a).target_le i j (φ.mapsTo hx')
  have hWd := (hVd j).differentiableAt ((c j).domain.isOpen.mem_nhds hy)
  have hV' : ∀ᶠ y in 𝓝 x, WithLp.ofLp (V j (φ.toFun y)) =
      (φ.jacobianMatrix y).det⁻¹ • (φ.jacobianMatrix y *ᵥ WithLp.ofLp (V i y)) :=
    Filter.mem_of_superset (((a).overlapSource i j).isOpen.mem_nhds hx') fun y hy => hV i j y hy
  have hG := reference.posDef i x ((c i).domain_subset_coordinateClosure (hc i)
    ((c i).overlapInterior_subset_domain (c j) (hc i) hx))
  have hρ : Real.sqrt (reference.coeff i x).det ≠ 0 := (Real.sqrt_pos.2 hG.det_pos).ne'
  have hρchange : Real.sqrt (reference.coeff j (φ.toFun x)).det =
      (φ.jacobianMatrix x).det⁻¹ * Real.sqrt (reference.coeff i x).det := by
    change Real.sqrt (reference.coeff j ((c i).coordinateChange (c j) x)).det = _
    rw [reference.change_coordinates i j x hx]
    exact metricVolume_change_coordinates (hpos x hx')
  exact normalized_coordinateDivergence_piola h₂ hWd (hpos x hx') hV' hρ hρchange

/-- The p-flux density in each chart, before division by the reference volume. -/
def weightedSurfaceChartFlux (p : ℝ) (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (v : ι → ChartPlane → Covector) (i : ι) (x : ChartPlane) : ChartPlane :=
  WithLp.toLp 2 (σ ((c i).coordinates.symm x) • fluxVector p (g.coeff i x) (v i x))

set_option maxHeartbeats 1100000 in
/-- The weighted p-flux transforms as a vector density on actual chart
overlaps, for chart covectors representing the same background differential. -/
theorem weightedSurfaceChartFlux_change_coordinates
    {p : ℝ} (hp : 1 < p) (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (v : ι → ChartPlane → Covector)
    (hv : ∀ i j x, x ∈ (c i).overlapInterior (c j) →
      let φ := (a).transition i j
      v j (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ *ᵥ v i x)
    (i j : ι) (x : ChartPlane) (hx : x ∈ (c i).overlapInterior (c j)) :
    let φ := (a).transition i j
    WithLp.ofLp (weightedSurfaceChartFlux c p g σ v j (φ.toFun x)) =
      (φ.jacobianMatrix x).det⁻¹ •
        (φ.jacobianMatrix x *ᵥ WithLp.ofLp (weightedSurfaceChartFlux c p g σ v i x)) := by
  intro φ
  have hPos : 0 < (φ.jacobianMatrix x).det := by
    rw [φ.jacobianMatrix_det]
    exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)
  have hG := g.posDef i x ((c i).domain_subset_coordinateClosure (hc i)
    ((c i).overlapInterior_subset_domain (c j) (hc i) hx))
  unfold weightedSurfaceChartFlux
  have hxσ : (c j).coordinates.symm (φ.toFun x) = (c i).coordinates.symm x :=
    symm_coordinateChange_eq hx
  have hxG : g.coeff j (φ.toFun x) =
      (φ.jacobianMatrix x)⁻¹ᵀ * g.coeff i x * (φ.jacobianMatrix x)⁻¹ :=
    g.change_coordinates i j x hx
  have hxv : v j (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ *ᵥ v i x :=
    hv i j x hx
  rw [hxσ, hxG, hxv, fluxVector_change_coordinates hp hG hPos, Matrix.mulVec_smul, smul_comm]

set_option maxHeartbeats 1900000 in
/-- Analytic chart readouts of the normalized divergence of a parameterized
vector density assemble into the compatible Hölder range. -/
theorem exists_analyticAt_surfaceHolderResidual_of_flux [Fintype ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {α : ℝ≥0}
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (R : (i : ι) → W → TauCeti.HolderSpace α (c i).coordinateClosure ℝ) (w₀ : W)
    (hRa : ∀ i, AnalyticAt ℝ (R i) w₀)
    (reference : SurfaceMetricInCharts c) (V : W → ι → ChartPlane → ChartPlane)
    (hV : ∀ᶠ w in 𝓝 w₀, ∀ i j x, x ∈ (c i).overlapInterior (c j) →
      let φ := (a).transition i j
      WithLp.ofLp (V w j (φ.toFun x)) =
        (φ.jacobianMatrix x).det⁻¹ • (φ.jacobianMatrix x *ᵥ WithLp.ofLp (V w i x)))
    (hFd : ∀ᶠ w in 𝓝 w₀, ∀ i, DifferentiableOn ℝ (V w i) (c i).domain)
    (hR : ∀ᶠ w in 𝓝 w₀, ∀ i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      R i w x = normalizedChartResidual c reference (V w) i x) :
    ∃ F : W → DirichletHolder.SurfaceHolder c α, AnalyticAt ℝ F w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∀ i, (F w).val i = R i w := by
  have hcompat : ∀ᶠ w in 𝓝 w₀, ∀ i j x (hi : x ∈ (c i).source) (hj : x ∈ (c j).source),
      x ∈ (𝓡∂ 2).interior M →
      R i w ⟨(c i).coordinates x, ⟨x, subset_closure hi, rfl⟩⟩ =
        R j w ⟨(c j).coordinates x, ⟨x, subset_closure hj, rfl⟩⟩ := by
    filter_upwards [hV, hFd, hR] with w hwV hwd hwR i j x hi hj hx
    let b := (c i).coordinates x
    have hb : b ∈ (c i).overlapInterior (c j) := ⟨x, ⟨⟨hi, hj⟩, hx⟩, rfl⟩
    have hb' : (c i).coordinateChange (c j) b = (c j).coordinates x := by
      change (c j).coordinates ((c i).coordinates.symm ((c i).coordinates x)) = _
      rw [(c i).coordinates.left_inv]
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hi
    have hbi : b ∈ (c i).domain := (c i).overlapInterior_subset_domain (c j) (hc i) hb
    have hbj : (c j).coordinates x ∈ (c j).domain :=
      (c j).overlapInterior_subset_domain (c i) (hc j) ⟨x, ⟨⟨hj, hi⟩, hx⟩, rfl⟩
    have hres := normalizedChartResidual_eq_on_overlap c hc horient reference
      (V w) hwd hwV i j b hb
    rw [hb'] at hres
    let qi : (c i).coordinateClosure := ⟨(c i).coordinates x, ⟨x, subset_closure hi, rfl⟩⟩
    let qj : (c j).coordinateClosure := ⟨(c j).coordinates x, ⟨x, subset_closure hj, rfl⟩⟩
    change R i w qi = R j w qj
    exact (hwR i qi hbi).trans (hres.symm.trans (hwR j qj hbj).symm)
  exact (DirichletHolder.exists_analyticAt_surfaceHolderResidual_iff (W := W) (α := α)
    c hcover R w₀).mpr ⟨hRa, hcompat⟩

set_option maxHeartbeats 1900000 in
/-- Checked chart residual formulas that read the divergence of a weighted
p-flux, normalized by reference volume, glue to an analytic scalar residual.
The only coordinate covariance input is the usual covector rule for the
background differential. -/
theorem exists_analyticAt_surfaceHolderResidual_of_weightedFlux [Fintype ι]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {α : ℝ≥0}
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (R : (i : ι) → W → TauCeti.HolderSpace α (c i).coordinateClosure ℝ) (w₀ : W)
    (hRa : ∀ i, AnalyticAt ℝ (R i) w₀)
    {p : ℝ} (hp : 1 < p) (reference g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (v : W → ι → ChartPlane → Covector)
    (hv : ∀ᶠ w in 𝓝 w₀, ∀ i j x, x ∈ (c i).overlapInterior (c j) →
      let φ := (a).transition i j
      v w j (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ *ᵥ v w i x)
    (hFd : ∀ᶠ w in 𝓝 w₀, ∀ i,
      DifferentiableOn ℝ (weightedSurfaceChartFlux c p g σ (v w) i) (c i).domain)
    (hR : ∀ᶠ w in 𝓝 w₀, ∀ i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      R i w x = normalizedChartResidual c reference (weightedSurfaceChartFlux c p g σ (v w)) i x) :
    ∃ F : W → DirichletHolder.SurfaceHolder c α, AnalyticAt ℝ F w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∀ i, (F w).val i = R i w := by
  refine exists_analyticAt_surfaceHolderResidual_of_flux c hc horient hcover R w₀ hRa
    reference (fun w => weightedSurfaceChartFlux c p g σ (v w)) ?_ hFd hR
  exact hv.mono fun w hw => weightedSurfaceChartFlux_change_coordinates c hc horient hp g σ (v w) hw

end PLaplaceGenus

#print axioms PLaplaceGenus.fluxVector_change_coordinates
#print axioms PLaplaceGenus.metricVolume_change_coordinates
#print axioms PLaplaceGenus.normalizedChartResidual_eq_on_overlap

#print axioms PLaplaceGenus.weightedSurfaceChartFlux_change_coordinates
#print axioms PLaplaceGenus.exists_analyticAt_surfaceHolderResidual_of_flux
#print axioms PLaplaceGenus.exists_analyticAt_surfaceHolderResidual_of_weightedFlux
