import SurfaceFlatImmersionJetUnoriented

noncomputable section

set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function Matrix
open scoped ContDiff Manifold Matrix Topology

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The developing Jacobian in the selected surface chart, defined also at
the physical face using the intrinsic inverse-chart differential. -/
def surfaceDevelopingJacobian (κ : M → E) (c : RelativelyCompactSurfaceChart M) (q : E) : Mat₂ :=
  Matrix.of fun i => surfaceChartCovector (fun x => κ x i) c q

theorem surfaceDevelopingJacobian_eq_fderiv
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
    {q : E} (hq : q ∈ c.domain) :
    surfaceDevelopingJacobian κ c q = euclideanJacobian (fderiv ℝ (κ ∘ c.coordinates.symm) q) := by
  have hC := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
    (fun _ => hc) hκ ()
  have hd : DifferentiableAt ℝ (κ ∘ c.coordinates.symm) q :=
    ((hC.mono (c.domain_subset_coordinateClosure hc) q hq).contDiffAt
      (c.domain.isOpen.mem_nhds hq)).differentiableAt (by simp)
  ext i j
  let π : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hi : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => κ x i) :=
    π.contDiff.contMDiff.comp hκ
  have hderiv := (π.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  change surfaceChartDifferential (fun x => κ x i) c q (e j) =
    euclideanJacobian (fderiv ℝ (κ ∘ c.coordinates.symm) q) i j
  rw [← c.fderiv_coordinateWeight_eq_surfaceChartDifferential hc hi hq]
  change fderiv ℝ (π ∘ (κ ∘ c.coordinates.symm)) q (e j) = _
  rw [hderiv]
  rw [euclideanJacobian, LinearMap.toMatrix_apply]
  rfl


/-- The intrinsic developing Jacobians construct the actual induced flat
metric. Full rank on the closed cores is the immersion condition. -/
def surfaceMetricInCharts_of_flatImmersion
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (G₀ : Mat₂) (hG₀ : G₀.PosDef)
    (hImm : ∀ i (q : (c i).coordinateClosure), (surfaceDevelopingJacobian κ (c i) q).det ≠ 0) :
    SurfaceMetricInCharts c where
  coeff i q := (surfaceDevelopingJacobian κ (c i) q)ᵀ * G₀ * surfaceDevelopingJacobian κ (c i) q
  continuousOn i := by
    have hP : ContinuousOn (surfaceDevelopingJacobian κ (c i)) (c i).coordinateClosure := by
      apply continuousOn_pi.2
      intro k
      exact surfaceChartCovector_continuousOn _ ((EuclideanSpace.proj k : E →L[ℝ] ℝ).contDiff.contMDiff.comp hκ)
        (c i) (hc i)
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hP.domRestrict.matrix_transpose.matrix_mul continuous_const).matrix_mul hP.domRestrict
  posDef i q hq := by
    have h := hG₀.conjTranspose_mul_mul_same
      (mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
        (isUnit_iff_ne_zero.mpr (hImm i ⟨q, hq⟩))))
    simpa only [conjTranspose_eq_transpose_of_trivial] using h
  change_coordinates i j q hq := by
    let φ := (c i).coordinateChange (c j)
    let P := euclideanJacobian (fderiv ℝ φ q)
    have hSrc := (c i).overlapInterior_subset_changeSource (c j)
    have hOpen := (c i).isOpen_overlapInterior (c j) (hc i)
    have hN := mem_of_superset (hOpen.mem_nhds hq) hSrc
    have hP : P.det ≠ 0 := by
      have hpos := horient i j q (hSrc hq)
      rw [fderivWithin_of_mem_nhds hN] at hpos
      change (euclideanJacobian (fderiv ℝ φ q)).det ≠ 0
      have hD : (euclideanJacobian (fderiv ℝ φ q)).det = (fderiv ℝ φ q).det := by
        simp [euclideanJacobian]
      rw [hD]
      exact hpos.ne'
    have hEq : surfaceDevelopingJacobian κ (c j) (φ q) = surfaceDevelopingJacobian κ (c i) q * P⁻¹ := by
      ext u v
      have h := congrFun (surfaceChartCovector_covariant (fun x => κ x u) (c i) (c j)
        (hc i) (hc j) hq hP) v
      simpa only [surfaceDevelopingJacobian, Matrix.of_apply, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, Matrix.transpose_apply, mul_comm] using h
    dsimp only
    change (surfaceDevelopingJacobian κ (c j) (φ q))ᵀ * G₀ *
      surfaceDevelopingJacobian κ (c j) (φ q) =
      P⁻¹ᵀ * ((surfaceDevelopingJacobian κ (c i) q)ᵀ * G₀ * surfaceDevelopingJacobian κ (c i) q) * P⁻¹
    rw [hEq, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem surfaceMetricInCharts_of_flatImmersion_coeff
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
    (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
    (G₀ : Mat₂) (hG₀ : G₀.PosDef)
    (hImm : ∀ i (q : (c i).coordinateClosure), (surfaceDevelopingJacobian κ (c i) q).det ≠ 0)
    (i : ι) (q : E) (hq : q ∈ (c i).domain) :
    let P := euclideanJacobian (fderiv ℝ (κ ∘ (c i).coordinates.symm) q)
    (surfaceMetricInCharts_of_flatImmersion c hc horient κ hκ G₀ hG₀ hImm).coeff i q = Pᵀ * G₀ * P := by
  dsimp only [surfaceMetricInCharts_of_flatImmersion]
  rw [surfaceDevelopingJacobian_eq_fderiv κ hκ (c i) (hc i) hq]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceMetricInCharts_of_flatImmersion
#print axioms PLaplaceGenus.surfaceMetricInCharts_of_flatImmersion_coeff
