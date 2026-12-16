import WeightRecoveryChartAlgebra
import SurfaceJetsFromSmooth

/-!
# Weight recovery at `p = 2`: chart readings of `σ g⁻¹ dV_g`

Readings of the quadratic densities `C = ofQuadraticMetric g σ = σ √det g g⁻¹`.

* `wr_ofQuadraticMetric_isSmooth` : smooth chart coefficients of `g` and a smooth weight
  give a smooth density.
* `wr_ofQuadraticMetric_normalized` : the conformal structure of `σ g⁻¹ dV_g` is
  `√det g g⁻¹`, independent of `σ`.
* `wr_weight_comp_of_pullbackEq` : `Φ^* (σ₂ g₂⁻¹ dV_{g₂}) = σ₁ g₁⁻¹ dV_{g₁}` gives
  `σ₂ ∘ Φ = σ₁` (determinants).
* `wr_unit_conformal_of_pullbackEq` : the same identity gives that `Φ` is conformal from
  `g₁` to `g₂`, in the form `ConformalPullbackEq` for the unit-weight densities.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- Smooth chart coefficients of a chart metric up to the closed chart cores. -/
def SurfaceMetricInCharts.IsSmooth (g : SurfaceMetricInCharts c) : Prop :=
  ∀ i k l, ContDiffOn ℝ ∞ (fun q => g.coeff i q k l) (c i).coordinateClosure

/-- The unit-weight quadratic density `g⁻¹ dV_g`, a smooth representative of the
conformal class of `g`. -/
def SurfaceConductivityDensity.unitQuadratic (g : SurfaceMetricInCharts c) :
    SurfaceConductivityDensity c :=
  SurfaceConductivityDensity.ofQuadraticMetric hc horient g (fun _ => 1) continuous_const
    (fun _ => one_pos)

omit [Fintype ι] in
theorem wr_ofQuadraticMetric_coeff (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x) (i : ι) (q : ChartPlane) :
    (SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ hσ hσpos).coeff i q =
      σ ((c i).coordinates.symm q) • (Real.sqrt (g.coeff i q).det • (g.coeff i q)⁻¹) := by
  change σ ((c i).coordinates.symm q) • conductivity 2 (g.coeff i q) 0 = _
  rw [conductivity_two_eq]

omit [Fintype ι] in
/-- The conformal structure of `σ g⁻¹ dV_g` does not depend on `σ`. -/
theorem wr_ofQuadraticMetric_normalized (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x) {i : ι} {q : ChartPlane}
    (hq : q ∈ (c i).coordinateClosure) :
    normalizedDensity
        ((SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ hσ hσpos).coeff i q) =
      Real.sqrt (g.coeff i q).det • (g.coeff i q)⁻¹ := by
  have hG := (g.posDef i q hq).det_pos
  rw [wr_ofQuadraticMetric_coeff, wr_normalizedDensity_smul (by rw [wr_quad_det hG]; exact one_pos)
    (hσpos _), wr_normalizedDensity_quad hG]

omit [Fintype ι] in
/-- Smoothness of `σ g⁻¹ dV_g` from smooth chart coefficients of `g` and a smooth `σ`. -/
theorem wr_ofQuadraticMetric_isSmooth (g : SurfaceMetricInCharts c) (hg : g.IsSmooth)
    (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (hσs : ∀ i, ContDiffOn ℝ ∞ (fun q => σ ((c i).coordinates.symm q)) (c i).coordinateClosure) :
    (SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ hσ hσpos).IsSmooth c := by
  intro i k l
  set S := (c i).coordinateClosure
  have hdet : ContDiffOn ℝ ∞ (fun q => (g.coeff i q).det) S := by
    have : (fun q => (g.coeff i q).det) = fun q =>
        g.coeff i q 0 0 * g.coeff i q 1 1 - g.coeff i q 0 1 * g.coeff i q 1 0 :=
      funext fun q => Matrix.det_fin_two _
    rw [this]
    exact ((hg i 0 0).mul (hg i 1 1)).sub ((hg i 0 1).mul (hg i 1 0))
  have hne : ∀ q ∈ S, (g.coeff i q).det ≠ 0 := fun q hq => (g.posDef i q hq).det_pos.ne'
  have hsqrt : ContDiffOn ℝ ∞ (fun q => Real.sqrt (g.coeff i q).det) S := hdet.sqrt hne
  have hinv : ContDiffOn ℝ ∞ (fun q => ((g.coeff i q).det)⁻¹) S := hdet.inv hne
  have hentry : ∀ k l, ContDiffOn ℝ ∞ (fun q => (g.coeff i q)⁻¹ k l) S := by
    intro k l
    have : ∀ q, (g.coeff i q)⁻¹ k l = ((g.coeff i q).det)⁻¹ * (g.coeff i q).adjugate k l := by
      intro q
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    simp_rw [this]
    refine hinv.mul ?_
    fin_cases k <;> fin_cases l <;>
      simp only [Matrix.adjugate_fin_two, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
        Matrix.cons_val_fin_one] <;>
      first | exact hg i _ _ | exact (hg i _ _).neg
  have : (fun q => (SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ hσ hσpos).coeff
      i q k l) = fun q => σ ((c i).coordinates.symm q) *
        (Real.sqrt (g.coeff i q).det * (g.coeff i q)⁻¹ k l) := by
    funext q
    rw [wr_ofQuadraticMetric_coeff, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
      smul_eq_mul]
  rw [this]
  exact (hσs i).mul (hsqrt.mul (hentry k l))

omit [Fintype ι] in
/-- Smoothness of `σ g⁻¹ dV_g` for a smooth function `σ` on the surface. -/
theorem wr_ofQuadraticMetric_isSmooth_of_contMDiff (g : SurfaceMetricInCharts c)
    (hg : g.IsSmooth) (σ : M → ℝ) (hσs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x) :
    (SurfaceConductivityDensity.ofQuadraticMetric hc horient g σ hσs.continuous hσpos).IsSmooth
      c :=
  wr_ofQuadraticMetric_isSmooth hc horient g hg σ hσs.continuous hσpos
    (fun i => DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff c hc hσs i)

omit [Fintype ι] in
theorem wr_unitQuadratic_isSmooth (g : SurfaceMetricInCharts c) (hg : g.IsSmooth) :
    (SurfaceConductivityDensity.unitQuadratic hc horient g).IsSmooth c :=
  wr_ofQuadraticMetric_isSmooth hc horient g hg _ continuous_const (fun _ => one_pos)
    (fun _ => contDiffOn_const)

omit [T2Space M] [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem wr_coordinates_mem_closure {i : ι} {x : M} (hx : x ∈ (c i).source) :
    (c i).coordinates x ∈ (c i).coordinateClosure :=
  ⟨x, subset_closure hx, rfl⟩

omit [Fintype ι] in
/-- `Φ^* (σ₂ g₂⁻¹ dV_{g₂}) = σ₁ g₁⁻¹ dV_{g₁}` gives `σ₂ (Φ x) = σ₁ x` at interior points:
compare determinants. -/
theorem wr_weight_comp_of_pullbackEq (g₁ g₂ : SurfaceMetricInCharts c) (σ₁ σ₂ : M → ℝ)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) (hσ₁pos : ∀ x, 0 < σ₁ x)
    (hσ₂pos : ∀ x, 0 < σ₂ x) {Φ : M → M}
    (h : SurfaceConductivityDensity.PullbackEq c Φ
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₁ σ₁ hσ₁ hσ₁pos)
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₂ σ₂ hσ₂ hσ₂pos))
    {i j : ι} {x : M} (hx : x ∈ (c i).source) (hj : Φ x ∈ (c j).source)
    (hint : x ∈ (𝓡∂ 2).interior M) :
    σ₂ (Φ x) = σ₁ x := by
  obtain ⟨hJ, heq⟩ := h i j x hx hj hint
  have hd := congrArg Matrix.det heq
  rw [SurfaceConductivityDensity.det_ofQuadraticMetric hc horient g₂ σ₂ hσ₂ hσ₂pos j _
      (wr_coordinates_mem_closure hj), Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
      Matrix.det_mul, Matrix.det_transpose,
      SurfaceConductivityDensity.det_ofQuadraticMetric hc horient g₁ σ₁ hσ₁ hσ₁pos i _
      (wr_coordinates_mem_closure hx),
      (c j).chart.extend_left_inv ((c j).source_subset hj),
      (c i).chart.extend_left_inv ((c i).source_subset hx)] at hd
  have hd' : σ₂ (Φ x) ^ 2 = σ₁ x ^ 2 := by
    rw [hd]
    field_simp
  exact (sq_eq_sq₀ (hσ₂pos _).le (hσ₁pos _).le).mp hd'

omit [Fintype ι] in
/-- `Φ^* (σ₂ g₂⁻¹ dV_{g₂}) = σ₁ g₁⁻¹ dV_{g₁}` makes `Φ` conformal from `g₁` to `g₂`. -/
theorem wr_unit_conformal_of_pullbackEq (g₁ g₂ : SurfaceMetricInCharts c) (σ₁ σ₂ : M → ℝ)
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂) (hσ₁pos : ∀ x, 0 < σ₁ x)
    (hσ₂pos : ∀ x, 0 < σ₂ x) {Φ : M → M}
    (h : SurfaceConductivityDensity.PullbackEq c Φ
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₁ σ₁ hσ₁ hσ₁pos)
      (SurfaceConductivityDensity.ofQuadraticMetric hc horient g₂ σ₂ hσ₂ hσ₂pos)) :
    SurfaceConductivityDensity.ConformalPullbackEq c Φ
      (SurfaceConductivityDensity.unitQuadratic hc horient g₁)
      (SurfaceConductivityDensity.unitQuadratic hc horient g₂) := by
  intro i j x hx hj hint
  obtain ⟨hJ, e⟩ := h.conformal i j x hx hj hint
  refine ⟨hJ, ?_⟩
  unfold SurfaceConductivityDensity.unitQuadratic
  rw [wr_ofQuadraticMetric_normalized hc horient g₂ _ continuous_const (fun _ => one_pos)
      (wr_coordinates_mem_closure hj),
    wr_ofQuadraticMetric_normalized hc horient g₁ _ continuous_const (fun _ => one_pos)
      (wr_coordinates_mem_closure hx)]
  rw [wr_ofQuadraticMetric_normalized hc horient g₂ σ₂ hσ₂ hσ₂pos (wr_coordinates_mem_closure hj),
    wr_ofQuadraticMetric_normalized hc horient g₁ σ₁ hσ₁ hσ₁pos
      (wr_coordinates_mem_closure hx)] at e
  exact e

end PLaplaceGenus

#print axioms PLaplaceGenus.wr_ofQuadraticMetric_normalized
#print axioms PLaplaceGenus.wr_ofQuadraticMetric_isSmooth
#print axioms PLaplaceGenus.wr_ofQuadraticMetric_isSmooth_of_contMDiff
#print axioms PLaplaceGenus.wr_weight_comp_of_pullbackEq
#print axioms PLaplaceGenus.wr_unit_conformal_of_pullbackEq
