import ScalarRecoveryCaller
import SurfaceDensityBoundaryRegularity
import SmoothSurfaceMetricExistence

/-!
# Measures for Lemma 13 on the surface: the bulk measure and the weight `W`

Construction of the area measure `μ` and the global weight `W = q₁ - q₂` asked for by
`SurfaceCGOLocalization` (`ScalarRecoveryCaller.lean`).

* `refDensity g k q = √det gₖ(q)` : the area density of a reference metric `g` in chart `k`.
* `potentialScalar g N s₁ s₂ k q = (chartPotential N s₁ k q - chartPotential N s₂ k q) / refDensity`.
  The chart potentials `div(Nₖ∇s)/s` are densities (Piola identity
  `normalizedChartResidual_eq_on_overlap` for the vector density `N∇s`), so the quotient by the
  reference density is chart independent: `potentialScalar_compat`.
* `potentialWeight g N s₁ s₂ : M → ℂ` : the global scalar `W` on `M°` (zero on `∂M`);
  `potentialWeight_read` is the chart reading `q₁ - q₂ = W ∘ φₖ⁻¹ · refDensity` required by
  `SurfaceCGOLocalization`; `continuousOn_potentialWeight`, `measurable_potentialWeight`,
  `exists_norm_potentialWeight_le`.
* `bulkMeasure g ρ = ∑ₖ (φₖ⁻¹)_* (ρₖ √det gₖ dq|domainₖ)` : a finite measure on `M` (the
  Riemannian area of `g`, written with the partition), and `integral_bulkMeasure` : the bulk
  representation `∫ W (g + i h) dμ = bulkPairingR g + i bulkPairingR h`.
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

/-! ### Generic push-forward measures -/

section Generic

variable {α X : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The push-forward of `ofReal r · μ|S` under `φ`. -/
def pushDensityMeasure (μ : Measure α) (S : Set α) (φ : α → X) (r : α → ℝ) : Measure X :=
  Measure.map φ ((μ.restrict S).withDensity fun x => ENNReal.ofReal (r x))

theorem aemeasurable_pushDensity {μ : Measure α} {S : Set α} (hS : MeasurableSet S)
    {φ : α → X} (hφ : ContinuousOn φ S) (r : α → ℝ) :
    AEMeasurable φ ((μ.restrict S).withDensity fun x => ENNReal.ofReal (r x)) :=
  (hφ.aemeasurable hS).mono_ac (withDensity_absolutelyContinuous _ _)

theorem integral_pushDensityMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {S : Set α} (hS : MeasurableSet S)
    {φ : α → X} (hφ : ContinuousOn φ S) {r : α → ℝ} (hr : ContinuousOn r S) {F : X → E}
    (hF : AEStronglyMeasurable F (pushDensityMeasure μ S φ r)) :
    ∫ z, F z ∂(pushDensityMeasure μ S φ r) = ∫ x in S, max (r x) 0 • F (φ x) ∂μ := by
  unfold pushDensityMeasure at hF ⊢
  rw [integral_map (aemeasurable_pushDensity hS hφ r) hF,
    integral_withDensity_eq_integral_toReal_smul₀ (hr.aemeasurable hS).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal']

theorem isFiniteMeasure_pushDensityMeasure {μ : Measure α} {S : Set α} {φ : α → X}
    {r : α → ℝ} (hr : IntegrableOn r S μ) : IsFiniteMeasure (pushDensityMeasure μ S φ r) := by
  unfold pushDensityMeasure
  have := isFiniteMeasure_withDensity_ofReal hr.hasFiniteIntegral
  infer_instance

end Generic

theorem isFiniteMeasure_finset_sum {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : ι → Measure X) (h : ∀ k, IsFiniteMeasure (μ k)) : IsFiniteMeasure (∑ k, μ k) := by
  refine ⟨?_⟩
  rw [FunLike.coe_sum, Finset.sum_apply]
  exact ENNReal.sum_lt_top.2 fun k _ => measure_lt_top _ _

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-! ### The reference density and the chart-independent potential -/

/-- Area density `√det gₖ` of a reference metric in chart `k`. -/
def refDensity (g : SurfaceMetricInCharts c) (k : ι) (q : ChartPlane) : ℝ :=
  Real.sqrt (g.coeff k q).det

theorem refDensity_pos (g : SurfaceMetricInCharts c) {k : ι} {q : ChartPlane}
    (hq : q ∈ (c k).coordinateClosure) : 0 < refDensity g k q :=
  Real.sqrt_pos.2 (g.posDef k q hq).det_pos

theorem continuousOn_refDensity (g : SurfaceMetricInCharts c) (k : ι) :
    ContinuousOn (refDensity g k) (c k).coordinateClosure :=
  ((continuous_id.matrix_det).comp_continuousOn (g.continuousOn k)).sqrt

/-- The potential difference divided by the reference density. -/
def potentialScalar (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c)
    (s₁ s₂ : M → ℝ) (k : ι) (q : ChartPlane) : ℝ :=
  (chartPotential N s₁ k q - chartPotential N s₂ k q) / refDensity g k q

include hc in
theorem chartDivergence_eq_coordinateDivergence_smoothDensityFlux
    (C : SurfaceConductivityDensity c) {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s)
    {k : ι} {q : ChartPlane} (hq : q ∈ (c k).domain) :
    chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector s (c k) x) q =
      coordinateDivergence (DirichletHolder.smoothDensityFlux c C s k) q := by
  rw [coordinateDivergence_eq_sum]
  unfold chartDivergence
  refine Finset.sum_congr rfl fun l _ => ?_
  have hev : (fun y => DirichletHolder.smoothDensityFlux c C s k y l) =ᶠ[𝓝 q]
      (fun x => (C.coeff k x *ᵥ surfaceChartCovector s (c k) x) l) := by
    filter_upwards [(c k).domain.isOpen.mem_nhds hq] with x hx
    simp only [DirichletHolder.smoothDensityFlux, PiLp.toLp_apply]
    rw [DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hs hx]
  rw [hev.fderiv_eq, EuclideanSpace.basisFun_apply]

include hc horient in
/-- **`chartPotential` is a density.** Divided by the reference density it is a scalar. -/
theorem chartPotential_div_refDensity_compat (g : SurfaceMetricInCharts c)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c) {s : M → ℝ}
    (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) {i j : ι} {y : M} (hi : y ∈ (c i).source)
    (hj : y ∈ (c j).source) (hy : y ∈ (𝓡∂ 2).interior M) :
    chartPotential N s i ((c i).coordinates y) / refDensity g i ((c i).coordinates y) =
      chartPotential N s j ((c j).coordinates y) / refDensity g j ((c j).coordinates y) := by
  let b := (c i).coordinates y
  have hb : b ∈ (c i).overlapInterior (c j) := ⟨y, ⟨⟨hi, hj⟩, hy⟩, rfl⟩
  have hb' : (c i).coordinateChange (c j) b = (c j).coordinates y := by
    change (c j).coordinates ((c i).coordinates.symm ((c i).coordinates y)) = _
    rw [(c i).coordinates.left_inv]
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hi
  have hbi : b ∈ (c i).domain := (c i).overlapInterior_subset_domain (c j) (hc i) hb
  have hbj : (c j).coordinates y ∈ (c j).domain :=
    (c j).overlapInterior_subset_domain (c i) (hc j) ⟨y, ⟨⟨hj, hi⟩, hy⟩, rfl⟩
  have hVd : ∀ k, DifferentiableOn ℝ (DirichletHolder.smoothDensityFlux c N s k) (c k).domain :=
    fun k => ((DirichletHolder.contDiffOn_smoothDensityFlux c hc hN hs k).mono
      ((c k).domain_subset_coordinateClosure (hc k))).differentiableOn (by simp)
  have hres := normalizedChartResidual_eq_on_overlap c hc horient g
    (DirichletHolder.smoothDensityFlux c N s) hVd
    (DirichletHolder.smoothDensityFlux_change_coordinates c hc horient N hs) i j b hb
  rw [hb'] at hres
  unfold normalizedChartResidual at hres
  unfold chartPotential refDensity
  rw [chartDivergence_eq_coordinateDivergence_smoothDensityFlux hc N hs hbi,
    chartDivergence_eq_coordinateDivergence_smoothDensityFlux hc N hs hbj,
    coordinates_symm_coordinates hi, coordinates_symm_coordinates hj,
    div_right_comm _ (s y), div_right_comm _ (s y), hres]

include hc horient in
theorem potentialScalar_compat (g : SurfaceMetricInCharts c)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    {i j : ι} {y : M} (hi : y ∈ (c i).source) (hj : y ∈ (c j).source)
    (hy : y ∈ (𝓡∂ 2).interior M) :
    potentialScalar g N s₁ s₂ i ((c i).coordinates y) =
      potentialScalar g N s₁ s₂ j ((c j).coordinates y) := by
  unfold potentialScalar
  rw [sub_div, sub_div, chartPotential_div_refDensity_compat hc horient g N hN hs₁ hi hj hy,
    chartPotential_div_refDensity_compat hc horient g N hN hs₂ hi hj hy]


include hc in
/-- `potentialScalar` agrees on the open half ball with a function continuous on the closed
chart core. -/
theorem exists_continuousOn_potentialScalar (g : SurfaceMetricInCharts c)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x) (k : ι) :
    ∃ w : ChartPlane → ℝ, ContinuousOn w (c k).coordinateClosure ∧
      ∀ q ∈ (c k).domain, potentialScalar g N s₁ s₂ k q = w q := by
  obtain ⟨D₁, hD₁, hD₁q⟩ := exists_continuousOn_chartDivergence hc N hN hs₁ k
  obtain ⟨D₂, hD₂, hD₂q⟩ := exists_continuousOn_chartDivergence hc N hN hs₂ k
  have hval : ∀ {f : M → ℝ}, Continuous f →
      ContinuousOn (fun q => f ((c k).coordinates.symm q)) (c k).coordinateClosure := fun hf =>
    hf.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse
  refine ⟨fun q => (D₁ q / s₁ ((c k).coordinates.symm q) - D₂ q / s₂ ((c k).coordinates.symm q))
    / refDensity g k q, ?_, fun q hq => ?_⟩
  · exact ((hD₁.div (hval hs₁.continuous) fun q _ => (hs₁pos _).ne').sub
      (hD₂.div (hval hs₂.continuous) fun q _ => (hs₂pos _).ne')).div
      (continuousOn_refDensity g k) fun q hq => (refDensity_pos g hq).ne'
  · simp only [potentialScalar, chartPotential, hD₁q q hq, hD₂q q hq]

theorem coordinates_coordinates_symm {k : ι} (hck : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {q : ChartPlane} (hq : q ∈ (c k).domain) :
    (c k).coordinates ((c k).coordinates.symm q) = q := by
  replace hq : q ∈ ((c k).domain : Set ChartPlane) := hq
  rw [← (c k).coordinates_image_source_interior hck] at hq
  obtain ⟨y, hy, rfl⟩ := hq
  rw [coordinates_symm_coordinates hy.1]

/-! ### The global weight `W` -/

open Classical in
/-- The scalar `W = (q₁ - q₂)` relative to the area of `g`, read in a chart containing `x`. -/
def potentialWeightInterior (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c)
    (s₁ s₂ : M → ℝ) (x : M) : ℂ :=
  if h : ∃ i, x ∈ (c i).source then
    ((potentialScalar g N s₁ s₂ h.choose ((c h.choose).coordinates x) : ℝ) : ℂ) else 0

open Classical in
/-- **The global weight `W`**: `potentialWeightInterior` on `M°`, zero on `∂M`. -/
def potentialWeight (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c)
    (s₁ s₂ : M → ℝ) : M → ℂ :=
  ((𝓡∂ 2).interior M).piecewise (potentialWeightInterior g N s₁ s₂) fun _ => 0

include hc horient in
theorem potentialWeightInterior_eq (g : SurfaceMetricInCharts c)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    {k : ι} {y : M} (hk : y ∈ (c k).source) (hy : y ∈ (𝓡∂ 2).interior M) :
    potentialWeightInterior g N s₁ s₂ y =
      ((potentialScalar g N s₁ s₂ k ((c k).coordinates y) : ℝ) : ℂ) := by
  have h : ∃ i, y ∈ (c i).source := ⟨k, hk⟩
  unfold potentialWeightInterior
  rw [dite_eq_left_of_eq_true (eq_true h), potentialScalar_compat hc horient g N hN hs₁ hs₂ h.choose_spec hk hy]

open Classical in
include hc horient in
theorem potentialWeight_eq (g : SurfaceMetricInCharts c)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    {k : ι} {y : M} (hk : y ∈ (c k).source) (hy : y ∈ (𝓡∂ 2).interior M) :
    potentialWeight g N s₁ s₂ y = ((potentialScalar g N s₁ s₂ k ((c k).coordinates y) : ℝ) : ℂ) := by
  unfold potentialWeight
  rw [piecewise_eq_of_mem _ _ _ hy, potentialWeightInterior_eq hc horient g N hN hs₁ hs₂ hk hy]

include hc horient in
/-- **Chart reading of `W`.** `q₁ - q₂ = W ∘ φₖ⁻¹ · √det gₖ` on every open half ball. -/
theorem potentialWeight_read (g : SurfaceMetricInCharts c)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (k : ι) (q : ChartPlane) (hq : q ∈ (c k).domain) :
    ((chartPotential N s₁ k q - chartPotential N s₂ k q : ℝ) : ℂ) =
      potentialWeight g N s₁ s₂ ((c k).coordinates.symm q) * (refDensity g k q : ℂ) := by
  obtain ⟨hxs, hint⟩ := coordinates_symm_mem_source_interior (hc k) hq
  rw [potentialWeight_eq hc horient g N hN hs₁ hs₂ hxs hint, coordinates_coordinates_symm (hc k) hq,
    ← Complex.ofReal_mul]
  congr 1
  unfold potentialScalar
  have := (refDensity_pos g ((c k).domain_subset_coordinateClosure (hc k) hq)).ne'
  field_simp

include hc horient in
theorem continuousOn_potentialWeightInterior (hcover : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x) :
    ContinuousOn (potentialWeightInterior g N s₁ s₂) ((𝓡∂ 2).interior M) := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
  have hxs := (c i).innerSource_subset_source hi
  obtain ⟨w, hw, hwq⟩ := exists_continuousOn_potentialScalar hc g N hN hs₁ hs₂ hs₁pos hs₂pos i
  have hq : (c i).coordinates x ∈ (c i).domain := sr_coordinates_mem_domain (hc i) hxs hx
  have hwc : ContinuousAt w ((c i).coordinates x) :=
    hw.continuousAt (mem_of_superset ((c i).domain.isOpen.mem_nhds hq)
      ((c i).domain_subset_coordinateClosure (hc i)))
  have hcomp : ContinuousAt (fun y => ((w ((c i).coordinates y) : ℝ) : ℂ)) x :=
    Complex.continuous_ofReal.continuousAt.comp (hwc.comp (continuousAt_coordinates hxs))
  have hopen : IsOpen ((𝓡∂ 2).interior M) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  have hev : potentialWeightInterior g N s₁ s₂ =ᶠ[𝓝 x]
      fun y => ((w ((c i).coordinates y) : ℝ) : ℂ) := by
    have hm : ∀ᶠ y in 𝓝 x, (c i).coordinates y ∈ (c i).domain :=
      (continuousAt_coordinates hxs).eventually ((c i).domain.isOpen.mem_nhds hq)
    filter_upwards [(c i).isOpen_source.mem_nhds hxs, hopen.mem_nhds hx, hm] with y hy hyi hyd
    rw [potentialWeightInterior_eq hc horient g N hN hs₁ hs₂ hy hyi, hwq _ hyd]
  exact (hcomp.congr hev.symm).continuousWithinAt

include hc horient in
theorem measurable_potentialWeight [MeasurableSpace M] [BorelSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x) :
    Measurable (potentialWeight g N s₁ s₂) := by
  classical
  have hopen : IsOpen ((𝓡∂ 2).interior M) := (𝓡∂ 2).isOpen_interior (n := ∞) (by simp)
  unfold potentialWeight
  convert (continuousOn_potentialWeightInterior hc horient hcover g N hN hs₁ hs₂ hs₁pos
    hs₂pos).measurable_piecewise continuousOn_const hopen.measurableSet

open Classical in
include hc horient in
/-- `W` is continuous on the interior `M°`. -/
theorem continuousOn_potentialWeight (hcover : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x) :
    ContinuousOn (potentialWeight g N s₁ s₂) ((𝓡∂ 2).interior M) :=
  (continuousOn_potentialWeightInterior hc horient hcover g N hN hs₁ hs₂ hs₁pos hs₂pos).congr
    fun _ hy => piecewise_eq_of_mem _ _ _ hy

open Classical in
include hc horient in
/-- `W` is bounded. -/
theorem exists_norm_potentialWeight_le (g : SurfaceMetricInCharts c)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x) :
    ∃ C, 0 ≤ C ∧ ∀ x, ‖potentialWeight g N s₁ s₂ x‖ ≤ C := by
  have hb : ∀ k, ∃ C, 0 ≤ C ∧ ∀ q ∈ (c k).domain, |potentialScalar g N s₁ s₂ k q| ≤ C := by
    intro k
    obtain ⟨w, hw, hwq⟩ := exists_continuousOn_potentialScalar hc g N hN hs₁ hs₂ hs₁pos hs₂pos k
    obtain ⟨C, hC⟩ := (c k).isCompact_coordinateClosure.exists_bound_of_continuousOn hw
    refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
    rw [hwq q hq]
    exact ((hC q ((c k).domain_subset_coordinateClosure (hc k) hq)).trans (le_max_left _ _))
  choose C hC0 hC using hb
  refine ⟨∑ k, C k, Finset.sum_nonneg fun k _ => hC0 k, fun x => ?_⟩
  by_cases hx : x ∈ (𝓡∂ 2).interior M
  · by_cases h : ∃ i, x ∈ (c i).source
    · obtain ⟨i, hi⟩ := h
      rw [potentialWeight_eq hc horient g N hN hs₁ hs₂ hi hx, Complex.norm_real, Real.norm_eq_abs]
      exact (hC i _ (sr_coordinates_mem_domain (hc i) hi hx)).trans
        (Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_univ i))
    · unfold potentialWeight potentialWeightInterior
      rw [piecewise_eq_of_mem _ _ _ hx, dite_eq_right_of_eq_false (eq_false h), norm_zero]
      exact Finset.sum_nonneg fun k _ => hC0 k
  · unfold potentialWeight
    rw [piecewise_eq_of_notMem _ _ _ hx, norm_zero]
    exact Finset.sum_nonneg fun k _ => hC0 k

/-! ### The bulk measure -/

/-- The density `ρₖ ∘ φₖ⁻¹ · √det gₖ` of the bulk measure in chart `k`. -/
def bulkChartDensity (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (k : ι) (q : ChartPlane) : ℝ :=
  ρ k ((c k).coordinates.symm q) * refDensity g k q

/-- **The bulk measure** `μ = ∑ₖ (φₖ⁻¹)_* (ρₖ √det gₖ dq|domainₖ)`: the area of `g`. -/
def bulkMeasure [MeasurableSpace M] (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) : Measure M :=
  ∑ k, pushDensityMeasure volume ((c k).domain : Set ChartPlane) (c k).coordinates.symm
    (bulkChartDensity g ρ k)

theorem continuousOn_bulkChartDensity (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (k : ι) :
    ContinuousOn (bulkChartDensity g ρ k) (c k).coordinateClosure :=
  ((ρ k).property.continuous.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse).mul
    (continuousOn_refDensity g k)

theorem bulkChartDensity_nonneg (g : SurfaceMetricInCharts c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (k : ι) (q : ChartPlane) :
    0 ≤ bulkChartDensity g ρ k q :=
  mul_nonneg (ρ.nonneg k _) (Real.sqrt_nonneg _)

include hc in
theorem isFiniteMeasure_bulkMeasure [MeasurableSpace M] [BorelSpace M]
    (g : SurfaceMetricInCharts c) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
    IsFiniteMeasure (bulkMeasure g ρ) :=
  isFiniteMeasure_finset_sum _ fun k => isFiniteMeasure_pushDensityMeasure
    (integrableOn_domain_of_continuousOn_coordinateClosure c hc k
      (continuousOn_bulkChartDensity g ρ k))

include hc horient in
/-- **Bulk representation.** `∫ W (G + i H) dμ = bulkPairingR G + i bulkPairingR H`. -/
theorem integral_bulkMeasure [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (G H : M → ℝ) (hG : Continuous G)
    (hH : Continuous H) :
    ∫ z, potentialWeight g N s₁ s₂ z * ((G z : ℂ) + Complex.I * (H z : ℂ)) ∂(bulkMeasure g ρ) =
      (bulkPairingR N s₁ s₂ ρ G : ℂ) + Complex.I * (bulkPairingR N s₁ s₂ ρ H : ℂ) := by
  set W := potentialWeight g N s₁ s₂
  have hWm : Measurable W :=
    measurable_potentialWeight hc horient hcover g N hN hs₁ hs₂ hs₁pos hs₂pos
  obtain ⟨CW, -, hCW⟩ := exists_norm_potentialWeight_le hc horient g N hN hs₁ hs₂ hs₁pos hs₂pos
  obtain ⟨CG, hCG⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨CH, hCH⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hFm : Measurable fun z => W z * ((G z : ℂ) + Complex.I * (H z : ℂ)) :=
    hWm.mul ((Complex.measurable_ofReal.comp hG.measurable).add
      (measurable_const.mul (Complex.measurable_ofReal.comp hH.measurable)))
  have hFb : ∀ z, ‖W z * ((G z : ℂ) + Complex.I * (H z : ℂ))‖ ≤ CW * (CG + CH) := by
    intro z
    rw [norm_mul]
    refine mul_le_mul (hCW z) ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
      ((norm_nonneg _).trans (hCW z))
    · rw [Complex.norm_real]; exact hCG z (mem_univ z)
    · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact hCH z (mem_univ z)
  have hsymm : ∀ k, ContinuousOn (c k).coordinates.symm ((c k).domain : Set ChartPlane) :=
    fun k => (c k).continuousOn_coordinateClosure_inverse.mono
      ((c k).domain_subset_coordinateClosure (hc k))
  have hr : ∀ k, ContinuousOn (bulkChartDensity g ρ k) ((c k).domain : Set ChartPlane) :=
    fun k => (continuousOn_bulkChartDensity g ρ k).mono ((c k).domain_subset_coordinateClosure (hc k))
  have hint : ∀ k ∈ (Finset.univ : Finset ι), Integrable
      (fun z => W z * ((G z : ℂ) + Complex.I * (H z : ℂ)))
      (pushDensityMeasure volume ((c k).domain : Set ChartPlane) (c k).coordinates.symm
        (bulkChartDensity g ρ k)) := by
    intro k _
    have := isFiniteMeasure_pushDensityMeasure (φ := (c k).coordinates.symm)
      (integrableOn_domain_of_continuousOn_coordinateClosure c hc k
        (continuousOn_bulkChartDensity g ρ k))
    exact Integrable.of_bound hFm.aestronglyMeasurable _ (Eventually.of_forall hFb)
  rw [bulkMeasure, integral_finsetSum_measure hint]
  have hterm : ∀ k, ∫ z, W z * ((G z : ℂ) + Complex.I * (H z : ℂ)) ∂(pushDensityMeasure volume
      ((c k).domain : Set ChartPlane) (c k).coordinates.symm (bulkChartDensity g ρ k)) =
      ((∫ q in ((c k).domain : Set ChartPlane), ρ k ((c k).coordinates.symm q) *
        ((chartPotential N s₁ k q - chartPotential N s₂ k q) * G ((c k).coordinates.symm q)) : ℝ)
        : ℂ) + Complex.I * ((∫ q in ((c k).domain : Set ChartPlane), ρ k ((c k).coordinates.symm q) *
        ((chartPotential N s₁ k q - chartPotential N s₂ k q) * H ((c k).coordinates.symm q)) : ℝ)
        : ℂ) := by
    intro k
    rw [integral_pushDensityMeasure (c k).domain.isOpen.measurableSet (hsymm k) (hr k)
      hFm.aestronglyMeasurable]
    have iG := (integrableOn_bulkPairing hc N hN hs₁ hs₂ hs₁pos hs₂pos ρ hG k).ofReal (𝕜 := ℂ)
    have iH := ((integrableOn_bulkPairing hc N hN hs₁ hs₂ hs₁pos hs₂pos ρ hH k).ofReal
      (𝕜 := ℂ)).const_mul Complex.I
    rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_const_mul]
    refine Eq.trans ?_ (integral_add iG iH)
    refine setIntegral_congr_fun (c k).domain.isOpen.measurableSet fun q hq => ?_
    obtain ⟨hxs, hxint⟩ := coordinates_symm_mem_source_interior (hc k) hq
    have hpos := (refDensity_pos g ((c k).domain_subset_coordinateClosure (hc k) hq)).ne'
    simp only [W]
    rw [max_eq_left (bulkChartDensity_nonneg g ρ k q),
      potentialWeight_eq hc horient g N hN hs₁ hs₂ hxs hxint,
      coordinates_coordinates_symm (hc k) hq, Complex.real_smul]
    simp only [bulkChartDensity, potentialScalar]
    have hposC : (refDensity g k q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpos
    push_cast
    field_simp
  simp only [hterm, bulkPairingR, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_pushDensityMeasure
#print axioms PLaplaceGenus.potentialScalar_compat
#print axioms PLaplaceGenus.potentialWeight_read
#print axioms PLaplaceGenus.measurable_potentialWeight
#print axioms PLaplaceGenus.continuousOn_potentialWeight
#print axioms PLaplaceGenus.exists_norm_potentialWeight_le
#print axioms PLaplaceGenus.isFiniteMeasure_bulkMeasure
#print axioms PLaplaceGenus.integral_bulkMeasure
