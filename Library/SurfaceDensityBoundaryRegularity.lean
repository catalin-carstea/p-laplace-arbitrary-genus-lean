import SurfaceFlatWeakDirichletJet
import SurfaceDensityStrongWeak
import SurfaceJetsFromSmooth
import SurfaceSmoothGradients
import SurfaceDensityBilinear
import SmoothConductivityReadings
import SurfaceInverseUniquenessInterface
import SurfaceSmoothDirichletSolvability
import SurfaceJetSobolev

/-!
# Boundary regularity for the linear anisotropic Dirichlet problem (A.1, step B2)

A weak solution `u` of `div (C ∇u) = 0` on the bordered surface, whose trace
is the trace of the Sobolev lift `φ` of a smooth surface function `f`, is
reduced to the zero-trace Poisson theory.

* `exists_smoothLiftForcing` : the readings `-(div (C ∇f)) / √det g`, taken
  with one-sided derivatives on the closed chart cores, are compatible
  (Piola identity `normalizedChartResidual_eq_on_overlap`), so they form an
  actual `SurfaceHolder` forcing.
* `surfaceDensity_smoothLift_reduction` : `T (u - φ) = 0` and `u - φ` solves
  the weak Poisson problem with that forcing, in the `chartReferenceForcing`
  format of `surfaceDensityPoisson_chart_flatBoundary_dirichletJet_of_zeroTrace`.
* `surfaceDensity_flatBoundary_dirichletJet_of_smoothLift` : `u - φ` agrees
  with a C²,α Dirichlet jet on a flat half ball at each physical boundary point.
* `surfaceDensity_flatBoundary_gradient_of_smoothLift` : the weak gradient of
  `u` has a representative continuous on the closed half ball.
* `surfaceDensity_gradient_continuousOn_core_of_smoothLift` : the weak gradient
  of `u` in each chart has a representative continuous on the whole closed chart
  core, the form consumed by `SameBoundaryCurrents`.

The reference metric only normalizes the forcing; its chart coefficients are
assumed smooth on the closed cores so that the normalized forcing is Hölder.
-/

noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function MeasureTheory TopologicalSpace Matrix TauCeti
open scoped NNReal ENNReal Manifold ContDiff BigOperators Gradient InnerProductSpace Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local notation "a" => toSobolevChartFamily c hc horient

/-- The closed-core covector reading of a surface function: the
one-sided differential of its chart reading within the closed core. -/
def smoothChartCovector (f : M → ℝ) (i : ι) (x : E) : Covector :=
  fun k => fderivWithin ℝ (f ∘ (c i).coordinates.symm) (c i).coordinateClosure x (e k)

include hc in
private theorem core_convex (i : ι) : Convex ℝ (c i).coordinateClosure := by
  rw [(c i).coordinateClosure_eq_closure_domain (hc i)]
  exact (c i).convex_domain.closure

include hc in
private theorem core_uniqueDiffOn (i : ι) : UniqueDiffOn ℝ (c i).coordinateClosure := by
  refine uniqueDiffOn_convex (core_convex c hc i) ?_
  rw [(c i).interior_coordinateClosure_eq_domain (hc i)]
  exact (c i).domain_nonempty

omit [T2Space M] in
include hc in
private theorem core_mem_nhds {i : ι} {x : E} (hx : x ∈ (c i).domain) :
    (c i).coordinateClosure ∈ 𝓝 x :=
  mem_of_superset ((c i).domain.isOpen.mem_nhds hx) ((c i).domain_subset_coordinateClosure (hc i))

include hc in
theorem contDiffOn_smoothChartCovector {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (i : ι) : ContDiffOn ℝ ∞ (smoothChartCovector c f i) (c i).coordinateClosure := by
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ (f ∘ (c i).coordinates.symm) (c i).coordinateClosure)
      (c i).coordinateClosure :=
    (contDiffOn_coordinateClosure_infty_of_contMDiff c hc hf i).fderivWithin
      (core_uniqueDiffOn c hc i) (by simp)
  exact contDiffOn_pi.2 fun k =>
    (ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp_contDiffOn hd

omit [T2Space M] in
include hc in
theorem smoothChartCovector_eq_of_mem_domain {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {i : ι} {x : E} (hx : x ∈ (c i).domain) :
    smoothChartCovector c f i x = surfaceChartCovector f (c i) x := by
  funext k
  simp only [smoothChartCovector, fderivWithin_of_mem_nhds (core_mem_nhds c hc hx),
    (c i).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc i) hf hx]
  rfl

include hc horient in
/-- The closed-core covector of a smooth function obeys the covector rule
on open chart overlaps. -/
theorem smoothChartCovector_change_coordinates {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (i j : ι) (x : E)
    (hx : x ∈ (c i).overlapInterior (c j)) :
    let φ := (a).transition i j
    smoothChartCovector c f j (φ.toFun x) =
      (φ.jacobianMatrix x)⁻¹ᵀ *ᵥ smoothChartCovector c f i x := by
  intro φ
  have hx' : x ∈ (a).overlapSource i j := hx
  have hdet : 0 < (φ.jacobianMatrix x).det := by
    rw [φ.jacobianMatrix_det]
    exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx')
  have hy : φ.toFun x ∈ (c j).domain := (a).target_le i j (φ.mapsTo hx')
  have hxi : x ∈ (c i).domain := (c i).overlapInterior_subset_domain (c j) (hc i) hx
  let B : (k : ι) → Set (c k).coordinateClosure := fun _ => ∅
  have hB : ∀ k (y : (c k).coordinateClosure), y ∈ B k → f ((c k).coordinates.symm y) = 0 :=
    fun _ _ h => h.elim
  let z := surfaceChartJetsOfSmooth c hc (α := 0) zero_le_one hf B hB
  have h : surfaceJetCovector c z j (φ.toFun x) =
      (φ.jacobianMatrix x)⁻¹ᵀ *ᵥ surfaceJetCovector c z i x :=
    surfaceJetCovector_change_coordinates c hc z i j hx hdet.ne'
  have h₁ := surfaceChartJetsOfSmooth_covector c hc zero_le_one hf B hB i
    ⟨x, (c i).domain_subset_coordinateClosure (hc i) hxi⟩
  have h₂ := surfaceChartJetsOfSmooth_covector c hc zero_le_one hf B hB j
    ⟨φ.toFun x, (c j).domain_subset_coordinateClosure (hc j) hy⟩
  rw [smoothChartCovector_eq_of_mem_domain c hc hf hy,
    smoothChartCovector_eq_of_mem_domain c hc hf hxi]
  change surfaceJetCovector c z i x = _ at h₁
  change surfaceJetCovector c z j (φ.toFun x) = _ at h₂
  rw [← h₁, ← h₂]
  exact h

/-- The conductivity flux field `C ∇f` of a smooth lift, read in a chart. -/
def smoothDensityFlux (C : SurfaceConductivityDensity c) (f : M → ℝ) (i : ι) (x : E) : E :=
  WithLp.toLp 2 (C.coeff i x *ᵥ smoothChartCovector c f i x)

include hc in
theorem contDiffOn_smoothDensityFlux {C : SurfaceConductivityDensity c} (hC : C.IsSmooth c)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (i : ι) :
    ContDiffOn ℝ ∞ (smoothDensityFlux c C f i) (c i).coordinateClosure := by
  have hv := contDiffOn_pi.1 (contDiffOn_smoothChartCovector c hc hf i)
  rw [contDiffOn_piLp 2]
  intro k
  simp only [smoothDensityFlux, PiLp.toLp_apply, mulVec, dotProduct]
  exact ContDiffOn.sum fun l _ => (hC i k l).mul (hv l)

include hc horient in
/-- The conductivity flux of a smooth lift is a vector density. -/
theorem smoothDensityFlux_change_coordinates (C : SurfaceConductivityDensity c) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (i j : ι) (x : E)
    (hx : x ∈ (c i).overlapInterior (c j)) :
    let φ := (a).transition i j
    WithLp.ofLp (smoothDensityFlux c C f j (φ.toFun x)) =
      (φ.jacobianMatrix x).det⁻¹ • (φ.jacobianMatrix x *ᵥ WithLp.ofLp (smoothDensityFlux c C f i x)) := by
  intro φ
  have hx' : x ∈ (a).overlapSource i j := hx
  have hdet : 0 < (φ.jacobianMatrix x).det := by
    rw [φ.jacobianMatrix_det]
    exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx')
  have hunit : IsUnit (φ.jacobianMatrix x).det := isUnit_iff_ne_zero.mpr hdet.ne'
  have hC : C.coeff j (φ.toFun x) = (φ.jacobianMatrix x).det⁻¹ •
      (φ.jacobianMatrix x * C.coeff i x * (φ.jacobianMatrix x)ᵀ) :=
    C.change_coordinates i j x hx
  have hv := smoothChartCovector_change_coordinates c hc horient hf i j x hx
  simp only [smoothDensityFlux]
  rw [hC, hv]
  set P := φ.jacobianMatrix x
  have hPP : Pᵀ * P⁻¹ᵀ = 1 := by
    rw [← transpose_mul, P.nonsing_inv_mul hunit, transpose_one]
  rw [smul_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hPP, Matrix.mul_one]

/-- One-sided chart divergence of the smooth flux on the closed core. -/
def smoothDensityDivergence (C : SurfaceConductivityDensity c) (f : M → ℝ) (i : ι) (x : E) : ℝ :=
  ∑ k : Fin 2, fderivWithin ℝ (fun y => smoothDensityFlux c C f i y k) (c i).coordinateClosure x (e k)

include hc in
theorem contDiffOn_smoothDensityDivergence {C : SurfaceConductivityDensity c} (hC : C.IsSmooth c)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (i : ι) :
    ContDiffOn ℝ ∞ (smoothDensityDivergence c C f i) (c i).coordinateClosure := by
  have hV := (contDiffOn_piLp 2).1 (contDiffOn_smoothDensityFlux c hc hC hf i)
  refine ContDiffOn.sum fun k _ => ?_
  exact (ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp_contDiffOn
    ((hV k).fderivWithin (core_uniqueDiffOn c hc i) (by simp))

omit [T2Space M] in
include hc in
theorem smoothDensityDivergence_eq_of_mem_domain (C : SurfaceConductivityDensity c) (f : M → ℝ)
    {i : ι} {x : E} (hx : x ∈ (c i).domain) :
    smoothDensityDivergence c C f i x = coordinateDivergence (smoothDensityFlux c C f i) x := by
  rw [coordinateDivergence_eq_sum]
  simp only [smoothDensityDivergence, fderivWithin_of_mem_nhds (core_mem_nhds c hc hx)]


variable [Fintype ι]

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem oneLT : (1 : ℝ≥0∞) < 2 := by norm_num
private theorem twoFinite : (2 : ℝ≥0∞) ≠ ⊤ := by simp
local notation "U" => SobolevChartFamily.compatibleSubmodule (p := 2) a twoFinite
local notation "T" => surfaceBoundaryTraceL c hc horient oneLT twoFinite

/-- The forcing reading `-(div (C ∇f)) / √det g` of a smooth lift on a
closed chart core, with one-sided derivatives on the core. -/
def smoothLiftForcingReading (reference : SurfaceMetricInCharts c)
    (C : SurfaceConductivityDensity c) (f : M → ℝ) (i : ι) (x : E) : ℝ :=
  -(smoothDensityDivergence c C f i x / Real.sqrt (reference.coeff i x).det)

omit [Fintype ι] in
include hc in
theorem contDiffOn_smoothLiftForcingReading (reference : SurfaceMetricInCharts c)
    (hRef : ∀ i k l, ContDiffOn ℝ ∞ (fun x => reference.coeff i x k l) (c i).coordinateClosure)
    {C : SurfaceConductivityDensity c} (hC : C.IsSmooth c)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (i : ι) :
    ContDiffOn ℝ ∞ (smoothLiftForcingReading c reference C f i) (c i).coordinateClosure := by
  have hR := (contDiffOn_det_two (hRef i)).sqrt (fun x hx => (reference.posDef i x hx).det_pos.ne')
  exact ((contDiffOn_smoothDensityDivergence c hc hC hf i).div hR
    (fun x hx => (Real.sqrt_pos.2 (reference.posDef i x hx).det_pos).ne')).neg

omit [Fintype ι] in
include hc horient in
/-- The normalized forcing readings of a smooth lift are compatible, hence
form an actual surface Hölder function. -/
theorem exists_smoothLiftForcing (hcover : (⋃ i, (c i).innerSource) = univ)
    {α : ℝ≥0} (hα : α ≤ 1) (reference : SurfaceMetricInCharts c)
    (hRef : ∀ i k l, ContDiffOn ℝ ∞ (fun x => reference.coeff i x k l) (c i).coordinateClosure)
    {C : SurfaceConductivityDensity c} (hC : C.IsSmooth c)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ F : SurfaceHolder c α, ∀ i (x : (c i).coordinateClosure),
      F.val i x = smoothLiftForcingReading c reference C f i x := by
  have hr := contDiffOn_smoothLiftForcingReading c hc reference hRef hC hf
  let G : ChartHolder α (fun i => (c i).coordinateClosure) := fun i =>
    holderOfContDiffOnCompactConvex (c i).isCompact_coordinateClosure (core_convex c hc i)
      ((hr i).of_le (by simp)) hα
  have hVd : ∀ k, DifferentiableOn ℝ (smoothDensityFlux c C f k) (c k).domain := fun k =>
    ((contDiffOn_smoothDensityFlux c hc hC hf k).mono
      ((c k).domain_subset_coordinateClosure (hc k))).differentiableOn (by simp)
  have hG : G ∈ SurfaceHolder c α := by
    apply (mem_surfaceHolder_iff_eq_on_interiorOverlaps c hcover G).mpr
    intro i j y hi hj hy
    simp only [G, holderOfContDiffOnCompactConvex_apply]
    let b := (c i).coordinates y
    have hb : b ∈ (c i).overlapInterior (c j) := ⟨y, ⟨⟨hi, hj⟩, hy⟩, rfl⟩
    have hb' : (c i).coordinateChange (c j) b = (c j).coordinates y := by
      change (c j).coordinates ((c i).coordinates.symm ((c i).coordinates y)) = _
      rw [(c i).coordinates.left_inv]
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).source_subset hi
    have hbi : b ∈ (c i).domain := (c i).overlapInterior_subset_domain (c j) (hc i) hb
    have hbj : (c j).coordinates y ∈ (c j).domain :=
      (c j).overlapInterior_subset_domain (c i) (hc j) ⟨y, ⟨⟨hj, hi⟩, hy⟩, rfl⟩
    have hres := normalizedChartResidual_eq_on_overlap c hc horient reference
      (smoothDensityFlux c C f) hVd (smoothDensityFlux_change_coordinates c hc horient C hf) i j b hb
    rw [hb'] at hres
    change smoothLiftForcingReading c reference C f i b =
      smoothLiftForcingReading c reference C f j ((c j).coordinates y)
    unfold smoothLiftForcingReading
    rw [smoothDensityDivergence_eq_of_mem_domain c hc C f hbi,
      smoothDensityDivergence_eq_of_mem_domain c hc C f hbj]
    unfold normalizedChartResidual at hres
    rw [hres]
  exact ⟨⟨G, hG⟩, fun i x => rfl⟩

include hc horient in
/-- The weak flux of a smooth lift against trace-zero tests is the
classical forcing `-(div (C ∇f))`, written in the reference-volume format. -/
theorem surfaceDensityFlux_smoothLift [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (reference : SurfaceMetricInCharts c)
    {C : SurfaceConductivityDensity c} (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (φ : U)
    (hφ : ∀ i, (W1p.value (φ.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm)
    {α : ℝ≥0} (F : SurfaceHolder c α)
    (hF : ∀ i (x : (c i).coordinateClosure), F.val i x = smoothLiftForcingReading c reference C f i x)
    (w : U) (hw : T w = 0) :
    surfaceDensityFlux hc horient C ρ φ.val w.val = ∑ i, ∫ x,
      chartReferenceForcing reference ρ F i x * W1p.value (w.val i) x ∂(a).chartMeasure i := by
  obtain ⟨L₀, hL₀⟩ := exists_surfaceVolumeForcingL hc horient reference ρ F
  have hgrad := gradient_smoothAtlasSection_ae c hc horient twoFinite hf φ hφ
  have hu : ∀ i, ∀ᵐ q ∂(a).chartMeasure i,
      WithLp.ofLp (W1p.gradient (φ.val i) q) = smoothChartCovector c f i q := by
    intro i
    filter_upwards [hgrad i, ae_restrict_mem (μ := (volume : Measure E))
      (c i).domain.isOpen.measurableSet] with q hq hqd
    rw [hq, smoothChartCovector_eq_of_mem_domain c hc hf hqd]
  have hJ : ∀ i, DifferentiableOn ℝ
      (fun x => WithLp.toLp 2 (C.coeff i x *ᵥ smoothChartCovector c f i x)) (c i).domain :=
    fun i => ((contDiffOn_smoothDensityFlux c hc hC hf i).mono
      ((c i).domain_subset_coordinateClosure (hc i))).differentiableOn (by simp)
  have hR : ∀ i, ContinuousOn (smoothDensityDivergence c C f i) (c i).domain := fun i =>
    (contDiffOn_smoothDensityDivergence c hc hC hf i).continuousOn.mono
      ((c i).domain_subset_coordinateClosure (hc i))
  have hdiv : ∀ i q, q ∈ (c i).domain →
      coordinateDivergence (fun x => WithLp.toLp 2 (C.coeff i x *ᵥ smoothChartCovector c f i x)) q =
        smoothDensityDivergence c C f i q :=
    fun i q hq => (smoothDensityDivergence_eq_of_mem_domain c hc C f hq).symm
  have hL : ∀ w : U, (-L₀) w = ∑ i, ∫ x, ρ i ((c i).coordinates.symm x) *
      smoothDensityDivergence c C f i x * W1p.value (w.val i) x ∂(a).chartMeasure i := by
    intro w
    rw [_root_.neg_apply, hL₀, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
      with x hx
    have hxK := (c i).domain_subset_coordinateClosure (hc i) hx
    have hpos : Real.sqrt (reference.coeff i x).det ≠ 0 :=
      (Real.sqrt_pos.2 (reference.posDef i x hxK).det_pos).ne'
    simp only [chartReferenceForcing, domainRead_of_mem _ _ hxK, hF i ⟨x, hxK⟩,
      smoothLiftForcingReading]
    field_simp
  have h := surfaceDensityWeak_forcing_of_coordinateDivergence c hc horient C reference ρ hρ hcover
    φ (smoothChartCovector c f) hu hJ (smoothDensityDivergence c C f) hR hdiv (-L₀) hL w hw
  rw [h, _root_.neg_apply, neg_neg, hL₀]

include hc horient in
/-- **Reduction to zero trace.** If `u` is a weak solution whose trace is the
trace of a smooth lift `φ` of `f`, then `u - φ` has zero trace and solves the
weak Poisson problem whose forcing is the classical `-(div (C ∇f))`, in the
`SurfaceHolder`/`chartReferenceForcing` format of the zero-trace theory. -/
theorem surfaceDensity_smoothLift_reduction [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) {α : ℝ≥0} (hα : α ≤ 1)
    (reference : SurfaceMetricInCharts c)
    (hRef : ∀ i k l, ContDiffOn ℝ ∞ (fun x => reference.coeff i x k l) (c i).coordinateClosure)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u φ : U)
    (hu : ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hφ : ∀ i, (W1p.value (φ.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm)
    (htrace : T u = T φ) :
    ∃ F : SurfaceHolder c α,
      (∀ i (x : (c i).coordinateClosure), F.val i x = smoothLiftForcingReading c reference C f i x) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun y => -(Real.sqrt (reference.coeff i y).det *
        domainRead (c i).coordinateClosure (F.val i) y)) (c i).coordinateClosure) ∧
      T (u - φ) = 0 ∧
      ∀ w : (T).ker, surfaceDensityFlux hc horient C ρ (u - φ).val (w : U).val =
        -(∑ i, ∫ x, chartReferenceForcing reference ρ F i x *
          W1p.value ((w : U).val i) x ∂(a).chartMeasure i) := by
  obtain ⟨F, hF⟩ := exists_smoothLiftForcing c hc horient hcover hα reference hRef hC hf
  refine ⟨F, hF, fun i => ?_, by rw [map_sub, htrace, sub_self], fun w => ?_⟩
  · refine (contDiffOn_smoothDensityDivergence c hc hC hf i).congr fun y hy => ?_
    have hpos : Real.sqrt (reference.coeff i y).det ≠ 0 :=
      (Real.sqrt_pos.2 (reference.posDef i y hy).det_pos).ne'
    rw [domainRead_of_mem _ _ hy, hF i ⟨y, hy⟩]
    unfold smoothLiftForcingReading
    field_simp
  · obtain ⟨σ, hσ, hσpos, hσco⟩ := exists_surfaceDensityWeight hc horient C ρ hρ
    obtain ⟨B, hB⟩ := exists_surfaceDensityBilinear hc horient C reference hσ hσpos hσco ρ hρ
    have hw : T (w : U) = 0 := w.property
    have hφw := surfaceDensityFlux_smoothLift c hc horient hcover reference hC ρ hρ hf φ hφ F hF
      (w : U) hw
    rw [← hB, show (u - φ).val = u.val - φ.val from rfl, map_sub,
      _root_.sub_apply, hB, hB, hu (w : U) hw, hφw, zero_sub]


include hc horient in
/-- **Boundary C²,α regularity, jet form.** Under the hypotheses of the
reduction, `u - φ` agrees with a C²,α Dirichlet jet on a flat half ball
around every physical boundary point of an inner chart source. -/
theorem surfaceDensity_flatBoundary_dirichletJet_of_smoothLift [CompactSpace M]
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (reference : SurfaceMetricInCharts c)
    (hRef : ∀ i k l, ContDiffOn ℝ ∞ (fun x => reference.coeff i x k l) (c i).coordinateClosure)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u φ : U)
    (hu : ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hφ : ∀ i, (W1p.value (φ.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm)
    (htrace : T u = T φ)
    (j : ι) (x : M) (hx : x ∈ (c j).innerSource) (hxB : x ∈ (𝓡∂ 2).boundary M) :
    let q : E := ((c j).chart x).val
    ∃ r > 0, shiftedFlatHalfBallOpen 0 q r ⊆ (c j).domain ∧
      ∃ J : dirichletGraph (F := ℝ) α (shiftedFlatHalfBallCore 0 q r) (shiftedFlatHalfBallOpen 0 q r)
          {y | (y : E) ∈ ball q r ∧ (y : E) 0 = 0},
        domainRead (shiftedFlatHalfBallCore 0 q r) (⇑J.val.1)
          =ᵐ[volume.restrict (shiftedFlatHalfBallOpen 0 q r)] (W1p.value ((u - φ).val j) : E → ℝ) := by
  obtain ⟨F, _, hF2, hT, hw⟩ := surfaceDensity_smoothLift_reduction c hc horient hcover hα₁.le
    reference hRef C hC ρ hρ u φ hu hf hφ htrace
  exact surfaceDensityPoisson_chart_flatBoundary_dirichletJet_of_zeroTrace hc horient hα hα₁
    reference C hcover ρ hρ F (u - φ) hw hT j x hx hxB
    (fun k l => (hC j k l).of_le (by simp)) ((hF2 j).of_le (by simp))

omit [T2Space M] [Fintype ι] in
/-- A Sobolev function agreeing on an open set with the value of a closed
jet has the stored jet gradient as its weak gradient there. -/
theorem gradient_ae_eq_of_dirichletGraph {Ω : Opens E} {O S : Set E} (hO : IsOpen O)
    (hOΩ : O ⊆ Ω) (hOS : O ⊆ S) (hS : IsCompact S) {α : ℝ≥0} {B : Set S}
    (J : dirichletGraph (F := ℝ) α S O B) (w : W1p volume Ω 2)
    (hw : domainRead S J.val.1 =ᵐ[volume.restrict O] W1p.value w) :
    ∀ᵐ y ∂volume.restrict O,
      WithLp.ofLp (W1p.gradient w y) = fun k => domainRead S J.val.2.1 y (e k) := by
  let Ω' : Opens E := ⟨O, hO⟩
  have hle : Ω' ≤ Ω := hOΩ
  let g := domainRead S J.val.1
  let G : E → E := fun y => (InnerProductSpace.toDual ℝ E).symm (domainRead S J.val.2.1 y)
  have hg : ContDiffOn ℝ 1 g O := (dirichletGraph_contDiffOn α S hO hOS B J).of_le (by norm_num)
  have hcg : ContinuousOn g S := continuousOn_domainRead _ _
  have hcG : ContinuousOn G S :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn (continuousOn_domainRead _ _)
  have hgp : MemLp g 2 (volume.restrict O) :=
    hcg.memLp_restrict_of_subset_isCompact hS hO.measurableSet hOS 2
  have hGp : MemLp G 2 (volume.restrict O) :=
    hcG.memLp_restrict_of_subset_isCompact hS hO.measurableSet hOS 2
  have he : G =ᵐ[volume.restrict O] ∇ g := by
    filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
    change (InnerProductSpace.toDual ℝ E).symm (domainRead S J.val.2.1 y) = ∇ g y
    rw [← dirichletGraph_fderiv α S O B J hy, ← toDual_gradient]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply _
  obtain ⟨V, hV, hgV⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := volume)
    (Omega := Ω') hg hgp (hGp.ae_eq he)
  have hres : W1p.restrictL hle w = V := by
    apply W1p.ext_value
    apply Lp.ext
    exact (W1p.value_restrictL_ae hle w).trans (hw.symm.trans hV.symm)
  have hgw : (W1p.gradient w : E → E) =ᵐ[volume.restrict O] (W1p.gradient V : E → E) := by
    rw [← hres]
    exact (W1p.gradient_restrictL_ae hle w).symm
  filter_upwards [hgw, hgV, he] with y hy hy' hy''
  rw [hy, hy', ← hy'']
  funext k
  change WithLp.ofLp (G y) k = domainRead S J.val.2.1 y (e k)
  rw [← EuclideanSpace.inner_basisFun_real]
  change (InnerProductSpace.toDual ℝ E (G y)) (e k) = _
  rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]


include hc horient in
/-- **Boundary regularity of the linear anisotropic Dirichlet problem (B2).**
Let `u` be a weak solution of `div (C ∇u) = 0` whose trace is the trace of
the Sobolev lift `φ` of a smooth surface function `f`. Near every physical
boundary point of an inner chart source, the weak gradient of `u` has a
representative continuous up to the flat boundary on a closed half ball. -/
theorem surfaceDensity_flatBoundary_gradient_of_smoothLift [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (reference : SurfaceMetricInCharts c)
    (hRef : ∀ i k l, ContDiffOn ℝ ∞ (fun x => reference.coeff i x k l) (c i).coordinateClosure)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u φ : U)
    (hu : ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hφ : ∀ i, (W1p.value (φ.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm)
    (htrace : T u = T φ)
    (j : ι) (x : M) (hx : x ∈ (c j).innerSource) (hxB : x ∈ (𝓡∂ 2).boundary M) :
    let q : E := ((c j).chart x).val
    ∃ r > 0, shiftedFlatHalfBallOpen 0 q r ⊆ (c j).domain ∧
      ∃ v : E → Covector, ContinuousOn v (shiftedFlatHalfBallCore 0 q r) ∧
        ∀ᵐ y ∂volume.restrict (shiftedFlatHalfBallOpen 0 q r),
          WithLp.ofLp (W1p.gradient (u.val j) y) = v y := by
  intro q
  obtain ⟨r, hr, hsub, J, hJ⟩ := surfaceDensity_flatBoundary_dirichletJet_of_smoothLift c hc horient
    (α := 1 / 2) (by norm_num) (by norm_num) hcover reference hRef C hC ρ hρ u φ hu hf hφ htrace
    j x hx hxB
  let O := shiftedFlatHalfBallOpen 0 q r
  let S := shiftedFlatHalfBallCore 0 q r
  have hq : q 0 = 0 :=
    (surfaceBoundaryPoint_iff_chart_zero (hc j) ((c j).mem_innerSource_iff.mp hx).1).1 hxB
  have hO : IsOpen O := isOpen_shiftedFlatHalfBallOpen 0 q r
  have hOS : O ⊆ S := shiftedFlatHalfBallOpen_subset_core 0 q r
  have hScl : S = closure O := (closure_shiftedFlatHalfBallOpen hq hr).symm
  have hS : IsCompact S := (isCompact_closedBall q r).of_isClosed_subset
    (hScl ▸ isClosed_closure) inter_subset_left
  have hSK : S ⊆ (c j).coordinateClosure := by
    rw [hScl, (c j).coordinateClosure_eq_closure_domain (hc j)]
    exact closure_mono hsub
  have hgJ := gradient_ae_eq_of_dirichletGraph hO hsub hOS hS J ((u - φ).val j) hJ
  have hgrad := gradient_smoothAtlasSection_ae c hc horient twoFinite hf φ hφ j
  have hsplit : u.val j = (u - φ).val j + φ.val j := by
    change u.val j = (u.val - φ.val) j + φ.val j
    rw [Pi.sub_apply, sub_add_cancel]
  have hadd : (W1p.gradient (u.val j) : E → E) =ᵐ[volume.restrict ((c j).domain : Set E)]
      (W1p.gradient ((u - φ).val j) : E → E) + (W1p.gradient (φ.val j) : E → E) := by
    rw [hsplit, map_add]
    exact Lp.coeFn_add _ _
  refine ⟨r, hr, hsub, fun y => (fun k => domainRead S J.val.2.1 y (e k)) +
    smoothChartCovector c f j y, ?_, ?_⟩
  · refine ContinuousOn.add ?_ ((contDiffOn_smoothChartCovector c hc hf j).continuousOn.mono hSK)
    exact continuousOn_pi.mpr fun k =>
      ((ContinuousLinearMap.apply ℝ ℝ (e k)).continuous.comp_continuousOn
        (continuousOn_domainRead _ _))
  · filter_upwards [hgJ, ae_restrict_of_ae_restrict_of_subset hsub hgrad,
      ae_restrict_of_ae_restrict_of_subset hsub hadd, ae_restrict_mem hO.measurableSet]
      with y hy₁ hy₂ hy₃ hy
    rw [hy₃, Pi.add_apply, WithLp.ofLp_add]; erw [hy₁, hy₂]; rw [
      smoothChartCovector_eq_of_mem_domain c hc hf (hsub hy)]


include hc horient in
/-- **Boundary regularity up to the closed chart cores.** Under the same
hypotheses the weak gradient of `u` in every chart has a representative
continuous on the whole closed chart core, which is the form consumed by
`SameBoundaryCurrents`. -/
theorem surfaceDensity_gradient_continuousOn_core_of_smoothLift [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (reference : SurfaceMetricInCharts c)
    (hRef : ∀ i k l, ContDiffOn ℝ ∞ (fun x => reference.coeff i x k l) (c i).coordinateClosure)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u φ : U)
    (hu : ∀ w : U, T w = 0 → surfaceDensityFlux hc horient C ρ u.val w.val = 0)
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (hφ : ∀ i, (W1p.value (φ.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm)
    (htrace : T u = T φ) (j : ι) :
    ∃ v : E → Covector, ContinuousOn v (c j).coordinateClosure ∧
      ∀ᵐ q ∂(a).chartMeasure j, WithLp.ofLp (W1p.gradient (u.val j) q) = v q := by
  obtain ⟨F, _, hF2, hT, hw⟩ := surfaceDensity_smoothLift_reduction c hc horient hcover
    (α := 1 / 2) (by norm_num) reference hRef C hC ρ hρ u φ hu hf hφ htrace
  obtain ⟨z, hz⟩ := exists_surfaceDirichletJet_of_smoothDensityPoisson c hc horient
    (α := 1 / 2) (by norm_num) (by norm_num) reference C hcover ρ hρ F (u - φ) hT hw hC hF2
  obtain ⟨w, hwv, hwg⟩ := exists_chartSobolev_of_surfaceJet c hc (p := 2) z j
  have hzw : (u - φ).val j = w := W1p.ext_value (Lp.ext ((hz j).trans hwv.symm))
  have hgrad := gradient_smoothAtlasSection_ae c hc horient twoFinite hf φ hφ j
  have hsplit : u.val j = (u - φ).val j + φ.val j := by
    change u.val j = (u.val - φ.val) j + φ.val j
    rw [Pi.sub_apply, sub_add_cancel]
  have hadd : (W1p.gradient (u.val j) : E → E) =ᵐ[volume.restrict ((c j).domain : Set E)]
      (W1p.gradient ((u - φ).val j) : E → E) + (W1p.gradient (φ.val j) : E → E) := by
    rw [hsplit, map_add]
    exact Lp.coeFn_add _ _
  refine ⟨fun y => surfaceJetCovector c z j y + smoothChartCovector c f j y, ?_, ?_⟩
  · refine ContinuousOn.add ?_ (contDiffOn_smoothChartCovector c hc hf j).continuousOn
    unfold surfaceJetFirst
    exact continuousOn_pi.mpr fun k =>
      ((ContinuousLinearMap.apply ℝ ℝ (e k)).continuous.comp_continuousOn
        (continuousOn_domainRead _ _))
  · filter_upwards [hwg, hgrad, hadd, ae_restrict_mem (μ := (volume : Measure E))
      (c j).domain.isOpen.measurableSet] with y hy₁ hy₂ hy₃ hy
    rw [hy₃, Pi.add_apply, WithLp.ofLp_add, hzw]; erw [hy₁, hy₂]; rw [
      smoothChartCovector_eq_of_mem_domain c hc hf hy]

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceDensity_smoothLift_reduction
#print axioms PLaplaceGenus.DirichletHolder.surfaceDensity_flatBoundary_dirichletJet_of_smoothLift
#print axioms PLaplaceGenus.DirichletHolder.surfaceDensity_flatBoundary_gradient_of_smoothLift
#print axioms PLaplaceGenus.DirichletHolder.surfaceDensity_gradient_continuousOn_core_of_smoothLift
