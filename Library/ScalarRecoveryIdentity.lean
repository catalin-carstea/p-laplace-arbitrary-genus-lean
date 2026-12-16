import FixedFactorBridge

/-!
# Lemma 11 for smooth classical solutions, real and complex

* `surfaceDensityWeak_of_smooth_classical` : a smooth `v` with `div(C∇v) = 0` classically on
  every open chart half ball is (the representative of) a weak solution.
* `boundaryMeasureIdentity_classical` : Lemma 11 for smooth classical solutions `vⱼ` of
  `div(Cⱼ∇vⱼ) = 0`, `uⱼ = sⱼ vⱼ`, without Sobolev data.
* `bulkPairing`, `facePairing` : the two sides of `eq:measure` for complex functions,
  in chart form with the partition `ρ`.
* `boundaryMeasureIdentity_complex` : Lemma 11 for complex solutions
  `uⱼ = sⱼ (vⱼ + i wⱼ)`, by bilinearity.
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem sr_two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
private theorem sr_one_lt_two : (1 : ℝ≥0∞) < 2 := by norm_num

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := (2 : ℝ≥0∞)) a sr_two_ne_top
local notation "T" => surfaceBoundaryTraceL c hc horient (p := (2 : ℝ≥0∞)) sr_one_lt_two sr_two_ne_top

include hc horient in
/-- A smooth classical solution of `div(C∇v) = 0` is a weak solution. -/
theorem surfaceDensityWeak_of_smooth_classical [CompactSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {v : M → ℝ} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v)
    (hdiv : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C.coeff k x *ᵥ surfaceChartCovector v (c k) x) q = 0) :
    ∃ v' : V, (∀ i, (W1p.value (v'.1 i) : ChartPlane → ℝ)
        =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)] v ∘ (c i).coordinates.symm) ∧
      ∀ w : V, T w = 0 → surfaceDensityFlux hc horient C ρ v'.val w.val = 0 := by
  obtain ⟨v', hv', -⟩ := existsUnique_smoothAtlasSection c hc horient (p := 2)
    ENNReal.ofNat_ne_top hv
  refine ⟨v', hv', ?_⟩
  let g : SurfaceMetricInCharts c := (exists_surfaceMetricInCharts hc).some
  have hgrad := gradient_smoothAtlasSection_ae c hc horient (p := 2) ENNReal.ofNat_ne_top hv v' hv'
  have hu : ∀ i, ∀ᵐ q ∂(a).chartMeasure i,
      WithLp.ofLp (W1p.gradient (v'.val i) q) = DirichletHolder.smoothChartCovector c v i q := by
    intro i
    filter_upwards [hgrad i, ae_restrict_mem (μ := (volume : Measure ChartPlane))
      (c i).domain.isOpen.measurableSet] with q hq hqd
    rw [hq, DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hv hqd]
  have hJ : ∀ i, DifferentiableOn ℝ
      (fun x => WithLp.toLp 2 (C.coeff i x *ᵥ DirichletHolder.smoothChartCovector c v i x))
      (c i).domain :=
    fun i => ((DirichletHolder.contDiffOn_smoothDensityFlux c hc hC hv i).mono
      ((c i).domain_subset_coordinateClosure (hc i))).differentiableOn (by simp)
  have hdiv' : ∀ i q, q ∈ (c i).domain → coordinateDivergence
      (fun x => WithLp.toLp 2 (C.coeff i x *ᵥ DirichletHolder.smoothChartCovector c v i x)) q
        = 0 := by
    intro i q hq
    rw [coordinateDivergence_eq_sum, ← hdiv i q hq]
    unfold chartDivergence
    refine Finset.sum_congr rfl fun l _ => ?_
    have hev : (fun y => (WithLp.toLp 2 (C.coeff i y *ᵥ
        DirichletHolder.smoothChartCovector c v i y) : ChartPlane) l) =ᶠ[𝓝 q]
        fun y => (C.coeff i y *ᵥ surfaceChartCovector v (c i) y) l := by
      filter_upwards [(c i).domain.isOpen.mem_nhds hq] with y hy
      rw [DirichletHolder.smoothChartCovector_eq_of_mem_domain c hc hv hy]
    rw [hev.fderiv_eq, EuclideanSpace.basisFun_apply]
  exact DirichletHolder.surfaceDensityWeak_of_coordinateDivergence c hc horient C g ρ hρ hcover
    v' (DirichletHolder.smoothChartCovector c v) hu hJ hdiv'

include hc horient in
set_option maxHeartbeats 1000000 in
/-- **Lemma 11 for smooth classical solutions.** -/
theorem boundaryMeasureIdentity_classical [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {v₁ v₂ : M → ℝ} (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁) (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂)
    (hdiv₁ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0)
    (hdiv₂ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0)
    {u₁ u₂ : M → ℝ} (hu₁ : ∀ x, u₁ x = s₁ x * v₁ x) (hu₂ : ∀ x, u₂ x = s₂ x * v₂ x) :
    (∑ k, ∫ q in ((c k).domain : Set ChartPlane),
        ρ k ((c k).coordinates.symm q) *
          ((chartPotential N s₁ k q - chartPotential N s₂ k q) *
            u₁ ((c k).coordinates.symm q) * u₂ ((c k).coordinates.symm q))) =
      -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (u₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
            u₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) /
            s₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
            ((N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
              (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
                surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0)) := by
  have hC₁s := hC₁.isSmooth hc hN hs₁
  have hC₂s := hC₂.isSmooth hc hN hs₂
  obtain ⟨v₁', hrep₁, hweak₁⟩ :=
    surfaceDensityWeak_of_smooth_classical hc horient hcover C₁ hC₁s ρ hρ hv₁ hdiv₁
  obtain ⟨v₂', hrep₂, hweak₂⟩ :=
    surfaceDensityWeak_of_smooth_classical hc horient hcover C₂ hC₂s ρ hρ hv₂ hdiv₂
  exact boundaryMeasureIdentity hc horient hcover root hroot N hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂
    hDN ρ hρ hv₁ hv₂ v₁' v₂' hrep₁ hrep₂ hweak₁ hweak₂ hdiv₁ hdiv₂ hu₁ hu₂

/-- Bulk side of `eq:measure` against a real function `g` (the chart reading of
`∫_M W g dV_g`). -/
def bulkPairingR (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (g : M → ℝ) : ℝ :=
  ∑ k, ∫ q in ((c k).domain : Set ChartPlane), ρ k ((c k).coordinates.symm q) *
    ((chartPotential N s₁ k q - chartPotential N s₂ k q) * g ((c k).coordinates.symm q))

/-- Boundary side of `eq:measure` against a real function `g` (the chart reading of
`∫_{∂M} b g dS`). -/
def facePairingR (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (g : M → ℝ) : ℝ :=
  -∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius},
    ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
      (g ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) /
        s₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
        ((N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
          (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0))

include hc in
theorem integrableOn_bulkPairing (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {g : M → ℝ} (hg : Continuous g) (k : ι) :
    IntegrableOn (fun q => ρ k ((c k).coordinates.symm q) *
      ((chartPotential N s₁ k q - chartPotential N s₂ k q) * g ((c k).coordinates.symm q)))
      ((c k).domain : Set ChartPlane) := by
  have i1 := integrableOn_domain_mul_chartDivergence hc N hN hs₁
    (θ := fun x => ρ k x * g x / s₁ x)
    (((ρ k).property.continuous.mul hg).div hs₁.continuous fun x => (hs₁pos x).ne') k
  have i2 := integrableOn_domain_mul_chartDivergence hc N hN hs₂
    (θ := fun x => ρ k x * g x / s₂ x)
    (((ρ k).property.continuous.mul hg).div hs₂.continuous fun x => (hs₂pos x).ne') k
  refine (i1.sub i2).congr_fun (fun q _ => ?_) (c k).domain.isOpen.measurableSet
  simp only [Pi.sub_apply, chartPotential]
  ring

include hc in
theorem integrableOn_facePairing [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {g : M → ℝ} (hg : Continuous g) (k : ι) :
    IntegrableOn (fun y => ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
      (g ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) /
        s₁ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
        ((N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
          (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0)))
      {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius} := by
  have hm : Continuous (fun p : Mat₂ × Covector => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hcur : ∀ {f : M → ℝ}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f →
      ContinuousOn (fun p => (N.coeff k p *ᵥ surfaceChartCovector f (c k) p) 0)
        (c k).coordinateClosure := fun hf =>
    (continuous_apply (0 : Fin 2)).comp_continuousOn (hm.comp_continuousOn
      ((N.continuousOn k).prodMk (surfaceChartCovector_continuousOn _ hf (c k) (hc k))))
  have hval : ∀ {f : M → ℝ}, Continuous f →
      ContinuousOn (fun p => f ((c k).coordinates.symm p)) (c k).coordinateClosure := fun hf =>
    hf.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse
  have hF : ContinuousOn (fun p => g ((c k).coordinates.symm p) / s₁ ((c k).coordinates.symm p) *
      ((N.coeff k p *ᵥ surfaceChartCovector s₁ (c k) p) 0 -
        (N.coeff k p *ᵥ surfaceChartCovector s₂ (c k) p) 0)) (c k).coordinateClosure :=
    ((hval hg).div (hval hs₁.continuous) fun p _ => (hs₁pos _).ne').mul ((hcur hs₁).sub (hcur hs₂))
  exact integrableOn_face k (ρ k).property.continuous (hρ k) hF

include hc in
theorem bulkPairingR_sub (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {g h : M → ℝ} (hg : Continuous g)
    (hh : Continuous h) :
    bulkPairingR N s₁ s₂ ρ (fun x => g x - h x) =
      bulkPairingR N s₁ s₂ ρ g - bulkPairingR N s₁ s₂ ρ h := by
  unfold bulkPairingR
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_sub (integrableOn_bulkPairing hc N hN hs₁ hs₂ hs₁pos hs₂pos ρ hg k)
    (integrableOn_bulkPairing hc N hN hs₁ hs₂ hs₁pos hs₂pos ρ hh k)]
  congr 1; funext q; ring

include hc in
theorem bulkPairingR_add (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {g h : M → ℝ} (hg : Continuous g)
    (hh : Continuous h) :
    bulkPairingR N s₁ s₂ ρ (fun x => g x + h x) =
      bulkPairingR N s₁ s₂ ρ g + bulkPairingR N s₁ s₂ ρ h := by
  unfold bulkPairingR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (integrableOn_bulkPairing hc N hN hs₁ hs₂ hs₁pos hs₂pos ρ hg k)
    (integrableOn_bulkPairing hc N hN hs₁ hs₂ hs₁pos hs₂pos ρ hh k)]
  congr 1; funext q; ring

include hc in
theorem facePairingR_sub [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {g h : M → ℝ} (hg : Continuous g) (hh : Continuous h) :
    facePairingR N s₁ s₂ ρ (fun x => g x - h x) =
      facePairingR N s₁ s₂ ρ g - facePairingR N s₁ s₂ ρ h := by
  unfold facePairingR
  rw [neg_sub_neg, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_sub (integrableOn_facePairing hc N hs₁ hs₂ hs₁pos ρ hρ hh k)
    (integrableOn_facePairing hc N hs₁ hs₂ hs₁pos ρ hρ hg k), ← integral_neg]
  congr 1; funext y; ring

include hc in
theorem facePairingR_add [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {g h : M → ℝ} (hg : Continuous g) (hh : Continuous h) :
    facePairingR N s₁ s₂ ρ (fun x => g x + h x) =
      facePairingR N s₁ s₂ ρ g + facePairingR N s₁ s₂ ρ h := by
  unfold facePairingR
  rw [← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (integrableOn_facePairing hc N hs₁ hs₂ hs₁pos ρ hρ hg k)
    (integrableOn_facePairing hc N hs₁ hs₂ hs₁pos ρ hρ hh k)]
  congr 1; funext y; ring

include hc horient in
/-- Lemma 11 for the product of smooth classical solutions, in pairing form. -/
theorem bulkPairingR_eq_facePairingR_product [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {v₁ v₂ : M → ℝ} (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁) (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂)
    (hdiv₁ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0)
    (hdiv₂ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0) :
    bulkPairingR N s₁ s₂ ρ (fun x => s₁ x * v₁ x * (s₂ x * v₂ x)) =
      facePairingR N s₁ s₂ ρ (fun x => s₁ x * v₁ x * (s₂ x * v₂ x)) := by
  have I := boundaryMeasureIdentity_classical hc horient hcover root hroot N hN hs₁ hs₂ hs₁pos
    hs₂pos hs₀ hC₁ hC₂ hDN ρ hρ hv₁ hv₂ hdiv₁ hdiv₂ (u₁ := fun x => s₁ x * v₁ x)
    (u₂ := fun x => s₂ x * v₂ x) (fun _ => rfl) (fun _ => rfl)
  unfold bulkPairingR facePairingR
  rw [← I]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1; funext q; ring

include hc horient in
/-- **Lemma 11 for complex solutions.** For `u₁ = s₁ (v₁ + i w₁)` and `u₂ = s₂ (v₂ + i w₂)` with
`vⱼ, wⱼ` smooth classical solutions of `div(Cⱼ∇·) = 0`, the real and imaginary parts of
`u₁u₂` satisfy the identity. -/
theorem boundaryMeasureIdentity_complex [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {v₁ w₁ v₂ w₂ : M → ℝ} (hv₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₁)
    (hw₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w₁) (hv₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v₂)
    (hw₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ w₂)
    (hdv₁ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector v₁ (c k) x) q = 0)
    (hdw₁ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₁.coeff k x *ᵥ surfaceChartCovector w₁ (c k) x) q = 0)
    (hdv₂ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector v₂ (c k) x) q = 0)
    (hdw₂ : ∀ k, ∀ q ∈ (c k).domain,
      chartDivergence (fun x => C₂.coeff k x *ᵥ surfaceChartCovector w₂ (c k) x) q = 0) :
    bulkPairingR N s₁ s₂ ρ (fun x => s₁ x * v₁ x * (s₂ x * v₂ x) - s₁ x * w₁ x * (s₂ x * w₂ x)) =
      facePairingR N s₁ s₂ ρ
        (fun x => s₁ x * v₁ x * (s₂ x * v₂ x) - s₁ x * w₁ x * (s₂ x * w₂ x)) ∧
    bulkPairingR N s₁ s₂ ρ (fun x => s₁ x * v₁ x * (s₂ x * w₂ x) + s₁ x * w₁ x * (s₂ x * v₂ x)) =
      facePairingR N s₁ s₂ ρ
        (fun x => s₁ x * v₁ x * (s₂ x * w₂ x) + s₁ x * w₁ x * (s₂ x * v₂ x)) := by
  have P := fun {f₁ f₂ : M → ℝ} (hf₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₁)
      (hf₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₂) hd₁ hd₂ =>
    bulkPairingR_eq_facePairingR_product hc horient hcover root hroot N hN hs₁ hs₂ hs₁pos hs₂pos
      hs₀ hC₁ hC₂ hDN ρ hρ (v₁ := f₁) (v₂ := f₂) hf₁ hf₂ hd₁ hd₂
  have cont : ∀ {f₁ f₂ : M → ℝ}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₁ →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₂ → Continuous (fun x => s₁ x * f₁ x * (s₂ x * f₂ x)) :=
    fun hf₁ hf₂ => (hs₁.continuous.mul hf₁.continuous).mul (hs₂.continuous.mul hf₂.continuous)
  constructor
  · rw [bulkPairingR_sub hc N hN hs₁ hs₂ hs₁pos hs₂pos ρ (cont hv₁ hv₂) (cont hw₁ hw₂),
      facePairingR_sub hc N hs₁ hs₂ hs₁pos ρ hρ (cont hv₁ hv₂) (cont hw₁ hw₂),
      P hv₁ hv₂ hdv₁ hdv₂, P hw₁ hw₂ hdw₁ hdw₂]
  · rw [bulkPairingR_add hc N hN hs₁ hs₂ hs₁pos hs₂pos ρ (cont hv₁ hw₂) (cont hw₁ hv₂),
      facePairingR_add hc N hs₁ hs₂ hs₁pos ρ hρ (cont hv₁ hw₂) (cont hw₁ hv₂),
      P hv₁ hw₂ hdv₁ hdw₂, P hw₁ hv₂ hdw₁ hdv₂]

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceDensityWeak_of_smooth_classical
#print axioms PLaplaceGenus.boundaryMeasureIdentity_classical
#print axioms PLaplaceGenus.bulkPairingR_eq_facePairingR_product
#print axioms PLaplaceGenus.boundaryMeasureIdentity_complex
