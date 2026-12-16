import FixedFactorBridge

/-!
# Corollary 14 of `inverse-uniqueness.tex` (scalar recovery), surface form

Setting of §5: `Cⱼ = sⱼ² N` with a common smooth density `N` and smooth positive `sⱼ`,
`s₁ = s₂` on `∂M`. Write `qⱼ = div(N∇sⱼ)/sⱼ` (chart reading `chartPotential N sⱼ`), and
`W = q₁ - q₂`.

* `chartDivergence_scalarRatioDefect` : if `W = 0` at an interior chart point, then
  `h = (s₁ - s₂)/s₂ = s₁/s₂ - 1` solves `div(C₂∇h) = 0` there (the Liouville identity
  `chartDivergence_liouville`; this is "`s₁/s₂` is a `C₂`-solution" of the paper).
* `smoothSurfaceDensityFlux_scalarRatioDefect_eq_zero` : Green's formula
  (`smoothSurfaceDensityFlux_add_bulk_eq_boundaryPairing`) with the trace `h = 0` on `∂M`
  gives zero energy `∫ ⟨∇h, C₂∇h⟩ = 0`.
* `isLocallyConstant_of_flux_self_eq_zero` : a smooth function with zero energy for a positive
  density is locally constant (positivity of the density, partition of unity, convexity of the
  chart half balls, continuity up to the closed cores).
* `scalar_eq_of_chartPotential_eq` : **Corollary 14, scalar form.** `W = 0` in every chart,
  `s₁ = s₂` on a nonempty boundary, `M` connected: `s₁ = s₂` everywhere. This replaces the
  paper's "Dirichlet uniqueness" by the energy argument.
* `ScalarPotentialRecovery` : the output of Lemma 13 (`W = 0` in every chart) for every
  fixed-factor decomposition of two densities with equal weak DN maps and equal normalized
  densities.
* `fixedConformalFactorPremiseDN_of_scalarPotentialRecovery` : **conditional caller.**
  `ScalarPotentialRecovery → FixedConformalFactorPremiseDN`.
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

theorem chartDivergence_sub {Φ Ψ : ChartPlane → Covector} {q : ChartPlane}
    (hΦ : ∀ l, DifferentiableAt ℝ (fun x => Φ x l) q)
    (hΨ : ∀ l, DifferentiableAt ℝ (fun x => Ψ x l) q) :
    chartDivergence (fun x => Φ x - Ψ x) q = chartDivergence Φ q - chartDivergence Ψ q := by
  unfold chartDivergence
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.sub_apply]
  rw [fderiv_fun_sub (hΦ l) (hΨ l)]
  simp

theorem chartGrad_sub {f g : ChartPlane → ℝ} {x : ChartPlane}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    chartGrad (fun y => f y - g y) x = chartGrad f x - chartGrad g x := by
  funext l
  simp only [chartGrad, Pi.sub_apply]
  rw [fderiv_fun_sub hf hg]
  simp

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- The relative defect `h = (s₁ - s₂)/s₂ = s₁/s₂ - 1`. -/
def scalarRatioDefect (s₁ s₂ : M → ℝ) : M → ℝ := fun x => (s₁ x - s₂ x) / s₂ x

theorem contMDiff_scalarRatioDefect {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₂pos : ∀ x, 0 < s₂ x) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (scalarRatioDefect s₁ s₂) :=
  (hs₁.sub hs₂).div₀ hs₂ fun x => (hs₂pos x).ne'

include hc in
/-- **`s₁/s₂` is a `C₂`-solution.** If `q₁ = q₂` at an interior chart point, then
`div(C₂ ∇h) = 0` there for `h = (s₁ - s₂)/s₂`. -/
theorem chartDivergence_scalarRatioDefect (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    {C₂ : SurfaceConductivityDensity c} (hC₂ : C₂.IsScalarMultiple N s₂)
    {k : ι} {q : ChartPlane} (hq : q ∈ (c k).domain)
    (hW : chartPotential N s₁ k q = chartPotential N s₂ k q) :
    chartDivergence (fun x => C₂.coeff k x *ᵥ
      surfaceChartCovector (scalarRatioDefect s₁ s₂) (c k) x) q = 0 := by
  let S₁ : ChartPlane → ℝ := s₁ ∘ (c k).coordinates.symm
  let S : ChartPlane → ℝ := s₂ ∘ (c k).coordinates.symm
  let V : ChartPlane → ℝ := scalarRatioDefect s₁ s₂ ∘ (c k).coordinates.symm
  have hh := contMDiff_scalarRatioDefect hs₁ hs₂ hs₂pos
  have hn : ((c k).domain : Set ChartPlane) ∈ 𝓝 q := (c k).domain.isOpen.mem_nhds hq
  have hncl : (c k).coordinateClosure ∈ 𝓝 q :=
    mem_of_superset hn ((c k).domain_subset_coordinateClosure (hc k))
  have hA : ∀ i j, DifferentiableAt ℝ (fun x => N.coeff k x i j) q := fun i j =>
    ((hN k i j).differentiableOn (by simp) q
      ((c k).domain_subset_coordinateClosure (hc k) hq)).differentiableAt hncl
  have hsymm : (N.coeff k q)ᵀ = N.coeff k q := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (N.posDef k q ((c k).domain_subset_coordinateClosure (hc k) hq)).isHermitian
  have hS₁ : ContDiffAt ℝ 2 S₁ q := (contDiffAt_coordinateReading hc hs₁ hq).of_le (by simp)
  have hS : ContDiffAt ℝ 2 S q := (contDiffAt_coordinateReading hc hs₂ hq).of_le (by simp)
  have hV : ContDiffAt ℝ 2 V q := (contDiffAt_coordinateReading hc hh hq).of_le (by simp)
  have L := chartDivergence_liouville hA hsymm hS hV
  have hSV : (fun y => S y * V y) = fun y => S₁ y - S y := by
    funext y
    simp only [S, V, S₁, Function.comp_apply, scalarRatioDefect]
    have := (hs₂pos ((c k).coordinates.symm y)).ne'
    field_simp
  have hS₁e : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ S₁ x :=
    ((hS₁.eventually (by simp))).mono fun x hx => hx.differentiableAt (by norm_num)
  have hSe : ∀ᶠ x in 𝓝 q, DifferentiableAt ℝ S x :=
    ((hS.eventually (by simp))).mono fun x hx => hx.differentiableAt (by norm_num)
  have hsub : (fun x => N.coeff k x *ᵥ chartGrad (fun y => S₁ y - S y) x) =ᶠ[𝓝 q]
      fun x => N.coeff k x *ᵥ chartGrad S₁ x - N.coeff k x *ᵥ chartGrad S x := by
    filter_upwards [hS₁e, hSe] with x h1 h2
    rw [chartGrad_sub h1 h2, mulVec_sub]
  rw [hSV, chartDivergence_congr hsub,
    chartDivergence_sub (differentiableAt_mulVec_chartGrad hA hS₁)
      (differentiableAt_mulVec_chartGrad hA hS)] at L
  have e1 : (fun x => N.coeff k x *ᵥ surfaceChartCovector s₁ (c k) x) =ᶠ[𝓝 q]
      fun x => N.coeff k x *ᵥ chartGrad S₁ x := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hs₁ hx]
  have e2 : (fun x => N.coeff k x *ᵥ surfaceChartCovector s₂ (c k) x) =ᶠ[𝓝 q]
      fun x => N.coeff k x *ᵥ chartGrad S x := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hs₂ hx]
  have e3 : (fun x => C₂.coeff k x *ᵥ surfaceChartCovector (scalarRatioDefect s₁ s₂) (c k) x)
      =ᶠ[𝓝 q] fun x => S x ^ 2 • (N.coeff k x *ᵥ chartGrad V x) := by
    filter_upwards [hn] with x hx
    rw [surfaceChartCovector_eq_chartGrad hc hh hx,
      hC₂ k x ((c k).domain_subset_coordinateClosure (hc k) hx), smul_mulVec]
    rfl
  have d1 : chartDivergence (fun x => N.coeff k x *ᵥ chartGrad S₁ x) q =
      chartPotential N s₁ k q * S₁ q := by
    have h0 : S₁ q ≠ 0 := (hs₁pos _).ne'
    rw [chartPotential, ← chartDivergence_congr e1]
    change _ = _ / S₁ q * S₁ q
    field_simp
  have d2 : chartDivergence (fun x => N.coeff k x *ᵥ chartGrad S x) q =
      chartPotential N s₂ k q * S q := by
    have h0 : S q ≠ 0 := (hs₂pos _).ne'
    rw [chartPotential, ← chartDivergence_congr e2]
    change _ = _ / S q * S q
    field_simp
  rw [chartDivergence_congr e3]
  have hVq : S q * V q = S₁ q - S q := congrFun hSV q
  rw [d1, d2, hW] at L
  have : S q * V q * (chartPotential N s₂ k q * S q) =
      (S₁ q - S q) * (chartPotential N s₂ k q * S q) := by rw [hVq]
  linarith

include hc horient in
/-- **Zero energy of the defect.** Green's formula with `div(C₂∇h) = 0` inside and `h = 0` on
`∂M` gives `∫ ⟨∇h, C₂ ∇h⟩ = 0`. -/
theorem smoothSurfaceDensityFlux_scalarRatioDefect_eq_zero [CompactSpace M]
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₂ : SurfaceConductivityDensity c} (hC₂ : C₂.IsScalarMultiple N s₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hW : ∀ k, ∀ q ∈ (c k).domain, chartPotential N s₁ k q = chartPotential N s₂ k q) :
    smoothSurfaceDensityFlux C₂ ρ (scalarRatioDefect s₁ s₂) (scalarRatioDefect s₁ s₂) = 0 := by
  have hh := contMDiff_scalarRatioDefect hs₁ hs₂ hs₂pos
  have G := smoothSurfaceDensityFlux_add_bulk_eq_boundaryPairing hc horient C₂
    (hC₂.isSmooth hc hN hs₂) ρ hρ hh hh
  have hbulk : (∑ k, ∫ q in ((c k).domain : Set ChartPlane),
      ρ k ((c k).coordinates.symm q) * scalarRatioDefect s₁ s₂ ((c k).coordinates.symm q) *
        chartDivergence (fun x => C₂.coeff k x *ᵥ
          surfaceChartCovector (scalarRatioDefect s₁ s₂) (c k) x) q) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [setIntegral_congr_fun (c k).domain.isOpen.measurableSet (g := fun _ => (0 : ℝ))
      fun q hq => ?_]
    · simp
    · simp only
      rw [chartDivergence_scalarRatioDefect hc N hN hs₁ hs₂ hs₁pos hs₂pos hC₂ hq (hW k q hq),
        mul_zero]
  have hface : (∑ k, ∫ y in {y : ℝ | chartProductCoordinates.symm (0, y) ∈
      ball (c k).center.val (c k).radius},
        ρ k ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          scalarRatioDefect s₁ s₂ ((c k).coordinates.symm (chartProductCoordinates.symm (0, y))) *
          (C₂.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
            surfaceChartCovector (scalarRatioDefect s₁ s₂) (c k)
              (chartProductCoordinates.symm (0, y))) 0) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [setIntegral_congr_fun (measurableSet_face k) (g := fun _ => (0 : ℝ)) fun y hy => ?_]
    · simp
    · have hb := hs₀ _ (face_mem_boundary hc k hy)
      simp only [scalarRatioDefect, hb, sub_self, zero_div, mul_zero, zero_mul]
  rw [hbulk, hface, add_zero, neg_zero] at G
  exact G

/-- Interior points of a chart source have coordinates in the open half ball, and conversely. -/
theorem sr_coordinates_mem_domain {k : ι} (hck : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {x : M} (hx : x ∈ (c k).source) (hint : x ∈ (𝓡∂ 2).interior M) :
    (c k).coordinates x ∈ (c k).domain := by
  show (c k).coordinates x ∈ ((c k).domain : Set ChartPlane)
  rw [← (c k).coordinates_image_source_interior hck]
  exact mem_image_of_mem _ ⟨hx, hint⟩

theorem coordinates_symm_mem_source_interior {k : ι}
    (hck : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M) {q : ChartPlane}
    (hq : q ∈ (c k).domain) :
    (c k).coordinates.symm q ∈ (c k).source ∧ (c k).coordinates.symm q ∈ (𝓡∂ 2).interior M := by
  replace hq : q ∈ ((c k).domain : Set ChartPlane) := hq
  rw [← (c k).coordinates_image_source_interior hck] at hq
  obtain ⟨y, hy, rfl⟩ := hq
  rw [coordinates_symm_coordinates hy.1]
  exact hy

theorem continuousAt_coordinates_symm {k : ι} (hck : (c k).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {q : ChartPlane} (hq : q ∈ (c k).domain) : ContinuousAt (c k).coordinates.symm q :=
  (c k).continuousOn_coordinateClosure_inverse.continuousAt
    (mem_of_superset ((c k).domain.isOpen.mem_nhds hq) ((c k).domain_subset_coordinateClosure hck))

theorem continuousAt_coordinates {k : ι} {x : M} (hx : x ∈ (c k).source) :
    ContinuousAt (c k).coordinates x :=
  (c k).chart.continuousAt_extend (I := 𝓡∂ 2) ((c k).source_subset hx)

include hc in
/-- A smooth function whose chart reading has zero derivative on the open half ball is constant
on the whole chart source. -/
theorem eq_on_source_of_fderiv_eq_zero {h : M → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h) (k : ι)
    (hzero : ∀ q ∈ (c k).domain, fderiv ℝ (h ∘ (c k).coordinates.symm) q = 0)
    {x y : M} (hx : x ∈ (c k).source) (hy : y ∈ (c k).source) : h y = h x := by
  let f : ChartPlane → ℝ := h ∘ (c k).coordinates.symm
  obtain ⟨q₀, hq₀⟩ := (c k).domain_nonempty
  have hdiff : DifferentiableOn ℝ f (c k).domain := fun q hq =>
    ((contDiffAt_coordinateReading hc hh hq).differentiableAt (by simp)).differentiableWithinAt
  have hconst : ∀ q ∈ (c k).domain, f q = f q₀ := fun q hq =>
    (c k).convex_domain.is_const_of_fderivWithin_eq_zero hdiff
      (fun z hz => by rw [fderivWithin_of_isOpen (c k).domain.isOpen hz]; exact hzero z hz) hq hq₀
  have hcont : ContinuousOn f (c k).coordinateClosure :=
    hh.continuous.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse
  have hK := eqOn_coordinateClosure_of_domain hc k (f := f) (g := fun _ => f q₀) hcont
    continuousOn_const hconst
  have hmem : ∀ z ∈ (c k).source, (c k).coordinates z ∈ (c k).coordinateClosure := fun z hz =>
    mem_image_of_mem _ (subset_closure hz)
  have ex := hK (hmem x hx)
  have ey := hK (hmem y hy)
  simp only [f, Function.comp_apply, coordinates_symm_coordinates hx,
    coordinates_symm_coordinates hy] at ex ey
  rw [ex, ey]

include hc in
/-- **Zero energy implies local constancy.** For a positive density `C`, a smooth `h` with
`∫ ⟨∇h, C∇h⟩ = 0` (with a subordinate partition `ρ`) is locally constant. -/
theorem isLocallyConstant_of_flux_self_eq_zero (hcover : (⋃ i, (c i).innerSource) = univ)
    (C : SurfaceConductivityDensity c)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {h : M → ℝ} (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h)
    (h0 : smoothSurfaceDensityFlux C ρ h h = 0) : IsLocallyConstant h := by
  -- Step A: each localized energy density vanishes on the open half balls.
  have hnonneg : ∀ k, ∀ q ∈ (c k).domain, 0 ≤ ρ k ((c k).coordinates.symm q) *
      (surfaceChartCovector h (c k) q ⬝ᵥ C.coeff k q *ᵥ surfaceChartCovector h (c k) q) := by
    intro k q hq
    refine mul_nonneg (ρ.nonneg k _) ?_
    have := (C.posDef k q ((c k).domain_subset_coordinateClosure (hc k) hq)).posSemidef
      |>.dotProduct_mulVec_nonneg (surfaceChartCovector h (c k) q)
    simpa using this
  have hcontk : ∀ k, ContinuousOn (fun q => ρ k ((c k).coordinates.symm q) *
      (surfaceChartCovector h (c k) q ⬝ᵥ C.coeff k q *ᵥ surfaceChartCovector h (c k) q))
      (c k).coordinateClosure := fun k =>
    continuousOn_weighted_densityPairing c hc C (ρ k) (ρ k).property.continuous hh hh k
  have hA : ∀ k, ∀ q ∈ (c k).domain, ρ k ((c k).coordinates.symm q) *
      (surfaceChartCovector h (c k) q ⬝ᵥ C.coeff k q *ᵥ surfaceChartCovector h (c k) q) = 0 := by
    have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
      setIntegral_nonneg (c k).domain.isOpen.measurableSet (hnonneg k))).1 h0
    intro k q hq
    have hk := hsum k (Finset.mem_univ k)
    have hint := integrableOn_domain_of_continuousOn_coordinateClosure c hc k (hcontk k)
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' (c k).domain.isOpen.measurableSet).2
        (Eventually.of_forall (hnonneg k))) hint).1 hk
    exact Measure.eqOn_open_of_ae_eq hae (c k).domain.isOpen
      ((hcontk k).mono ((c k).domain_subset_coordinateClosure (hc k))) continuousOn_const hq
  -- Step B: zero derivative where the partition function is positive.
  have hB : ∀ k, ∀ q ∈ (c k).domain, 0 < ρ k ((c k).coordinates.symm q) →
      fderiv ℝ (h ∘ (c k).coordinates.symm) q = 0 := by
    intro k q hq hρq
    have hpair := (mul_eq_zero.1 (hA k q hq)).resolve_left hρq.ne'
    have hcov : surfaceChartCovector h (c k) q = 0 := by
      by_contra hne
      have := (C.posDef k q ((c k).domain_subset_coordinateClosure (hc k) hq)).dotProduct_mulVec_pos
        hne
      simp only [star_trivial] at this
      linarith
    apply ContinuousLinearMap.coe_injective
    refine (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.ext fun l => ?_
    have := surfaceChartCovector_eq_fderiv c hc hh hq l
    rw [hcov] at this
    simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.toLinearMap_zero, LinearMap.zero_apply]
    exact this.symm
  -- Step C: local constancy at interior points.
  have hC : ∀ x ∈ (𝓡∂ 2).interior M, ∀ᶠ y in 𝓝 x, h y = h x := by
    intro x hint
    obtain ⟨l, hl⟩ : ∃ l, 0 < ρ l x := by
      by_contra hne
      simp only [not_exists, not_lt] at hne
      have h1 := ρ.sum_eq_one (mem_univ x)
      rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero fun l _ =>
        le_antisymm (hne l) (ρ.nonneg l x)] at h1
      exact zero_ne_one h1
    have hxs : x ∈ (c l).source := hρ l (subset_tsupport _ (ne_of_gt hl))
    set q' := (c l).coordinates x
    have hq' : q' ∈ (c l).domain := sr_coordinates_mem_domain (hc l) hxs hint
    have hsq' : (c l).coordinates.symm q' = x := coordinates_symm_coordinates hxs
    have hev : ∀ᶠ y in 𝓝 q', y ∈ (c l).domain ∧ 0 < ρ l ((c l).coordinates.symm y) := by
      refine (show ∀ᶠ y in 𝓝 q', y ∈ (c l).domain from
        (c l).domain.isOpen.mem_nhds hq').and ?_
      have hcont : ContinuousAt (fun y => ρ l ((c l).coordinates.symm y)) q' :=
        (ρ l).property.continuous.continuousAt.comp (continuousAt_coordinates_symm (hc l) hq')
      exact hcont.eventually (lt_mem_nhds (by simp only [hsq']; exact hl))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
    let f : ChartPlane → ℝ := h ∘ (c l).coordinates.symm
    have hdiff : DifferentiableOn ℝ f (ball q' ε) := fun q hq =>
      ((contDiffAt_coordinateReading hc hh (hball hq).1).differentiableAt
        (by simp)).differentiableWithinAt
    have hconst : ∀ q ∈ ball q' ε, f q = f q' := fun q hq =>
      (convex_ball q' ε).is_const_of_fderivWithin_eq_zero hdiff
        (fun z hz => by
          rw [fderivWithin_of_isOpen isOpen_ball hz]
          exact hB l z (hball hz).1 (hball hz).2) hq (mem_ball_self hε)
    have hnx : ∀ᶠ y in 𝓝 x, y ∈ (c l).source ∧ (c l).coordinates y ∈ ball q' ε :=
      (show ∀ᶠ y in 𝓝 x, y ∈ (c l).source from (c l).isOpen_source.mem_nhds hxs).and
        ((continuousAt_coordinates hxs).eventually (isOpen_ball.mem_nhds (mem_ball_self hε)))
    filter_upwards [hnx] with y hy
    have e := hconst _ hy.2
    simp only [f, Function.comp_apply, coordinates_symm_coordinates hy.1, hsq'] at e
    exact e
  -- Step D: zero derivative on every open half ball.
  have hD : ∀ k, ∀ q ∈ (c k).domain, fderiv ℝ (h ∘ (c k).coordinates.symm) q = 0 := by
    intro k q hq
    obtain ⟨-, hint⟩ := coordinates_symm_mem_source_interior (hc k) hq
    have hev : (h ∘ (c k).coordinates.symm) =ᶠ[𝓝 q]
        fun _ => h ((c k).coordinates.symm q) :=
      (continuousAt_coordinates_symm (hc k) hq).eventually (hC _ hint)
    rw [hev.fderiv_eq]
    simp
  -- Step E: constant on every chart source.
  refine (IsLocallyConstant.iff_eventually_eq h).2 fun x => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
  have hxs := (c k).innerSource_subset_source hk
  filter_upwards [(c k).isOpen_source.mem_nhds hxs] with y hy
  exact eq_on_source_of_fderiv_eq_zero hc hh k (hD k) hxs hy

include hc horient in
/-- **Corollary 14, scalar form.** If `W = q₁ - q₂` vanishes in every chart, `s₁ = s₂` on the
nonempty boundary and `M` is connected, then `s₁ = s₂` everywhere. -/
theorem scalar_eq_of_chartPotential_eq [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₂ : SurfaceConductivityDensity c} (hC₂ : C₂.IsScalarMultiple N s₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (hW : ∀ k, ∀ q ∈ (c k).domain, chartPotential N s₁ k q = chartPotential N s₂ k q) :
    ∀ x, s₁ x = s₂ x := by
  have hh := contMDiff_scalarRatioDefect hs₁ hs₂ hs₂pos
  have h0 := smoothSurfaceDensityFlux_scalarRatioDefect_eq_zero hc horient N hN hs₁ hs₂ hs₁pos
    hs₂pos hs₀ hC₂ ρ hρ hW
  have hlc := isLocallyConstant_of_flux_self_eq_zero hc hcover C₂ ρ hρ hh h0
  obtain ⟨b, hb⟩ := hbd
  intro x
  have e := hlc.apply_eq_of_preconnectedSpace x b
  simp only [scalarRatioDefect, hs₀ b hb, sub_self, zero_div] at e
  have := (hs₂pos x).ne'
  rw [div_eq_zero_iff] at e
  rcases e with e | e
  · linarith
  · exact absurd e this

/-- **Output of Lemma 13 (Gaussian localization), as a premise.** For two smooth densities
with equal weak DN maps and equal normalized densities at interior points, and every
decomposition `Cⱼ = sⱼ² N` with common smooth `N` (`det N = 1`) and smooth positive `sⱼ`
equal on `∂M`, the potentials `qⱼ = div(N∇sⱼ)/sⱼ` agree in every chart (`W = 0` on `M°`). -/
def ScalarPotentialRecovery [CompactSpace M] [ConnectedSpace M] : Prop :=
  (⋃ i, (c i).innerSource) = univ → ((𝓡∂ 2).boundary M).Nonempty →
  ∀ C₁ C₂ : SurfaceConductivityDensity c, C₁.IsSmooth c → C₂.IsSmooth c →
    SameWeakLinearDN hc horient C₁ C₂ →
    (∀ i (x : M), x ∈ (c i).source → x ∈ (𝓡∂ 2).interior M →
      normalizedDensity (C₁.coeff i ((c i).coordinates x)) =
        normalizedDensity (C₂.coeff i ((c i).coordinates x))) →
    ∀ (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ), N.IsSmooth c →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂ →
      (∀ x, 0 < s₁ x) → (∀ x, 0 < s₂ x) → (∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x) →
      C₁.IsScalarMultiple N s₁ → C₂.IsScalarMultiple N s₂ →
      (∀ k, ∀ q ∈ (c k).coordinateClosure, (N.coeff k q).det = 1) →
      ∀ k, ∀ q ∈ (c k).domain, chartPotential N s₁ k q = chartPotential N s₂ k q

include hc horient in
/-- **Conditional caller of premise B5b.** Lemma 13 (in the form `ScalarPotentialRecovery`)
together with Lemma 11's setting (`exists_fixedFactorData`) and Corollary 14
(`scalar_eq_of_chartPotential_eq`) gives `FixedConformalFactorPremiseDN`. -/
theorem fixedConformalFactorPremiseDN_of_scalarPotentialRecovery [CompactSpace M]
    [ConnectedSpace M] (hW : ScalarPotentialRecovery hc horient) :
    FixedConformalFactorPremiseDN hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN hnorm i x hx _
  obtain ⟨N, s₁, s₂, hN, hs₁, hs₂, hs₁pos, hs₂pos, hs₀, hC₁, hC₂, hNdef, -⟩ :=
    exists_fixedFactorData hc horient hcover C₁ C₂ h₁ h₂ hDN hnorm
  have hDN' := hDN
  obtain ⟨ρ, hρ, -⟩ := hDN'
  have hpot := hW hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂
    (fun k q hq => (hNdef k q hq).2)
  have hs := scalar_eq_of_chartPotential_eq hc horient hcover hbd N hN hs₁ hs₂ hs₁pos hs₂pos hs₀
    hC₂ ρ hρ hpot
  have hp : (c i).coordinates x ∈ (c i).coordinateClosure :=
    mem_image_of_mem _ (subset_closure hx)
  rw [hC₁ i _ hp, hC₂ i _ hp, hs]

end PLaplaceGenus

#print axioms PLaplaceGenus.chartDivergence_scalarRatioDefect
#print axioms PLaplaceGenus.smoothSurfaceDensityFlux_scalarRatioDefect_eq_zero
#print axioms PLaplaceGenus.isLocallyConstant_of_flux_self_eq_zero
#print axioms PLaplaceGenus.scalar_eq_of_chartPotential_eq
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_of_scalarPotentialRecovery
