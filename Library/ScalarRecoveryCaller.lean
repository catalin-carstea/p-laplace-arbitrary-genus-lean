import ScalarRecovery
import ScalarRecoveryGaussian
import ScalarRecoveryIdentity

/-!
# Lemma 13 on the surface and the conditional caller of premise B5b

* `continuousOn_chartPotential` : the chart potential `div(N∇s)/s` is continuous on the open
  half ball.
* `chartPotential_eq_of_closure` : if `q₁ = q₂` in chart `k` at every point whose surface point
  lies in a set `G` that is dense in the interior `M°`, then `q₁ = q₂` on the whole half ball
  (density of good points and continuity of `W`).
* `SurfaceGaussianLocalization` : the hypotheses of Lemma 13 on the surface — for every
  fixed-factor decomposition there are an area measure `μ`, a boundary measure `ν`, a global
  weight `W` whose chart readings are the potential differences up to a factor (`W dV_g` read
  in chart `k`), and a set `G` of good points, dense in `M°`, at each of which the data of the
  proof of Lemma 13 exist (`GaussianLocalizationAt`: Lemma 4 choices, CGO family with remainder
  bound, identity `eq:measure` for the CGO products, fiber disks).
* `scalarPotentialRecovery_of_surfaceGaussianLocalization` : **Lemma 13 on the surface.**
* `fixedConformalFactorPremiseDN_of_surfaceGaussianLocalization` : **conditional caller.**
  `SurfaceGaussianLocalization → FixedConformalFactorPremiseDN`.
* `SurfaceCGOAt` : CGO data at a good point with the CGO solutions given as
  `uⱼ = sⱼ (vⱼ + i wⱼ)`, `vⱼ, wⱼ` smooth real classical solutions of `div(Cⱼ∇·) = 0`, instead of
  the identity `eq:measure`.
* `SurfaceCGOAt.toGaussianLocalizationAt` : the identity `eq:measure` for the CGO products from
  Lemma 11 (`boundaryMeasureIdentity_complex`), given that `μ, W` and `ν, b` represent the chart
  pairings `bulkPairingR`, `facePairingR`.
* `SurfaceCGOLocalization` : `SurfaceGaussianLocalization` with the identity replaced by the
  representation of the measures and `SurfaceCGOAt`.
* `fixedConformalFactorPremiseDN_of_surfaceCGOLocalization` : **conditional caller, strongest
  form.** `SurfaceCGOLocalization → FixedConformalFactorPremiseDN` (given a chart `root` centered
  on the boundary, as for Lemma 11).
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

include hc in
theorem continuousOn_chartPotential (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s : M → ℝ} (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s) (hspos : ∀ x, 0 < s x) (k : ι) :
    ContinuousOn (chartPotential N s k) (c k).domain := by
  obtain ⟨D, hD, hDq⟩ := exists_continuousOn_chartDivergence hc N hN hs k
  have hsc : ContinuousOn (fun q => s ((c k).coordinates.symm q)) (c k).coordinateClosure :=
    hs.continuous.comp_continuousOn (c k).continuousOn_coordinateClosure_inverse
  have h := (hD.div hsc fun q _ => (hspos _).ne').mono
    ((c k).domain_subset_coordinateClosure (hc k))
  refine h.congr fun q hq => ?_
  simp only [chartPotential, hDq q hq, Pi.div_apply]

include hc in
/-- **Density of good points and continuity of `W`.** -/
theorem chartPotential_eq_of_closure (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    {G : Set M} (hG : ∀ x ∈ (𝓡∂ 2).interior M, x ∈ closure G) (k : ι)
    (hzero : ∀ q ∈ (c k).domain, (c k).coordinates.symm q ∈ G →
      chartPotential N s₁ k q = chartPotential N s₂ k q) :
    ∀ q ∈ (c k).domain, chartPotential N s₁ k q = chartPotential N s₂ k q := by
  let T : Set ChartPlane := {q | q ∈ (c k).domain ∧ (c k).coordinates.symm q ∈ G}
  have hf : ContinuousOn (fun q => chartPotential N s₁ k q - chartPotential N s₂ k q)
      (c k).domain :=
    (continuousOn_chartPotential hc N hN hs₁ hs₁pos k).sub
      (continuousOn_chartPotential hc N hN hs₂ hs₂pos k)
  intro q hq
  -- `q` lies in the closure of `T`
  have hqT : q ∈ closure T := by
    rw [mem_closure_iff_nhds]
    intro t ht
    obtain ⟨hxs, hxint⟩ := coordinates_symm_mem_source_interior (hc k) hq
    set x := (c k).coordinates.symm q
    have hqx : (c k).coordinates x = q := by
      replace hq : q ∈ ((c k).domain : Set ChartPlane) := hq
      rw [← (c k).coordinates_image_source_interior (hc k)] at hq
      obtain ⟨y, hy, rfl⟩ := hq
      simp only [x, coordinates_symm_coordinates hy.1]
    have ht' : t ∩ (c k).domain ∈ 𝓝 q := inter_mem ht ((c k).domain.isOpen.mem_nhds hq)
    obtain ⟨O, hOt, hOopen, hqO⟩ := _root_.mem_nhds_iff.1 ht'
    let Q : Set M := (c k).source ∩ (c k).coordinates ⁻¹' O
    have hQopen : IsOpen Q := by
      have hcont : ContinuousOn (c k).coordinates (c k).source := fun y hy =>
        (continuousAt_coordinates hy).continuousWithinAt
      exact hcont.isOpen_inter_preimage (c k).isOpen_source hOopen
    have hxQ : x ∈ Q := ⟨hxs, by simp only [mem_preimage, hqx]; exact hqO⟩
    obtain ⟨g, ⟨hgs, hgO⟩, hgG⟩ := mem_closure_iff.1 (hG x hxint) Q hQopen hxQ
    have hgt := hOt hgO
    refine ⟨(c k).coordinates g, hgt.1, hgt.2, ?_⟩
    rw [coordinates_symm_coordinates hgs]
    exact hgG
  have hne : (𝓝[T] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqT
  have hlim : Tendsto (fun q => chartPotential N s₁ k q - chartPotential N s₂ k q) (𝓝[T] q)
      (𝓝 (chartPotential N s₁ k q - chartPotential N s₂ k q)) :=
    ((hf q hq).continuousAt ((c k).domain.isOpen.mem_nhds hq)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hev : (fun q => chartPotential N s₁ k q - chartPotential N s₂ k q) =ᶠ[𝓝[T] q]
      fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hzero y hy.1 hy.2, sub_self]
  have h0 := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  linarith

/-- **Hypotheses of Lemma 13 on the surface.** For two smooth densities with equal weak DN maps
and equal normalized densities, and every decomposition `Cⱼ = sⱼ² N` (`N` smooth, `det N = 1`,
`sⱼ` smooth positive, `s₁ = s₂` on `∂M`), there are

* a measurable structure on `M`, a finite area measure `μ` and a finite boundary measure `ν`;
* a global weight `W` and boundary coefficient `b`, with the chart readings
  `q₁ - q₂ = chartPotential N s₁ k - chartPotential N s₂ k` equal to `W ∘ φₖ⁻¹` times a chart
  factor `J k` (the reading of `W dV_g`);
* a set `G` of good points, dense in `M°`, at each of which the data of the proof of Lemma 13
  exist (`GaussianLocalizationAt μ ν W b p`). -/
def SurfaceGaussianLocalization [CompactSpace M] [ConnectedSpace M] : Prop :=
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
      ∃ (_ : MeasurableSpace M) (μ ν : Measure M) (_ : IsFiniteMeasure μ)
        (_ : IsFiniteMeasure ν) (W b : M → ℂ) (J : ι → ChartPlane → ℝ) (G : Set M),
        (∀ k, ∀ q ∈ (c k).domain,
          ((chartPotential N s₁ k q - chartPotential N s₂ k q : ℝ) : ℂ) =
            W ((c k).coordinates.symm q) * J k q) ∧
        (∀ x ∈ (𝓡∂ 2).interior M, x ∈ closure G) ∧
        ∀ p ∈ G, Nonempty (GaussianLocalizationAt μ ν W b p)

include hc in
/-- **Lemma 13 on the surface.** -/
theorem scalarPotentialRecovery_of_surfaceGaussianLocalization [CompactSpace M]
    [ConnectedSpace M] (hL : SurfaceGaussianLocalization hc horient) :
    ScalarPotentialRecovery hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet k
  obtain ⟨_, μ, ν, hμ, hν, W, b, J, G, hread, hG, hgood⟩ :=
    hL hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  refine chartPotential_eq_of_closure hc N hN hs₁ hs₂ hs₁pos hs₂pos hG k fun q hq hqG => ?_
  obtain ⟨L⟩ := hgood _ hqG
  have hW := L.weight_eq_zero
  have e := hread k q hq
  rw [hW, zero_mul] at e
  have e' : chartPotential N s₁ k q - chartPotential N s₂ k q = 0 := by exact_mod_cast e
  linarith

include hc horient in
/-- **Conditional caller of premise B5b (DN form).** Lemma 13 on the surface, as the explicit
hypothesis `SurfaceGaussianLocalization`, gives `FixedConformalFactorPremiseDN`. -/
theorem fixedConformalFactorPremiseDN_of_surfaceGaussianLocalization [CompactSpace M]
    [ConnectedSpace M] (hL : SurfaceGaussianLocalization hc horient) :
    FixedConformalFactorPremiseDN hc horient :=
  fixedConformalFactorPremiseDN_of_scalarPotentialRecovery hc horient
    (scalarPotentialRecovery_of_surfaceGaussianLocalization hc horient hL)

/-- **CGO data at a good point, with the identity left to Lemma 11.** Besides the core data of
the proof of Lemma 13 (`GaussianLocalizationCore`, here with `Z = Y = M`), the CGO solutions
for `|k| ≥ R` are `u₁ = s₁ (v₁ k + i w₁ k)` and `u₂ = s₂ (v₂ k + i w₂ k)` with `vⱼ k, wⱼ k` smooth
real classical solutions of `div(Cⱼ∇·) = 0` (equivalently `Δ_g uⱼ = qⱼ uⱼ`), whose product is
`E_k (a + r₁ k) conj(a + r₂ k)` on `M`, and `E_k (ab + rb₁ k) conj(ab + rb₂ k)` for the boundary
data. -/
structure SurfaceCGOAt [MeasurableSpace M] (C₁ C₂ : SurfaceConductivityDensity c)
    (s₁ s₂ : M → ℝ) (μ ν : Measure M) (W b : M → ℂ) (p : M)
    extends GaussianLocalizationCore μ ν W b p where
  v₁ : ℂ → M → ℝ
  w₁ : ℂ → M → ℝ
  v₂ : ℂ → M → ℝ
  w₂ : ℂ → M → ℝ
  smooth_v₁ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₁ k)
  smooth_w₁ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ k)
  smooth_v₂ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₂ k)
  smooth_w₂ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ k)
  div_v₁ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
    chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (v₁ k) (c i) x) q = 0
  div_w₁ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
    chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (w₁ k) (c i) x) q = 0
  div_v₂ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
    chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (v₂ k) (c i) x) q = 0
  div_w₂ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
    chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (w₂ k) (c i) x) q = 0
  product : ∀ k, R ≤ ‖k‖ → ∀ z,
    (((s₁ z * v₁ k z : ℝ) : ℂ) + Complex.I * ((s₁ z * w₁ k z : ℝ) : ℂ)) *
      (((s₂ z * v₂ k z : ℝ) : ℂ) + Complex.I * ((s₂ z * w₂ k z : ℝ) : ℂ)) =
      gaussPhase F k z * ((a z + r₁ k z) * (starRingEnd ℂ) (a z + r₂ k z))
  product_boundary : ∀ k, R ≤ ‖k‖ → ∀ z,
    (((s₁ z * v₁ k z : ℝ) : ℂ) + Complex.I * ((s₁ z * w₁ k z : ℝ) : ℂ)) *
      (((s₂ z * v₂ k z : ℝ) : ℂ) + Complex.I * ((s₂ z * w₂ k z : ℝ) : ℂ)) =
      gaussPhase Fb k z * ((ab z + rb₁ k z) * (starRingEnd ℂ) (ab z + rb₂ k z))

theorem complex_product_eq (A B C D : ℝ) :
    ((A : ℂ) + Complex.I * (B : ℂ)) * ((C : ℂ) + Complex.I * (D : ℂ)) =
      ((A * C - B * D : ℝ) : ℂ) + Complex.I * ((A * D + B * C : ℝ) : ℂ) := by
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

include hc horient in
/-- **The identity `eq:measure` for the CGO products from Lemma 11.** If `μ, W` and `ν, b`
represent the bulk and boundary chart pairings of Lemma 11, the CGO data give the full data of
the proof of Lemma 13. -/
def SurfaceCGOAt.toGaussianLocalizationAt [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (hs₀ : ∀ x ∈ (𝓡∂ 2).boundary M, s₁ x = s₂ x)
    {C₁ C₂ : SurfaceConductivityDensity c} (hC₁ : C₁.IsScalarMultiple N s₁)
    (hC₂ : C₂.IsScalarMultiple N s₂) (hDN : SameWeakLinearDN hc horient C₁ C₂)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    [MeasurableSpace M] {μ ν : Measure M} {W b : M → ℂ}
    (hμ : ∀ g h : M → ℝ, Continuous g → Continuous h →
      ∫ z, W z * ((g z : ℂ) + Complex.I * (h z : ℂ)) ∂μ =
        (bulkPairingR N s₁ s₂ ρ g : ℂ) + Complex.I * (bulkPairingR N s₁ s₂ ρ h : ℂ))
    (hν : ∀ g h : M → ℝ, Continuous g → Continuous h →
      ∫ z, b z * ((g z : ℂ) + Complex.I * (h z : ℂ)) ∂ν =
        (facePairingR N s₁ s₂ ρ g : ℂ) + Complex.I * (facePairingR N s₁ s₂ ρ h : ℂ))
    {p : M} (L : SurfaceCGOAt C₁ C₂ s₁ s₂ μ ν W b p) : GaussianLocalizationAt μ ν W b p where
  toGaussianLocalizationCore := L.toGaussianLocalizationCore
  identity := by
    intro k hk
    have hv₁ := L.smooth_v₁ k hk
    have hw₁ := L.smooth_w₁ k hk
    have hv₂ := L.smooth_v₂ k hk
    have hw₂ := L.smooth_w₂ k hk
    obtain ⟨e₁, e₂⟩ := boundaryMeasureIdentity_complex hc horient hcover root hroot N hN hs₁ hs₂
      hs₁pos hs₂pos hs₀ hC₁ hC₂ hDN ρ hρ hv₁ hw₁ hv₂ hw₂ (L.div_v₁ k hk) (L.div_w₁ k hk)
      (L.div_v₂ k hk) (L.div_w₂ k hk)
    have cont : ∀ {f₁ f₂ : M → ℝ}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₁ →
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f₂ → Continuous (fun x => s₁ x * f₁ x * (s₂ x * f₂ x)) :=
      fun hf₁ hf₂ => (hs₁.continuous.mul hf₁.continuous).mul (hs₂.continuous.mul hf₂.continuous)
    have hg : Continuous (fun x => s₁ x * L.v₁ k x * (s₂ x * L.v₂ k x) -
        s₁ x * L.w₁ k x * (s₂ x * L.w₂ k x)) := (cont hv₁ hv₂).sub (cont hw₁ hw₂)
    have hh : Continuous (fun x => s₁ x * L.v₁ k x * (s₂ x * L.w₂ k x) +
        s₁ x * L.w₁ k x * (s₂ x * L.v₂ k x)) := (cont hv₁ hw₂).add (cont hw₁ hv₂)
    have i1 : ∫ z, W z * (gaussPhase L.F k z * ((L.a z + L.r₁ k z) *
        (starRingEnd ℂ) (L.a z + L.r₂ k z))) ∂μ =
        ∫ z, W z * (((s₁ z * L.v₁ k z * (s₂ z * L.v₂ k z) -
          s₁ z * L.w₁ k z * (s₂ z * L.w₂ k z) : ℝ) : ℂ) + Complex.I *
          ((s₁ z * L.v₁ k z * (s₂ z * L.w₂ k z) + s₁ z * L.w₁ k z * (s₂ z * L.v₂ k z) : ℝ) : ℂ))
          ∂μ := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [← L.product k hk z, complex_product_eq]
    have i2 : ∫ z, b z * (gaussPhase L.Fb k z * ((L.ab z + L.rb₁ k z) *
        (starRingEnd ℂ) (L.ab z + L.rb₂ k z))) ∂ν =
        ∫ z, b z * (((s₁ z * L.v₁ k z * (s₂ z * L.v₂ k z) -
          s₁ z * L.w₁ k z * (s₂ z * L.w₂ k z) : ℝ) : ℂ) + Complex.I *
          ((s₁ z * L.v₁ k z * (s₂ z * L.w₂ k z) + s₁ z * L.w₁ k z * (s₂ z * L.v₂ k z) : ℝ) : ℂ))
          ∂ν := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only
      rw [← L.product_boundary k hk z, complex_product_eq]
    refine (i1.trans ?_).trans i2.symm
    rw [hμ _ _ hg hh, hν _ _ hg hh]
    exact congrArg₂ (fun x y : ℝ => (x : ℂ) + Complex.I * (y : ℂ)) e₁ e₂

/-- **Hypotheses of Lemma 13 on the surface, identity discharged by Lemma 11.** As
`SurfaceGaussianLocalization`, but instead of assuming `eq:measure` for the CGO products, there
are a subordinate partition `ρ` and the measures `μ, ν` with `W, b` representing the bulk and
boundary chart pairings of Lemma 11 (`bulkPairingR`, `facePairingR`, i.e. `∫_M W g dV_g` and
`∫_{∂M} b g dS`, extended complex-linearly), and at every good point the CGO solutions are given
by smooth real classical solutions (`SurfaceCGOAt`). -/
def SurfaceCGOLocalization [CompactSpace M] [ConnectedSpace M] : Prop :=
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
      ∃ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (_ : ρ.IsSubordinate (fun i => (c i).source))
        (_ : MeasurableSpace M) (μ ν : Measure M) (_ : IsFiniteMeasure μ)
        (_ : IsFiniteMeasure ν) (W b : M → ℂ) (J : ι → ChartPlane → ℝ) (G : Set M),
        (∀ g h : M → ℝ, Continuous g → Continuous h →
          ∫ z, W z * ((g z : ℂ) + Complex.I * (h z : ℂ)) ∂μ =
            (bulkPairingR N s₁ s₂ ρ g : ℂ) + Complex.I * (bulkPairingR N s₁ s₂ ρ h : ℂ)) ∧
        (∀ g h : M → ℝ, Continuous g → Continuous h →
          ∫ z, b z * ((g z : ℂ) + Complex.I * (h z : ℂ)) ∂ν =
            (facePairingR N s₁ s₂ ρ g : ℂ) + Complex.I * (facePairingR N s₁ s₂ ρ h : ℂ)) ∧
        (∀ k, ∀ q ∈ (c k).domain,
          ((chartPotential N s₁ k q - chartPotential N s₂ k q : ℝ) : ℂ) =
            W ((c k).coordinates.symm q) * J k q) ∧
        (∀ x ∈ (𝓡∂ 2).interior M, x ∈ closure G) ∧
        ∀ p ∈ G, Nonempty (SurfaceCGOAt C₁ C₂ s₁ s₂ μ ν W b p)

include hc horient in
/-- Lemma 11 discharges the identity hypothesis of Lemma 13. -/
theorem surfaceGaussianLocalization_of_surfaceCGOLocalization [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0) (hL : SurfaceCGOLocalization hc horient) :
    SurfaceGaussianLocalization hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  obtain ⟨ρ, hρ, _, μ, ν, hμf, hνf, W, b, J, G, hμ, hν, hread, hG, hgood⟩ :=
    hL hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  refine ⟨_, μ, ν, hμf, hνf, W, b, J, G, hread, hG, fun p hp => ?_⟩
  obtain ⟨L⟩ := hgood p hp
  exact ⟨L.toGaussianLocalizationAt hc horient hcover root hroot N hN hs₁ hs₂ hs₁pos hs₂pos hs₀
    hC₁ hC₂ hDN ρ hρ hμ hν⟩

include hc horient in
/-- **Conditional caller of premise B5b (DN form), strongest form.** Lemma 13 with the identity
discharged by Lemma 11 (`SurfaceCGOLocalization`), Corollary 14 and the fixed-factor bridge give
`FixedConformalFactorPremiseDN`. -/
theorem fixedConformalFactorPremiseDN_of_surfaceCGOLocalization [CompactSpace M]
    [ConnectedSpace M] (root : ι) (hroot : (c root).center.val 0 = 0)
    (hL : SurfaceCGOLocalization hc horient) : FixedConformalFactorPremiseDN hc horient :=
  fixedConformalFactorPremiseDN_of_surfaceGaussianLocalization hc horient
    (surfaceGaussianLocalization_of_surfaceCGOLocalization hc horient root hroot hL)

end PLaplaceGenus

#print axioms PLaplaceGenus.continuousOn_chartPotential
#print axioms PLaplaceGenus.chartPotential_eq_of_closure
#print axioms PLaplaceGenus.scalarPotentialRecovery_of_surfaceGaussianLocalization
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_of_surfaceGaussianLocalization
#print axioms PLaplaceGenus.surfaceGaussianLocalization_of_surfaceCGOLocalization
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_of_surfaceCGOLocalization
