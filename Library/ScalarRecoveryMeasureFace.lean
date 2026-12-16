import ScalarRecoveryMeasure

/-!
# Measures for Lemma 13 on the surface: the boundary measure `ν` and coefficient `b`

The boundary side of `eq:measure` (`facePairingR`) is a signed functional
`G ↦ ∑ₖ ∫_{faceₖ} βₖ(y) G(φₖ⁻¹(0, y)) dy`. We write it as `∫ b G dν` with

* `ν₊ = ∑ₖ (face map)_* (βₖ⁺ dy)`, `ν₋ = ∑ₖ (face map)_* (βₖ⁻ dy)`, `ν = ν₊ + ν₋` (finite,
  concentrated on the images of the flat faces, i.e. on `∂M`);
* `b = min 1 (dν₊/dν) - min 1 (dν₋/dν)` (Radon–Nikodym derivatives, real valued with
  `|b| ≤ 1` everywhere).

Only the signed measure `b ν` is determined by `facePairingR`, so no chart compatibility of the
boundary flux is needed.

* `integral_faceMeasure` : `∫ b (G + i H) dν = facePairingR G + i facePairingR H`.
* `measurable_faceWeight`, `norm_faceWeight_le_one`, `isFiniteMeasure_faceMeasure`.
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

/-- The flat face of chart `k`, as a set of tangential coordinates. -/
def faceSet (c : ι → RelativelyCompactSurfaceChart M) (k : ι) : Set ℝ :=
  {y : ℝ | chartProductCoordinates.symm (0, y) ∈ ball (c k).center.val (c k).radius}

/-- The face parametrization `y ↦ φₖ⁻¹(0, y)`. -/
def faceMap (c : ι → RelativelyCompactSurfaceChart M) (k : ι) (y : ℝ) : M :=
  (c k).coordinates.symm (chartProductCoordinates.symm (0, y))

/-- The boundary density `βₖ` of `facePairingR`. -/
def faceDensity (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (k : ι) (y : ℝ) : ℝ :=
  -(ρ k (faceMap c k y) * (1 / s₁ (faceMap c k y) *
    ((N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector s₁ (c k) (chartProductCoordinates.symm (0, y))) 0 -
      (N.coeff k (chartProductCoordinates.symm (0, y)) *ᵥ
        surfaceChartCovector s₂ (c k) (chartProductCoordinates.symm (0, y))) 0)))

variable [MeasurableSpace M]

/-- Positive part of the boundary measure. -/
def facePlus (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) : Measure M :=
  ∑ k, pushDensityMeasure volume (faceSet c k) (faceMap c k) (faceDensity N s₁ s₂ ρ k)

/-- Negative part of the boundary measure. -/
def faceMinus (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) : Measure M :=
  ∑ k, pushDensityMeasure volume (faceSet c k) (faceMap c k) fun y => -faceDensity N s₁ s₂ ρ k y

/-- **The boundary measure** `ν = ν₊ + ν₋`. -/
def faceMeasure (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) : Measure M :=
  facePlus N s₁ s₂ ρ + faceMinus N s₁ s₂ ρ

/-- Real boundary coefficient `b = min 1 (dν₊/dν) - min 1 (dν₋/dν)`. -/
def faceWeightR (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (z : M) : ℝ :=
  min 1 ((facePlus N s₁ s₂ ρ).rnDeriv (faceMeasure N s₁ s₂ ρ) z).toReal -
    min 1 ((faceMinus N s₁ s₂ ρ).rnDeriv (faceMeasure N s₁ s₂ ρ) z).toReal

/-- **The boundary coefficient** `b`. -/
def faceWeight (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (z : M) : ℂ :=
  (faceWeightR N s₁ s₂ ρ z : ℂ)

theorem measurable_faceWeightR (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) : Measurable (faceWeightR N s₁ s₂ ρ) :=
  (measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal).sub
    (measurable_const.min (Measure.measurable_rnDeriv _ _).ennreal_toReal)

theorem measurable_faceWeight (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) : Measurable (faceWeight N s₁ s₂ ρ) :=
  Complex.measurable_ofReal.comp (measurable_faceWeightR N s₁ s₂ ρ)

theorem abs_faceWeightR_le_one (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (z : M) : |faceWeightR N s₁ s₂ ρ z| ≤ 1 := by
  unfold faceWeightR
  have h1 := ENNReal.toReal_nonneg (a := (facePlus N s₁ s₂ ρ).rnDeriv (faceMeasure N s₁ s₂ ρ) z)
  have h2 := ENNReal.toReal_nonneg (a := (faceMinus N s₁ s₂ ρ).rnDeriv (faceMeasure N s₁ s₂ ρ) z)
  rw [abs_le]
  constructor <;>
  · have := le_min zero_le_one h1
    have := le_min zero_le_one h2
    have := min_le_left (1 : ℝ) ((faceMinus N s₁ s₂ ρ).rnDeriv (faceMeasure N s₁ s₂ ρ) z).toReal
    have := min_le_left (1 : ℝ) ((facePlus N s₁ s₂ ρ).rnDeriv (faceMeasure N s₁ s₂ ρ) z).toReal
    linarith

theorem norm_faceWeight_le_one (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (z : M) : ‖faceWeight N s₁ s₂ ρ z‖ ≤ 1 := by
  rw [faceWeight, Complex.norm_real, Real.norm_eq_abs]
  exact abs_faceWeightR_le_one N s₁ s₂ ρ z

variable [BorelSpace M]

theorem continuous_faceCoordinates : Continuous fun y : ℝ => chartProductCoordinates.symm (0, y) :=
  chartProductCoordinates.symm.continuous.comp (continuous_const.prodMk continuous_id)

theorem measurableSet_faceSet (k : ι) : MeasurableSet (faceSet c k) := measurableSet_face k

theorem continuousOn_faceMap (k : ι) : ContinuousOn (faceMap c k) (faceSet c k) :=
  (c k).continuousOn_coordinateClosure_inverse.comp continuous_faceCoordinates.continuousOn
    fun _ hy => face_mem_coordinateClosure k hy

include hc in
theorem continuousOn_faceDensity (N : SurfaceConductivityDensity c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (k : ι) :
    ContinuousOn (faceDensity N s₁ s₂ ρ k) (faceSet c k) := by
  have hm : Continuous (fun p : Mat₂ × Covector => p.1 *ᵥ p.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have hcur : ∀ {f : M → ℝ}, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f →
      ContinuousOn (fun p => (N.coeff k p *ᵥ surfaceChartCovector f (c k) p) 0)
        (c k).coordinateClosure := fun hf =>
    (continuous_apply (0 : Fin 2)).comp_continuousOn (hm.comp_continuousOn
      ((N.continuousOn k).prodMk (surfaceChartCovector_continuousOn _ hf (c k) (hc k))))
  have hmap : MapsTo (fun y : ℝ => chartProductCoordinates.symm (0, y)) (faceSet c k)
      (c k).coordinateClosure := fun _ hy => face_mem_coordinateClosure k hy
  have hX := ((hcur hs₁).sub (hcur hs₂)).comp continuous_faceCoordinates.continuousOn hmap
  have hφ := continuousOn_faceMap (c := c) k
  exact (((ρ k).property.continuous.comp_continuousOn hφ).mul
    ((continuousOn_const.div (hs₁.continuous.comp_continuousOn hφ) fun _ _ =>
      (hs₁pos _).ne').mul hX)).neg

include hc in
theorem integrableOn_faceDensity [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (k : ι) :
    IntegrableOn (faceDensity N s₁ s₂ ρ k) (faceSet c k) :=
  (integrableOn_facePairing hc N hs₁ hs₂ hs₁pos ρ hρ (g := fun _ => 1) continuous_const k).neg

include hc in
theorem isFiniteMeasure_facePlus [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) : IsFiniteMeasure (facePlus N s₁ s₂ ρ) :=
  isFiniteMeasure_finset_sum _ fun k => isFiniteMeasure_pushDensityMeasure
    (integrableOn_faceDensity hc N hs₁ hs₂ hs₁pos ρ hρ k)

include hc in
theorem isFiniteMeasure_faceMinus [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) : IsFiniteMeasure (faceMinus N s₁ s₂ ρ) :=
  isFiniteMeasure_finset_sum _ fun k => isFiniteMeasure_pushDensityMeasure
    (integrableOn_faceDensity hc N hs₁ hs₂ hs₁pos ρ hρ k).neg

include hc in
theorem isFiniteMeasure_faceMeasure [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) : IsFiniteMeasure (faceMeasure N s₁ s₂ ρ) := by
  have := isFiniteMeasure_facePlus hc N hs₁ hs₂ hs₁pos ρ hρ
  have := isFiniteMeasure_faceMinus hc N hs₁ hs₂ hs₁pos ρ hρ
  unfold faceMeasure
  infer_instance

include hc in
/-- `∫ G dν₊ - ∫ G dν₋ = facePairingR G`. -/
theorem integral_facePlus_sub_faceMinus [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) {G : M → ℝ} (hG : Continuous G) :
    ∫ z, G z ∂(facePlus N s₁ s₂ ρ) - ∫ z, G z ∂(faceMinus N s₁ s₂ ρ) =
      facePairingR N s₁ s₂ ρ G := by
  obtain ⟨CG, hCG⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  have hβ := fun k => continuousOn_faceDensity hc N hs₁ hs₂ hs₁pos ρ k
  have hβi := fun k => integrableOn_faceDensity hc N hs₁ hs₂ hs₁pos ρ hρ k
  have hint : ∀ (r : ℝ → ℝ) (k : ι), IntegrableOn r (faceSet c k) → Integrable G
      (pushDensityMeasure volume (faceSet c k) (faceMap c k) r) := by
    intro r k hr
    have := isFiniteMeasure_pushDensityMeasure (φ := faceMap c k) hr
    exact Integrable.of_bound hG.measurable.aestronglyMeasurable CG
      (Eventually.of_forall fun z => hCG z (mem_univ z))
  have hGφ : ∀ k, ContinuousOn (fun y => G (faceMap c k y)) (faceSet c k) :=
    fun k => hG.comp_continuousOn (continuousOn_faceMap k)
  have hloc : ∀ (r : ℝ → ℝ) (k : ι), ContinuousOn r (faceSet c k) →
      IntegrableOn r (faceSet c k) →
      IntegrableOn (fun y => max (r y) 0 • G (faceMap c k y)) (faceSet c k) := by
    intro r k hr hri
    refine Integrable.mono' (hri.norm.mul_const CG) ?_ ?_
    · exact ((hr.sup continuousOn_const).smul (hGφ k)).aestronglyMeasurable
        (measurableSet_faceSet k)
    · refine (ae_restrict_iff' (measurableSet_faceSet k)).2 (Eventually.of_forall fun y _ => ?_)
      rw [norm_smul]
      refine mul_le_mul ?_ (hCG _ (mem_univ _)) (norm_nonneg _) (norm_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
  unfold facePlus faceMinus
  rw [integral_finsetSum_measure fun k _ => hint _ k (hβi k),
    integral_finsetSum_measure fun k _ => hint (fun y => -faceDensity N s₁ s₂ ρ k y) k (hβi k).neg, ← Finset.sum_sub_distrib]
  unfold facePairingR
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_pushDensityMeasure (measurableSet_faceSet k) (continuousOn_faceMap k) (hβ k)
      hG.measurable.aestronglyMeasurable,
    integral_pushDensityMeasure (r := fun y => -faceDensity N s₁ s₂ ρ k y)
      (measurableSet_faceSet k) (continuousOn_faceMap k) (hβ k).neg
      hG.measurable.aestronglyMeasurable,
    ← integral_neg]
  refine (integral_sub (hloc _ k (hβ k) (hβi k))
    (hloc (fun y => -faceDensity N s₁ s₂ ρ k y) k (hβ k).neg (hβi k).neg)).symm.trans ?_
  refine setIntegral_congr_fun (measurableSet_faceSet k) fun y _ => ?_
  simp only [smul_eq_mul, ← sub_mul, max_zero_sub_eq_self, faceDensity, faceMap]
  ring

include hc in
/-- `∫ b G dν = ∫ G dν₊ - ∫ G dν₋`. -/
theorem integral_faceWeightR_mul [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) {G : M → ℝ} (hG : Continuous G) :
    ∫ z, faceWeightR N s₁ s₂ ρ z * G z ∂(faceMeasure N s₁ s₂ ρ) =
      ∫ z, G z ∂(facePlus N s₁ s₂ ρ) - ∫ z, G z ∂(faceMinus N s₁ s₂ ρ) := by
  have := isFiniteMeasure_facePlus hc N hs₁ hs₂ hs₁pos ρ hρ
  have := isFiniteMeasure_faceMinus hc N hs₁ hs₂ hs₁pos ρ hρ
  have := isFiniteMeasure_faceMeasure hc N hs₁ hs₂ hs₁pos ρ hρ
  obtain ⟨CG, hCG⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  set ν := faceMeasure N s₁ s₂ ρ
  have hle₁ : facePlus N s₁ s₂ ρ ≤ ν := Measure.le_add_right le_rfl
  have hle₂ : faceMinus N s₁ s₂ ρ ≤ ν := Measure.le_add_left le_rfl
  have hac₁ := Measure.absolutelyContinuous_of_le hle₁
  have hac₂ := Measure.absolutelyContinuous_of_le hle₂
  have hGi : ∀ μ : Measure M, IsFiniteMeasure μ → Integrable G μ := fun μ _ =>
    Integrable.of_bound hG.measurable.aestronglyMeasurable CG
      (Eventually.of_forall fun z => hCG z (mem_univ z))
  have hmin : ∀ {μ : Measure M}, μ ≤ ν → ∀ᵐ z ∂ν,
      min 1 (μ.rnDeriv ν z).toReal = (μ.rnDeriv ν z).toReal := by
    intro μ hμ
    filter_upwards [Measure.rnDeriv_le_one_of_le hμ] with z hz
    refine min_eq_right ?_
    have := ENNReal.toReal_mono ENNReal.one_ne_top hz
    simpa using this
  have e : (fun z => faceWeightR N s₁ s₂ ρ z * G z) =ᵐ[ν] fun z =>
      ((facePlus N s₁ s₂ ρ).rnDeriv ν z).toReal * G z -
        ((faceMinus N s₁ s₂ ρ).rnDeriv ν z).toReal * G z := by
    filter_upwards [hmin hle₁, hmin hle₂] with z h₁ h₂
    simp only [faceWeightR]
    rw [h₁, h₂, sub_mul]
  have i₁ : Integrable (fun z => ((facePlus N s₁ s₂ ρ).rnDeriv ν z).toReal * G z) ν :=
    (integrable_toReal_rnDeriv_mul_iff hac₁).2 (hGi _ inferInstance)
  have i₂ : Integrable (fun z => ((faceMinus N s₁ s₂ ρ).rnDeriv ν z).toReal * G z) ν :=
    (integrable_toReal_rnDeriv_mul_iff hac₂).2 (hGi _ inferInstance)
  have k₁ := integral_toReal_rnDeriv_mul hac₁ (f := G)
  have k₂ := integral_toReal_rnDeriv_mul hac₂ (f := G)
  rw [integral_congr_ae e, integral_sub i₁ i₂, k₁, k₂]

include hc in
/-- **Boundary representation.** `∫ b (G + i H) dν = facePairingR G + i facePairingR H`. -/
theorem integral_faceMeasure [CompactSpace M] (N : SurfaceConductivityDensity c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (G H : M → ℝ) (hG : Continuous G)
    (hH : Continuous H) :
    ∫ z, faceWeight N s₁ s₂ ρ z * ((G z : ℂ) + Complex.I * (H z : ℂ)) ∂(faceMeasure N s₁ s₂ ρ) =
      (facePairingR N s₁ s₂ ρ G : ℂ) + Complex.I * (facePairingR N s₁ s₂ ρ H : ℂ) := by
  have := isFiniteMeasure_faceMeasure hc N hs₁ hs₂ hs₁pos ρ hρ
  have hbi : ∀ {F : M → ℝ}, Continuous F →
      Integrable (fun z => faceWeightR N s₁ s₂ ρ z * F z) (faceMeasure N s₁ s₂ ρ) := by
    intro F hF
    obtain ⟨CF, hCF⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
    refine Integrable.of_bound ((measurable_faceWeightR N s₁ s₂ ρ).mul
      hF.measurable).aestronglyMeasurable CF (Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |faceWeightR N s₁ s₂ ρ z| * ‖F z‖ ≤ 1 * CF :=
          mul_le_mul (abs_faceWeightR_le_one N s₁ s₂ ρ z) (hCF z (mem_univ z)) (norm_nonneg _)
            zero_le_one
      _ = CF := one_mul _
  have e : (fun z => faceWeight N s₁ s₂ ρ z * ((G z : ℂ) + Complex.I * (H z : ℂ))) =
      fun z => ((faceWeightR N s₁ s₂ ρ z * G z : ℝ) : ℂ) +
        Complex.I * ((faceWeightR N s₁ s₂ ρ z * H z : ℝ) : ℂ) := by
    funext z
    simp only [faceWeight]
    push_cast
    ring
  have iG : Integrable (fun z => ((faceWeightR N s₁ s₂ ρ z * G z : ℝ) : ℂ))
      (faceMeasure N s₁ s₂ ρ) := (hbi hG).ofReal
  have iH : Integrable (fun z => Complex.I * ((faceWeightR N s₁ s₂ ρ z * H z : ℝ) : ℂ))
      (faceMeasure N s₁ s₂ ρ) := (hbi hH).ofReal.const_mul Complex.I
  have a₁ := integral_add iG iH
  have a₂ : ∫ z, Complex.I * ((faceWeightR N s₁ s₂ ρ z * H z : ℝ) : ℂ) ∂(faceMeasure N s₁ s₂ ρ)
      = Complex.I * ((∫ z, faceWeightR N s₁ s₂ ρ z * H z ∂(faceMeasure N s₁ s₂ ρ) : ℝ) : ℂ) := by
    rw [integral_const_mul, integral_complex_ofReal]
  have a₃ : ∫ z, ((faceWeightR N s₁ s₂ ρ z * G z : ℝ) : ℂ) ∂(faceMeasure N s₁ s₂ ρ)
      = ((∫ z, faceWeightR N s₁ s₂ ρ z * G z ∂(faceMeasure N s₁ s₂ ρ) : ℝ) : ℂ) :=
    integral_complex_ofReal
  rw [e, a₁, a₂, a₃, integral_faceWeightR_mul hc N hs₁ hs₂ hs₁pos ρ hρ hG,
    integral_faceWeightR_mul hc N hs₁ hs₂ hs₁pos ρ hρ hH,
    integral_facePlus_sub_faceMinus hc N hs₁ hs₂ hs₁pos ρ hρ hG,
    integral_facePlus_sub_faceMinus hc N hs₁ hs₂ hs₁pos ρ hρ hH]

end PLaplaceGenus

#print axioms PLaplaceGenus.isFiniteMeasure_faceMeasure
#print axioms PLaplaceGenus.integral_facePlus_sub_faceMinus
#print axioms PLaplaceGenus.integral_faceWeightR_mul
#print axioms PLaplaceGenus.integral_faceMeasure
#print axioms PLaplaceGenus.measurable_faceWeight
#print axioms PLaplaceGenus.norm_faceWeight_le_one
