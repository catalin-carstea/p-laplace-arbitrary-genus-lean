import ReconstructionBackgroundMetric
import SurfaceMaximalCharts

/-!
# Reconstruction, steps 4 and 5 on an arbitrary oriented atlas

`reconstruction_background_and_metric_of_pullbackEq_anyAtlas` removes the hypothesis that the
charts transported by `Φ` are atlas charts from `reconstruction_background_and_metric_of_pullbackEq`.
The argument is run in the saturated charted structure `surfaceMaximalChartedSpace`, which keeps
the chosen charts `chartAt` and the fibrewise inner products of the intrinsic metrics; the
chart readings of the metrics agree (`intrinsicChartPlaneMetric_surfaceMaximal`), and the
conclusion is read back with `mfderiv_surfaceMaximal`.
-/

noncomputable section

open Set Filter MeasureTheory Matrix TopologicalSpace TauCeti
open scoped Manifold ENNReal ContDiff Topology

namespace PLaplaceGenus
open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

section Back

variable {M : Type*} [tm : TopologicalSpace M]
  [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M]

/-- Preservation of the intrinsic metric can be read back from the saturated atlas. -/
theorem reconstruction_preservesIntrinsicMetric_of_surfaceMaximal {e : M ≃ₜ M}
    {g₁ g₂ : IntrinsicMetric M}
    (h : @PreservesIntrinsicMetric M M tm tm (@surfaceMaximalChartedSpace M tm cm im)
      (@surfaceMaximalChartedSpace M tm cm im) (@surfaceMaximalIsManifold M tm cm im)
      (@surfaceMaximalIsManifold M tm cm im) e
      (IntrinsicMetric.surfaceMaximal g₁) (IntrinsicMetric.surfaceMaximal g₂)) :
    PreservesIntrinsicMetric e g₁ g₂ := by
  intro x v w
  have hx := h x v w
  with_unfolding_all rw [@mfderiv_surfaceMaximal M M tm tm cm im cm im e x]
  with_unfolding_all exact hx

/-- Real-valued manifold derivatives agree for the chosen and the saturated atlas. -/
theorem reconstruction_mfderiv_real_surfaceMaximal (f : M → ℝ) (x : M) :
    @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm cm _ _ _ _ _ 𝓘(ℝ, ℝ) ℝ _ _ f x =
    @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm (@surfaceMaximalChartedSpace M tm cm im) _ _ _ _ _
      𝓘(ℝ, ℝ) ℝ _ _ f x := by
  unfold mfderiv
  have h : @MDifferentiableAt ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm cm _ _ _ _ _ 𝓘(ℝ, ℝ) ℝ _ _ f x =
      @MDifferentiableAt ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm (@surfaceMaximalChartedSpace M tm cm im)
        _ _ _ _ _ 𝓘(ℝ, ℝ) ℝ _ _ f x := by
    simp only [MDifferentiableAt, ChartedSpace.liftPropAt_iff]
    rfl
  with_unfolding_all rw [h]
  with_unfolding_all rfl

/-- Chart covectors agree for the chosen and the saturated atlas. -/
theorem reconstruction_surfaceChartCovector_surfaceMaximal (f : M → ℝ)
    (d : RelativelyCompactSurfaceChart M) :
    @surfaceChartCovector M tm (@surfaceMaximalChartedSpace M tm cm im) f d =
      surfaceChartCovector f d := by
  funext q k
  unfold surfaceChartCovector surfaceChartDifferential intrinsicInverseChartDeriv
  have e (h : EuclideanHalfSpace 2 → M) (y : EuclideanHalfSpace 2) :
      @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) (EuclideanHalfSpace 2) _ _ _ _ _ _ _ (𝓡∂ 2) M tm cm h y =
      @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) (EuclideanHalfSpace 2) _ _ _ _ _ _ _ (𝓡∂ 2) M tm
        (@surfaceMaximalChartedSpace M tm cm im) h y := by
    unfold mfderiv
    have h' : @MDifferentiableAt ℝ _ _ _ _ _ _ (𝓡∂ 2) (EuclideanHalfSpace 2) _ _
        _ _ _ _ _ (𝓡∂ 2) M tm cm h y =
        @MDifferentiableAt ℝ _ _ _ _ _ _ (𝓡∂ 2) (EuclideanHalfSpace 2) _ _
        _ _ _ _ _ (𝓡∂ 2) M tm (@surfaceMaximalChartedSpace M tm cm im) h y := by
      simp only [MDifferentiableAt, ChartedSpace.liftPropAt_iff]
      rfl
    with_unfolding_all rw [h']
    with_unfolding_all rfl
  dsimp only
  with_unfolding_all rw [← e, ← reconstruction_mfderiv_real_surfaceMaximal]
  with_unfolding_all rfl

/-- A chain rule read in the saturated atlas holds in the chosen atlas. -/
theorem reconstruction_chainRule_of_surfaceMaximal (f g : M → ℝ) (φ : M → M) (x : M)
    (h : @mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm (@surfaceMaximalChartedSpace M tm cm im) _ _ _ _ _
        𝓘(ℝ, ℝ) ℝ _ _ f x =
      (@mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm (@surfaceMaximalChartedSpace M tm cm im) _ _ _ _ _
        𝓘(ℝ, ℝ) ℝ _ _ g (φ x)).comp
        (@mfderiv ℝ _ _ _ _ _ _ (𝓡∂ 2) M tm (@surfaceMaximalChartedSpace M tm cm im) _ _ _ _ _
          (𝓡∂ 2) M tm (@surfaceMaximalChartedSpace M tm cm im) φ x)) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f x =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (φ x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x) := by
  have e1 := reconstruction_mfderiv_real_surfaceMaximal (cm := cm) (im := im) f x
  have e2 := reconstruction_mfderiv_real_surfaceMaximal (cm := cm) (im := im) g (φ x)
  have e3 := mfderiv_surfaceMaximal (cm := cm) (im := im) (cn := cm) (inn := im) φ x
  rw [e1, e2, e3]
  exact h

end Back

variable {M ι : Type*} [tm : TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [cm : ChartedSpace (EuclideanHalfSpace 2) M] [im : IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "Vp" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "Tp" => surfaceBoundaryTraceL c hc horient hp hpTop

set_option linter.style.haveILetI false in
set_option maxHeartbeats 20000000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency false in
/-- **Steps 4 and 5, any oriented atlas.** For the same boundary-fixing `Φ` with
`Φ^* C₂ = C₁` between the actual linearized densities, `F₁ = F₂ ∘ Φ`, `Φ^* dF₂ = dF₁` and
`Φ^* g₂ = g₁`. -/
theorem reconstruction_background_and_metric_of_pullbackEq_anyAtlas
    (hp₂ : p ≠ 2)
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₁ g₂ : IntrinsicMetric M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (u₁ u₂ : Vp) (hbase : Tp u₁ = Tp u₂)
    {F₁ F₂ : M → ℝ} (hF₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₁) (hF₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ) 1 F₂)
    (hnc₁ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₁ x ≠ 0) (hnc₂ : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₂ x ≠ 0)
    (hval₁ : ∀ i, (W1p.value (u₁.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F₁ ∘ (c i).coordinates.symm)
    (hval₂ : ∀ i, (W1p.value (u₂.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F₂ ∘ (c i).coordinates.symm)
    (hweak₁ : let part := surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (fun _ => 1) ρ hρ
      ∀ w : Vp, Tp w = 0 → (a).metricFluxIntegral part.metric part.weighted u₁.1 w.1 = 0)
    (hweak₂ : let part := surfaceWeightedPartition c hc horient (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) ρ hρ
      ∀ w : Vp, Tp w = 0 → (a).metricFluxIntegral part.metric part.weighted u₂.1 w.1 = 0)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) :
    let hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
    let C₁ := SurfaceConductivityDensity.linearized hc horient hpR
      (SurfaceMetricInCharts.ofIntrinsic c hc g₁) (fun _ => 1) continuous_const
      (fun _ => zero_lt_one) (NoncriticalCovectors.ofC1Representative hc horient F₁ hF₁ hnc₁)
    let C₂ := SurfaceConductivityDensity.linearized hc horient hpR
      (SurfaceMetricInCharts.ofIntrinsic c hc g₂) (fun _ => 1) continuous_const
      (fun _ => zero_lt_one) (NoncriticalCovectors.ofC1Representative hc horient F₂ hF₂ hnc₂)
    SurfaceConductivityDensity.PullbackEq c Φ C₁ C₂ →
    F₁ = F₂ ∘ Φ ∧
      (∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ) F₁ x =
        (mfderiv (𝓡∂ 2) 𝓘(ℝ) F₂ (Φ x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x)) ∧
      PreservesIntrinsicMetric Φ.toHomeomorph g₁ g₂ := by
  intro hpR C₁ C₂ hpull
  have hc' : ∀ i, (c i).chart ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun i => IsManifold.subset_maximalAtlas (hc i)
  have hd' : ∀ i, ((c i).pullbackChart Φ.toHomeomorph).chart ∈
      IsManifold.maximalAtlas (𝓡∂ 2) ∞ M :=
    fun i => (c i).pullbackChart_mem_maximalAtlas Φ (hc' i)
  have hg₁ : ∀ i, @intrinsicChartPlaneMetric M tm (@surfaceMaximalChartedSpace M tm cm im)
      (@surfaceMaximalIsManifold M tm cm im) (IntrinsicMetric.surfaceMaximal g₁) (c i) =
      intrinsicChartPlaneMetric g₁ (c i) :=
    fun i => intrinsicChartPlaneMetric_surfaceMaximal g₁ (c i)
  have hg₂ : ∀ i, @intrinsicChartPlaneMetric M tm (@surfaceMaximalChartedSpace M tm cm im)
      (@surfaceMaximalIsManifold M tm cm im) (IntrinsicMetric.surfaceMaximal g₂) (c i) =
      intrinsicChartPlaneMetric g₂ (c i) :=
    fun i => intrinsicChartPlaneMetric_surfaceMaximal g₂ (c i)
  let Φ' := Φ.surfaceMaximal
  let ρ' := ρ.surfaceMaximal
  have hρ' := ρ.surfaceMaximal_isSubordinate hρ
  let g₁' := IntrinsicMetric.surfaceMaximal g₁
  let g₂' := IntrinsicMetric.surfaceMaximal g₂
  have hC₁0 : ∀ i q, C₁.coeff i q = (1 : ℝ) • conductivity p.toReal
      (intrinsicChartPlaneMetric g₁ (c i) q) (surfaceChartCovector F₁ (c i) q) := fun _ _ => rfl
  have hC₂0 : ∀ i q, C₂.coeff i q = (1 : ℝ) • conductivity p.toReal
      (intrinsicChartPlaneMetric g₂ (c i) q) (surfaceChartCovector F₂ (c i) q) := fun _ _ => rfl
  letI : ChartedSpace (EuclideanHalfSpace 2) M := @surfaceMaximalChartedSpace M tm cm im
  letI : IsManifold (𝓡∂ 2) ∞ M := @surfaceMaximalIsManifold M tm cm im
  have hF₁' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F₁ := by
    intro x
    have hx := hF₁ x
    simp only [contMDiffAt_iff] at hx ⊢
    with_unfolding_all exact hx
  have hF₂' : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 F₂ := by
    intro x
    have hx := hF₂ x
    simp only [contMDiffAt_iff] at hx ⊢
    with_unfolding_all exact hx
  have hnc₁' : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F₁ x ≠ 0 := fun x => by
    rw [← reconstruction_mfderiv_real_surfaceMaximal (cm := cm) (im := im) F₁ x]
    exact hnc₁ x
  have hnc₂' : ∀ x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F₂ x ≠ 0 := fun x => by
    rw [← reconstruction_mfderiv_real_surfaceMaximal (cm := cm) (im := im) F₂ x]
    exact hnc₂ x
  have hweak₁' : let part := surfaceWeightedPartition c hc' horient (SurfaceMetricInCharts.ofIntrinsic c hc' g₁') (fun _ => 1) ρ' hρ'
      ∀ w : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc' horient) hpTop,
        surfaceBoundaryTraceL c hc' horient hp hpTop w = 0 →
        (toSobolevChartFamily c hc' horient).metricFluxIntegral part.metric part.weighted
          u₁.1 w.1 = 0 := by
    intro part w hw
    have h := hweak₁ w hw
    change (toSobolevChartFamily c hc' horient).metricFluxIntegral
      (fun i => intrinsicChartPlaneMetric g₁' (c i)) part.weighted u₁.1 w.1 = 0
    rw [show (fun i => intrinsicChartPlaneMetric g₁' (c i)) =
      fun i => @intrinsicChartPlaneMetric M tm cm im g₁ (c i) from funext hg₁]
    exact h
  have hweak₂' : let part := surfaceWeightedPartition c hc' horient (SurfaceMetricInCharts.ofIntrinsic c hc' g₂') (fun _ => 1) ρ' hρ'
      ∀ w : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc' horient) hpTop,
        surfaceBoundaryTraceL c hc' horient hp hpTop w = 0 →
        (toSobolevChartFamily c hc' horient).metricFluxIntegral part.metric part.weighted
          u₂.1 w.1 = 0 := by
    intro part w hw
    have h := hweak₂ w hw
    change (toSobolevChartFamily c hc' horient).metricFluxIntegral
      (fun i => intrinsicChartPlaneMetric g₂' (c i)) part.weighted u₂.1 w.1 = 0
    rw [show (fun i => intrinsicChartPlaneMetric g₂' (c i)) =
      fun i => @intrinsicChartPlaneMetric M tm cm im g₂ (c i) from funext hg₂]
    exact h
  let C₁' := SurfaceConductivityDensity.linearized hc' horient hpR
    (SurfaceMetricInCharts.ofIntrinsic c hc' g₁') (fun _ => 1) continuous_const
    (fun _ => zero_lt_one) (NoncriticalCovectors.ofC1Representative hc' horient F₁ hF₁' hnc₁')
  let C₂' := SurfaceConductivityDensity.linearized hc' horient hpR
    (SurfaceMetricInCharts.ofIntrinsic c hc' g₂') (fun _ => 1) continuous_const
    (fun _ => zero_lt_one) (NoncriticalCovectors.ofC1Representative hc' horient F₂ hF₂' hnc₂')
  have hC₁ : ∀ i q, C₁'.coeff i q = (1 : ℝ) • conductivity p.toReal
      (@intrinsicChartPlaneMetric M tm cm im g₁ (c i) q)
        (@surfaceChartCovector M tm cm F₁ (c i) q) := by
    intro i q
    rw [← hg₁ i, ← reconstruction_surfaceChartCovector_surfaceMaximal (cm := cm) (im := im) F₁]
    rfl
  have hC₂ : ∀ i q, C₂'.coeff i q = (1 : ℝ) • conductivity p.toReal
      (@intrinsicChartPlaneMetric M tm cm im g₂ (c i) q)
        (@surfaceChartCovector M tm cm F₂ (c i) q) := by
    intro i q
    rw [← hg₂ i, ← reconstruction_surfaceChartCovector_surfaceMaximal (cm := cm) (im := im) F₂]
    rfl
  have hpull' : SurfaceConductivityDensity.PullbackEq c Φ' C₁' C₂' := by
    intro i j x hx hΦx hint
    obtain ⟨h1, h2⟩ := hpull i j x hx hΦx hint
    rw [hC₁0, hC₂0] at h2
    refine ⟨h1, ?_⟩
    rw [hC₁, hC₂]
    exact h2
  have hfix' : ∀ x ∈ (𝓡∂ 2).boundary M, Φ' x = x := hfix
  have hinner' : (⋃ i, (c i).innerSource) = univ := hinner
  have hval₁' : ∀ i, (W1p.value (u₁.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F₁ ∘ (c i).coordinates.symm := hval₁
  have hval₂' : ∀ i, (W1p.value (u₂.1 i) : ChartPlane → ℝ) =ᵐ[volume.restrict (c i).domain]
      F₂ ∘ (c i).coordinates.symm := hval₂
  have hbase' : surfaceBoundaryTraceL c hc' horient hp hpTop u₁ =
      surfaceBoundaryTraceL c hc' horient hp hpTop u₂ := hbase
  obtain ⟨h1, h2, h3⟩ := reconstruction_background_and_metric_of_pullbackEq hc' horient hp hpTop
    hp₂ hinner' root hroot g₁' g₂' ρ' hρ' u₁ u₂ hbase' hF₁' hF₂' hnc₁' hnc₂' hval₁' hval₂' hweak₁'
    hweak₂' Φ' hfix' hd' hpull'
  refine ⟨h1, fun x => ?_, ?_⟩
  · have hx := reconstruction_chainRule_of_surfaceMaximal (cm := cm) (im := im) F₁ F₂ (⇑Φ') x
      (h2 x)
    exact hx
  · exact reconstruction_preservesIntrinsicMetric_of_surfaceMaximal (cm := cm) (im := im) h3

end PLaplaceGenus

#print axioms PLaplaceGenus.reconstruction_preservesIntrinsicMetric_of_surfaceMaximal
#print axioms PLaplaceGenus.reconstruction_mfderiv_real_surfaceMaximal
#print axioms PLaplaceGenus.reconstruction_surfaceChartCovector_surfaceMaximal
#print axioms PLaplaceGenus.reconstruction_chainRule_of_surfaceMaximal
#print axioms PLaplaceGenus.reconstruction_background_and_metric_of_pullbackEq_anyAtlas
