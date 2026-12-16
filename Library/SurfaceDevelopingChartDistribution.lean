import SurfaceDevelopingChartDensityAdjoint
import SurfaceDevelopingAreaChart
import SurfaceDevelopingTestHilbert
import SurfaceInteriorAmbientExtension

noncomputable section

set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function MeasureTheory
open scoped ContDiff Manifold Topology ENNReal

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {O : Set M} (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (C : RelativelyCompactSurfaceChart M) (hC : C.chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hdet : ∀ q ∈ C.domain,
    0 < (euclideanJacobian (fderiv ℝ (κ ∘ C.coordinates.symm) q)).det)

local notation "V" => (SurfaceCompactSmoothTests O)
local notation "J" => surfaceDevelopingAreaDensity κ C

include hC hκ hdet in
/-- A Euclidean compact smooth test lifts to a surface test after division
by the actual positive chart density. The support stays on that sheet. -/
theorem exists_surfaceDevelopingDensityTestLift
    {Ω : Set E} (hΩ : Ω ⊆ C.domain) (hO : C.coordinates.symm '' Ω ⊆ O)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηs : tsupport η ⊆ Ω) :
    ∃ f : V, tsupport f.val ⊆ C.source ∧
      EqOn (fun q => J q * f.val (C.coordinates.symm q)) η C.domain := by
  classical
  let φ : E → ℝ := fun q => η q / J q
  have hφs : tsupport φ ⊆ tsupport η := by
    apply closure_minimal _ (isClosed_tsupport η)
    intro q hq
    apply subset_tsupport
    intro hz
    exact hq (by simp [φ, hz])
  have hpos (q : E) (hq : q ∈ C.domain) : 0 < J q := by
    rw [surfaceDevelopingAreaDensity, surfaceDevelopingJacobian_eq_fderiv κ hκ C hC hq]
    exact abs_pos.mpr (hdet q hq).ne'
  have hφ : ContDiff ℝ ∞ φ := by
    apply contDiff_iff_contDiffAt.mpr
    intro q
    by_cases hq : q ∈ tsupport η
    · have hqD := hΩ (hηs hq)
      have hJ := ((contDiffOn_surfaceDevelopingAreaDensity κ hκ C hC hdet) q hqD).contDiffAt
        (C.domain.isOpen.mem_nhds hqD)
      exact hη.contDiffAt.div hJ (hpos q hqD).ne'
    · have hzero := notMem_tsupport_iff_eventuallyEq.mp hq
      apply contDiffAt_const.congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      change η y / J y = 0
      rw [show η y = 0 from hy, zero_div]
  have hφΩ : tsupport φ ⊆ Ω := hφs.trans hηs
  have hφD : tsupport φ ⊆ C.domain := hφΩ.trans hΩ
  let F := C.source.indicator (φ ∘ C.coordinates)
  obtain ⟨hF, hFc, hFI⟩ := C.smooth_interior_ambientExtension hC hφ
    (fun _ hq => (hφD hq).1) (fun _ hq => (hφD hq).2)
  have hFs : tsupport F ⊆ C.source := (C.smooth_subordinate_ambientCutoff hC hφ
    (fun _ hq => (hφD hq).1)).2
  have hsource (x : M) (hx : x ∈ C.source) : x ∈ C.coordinates.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using C.source_subset hx
  have hFO : tsupport F ⊆ O := by
    intro x hx
    have hxs := hFs hx
    have hxφ : C.coordinates x ∈ tsupport φ := by
      by_contra hnq
      have hc' : ContinuousAt (C.coordinates : M → E) x :=
        (C.chart.continuousOn_extend (I := 𝓡∂ 2) x (hsource x hxs)).continuousAt
          (by simpa only [OpenPartialHomeomorph.extend_source] using
            C.chart.open_source.mem_nhds (C.source_subset hxs))
      have hnear : ∀ᶠ y in 𝓝 x, C.coordinates y ∈ (tsupport φ)ᶜ :=
        hc'.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds hnq)
      apply (notMem_tsupport_iff_eventuallyEq.2 ?_) hx
      filter_upwards [hnear, C.isOpen_source.mem_nhds hxs] with y hy hys
      change F y = 0
      rw [show F y = φ (C.coordinates y) from indicator_of_mem hys _]
      exact image_eq_zero_of_notMem_tsupport hy
    apply hO
    exact ⟨C.coordinates x, hφΩ hxφ, C.coordinates.left_inv (hsource x hxs)⟩
  refine ⟨⟨F, hF, hFc, hFO⟩, hFs, ?_⟩
  intro q hq
  have hqD := hq
  change q ∈ (C.domain : Set E) at hq
  rw [← C.coordinates_image_source_interior hC] at hq
  obtain ⟨x, ⟨hxs, _⟩, rfl⟩ := hq
  change J (C.coordinates x) * F (C.coordinates.symm (C.coordinates x)) = η (C.coordinates x)
  rw [C.coordinates.left_inv (hsource x hxs),
    show F x = φ (C.coordinates x) from indicator_of_mem hxs _]
  dsimp only [φ]
  exact mul_div_cancel₀ _ (hpos _ hqD).ne'

variable {ι : Type*} [Fintype ι] [MeasurableSpace M] [BorelSpace M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j)) ((c i).coordinateChange (c j)).source q).det)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
  (hρ : ρ.IsSubordinate (fun i => (c i).source))

local notation "dArea" => surfaceDevelopingAreaMeasure c κ ρ
local notation "dLocal" => Measure.restrict dArea O

include hc horient hκ hImm hρ in
/-- Convert a distributional surface pairing with adapted density to the
ordinary Euclidean pairing on a single chart. Both scalar reads have the
density multiplied in, so the operator read is the Lebesgue transpose. -/
theorem surfaceDeveloping_distributionalPairing_singleChart
    (P : Module.End ℝ V) (j : ι) (w F : Lp ℝ 2 dLocal)
    (hDistribution : ∀ f : V,
      (∫ x, (w : M → ℝ) x * (P f).val x ∂dLocal) =
        ∫ x, (F : M → ℝ) x * f.val x ∂dLocal)
    (f : V) (hf : tsupport f.val ⊆ (c j).source) (hPf : tsupport (P f).val ⊆ (c j).source)
    (φ η : E → ℝ)
    (hφ : EqOn (fun q => surfaceDevelopingAreaDensity κ (c j) q *
      (P f).val ((c j).coordinates.symm q)) φ (c j).domain)
    (hη : EqOn (fun q => surfaceDevelopingAreaDensity κ (c j) q *
      f.val ((c j).coordinates.symm q)) η (c j).domain) :
    (∫ q in ((c j).domain : Set E), (w : M → ℝ) ((c j).coordinates.symm q) * φ q) =
      ∫ q in ((c j).domain : Set E), (F : M → ℝ) ((c j).coordinates.symm q) * η q := by
  let _ := isFiniteMeasure_surfaceDevelopingAreaMeasure c hc hκ ρ
  have read (g : V) (u : Lp ℝ 2 dLocal) (hg : tsupport g.val ⊆ (c j).source)
      (ξ : E → ℝ) (hξ : EqOn (fun q => surfaceDevelopingAreaDensity κ (c j) q *
        g.val ((c j).coordinates.symm q)) ξ (c j).domain) :
      (∫ x, (u : M → ℝ) x * g.val x ∂dLocal) =
        ∫ q in ((c j).domain : Set E), (u : M → ℝ) ((c j).coordinates.symm q) * ξ q := by
    have hs : support (fun x => (u : M → ℝ) x * g.val x) ⊆ tsupport g.val := by
      intro x hx
      apply subset_tsupport
      change g.val x ≠ 0
      exact fun hz => hx (by change (u : M → ℝ) x * g.val x = 0; rw [hz, mul_zero])
    have hInt : Integrable (fun x => (u : M → ℝ) x * g.val x) dArea :=
      (integrableOn_iff_integrable_of_support_subset (hs.trans g.property.2.2)).mp
        ((Lp.memLp u).integrable_mul (surfaceCompactSmoothTests_memLp dLocal g))
    have hz : ∀ᵐ x ∂dArea, x ∉ O → (u : M → ℝ) x * g.val x = 0 :=
      Eventually.of_forall fun x hx => by
        by_contra hn
        exact hx (g.property.2.2 (hs hn))
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz,
      integral_surfaceDevelopingAreaMeasure_single_chart c hc horient κ hκ hImm ρ hρ hInt j
        (hs.trans hg)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ((c j).domain).isOpen.measurableSet] with q hq
    rw [← hξ hq]
    ring
  rw [← read (P f) w hPf φ hφ, ← read f F hf η hη]
  exact hDistribution f

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceDevelopingDensityTestLift
#print axioms PLaplaceGenus.surfaceDeveloping_distributionalPairing_singleChart
