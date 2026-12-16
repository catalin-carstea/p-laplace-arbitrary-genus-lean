import ScalarRecoveryMeasureFace

/-!
# Refined conditional caller of premise B5b: measures discharged

`SurfaceCGOLocalization` (`ScalarRecoveryCaller.lean`) asks for measures `μ, ν`, weights
`W, b`, chart factors `J` with the representation of `bulkPairingR`, `facePairingR` and the
chart reading of `W`. These are now constructed (`ScalarRecoveryMeasure*.lean`):

* `μ = bulkMeasure g ρ` (area of a reference metric `g`), `W = potentialWeight g N s₁ s₂`
  (the scalar `q₁ - q₂`, chart independent by the Piola identity), `J = refDensity g`;
* `ν = faceMeasure N s₁ s₂ ρ`, `b = faceWeight N s₁ s₂ ρ` (Radon–Nikodym form of the signed
  boundary functional `facePairingR`).

Results.

* `SurfaceCGOGoodPoints` : the remaining hypothesis — a subordinate partition `ρ`, a reference
  metric `g` and a set `G` of good points dense in `M°` at each of which there are CGO data
  (`SurfaceCGOAt`) for **these** explicit `μ, ν, W, b`.
* `surfaceCGOLocalization_of_surfaceCGOGoodPoints` : `SurfaceCGOGoodPoints → SurfaceCGOLocalization`.
* `fixedConformalFactorPremiseDN_of_surfaceCGOGoodPoints` : **refined conditional caller.**
* `ae_faceMeasure_boundary` : `ν` is concentrated on `∂M` (for the field `sep_boundary`).
* `exists_innerBoundaryWindow_nonempty` : the covering hypothesis and a nonempty boundary give a
  chart whose inner boundary window is nonempty (this, not `(c root).center.val 0 = 0`, is what
  the anchor lemma `innerBoundaryWindow_lp_ne_zero_of_ae_eq_one` uses; a boundary-centered chart
  is not derivable for an arbitrary chart family).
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
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **Remaining hypothesis of Lemma 13 on the surface.** For every fixed-factor decomposition
there are a subordinate partition `ρ`, a reference metric `g` and a set `G` of good points,
dense in `M°`, with CGO data (`SurfaceCGOAt`) at every `p ∈ G` for the explicit measures
`bulkMeasure g ρ`, `faceMeasure N s₁ s₂ ρ` and weights `potentialWeight g N s₁ s₂`,
`faceWeight N s₁ s₂ ρ`. -/
def SurfaceCGOGoodPoints [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] : Prop :=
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
        (g : SurfaceMetricInCharts c) (G : Set M),
        (∀ x ∈ (𝓡∂ 2).interior M, x ∈ closure G) ∧
        ∀ p ∈ G, Nonempty (SurfaceCGOAt C₁ C₂ s₁ s₂ (bulkMeasure g ρ) (faceMeasure N s₁ s₂ ρ)
          (potentialWeight g N s₁ s₂) (faceWeight N s₁ s₂ ρ) p)

include hc horient in
/-- The measures and weights of `SurfaceCGOLocalization` are discharged. -/
theorem surfaceCGOLocalization_of_surfaceCGOGoodPoints [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (hL : SurfaceCGOGoodPoints hc horient) :
    SurfaceCGOLocalization hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  obtain ⟨ρ, hρ, g, G, hG, hgood⟩ :=
    hL hcover hbd C₁ C₂ h₁ h₂ hDN hnorm N s₁ s₂ hN hs₁ hs₂ hs₁pos hs₂pos hs₀ hC₁ hC₂ hdet
  have hμ := isFiniteMeasure_bulkMeasure hc g ρ
  have hν := isFiniteMeasure_faceMeasure hc N hs₁ hs₂ hs₁pos ρ hρ
  refine ⟨ρ, hρ, ‹_›, bulkMeasure g ρ, faceMeasure N s₁ s₂ ρ, hμ, hν, potentialWeight g N s₁ s₂,
    faceWeight N s₁ s₂ ρ, refDensity g, G, ?_, ?_, ?_, hG, hgood⟩
  · exact fun G' H' hG' hH' => integral_bulkMeasure hc horient hcover g N hN hs₁ hs₂ hs₁pos
      hs₂pos ρ G' H' hG' hH'
  · exact fun G' H' hG' hH' => integral_faceMeasure hc N hs₁ hs₂ hs₁pos ρ hρ G' H' hG' hH'
  · exact potentialWeight_read hc horient g N hN hs₁ hs₂

include hc horient in
/-- **Refined conditional caller of premise B5b (DN form).** Only the good points with their CGO
data (`SurfaceCGOGoodPoints`) and a boundary-centered chart remain. -/
theorem fixedConformalFactorPremiseDN_of_surfaceCGOGoodPoints [CompactSpace M] [ConnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (root : ι) (hroot : (c root).center.val 0 = 0)
    (hL : SurfaceCGOGoodPoints hc horient) : FixedConformalFactorPremiseDN hc horient :=
  fixedConformalFactorPremiseDN_of_surfaceCGOLocalization hc horient root hroot
    (surfaceCGOLocalization_of_surfaceCGOGoodPoints hc horient hL)

include hc in
/-- The boundary measure is concentrated on `∂M`. -/
theorem ae_faceMeasure_boundary [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (N : SurfaceConductivityDensity c) (s₁ s₂ : M → ℝ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
    ∀ᵐ z ∂(faceMeasure N s₁ s₂ ρ), z ∈ (𝓡∂ 2).boundary M := by
  have hclosed : IsClosed ((𝓡∂ 2).boundary M) := by
    rw [← (𝓡∂ 2).compl_interior]
    exact ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).isClosed_compl
  have hk : ∀ k (r : ℝ → ℝ), ∀ᵐ z ∂(pushDensityMeasure volume (faceSet c k) (faceMap c k) r),
      z ∈ (𝓡∂ 2).boundary M := by
    intro k r
    unfold pushDensityMeasure
    refine (ae_map_iff (aemeasurable_pushDensity (measurableSet_faceSet k) (continuousOn_faceMap k) r)
      (p := fun z => z ∈ (𝓡∂ 2).boundary M) hclosed.measurableSet).2 ?_
    exact (withDensity_absolutelyContinuous _ _).ae_le
      ((ae_restrict_iff' (measurableSet_faceSet k)).2
        (Eventually.of_forall fun y hy => face_mem_boundary hc k hy))
  have hsum : ∀ (r : ι → ℝ → ℝ), ∀ᵐ z ∂(∑ k, pushDensityMeasure volume (faceSet c k)
      (faceMap c k) (r k)), z ∈ (𝓡∂ 2).boundary M := by
    intro r
    rw [ae_iff, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_zero_iff]
    exact fun k _ => ae_iff.1 (hk k (r k))
  unfold faceMeasure facePlus faceMinus
  rw [ae_add_measure_iff]
  exact ⟨hsum _, hsum fun k y => -faceDensity N s₁ s₂ ρ k y⟩

/-- A covering family on a surface with nonempty boundary has a chart with nonempty inner
boundary window. -/
theorem exists_innerBoundaryWindow_nonempty (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty) :
    ∃ i, (c i).innerBoundaryWindow.Nonempty := by
  obtain ⟨x, hx⟩ := hbd
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover ▸ mem_univ x)
  have hxs : x ∈ (c i).chart.source := ((c i).mem_innerSource_iff.mp hi).1
  have h0 := (surfaceBoundaryPoint_iff_chart_zero (hc i) hxs).mp hx
  refine ⟨i, ((c i).chart x).val 1, ?_⟩
  show surfaceBoundaryModelPoint (((c i).chart x).val 1) ∈ (c i).chart '' (c i).innerSource
  rw [surfaceBoundaryModelPoint_tangent h0]
  exact mem_image_of_mem _ hi

end PLaplaceGenus

#print axioms PLaplaceGenus.potentialScalar_compat
#print axioms PLaplaceGenus.potentialWeight_read
#print axioms PLaplaceGenus.measurable_potentialWeight
#print axioms PLaplaceGenus.continuousOn_potentialWeight
#print axioms PLaplaceGenus.exists_norm_potentialWeight_le
#print axioms PLaplaceGenus.integral_bulkMeasure
#print axioms PLaplaceGenus.integral_faceMeasure
#print axioms PLaplaceGenus.norm_faceWeight_le_one
#print axioms PLaplaceGenus.surfaceCGOLocalization_of_surfaceCGOGoodPoints
#print axioms PLaplaceGenus.fixedConformalFactorPremiseDN_of_surfaceCGOGoodPoints
#print axioms PLaplaceGenus.ae_faceMeasure_boundary
#print axioms PLaplaceGenus.exists_innerBoundaryWindow_nonempty
