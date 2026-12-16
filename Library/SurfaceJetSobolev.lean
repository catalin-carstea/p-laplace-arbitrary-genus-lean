import SurfaceJetReadings
import SurfaceSmoothGradients

noncomputable section

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Gradient Manifold NNReal Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {α : ℝ≥0} {B : (i : ι) → Set ((c i).coordinateClosure)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "J" => SurfaceChartJets c α B
local notation "a" => toSobolevChartFamily c hc horient

include hc in
/-- A closed Hölder jet represents a chart Sobolev function for every finite
exponent. The weak gradient is the stored gradient, restricted to the chart. -/
theorem exists_chartSobolev_of_surfaceJet (z : J) (i : ι) :
    ∃ u : W1p volume (c i).domain p,
      W1p.value u =ᵐ[volume.restrict ((c i).domain : Set E)] surfaceJetChartValue c z i ∧
      ∀ᵐ q ∂volume.restrict ((c i).domain : Set E),
        WithLp.ofLp (W1p.gradient u q) = surfaceJetCovector c z i q := by
  let φ := surfaceJetChartValue c z i
  let G : E → E := fun q => (InnerProductSpace.toDual ℝ E).symm (surfaceJetFirst c z i q)
  have hD : ((c i).domain : Set E) ⊆ interior (c i).coordinateClosure := by
    exact ((c i).interior_coordinateClosure_eq_domain (hc i)).ge
  have hφ : ContDiffOn ℝ 1 φ (c i).domain :=
    ((dirichletGraph_contDiffOn α (c i).coordinateClosure isOpen_interior interior_subset
      (B i) (z.val i)).mono hD).of_le (by decide)
  have hcφ : ContinuousOn φ (c i).coordinateClosure := continuousOn_domainRead _ _
  have hcG : ContinuousOn G (c i).coordinateClosure :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn (continuousOn_domainRead _ _)
  have hmem := (c i).domain_subset_coordinateClosure (hc i)
  have hφp : MemLp φ p (volume.restrict ((c i).domain : Set E)) :=
    hcφ.memLp_restrict_of_subset_isCompact (c i).isCompact_coordinateClosure
      (c i).domain.isOpen.measurableSet hmem p
  have hGp : MemLp G p (volume.restrict ((c i).domain : Set E)) :=
    hcG.memLp_restrict_of_subset_isCompact (c i).isCompact_coordinateClosure
      (c i).domain.isOpen.measurableSet hmem p
  have he : G =ᵐ[volume.restrict ((c i).domain : Set E)] ∇ φ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (c i).domain.isOpen.measurableSet]
      with q hq
    change (InnerProductSpace.toDual ℝ E).symm (surfaceJetFirst c z i q) = ∇ φ q
    rw [surfaceJetFirst_eq_fderiv c hc z i hq, ← toDual_gradient]
    exact (InnerProductSpace.toDual ℝ E).symm_apply_apply _
  obtain ⟨u, hu, hgu⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hφ hφp (hGp.ae_eq he)
  refine ⟨u, hu, ?_⟩
  filter_upwards [hgu.trans he.symm] with q hq
  rw [hq]
  funext k
  change WithLp.ofLp (G q) k = surfaceJetFirst c z i q (e k)
  rw [← EuclideanSpace.inner_basisFun_real]
  change (InnerProductSpace.toDual ℝ E (G q)) (e k) = _
  rw [(InnerProductSpace.toDual ℝ E).apply_symm_apply]

set_option maxHeartbeats 2200000 in
/-- A C² jet determines a compatible Sobolev section with its
continuous global value, and with its stored covector in every chart. -/
theorem exists_surfaceSobolev_of_jet [Fintype ι]
    (hpTop : p ≠ ⊤) (hcover : (⋃ i, (c i).innerSource) = univ) (z : J) :
    ∃ (f : M → ℝ) (u : (a).compatibleSubmodule hpTop), Continuous f ∧
      (∀ i (q : (c i).coordinateClosure),
        f ((c i).coordinates.symm q) = surfaceJetChartValue c z i q) ∧
      (∀ i, (W1p.value (u.val i) : E → ℝ) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm) ∧
      (∀ i, ∀ᵐ q ∂(a).chartMeasure i,
        WithLp.ofLp (W1p.gradient (u.val i) q) = surfaceJetCovector c z i q) := by
  obtain ⟨f, ⟨hf, hread⟩, _⟩ := existsUnique_continuous_surfaceJetValue c hcover z
  have hv (i : ι) := exists_chartSobolev_of_surfaceJet c hc (p := p) z i
  choose u huv hug using hv
  have hfval (i : ι) : W1p.value (u i) =ᵐ[(a).chartMeasure i] f ∘ (c i).coordinates.symm := by
    filter_upwards [huv i, ae_restrict_mem (μ := (volume : Measure E))
      (c i).domain.isOpen.measurableSet] with q hq hq'
    have hqc := (c i).domain_subset_coordinateClosure (hc i) hq'
    rw [hq]
    have h := hread i ⟨q, hqc⟩
    rw [surfaceJetChartValue, domainRead_of_mem _ _ hqc]
    exact h.symm
  have hucomp : u ∈ (a).compatibleSubmodule hpTop := by
    apply (a).mem_compatibleSubmodule_of_value_overlap hpTop
    intro i j
    have hsrc := ae_mono (Measure.restrict_mono_set volume ((a).source_le i j)) (hfval i)
    have htgt := ((a).transition i j).ae_comp
      (ae_mono (Measure.restrict_mono_set volume ((a).target_le i j)) (hfval j))
    filter_upwards [hsrc, htgt, ae_restrict_mem (μ := (volume : Measure E))
      ((a).overlapSource i j).isOpen.measurableSet] with q hq hq' ho
    change W1p.value (u i) q = W1p.value (u j) ((c i).coordinateChange (c j) q)
    change W1p.value (u j) ((c i).coordinateChange (c j) q) =
      f ((c j).coordinates.symm ((c i).coordinateChange (c j) q)) at hq'
    rw [symm_coordinateChange_eq ho] at hq'
    exact hq.trans hq'.symm
  refine ⟨f, ⟨u, hucomp⟩, hf, ?_, hfval, hug⟩
  intro i q
  rw [surfaceJetChartValue, domainRead_of_mem _ _ q.2]
  exact hread i q

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_chartSobolev_of_surfaceJet
#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceSobolev_of_jet
