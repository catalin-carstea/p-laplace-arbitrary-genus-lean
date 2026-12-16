import SurfaceJetReadings
import SurfaceSmoothGradients
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Topology.MetricSpace.Holder

noncomputable section

set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 130000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Topology

namespace PLaplaceGenus.DirichletHolder

section Domain

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def holderOfContDiffOnCompactConvex
    {s : Set E} (hs : IsCompact s) (hc : Convex ℝ s) {f : E → V}
    (hf : ContDiffOn ℝ 1 f s) {α : ℝ≥0} (hα : α ≤ 1) : HolderSpace α s V := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have hloc : LocallyLipschitzOn s f :=
    fun x hx => (hf x hx).exists_lipschitzOnWith hc
  let K := (hloc.exists_lipschitzOnWith_of_compact hs).choose
  have hK : LipschitzOnWith K f s := (hloc.exists_lipschitzOnWith_of_compact hs).choose_spec
  let F : s →ᵇ V := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : s => f x, hf.continuousOn.domRestrict⟩
  have hnorm (x : E) (hx : x ∈ s) : ‖f x‖ ≤ (‖F‖₊ : ℝ) :=
    BoundedContinuousFunction.norm_coe_le_norm F ⟨x, hx⟩
  refine HolderSpace.ofBoundedContinuousFunction F ⟨K + 2 * ‖F‖₊, ?_⟩
  intro x y
  exact hK.holderOnWith_of_norm_le hnorm hα x x.2 y y.2

theorem holderOfContDiffOnCompactConvex_apply
    {s : Set E} (hs : IsCompact s) (hc : Convex ℝ s) {f : E → V}
    (hf : ContDiffOn ℝ 1 f s) {α : ℝ≥0} (hα : α ≤ 1) (x : s) :
    holderOfContDiffOnCompactConvex hs hc hf hα x = f x := rfl

/-- A (C^3) function on a compact convex core gives a compatible
(C^{2,α}) jet by storing its first two derivatives within the core. -/
def chartJetOfContDiffOn {s : Set E} (hs : IsCompact s) (hc : Convex ℝ s)
    (hi : (interior s).Nonempty) {f : E → ℝ} (hf : ContDiffOn ℝ 3 f s)
    {α : ℝ≥0} (hα : α ≤ 1) (B : Set s) (hB : ∀ x ∈ B, f x = 0) :
    dirichletGraph (F := ℝ) α s (interior s) B := by
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let G := fderivWithin ℝ f s
  let H := fderivWithin ℝ G s
  have huniq : UniqueDiffOn ℝ s := uniqueDiffOn_convex hc hi
  have hG : ContDiffOn ℝ 2 G s := hf.fderivWithin huniq (by decide)
  have hH : ContDiffOn ℝ 1 H s := hG.fderivWithin huniq (by decide)
  let fv : s →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : s => f x, hf.continuousOn.domRestrict⟩
  let gv : s →ᵇ (E →L[ℝ] ℝ) := BoundedContinuousFunction.mkOfCompact
    ⟨fun x : s => G x, hG.continuousOn.domRestrict⟩
  let hv := holderOfContDiffOnCompactConvex hs hc hH hα
  refine ⟨(fv, gv, hv), ?_, ?_, hB⟩
  · intro x hx
    have hsn := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    have hxs : x ∈ s := interior_subset hx
    rw [domainRead_of_mem _ _ hxs]
    change HasFDerivAt (domainRead s fv) (G x) x
    exact ((hf.differentiableOn (by decide) x hxs).hasFDerivWithinAt.hasFDerivAt hsn).congr_of_eventuallyEq
        (Filter.mem_of_superset hsn fun y hy => domainRead_of_mem s fv hy)
  · intro x hx
    have hsn := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
    have hxs : x ∈ s := interior_subset hx
    rw [domainRead_of_mem _ _ hxs]
    change HasFDerivAt (domainRead s gv) (hv ⟨x, hxs⟩) x
    rw [holderOfContDiffOnCompactConvex_apply]
    exact ((hG.differentiableOn (by decide) x hxs).hasFDerivWithinAt.hasFDerivAt hsn).congr_of_eventuallyEq
        (Filter.mem_of_superset hsn fun y hy => domainRead_of_mem s gv hy)

end Domain

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

omit [Fintype ι] in
include hc in
/-- A smooth surface function has smooth readings within each closed chart core. -/
theorem contDiffOn_coordinateClosure_infty_of_contMDiff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) (i : ι) :
    ContDiffOn ℝ ∞ (f ∘ (c i).coordinates.symm) (c i).coordinateClosure := by
  have htarget : (c i).coordinateClosure ⊆ (c i).coordinates.target := by
    rintro q ⟨x, hx, rfl⟩
    apply (c i).coordinates.map_source
    simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).compact_closure_source.2 hx
  have hs : ContDiffOn ℝ ∞ (f ∘ (c i).coordinates.symm) (c i).coordinates.target := by
    intro q hq
    have hsrc : (c i).coordinates.symm q ∈ (c i).chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using (c i).coordinates.map_target hq
    have h := (contMDiffWithinAt_iff_source_of_mem_maximalAtlas (s := univ)
      (IsManifold.subset_maximalAtlas (hc i)) hsrc).1
        (hf ((c i).coordinates.symm q)).contMDiffWithinAt
    rw [contMDiffWithinAt_iff_contDiffWithinAt] at h
    simp only [preimage_univ, univ_inter, coordinates, (c i).coordinates.right_inv hq] at h
    exact h.mono ((c i).chart.extend_target_subset_range (I := 𝓡∂ 2))
  exact hs.mono htarget

omit [Fintype ι] in
include hc in
/-- Smooth surface functions have (C^3) readings on each closed chart core. -/
theorem contDiffOn_coordinateClosure_of_contMDiff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, V) ∞ f) (i : ι) :
    ContDiffOn ℝ 3 (f ∘ (c i).coordinates.symm) (c i).coordinateClosure :=
  (contDiffOn_coordinateClosure_infty_of_contMDiff c hc hf i).of_le (by simp)

include hc in
/-- Smooth functions embed in the actual compatible Hölder jet space with
their pointwise value unchanged, and satisfy any imposed vanishing values. -/
def surfaceChartJetsOfSmooth (hα : α ≤ 1) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (B : (i : ι) → Set (c i).coordinateClosure)
    (hB : ∀ i (x : (c i).coordinateClosure), x ∈ B i → f ((c i).coordinates.symm x) = 0) :
    SurfaceChartJets c α B := by
  let J (i : ι) := chartJetOfContDiffOn (c i).isCompact_coordinateClosure
    (by rw [(c i).coordinateClosure_eq_closure_domain (hc i)]; exact (c i).convex_domain.closure)
    (by rw [(c i).interior_coordinateClosure_eq_domain (hc i)]; exact (c i).domain_nonempty)
    (contDiffOn_coordinateClosure_of_contMDiff c hc hf i) hα (B i) (hB i)
  refine ⟨J, mem_compatibleChartJets_iff.mpr ?_⟩
  intro i j x y hxy
  exact congrArg f hxy

omit [Fintype ι] in
theorem surfaceChartJetsOfSmooth_value (hα : α ≤ 1) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (B : (i : ι) → Set (c i).coordinateClosure)
    (hB : ∀ i (x : (c i).coordinateClosure), x ∈ B i → f ((c i).coordinates.symm x) = 0)
    (i : ι) (x : (c i).coordinateClosure) :
    ((surfaceChartJetsOfSmooth c hc hα hf B hB).val i).val.1 x = f ((c i).coordinates.symm x) := rfl

omit [Fintype ι] in
/-- On every closed core the stored differential of a smooth function agrees
with the usual surface covector, including at boundary points. -/
theorem surfaceChartJetsOfSmooth_covector (hα : α ≤ 1) {f : M → ℝ}
    (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f)
    (B : (i : ι) → Set (c i).coordinateClosure)
    (hB : ∀ i (x : (c i).coordinateClosure), x ∈ B i → f ((c i).coordinates.symm x) = 0)
    (i : ι) (q : (c i).coordinateClosure) :
    surfaceJetCovector c (surfaceChartJetsOfSmooth c hc hα hf B hB) i q =
      surfaceChartCovector f (c i) q := by
  let z := surfaceChartJetsOfSmooth c hc hα hf B hB
  have hcont : ContinuousOn (surfaceJetCovector c z i) (c i).coordinateClosure := by
    unfold surfaceJetCovector surfaceJetFirst
    exact continuousOn_pi.mpr fun j =>
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 2) ℝ j)).continuous.comp_continuousOn
        (continuousOn_domainRead _ _))
  have heq : EqOn (surfaceJetCovector c z i) (surfaceChartCovector f (c i)) (c i).domain := by
    intro x hx
    have hv : surfaceJetChartValue c z i =ᶠ[𝓝 x] f ∘ (c i).coordinates.symm := by
      filter_upwards [(c i).domain.isOpen.eventually_mem hx] with y hy
      unfold surfaceJetChartValue
      rw [domainRead_of_mem _ _ ((c i).domain_subset_coordinateClosure (hc i) hy)]
      rfl
    unfold surfaceJetCovector
    rw [surfaceJetFirst_eq_fderiv c hc z i hx, hv.fderiv_eq,
      (c i).fderiv_coordinateWeight_eq_surfaceChartDifferential (hc i) hf hx]
    rfl
  exact heq.of_subset_closure hcont (surfaceChartCovector_continuousOn f hf (c i) (hc i))
    ((c i).domain_subset_coordinateClosure (hc i))
    ((c i).coordinateClosure_eq_closure_domain (hc i)).le q.2

#print axioms surfaceChartJetsOfSmooth_value
end PLaplaceGenus.DirichletHolder
