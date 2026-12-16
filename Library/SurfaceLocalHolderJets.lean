import ChartCoreLocalJet
import LocalWithinHolderTransfer
import SurfaceHolderApproximationGeometry

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)

include hc in
/-- Regular local value readings in a covering system of patches yield
closed Hölder jets in every original atlas chart. The cover need only meet
the original chart at a point of its closed core. -/
theorem exists_surfaceChartJets_of_localHolder
    {α : ℝ≥0} (hα : α ≤ 1)
    (idx : κ → ι) (W : κ → Set M) (hW : ∀ k, IsOpen (W k))
    (hWc : ∀ k, W k ⊆ (c (idx k)).source) (hcover : (⋃ k, W k) = univ)
    (S : κ → Set E) (hS : ∀ k, IsCompact (S k))
    (hSc : ∀ k, Convex ℝ (S k)) (hSU : ∀ k, UniqueDiffOn ℝ (S k))
    (hMap : ∀ k, MapsTo (c (idx k)).coordinates (W k) (S k))
    (v : κ → E → ℝ) (hv : ∀ k, ContDiffOn ℝ 2 (v k) (S k))
    (hH : ∀ k, ∃ C : ℝ≥0,
      HolderOnWith C α (fderivWithin ℝ (fderivWithin ℝ (v k) (S k)) (S k)) (S k))
    {f : M → ℝ} (hf : ∀ k, EqOn f (v k ∘ (c (idx k)).coordinates) (W k)) :
    ∀ i, ∃ z : dirichletGraph (F := ℝ) α (c i).coordinateClosure
        (interior (c i).coordinateClosure) ∅,
      ∀ q : (c i).coordinateClosure, z.val.1 q = f ((c i).coordinates.symm q) := by
  intro i
  let d := c i
  let K := d.coordinateClosure
  have hKc : Convex ℝ K := by
    rw [show K = d.coordinateClosure from rfl, d.coordinateClosure_eq_closure_domain (hc i)]
    exact d.convex_domain.closure
  have hKi : (interior K).Nonempty := by
    rw [show K = d.coordinateClosure from rfl, d.interior_coordinateClosure_eq_domain (hc i)]
    exact d.domain_nonempty
  refine exists_dirichletGraph_of_local_contDiffOn_two (f := f ∘ d.coordinates.symm)
    d.isCompact_coordinateClosure
    (uniqueDiffOn_convex hKc hKi) ?_
  intro q hq
  have hqCov : d.coordinates.symm q ∈ ⋃ k, W k := by rw [hcover]; trivial
  obtain ⟨k, hk⟩ := mem_iUnion.mp hqCov
  let j := idx k
  let δ := c j
  let A : Set K := (fun x : K => d.coordinates.symm x) ⁻¹' W k
  have hContinuous : Continuous fun x : K => d.coordinates.symm x :=
    (d.chart.continuousOn_extend_symm.mono d.coordinateClosure_subset_extendedTarget).domRestrict
  have hA : IsOpen A := (hW k).preimage hContinuous
  obtain ⟨V, hV, hVeq⟩ := isOpen_induced_iff.mp hA
  have hqV : q ∈ V := by
    change (⟨q, hq⟩ : K) ∈ (Subtype.val ⁻¹' V : Set K)
    rw [hVeq]
    exact hk
  have hmapW : MapsTo d.coordinates.symm (K ∩ V) (W k) := by
    intro y hy
    change (⟨y, hy.1⟩ : K) ∈ A
    rw [← hVeq]
    exact hy.2
  let φ := d.coordinateChange δ
  have hφDom : K ∩ V ⊆ φ.source := by
    intro y hy
    have hyt := d.coordinateClosure_subset_extendedTarget hy.1
    have hyi : d.coordinates.symm y ∈ d.chart.source := by
      simpa only [coordinates, OpenPartialHomeomorph.extend_source] using d.coordinates.map_target hyt
    have hyj : d.coordinates.symm y ∈ δ.chart.source := δ.source_subset (hWc k (hmapW hy))
    change y ∈ ((𝓡∂ 2).extendCoordChange d.chart δ.chart).source
    rw [← OpenPartialHomeomorph.extend_image_source_inter]
    exact ⟨d.coordinates.symm y, ⟨hyi, hyj⟩, d.coordinates.right_inv hyt⟩
  have hφSmooth : ContDiffOn ℝ ∞ φ φ.source :=
    (𝓡∂ 2).contDiffOn_extendCoordChange (IsManifold.subset_maximalAtlas (hc i))
      (IsManifold.subset_maximalAtlas (hc j))
  have hφ : ContDiffOn ℝ 3 φ (K ∩ V) :=
    (hφSmooth.of_le (by simp)).mono hφDom
  have hφMap : MapsTo φ (K ∩ V) (S k) := by
    intro y hy
    change δ.coordinates (d.coordinates.symm y) ∈ S k
    exact hMap k (hmapW hy)
  have hEq : EqOn (f ∘ d.coordinates.symm) (v k ∘ φ) (K ∩ V) :=
    fun y hy => hf k (hmapW hy)
  obtain ⟨C, hC⟩ := hH k
  exact exists_local_contDiffOn_two_holderWithin_of_change d.isCompact_coordinateClosure hKc hKi
    (hS k) (hSc k) (hSU k) hV hq hqV hφ (hv k) hφMap hEq hα hC

#print axioms exists_surfaceChartJets_of_localHolder

end PLaplaceGenus.DirichletHolder
