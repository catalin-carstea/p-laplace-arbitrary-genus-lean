import SurfaceAngularSmooth
import SurfaceCriticalPreferredDisks
noncomputable section
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter TauCeti MeasureTheory TopologicalSpace
open scoped Manifold ContDiff BigOperators Topology
namespace PLaplaceGenus
variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Isolated interior zeros admit actual disjoint coordinate disks and a
smooth cutoff Stokes decomposition supported in those disks. -/
theorem surfaceAngularForm_excision_on_critical_disks
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f)
    (hfin : {x | f x = 0}.Finite) (hint : {x | f x = 0} ⊆ (𝓡∂ 2).interior M) :
    letI := hfin.fintype
    ∃ (d : (x : {x | f x = 0}) → InteriorCoordinateDisk (x : M)) (W : Set M)
      (ψ : M → ℝ) (β : {x | f x = 0} → RoughForm (𝓡∂ 2) M ℝ 2),
      Pairwise (fun x y => Disjoint (d x).closedDisk (d y).closedDisk) ∧
      (∀ x, (d x).chart = chartAt (EuclideanHalfSpace 2) (x : M)) ∧
      (∀ x, (d x).closedDisk ∩ {x | f x = 0} = {(x : M)}) ∧
      IsOpen W ∧ {x | f x = 0} ⊆ W ∧ Disjoint W ((𝓡∂ 2).boundary M) ∧
      closure W ⊆ ⋃ i, (d i).openDisk ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ψ ∧
      (∀ᶠ x in 𝓝ˢ {x | f x = 0}, ψ x = 0) ∧ (∀ x ∉ W, ψ x = 1) ∧
      (∀ i, IntegrableTopForm (β i)) ∧
      (∀ i, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ (d i).openDisk) ∧
      (∀ i, ∀ x ∈ (d i).openDisk, β i x = mextDeriv (fun x => ψ x • surfaceAngularForm f x) x) ∧
      integralTopForm (boundaryOrientation o) (boundaryRestriction (surfaceAngularForm f)) =
        ∑ i, integralTopForm o (β i) := by
  classical
  let Z : Set M := {x | f x = 0}
  let : Fintype Z := hfin.fintype
  obtain ⟨d, hd, hpreferred, hdz⟩ := exists_disjoint_interiorCoordinateDisks_chartAt hfin hint
  let U : Set M := ⋃ i : Z, (d i).openDisk
  have hU : IsOpen U := isOpen_iUnion fun i => (d i).isOpen_openDisk
  have hZU : Z ⊆ U := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, (d ⟨x, hx⟩).center_mem_openDisk⟩
  have hK : IsCompact Z := hfin.isCompact
  obtain ⟨W, hW, hZW, hWU⟩ := hK.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hZU)
  have hWboundary : Disjoint W ((𝓡∂ 2).boundary M) := by
    apply Set.disjoint_left.mpr
    intro x hxW hxB
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hWU (subset_closure hxW))
    have hxI : x ∈ (𝓡∂ 2).interior M := (d i).closedDisk_subset_interior ((d i).openDisk_subset_closedDisk hi)
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x).mp hxI hxB
  have hVdis : ∀ i ∈ (Finset.univ : Finset Z), ∀ j ∈ Finset.univ, i ≠ j →
      Disjoint (d i).openDisk (d j).openDisk := by
    intro i _ j _ hij
    exact (hd hij).mono (d i).openDisk_subset_closedDisk (d j).openDisk_subset_closedDisk
  have hWV : closure W ⊆ ⋃ i ∈ (Finset.univ : Finset Z), (d i).openDisk := by
    simpa only [Finset.mem_univ, iUnion_true] using hWU
  obtain ⟨ψ, β, hψ, hψ0, hψ1, hβ, hβs, hβread, hsum⟩ :=
    surfaceAngularForm_excision_local_readings o f hf hW hZW hWboundary Finset.univ
      (fun i : Z => (d i).openDisk) (fun i => (d i).isOpen_openDisk) hVdis hWV
  refine ⟨d, W, ψ, β, hd, hpreferred, hdz, hW, hZW, hWboundary, hWU, hψ, hψ0, hψ1, ?_, ?_, ?_, ?_⟩
  · intro i; exact hβ i (Finset.mem_univ _)
  · intro i; exact hβs i (Finset.mem_univ _)
  · intro i; exact hβread i (Finset.mem_univ _)
  · simpa using hsum

omit [T2Space M] [SigmaCompactSpace M] [CompactSpace M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Every selected disk lies in its own extended chart source. -/
theorem InteriorCoordinateDisk.openDisk_subset_chartSource {x : M}
    (d : InteriorCoordinateDisk x) : d.openDisk ⊆ d.chart.source := by
  rintro y ⟨q, hq, rfl⟩
  have h := (d.chart.extend (𝓡∂ 2)).map_target (d.ball_target (Metric.ball_subset_closedBall hq))
  simpa only [OpenPartialHomeomorph.extend_source] using h

/-- Actual isolated interior zeros admit disjoint preferred-chart disks whose
localized angular contributions sum as signed chart integrals. -/
theorem surfaceAngularForm_critical_disks_chart_sum
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    (f : M → ℂ) (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) 2 f)
    (hfin : {x | f x = 0}.Finite) (hint : {x | f x = 0} ⊆ (𝓡∂ 2).interior M) :
    letI := hfin.fintype
    ∃ (d : (x : {x | f x = 0}) → InteriorCoordinateDisk (x : M))
      (l : Manifold.OrientationLift (𝓡∂ 2) M (Fin 2))
      (W : Set M) (ψ : M → ℝ) (β : {x | f x = 0} → RoughForm (𝓡∂ 2) M ℝ 2),
      o = Manifold.Orientation.mk l ∧
      Pairwise (fun x y => Disjoint (d x).closedDisk (d y).closedDisk) ∧
      (∀ x, (d x).chart = chartAt (EuclideanHalfSpace 2) (x : M)) ∧
      (∀ x, (d x).closedDisk ∩ {x | f x = 0} = {(x : M)}) ∧
      IsOpen W ∧ {x | f x = 0} ⊆ W ∧ Disjoint W ((𝓡∂ 2).boundary M) ∧
      closure W ⊆ ⋃ i, (d i).openDisk ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ ψ ∧
      (∀ᶠ x in 𝓝ˢ {x | f x = 0}, ψ x = 0) ∧ (∀ x ∉ W, ψ x = 1) ∧
      (∀ i, IntegrableTopForm (β i)) ∧
      (∀ i, _root_.tsupport (α := (EuclideanSpace ℝ (Fin 2)) [⋀^Fin 2]→L[ℝ] ℝ) (β i) ⊆ (d i).openDisk) ∧
      (∀ i, ∀ x ∈ (d i).openDisk, β i x = mextDeriv (fun x => ψ x • surfaceAngularForm f x) x) ∧
      integralTopForm (boundaryOrientation o) (boundaryRestriction (surfaceAngularForm f)) =
        ∑ i, l.chartIntegral (β i) (i : M) := by
  classical
  let : Fintype {x | f x = 0} := hfin.fintype
  obtain ⟨d, W, ψ, β, hd, hpref, hdz, hW, hZW, hWb, hWU, hψ, hψ0, hψ1, hβ, hβs, hβread, hsum⟩ :=
    surfaceAngularForm_excision_on_critical_disks o f hf hfin hint
  obtain ⟨l, hl⟩ := o.exists_lift
  refine ⟨d, l, W, ψ, β, hl.symm, hd, hpref, hdz, hW, hZW, hWb, hWU, hψ, hψ0, hψ1, hβ, hβs, hβread, ?_⟩
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← hl]
  apply integralTopForm_eq_chartIntegral l (β i) (hβ i) (i : M)
  apply (hβs i).trans
  intro x hx
  have hs := (d i).openDisk_subset_chartSource hx
  rw [hpref i] at hs
  simpa only [extChartAt_source] using hs

#print axioms surfaceAngularForm_excision_on_critical_disks
#print axioms InteriorCoordinateDisk.openDisk_subset_chartSource
#print axioms surfaceAngularForm_critical_disks_chart_sum
end PLaplaceGenus
