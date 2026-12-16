import SurfaceMetricCoefficientSpace

noncomputable section

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open Filter Set Matrix TauCeti
open scoped Manifold ContDiff NNReal Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  {α : ℝ≥0}

omit [Fintype ι] in
include hc in
/-- A positive metric in the atlas jet space supplies the fixed reference
density of the residual. Its reciprocal is Hölder on every closed core. -/
theorem exists_surfaceCoefficientReferenceDensity
    (A : surfaceMetricCoefficientSpace c α)
    (hA : ∀ i (x : (c i).coordinateClosure), (metricCoefficientAtL c α i x A.val).PosDef) :
    ∃ V : ∀ i, HolderSpace α (c i).coordinateClosure ℝ,
      ∀ i (x : (c i).coordinateClosure),
        V i x = (Real.sqrt ((surfaceMetricOfCoefficientJets c α A hA).coeff i x).det)⁻¹ := by
  have hi (i : ι) : ∃ V : HolderSpace α (c i).coordinateClosure ℝ,
      ∀ x : (c i).coordinateClosure,
        V x = (Real.sqrt ((surfaceMetricOfCoefficientJets c α A hA).coeff i x).det)⁻¹ := by
    let : Nonempty (c i).coordinateClosure := by
      obtain ⟨x, hx⟩ := (c i).domain_nonempty
      exact ⟨⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩⟩
    let : CompactSpace (c i).coordinateClosure :=
      isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
    let G : Matrix (Fin 2) (Fin 2) (HolderSpace α (c i).coordinateClosure ℝ) :=
      Matrix.of fun j k => chartCoefficientValueL (A.val i j k)
    have hG (x : (c i).coordinateClosure) :
        Matrix.of (fun j k => G j k x) = (surfaceMetricOfCoefficientJets c α A hA).coeff i x := by
      change _ = metricCoefficientAtL c α i x A.val
      rw [metricCoefficientAtL_apply]
      ext j k
      simp only [G, Matrix.of_apply, chartCoefficientValueL_apply,
        chartMetricCoefficientRead, chartCoefficientRead_of_mem _ x.2]
    have hcd : Continuous (fun x : (c i).coordinateClosure =>
        ((surfaceMetricOfCoefficientJets c α A hA).coeff i x).det) :=
      ((surfaceMetricOfCoefficientJets c α A hA).continuousOn i).domRestrict.matrix_det
    obtain ⟨m, hm, hmv⟩ := isCompact_univ.exists_forall_le' hcd.continuousOn (fun x _ => (hA i x).det_pos)
    have hmG (x : (c i).coordinateClosure) : m ≤ (Matrix.of (fun j k => G j k x)).det := by
      rw [hG]
      exact hmv x (mem_univ x)
    obtain ⟨_, _, N, _, _, _, _, _, hN⟩ :=
      exists_holder_metric_readouts_analytic (W := ℝ) (fun _ => G) 0
        (fun _ _ => analyticAt_const) hm hmG
    refine ⟨N 0, fun x => ?_⟩
    rw [← hG x]
    exact (hN.self_of_nhds x).2.2.1
  choose V hV using hi
  exact ⟨V, hV⟩

#print axioms exists_surfaceCoefficientReferenceDensity

end PLaplaceGenus.DirichletHolder
