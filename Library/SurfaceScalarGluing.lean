import SurfacePartition

open Set Topology
open scoped Manifold ContDiff

namespace PLaplaceGenus

/-- Continuous positive chart scalars agreeing on the trimmed interior overlaps
define a continuous positive function on the surface. -/
theorem exists_surfaceScalar_of_overlap
    {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun j => (c j).source))
    (f : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hf : ∀ i, ContinuousOn (f i) (c i).coordinateClosure)
    (hfPos : ∀ i q, q ∈ (c i).coordinateClosure → 0 < f i q)
    (hagree : ∀ i j q, q ∈ (c i).overlapInterior (c j) →
      f i q = f j ((c i).coordinateChange (c j) q)) :
    ∃ F : M → ℝ, Continuous F ∧ (∀ x, 0 < F x) ∧
      ∀ i q, q ∈ (c i).domain → F ((c i).coordinates.symm q) = f i q := by
  classical
  have hsrc (i : ι) {x : M} (hx : x ∈ (c i).source) :
      x ∈ (c i).coordinates.source := by
    simpa only [RelativelyCompactSurfaceChart.coordinates, OpenPartialHomeomorph.extend_source]
      using (c i).source_subset hx
  have hcl (i : ι) {x : M} (hx : x ∈ (c i).source) :
      (c i).coordinates x ∈ (c i).coordinateClosure :=
    mem_image_of_mem _ (subset_closure hx)
  have hsum (x : M) : (∑ i, ρ i x) = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  have hzero (i : ι) {x : M} (hx : x ∉ (c i).source) : ρ i x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (hρ i hs))
  let F : M → ℝ := fun x => ∑ i, ρ i x * f i ((c i).coordinates x)
  refine ⟨F, ?_, ?_, ?_⟩
  · apply continuous_finsetSum
    intro i _
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ (c i).source
    · refine ((ρ i).property.continuous.continuousAt).mul ?_
      apply ContinuousOn.continuousAt _ ((c i).isOpen_source.mem_nhds hx)
      exact (hf i).comp ((c i).chart.continuousOn_extend.mono (fun _ hy => hsrc i hy))
        (fun _ hy => hcl i hy)
    · refine (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hnot : x ∉ tsupport (ρ i) := fun hs => hx (hρ i hs)
      filter_upwards [((isClosed_tsupport (f := (ρ i : M → ℝ))).isOpen_compl.mem_nhds hnot)] with y hy
      have hyzero : ρ i y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp only [hyzero, zero_mul]
  · intro x
    obtain ⟨i, hi⟩ : ∃ i, ρ i x ≠ 0 := by
      by_contra! hall
      have heq := hsum x
      simp [hall] at heq
    have hpos : 0 < ρ i x := lt_of_le_of_ne (ρ.nonneg i x) (Ne.symm hi)
    have hx : x ∈ (c i).source := by
      by_contra hnot
      exact hi (hzero i hnot)
    apply Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i,
      mul_pos hpos (hfPos i _ (hcl i hx))⟩
    by_cases hj : x ∈ (c j).source
    · exact mul_nonneg (ρ.nonneg j x) (hfPos j _ (hcl j hj)).le
    · rw [hzero j hj, zero_mul]
  · intro i q hq
    change q ∈ ((c i).domain : Set _) at hq
    rw [← (c i).coordinates_image_source_interior (hc i)] at hq
    obtain ⟨x, ⟨hx, hxint⟩, rfl⟩ := hq
    have hinv := (c i).coordinates.left_inv (hsrc i hx)
    rw [hinv]
    change ∑ j, ρ j x * f j ((c j).coordinates x) = f i ((c i).coordinates x)
    calc
      _ = ∑ j, ρ j x * f i ((c i).coordinates x) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : x ∈ (c j).source
        · have hov : (c i).coordinates x ∈ (c i).overlapInterior (c j) :=
            ⟨x, ⟨⟨hx, hj⟩, hxint⟩, rfl⟩
          have heq := hagree i j _ hov
          change f i ((c i).coordinates x) =
            f j ((c j).coordinates ((c i).coordinates.symm ((c i).coordinates x))) at heq
          rw [hinv] at heq
          rw [heq]
        · simp only [hzero j hj, zero_mul]
      _ = _ := by rw [← Finset.sum_mul, hsum x, one_mul]

#print axioms exists_surfaceScalar_of_overlap

end PLaplaceGenus
