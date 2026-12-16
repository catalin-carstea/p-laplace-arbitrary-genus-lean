import SurfaceFluxPartition

open Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal Manifold ContDiff BigOperators

namespace PLaplaceGenus

variable {M ι κ : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [Fintype ι] [Fintype κ]

private noncomputable def leftSurfacePartition (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) :
    SmoothPartitionOfUnity (ι ⊕ κ) (𝓡∂ 2) M univ := by
  let f : ι ⊕ κ → C^∞⟮𝓡∂ 2, M; 𝓘(ℝ), ℝ⟯ := Sum.elim ρ (fun _ => ⟨fun _ => 0, contMDiff_const⟩)
  have hsum (x : M) : ∑ᶠ i, f i x = 1 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    change (∑ i, ρ i x) + (∑ _ : κ, (0 : ℝ)) = 1
    rw [Finset.sum_const_zero, add_zero]
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ x)
  exact {
    toFun := f
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := fun i x => Sum.rec (fun j => ρ.nonneg j x) (fun _ => le_rfl) i
    sum_eq_one' := fun x _ => hsum x
    sum_le_one' := fun x => (hsum x).le }

private noncomputable def rightSurfacePartition (θ : SmoothPartitionOfUnity κ (𝓡∂ 2) M univ) :
    SmoothPartitionOfUnity (ι ⊕ κ) (𝓡∂ 2) M univ := by
  let f : ι ⊕ κ → C^∞⟮𝓡∂ 2, M; 𝓘(ℝ), ℝ⟯ := Sum.elim (fun _ => ⟨fun _ => 0, contMDiff_const⟩) θ
  have hsum (x : M) : ∑ᶠ i, f i x = 1 := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    change (∑ _ : ι, (0 : ℝ)) + (∑ j, θ j x) = 1
    rw [Finset.sum_const_zero, zero_add]
    simpa only [finsum_eq_sum_of_fintype] using θ.sum_eq_one (mem_univ x)
  exact {
    toFun := f
    locallyFinite' := locallyFinite_of_finite _
    nonneg' := fun i x => Sum.rec (fun _ => le_rfl) (fun j => θ.nonneg j x) i
    sum_eq_one' := fun x _ => hsum x
    sum_le_one' := fun x => (hsum x).le }

open RelativelyCompactSurfaceChart

variable (c : ι ⊕ κ → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

set_option maxHeartbeats 1500000 in
/-- For sections compatible on a common atlas, the weighted metric flux can
be computed using the partition on either covering subfamily. -/
theorem surface_metricFlux_sum_cover_independent (hp : 1 < p) (hpTop : p ≠ ⊤)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσnonneg : ∀ x, 0 ≤ σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (θ : SmoothPartitionOfUnity κ (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c (.inl i)).source))
    (hθ : θ.IsSubordinate (fun j => (c (.inr j)).source))
    (u w : (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) :
    let a := toSobolevChartFamily c hc horient
    let F (i : ι ⊕ κ) (q : ChartPlane) := fluxPair p.toReal (g.coeff i q)
      (WithLp.ofLp (W1p.gradient (u.1 i) q)) (WithLp.ofLp (W1p.gradient (w.1 i) q))
    (∑ i, ∫ q, (ρ i ((c (.inl i)).coordinates.symm q) *
      σ ((c (.inl i)).coordinates.symm q)) * F (.inl i) q ∂a.chartMeasure (.inl i)) =
    ∑ j, ∫ q, (θ j ((c (.inr j)).coordinates.symm q) *
      σ ((c (.inr j)).coordinates.symm q)) * F (.inr j) q ∂a.chartMeasure (.inr j) := by
  intro a F
  let ρ' : SmoothPartitionOfUnity (ι ⊕ κ) (𝓡∂ 2) M univ := leftSurfacePartition ρ
  let θ' : SmoothPartitionOfUnity (ι ⊕ κ) (𝓡∂ 2) M univ := rightSurfacePartition θ
  have hρ' : ρ'.IsSubordinate (fun i => (c i).source) := by
    intro i
    cases i with
    | inl i => exact hρ i
    | inr j =>
      change tsupport (fun _ : M => (0 : ℝ)) ⊆ _
      simp [tsupport]
  have hθ' : θ'.IsSubordinate (fun i => (c i).source) := by
    intro i
    cases i with
    | inl i =>
      change tsupport (fun _ : M => (0 : ℝ)) ⊆ _
      simp [tsupport]
    | inr j => exact hθ j
  have h := surface_metricFlux_partition_independent_of_continuous c hc horient hp hpTop
    g σ hσ hσnonneg ρ' θ' hρ' hθ' u w
  change (∑ i, ∫ q, (ρ' i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)) *
    F i q ∂a.chartMeasure i) =
    ∑ i, ∫ q, (θ' i ((c i).coordinates.symm q) * σ ((c i).coordinates.symm q)) *
      F i q ∂a.chartMeasure i at h
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have hρL (i : ι) (x : M) : ρ' (.inl i) x = ρ i x := rfl
  have hρR (j : κ) (x : M) : ρ' (.inr j) x = 0 := rfl
  have hθL (i : ι) (x : M) : θ' (.inl i) x = 0 := rfl
  have hθR (j : κ) (x : M) : θ' (.inr j) x = θ j x := rfl
  simpa only [hρL, hρR, hθL, hθR, zero_mul, integral_zero, Finset.sum_const_zero,
    add_zero, zero_add] using h

#print axioms surface_metricFlux_sum_cover_independent

end PLaplaceGenus
