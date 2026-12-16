import SecondLemma7TransferField

/-!
# Lemma 7 for surface 2: the comparison constants from continuous comparison functions

The constants `a, b` of `SecondLemma7SolutionTransferField` are produced by compactness of the
closed chart cores `(c k).coordinateClosure` (the inner face points lie in them) from comparison
functions `θ k, θ' k`, continuous on the closed chart cores and independent of the solution:

* `SecondLemma7SolutionTransferLocal` (residual) : as `SecondLemma7SolutionTransferField` with the
  pointwise comparisons `‖dv‖ ≤ θ k · |s du|_g ∘ R.emb` and `|s du|_g ∘ R.emb ≤ θ' k · ‖dv‖`.
* `secondLemma7SolutionTransferField_of_local`.
* `secondLemma7ImmersionTransfer_of_local`, `secondLemma7ChartPremise_of_local`.
-/

noncomputable section
open Set Metric Filter Function Matrix
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

omit [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- A uniform bound for finitely many functions continuous on the closed chart cores. -/
theorem exists_uniform_bound_coordinateClosure {c : ι → RelativelyCompactSurfaceChart M}
    [Fintype ι] {θ : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hθ : ∀ k, ContinuousOn (θ k) (c k).coordinateClosure) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ k, ∀ q ∈ (c k).coordinateClosure, θ k q ≤ a := by
  choose A hA using fun k => (c k).isCompact_coordinateClosure.exists_bound_of_continuousOn (hθ k)
  refine ⟨∑ k, max (A k) 0, Finset.sum_nonneg fun k _ => le_max_right _ _, fun k q hq => ?_⟩
  calc θ k q ≤ ‖θ k q‖ := Real.le_norm_self _
    _ ≤ A k := hA k q hq
    _ ≤ max (A k) 0 := le_max_left _ _
    _ ≤ ∑ j, max (A j) 0 :=
      Finset.single_le_sum (f := fun j => max (A j) 0) (fun j _ => le_max_right _ _)
        (Finset.mem_univ k)

open HolChartFamily in
/-- **Residual hypothesis (solution transfer, pointwise comparisons).** As
`SecondLemma7SolutionTransferField`, with the constants `a, b` replaced by comparison functions
`θ k, θ' k` continuous on the closed chart cores (independent of the solution `v`):
`‖dv‖ ≤ θ k · |s du|_g ∘ R.emb` on the closed chart cores and `|s du|_g ∘ R.emb ≤ θ' k · ‖dv‖` at
the inner face points. -/
def SecondLemma7SolutionTransferLocal (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₂ : SurfaceConductivityDensity c) (h₂ : C₂.IsSmooth c),
      ∀ R : EnlargedConformalRealization hA
          (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient), R.IsSmoothImmersion →
        ∃ N : Set R.Y, IsOpen N ∧ range R.emb ⊆ N ∧
        ∃ s : R.Y → ℝ, (∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) ∧
          (∀ p ∈ N, 0 < s p) ∧
        ∀ (G : R.κ → ℂ → ℝ) (O : R.κ → Set ℂ), WeightLaw R.F G → (∀ i, IsOpen (O i)) →
          (∀ i, R.F.coreSlice (range R.emb) i ⊆ O i) → (∀ i, ContDiffOn ℝ ∞ (G i) (O i)) →
          (∀ i, ∀ z ∈ O i, 0 < G i z) →
        ∃ θ θ' : ι → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ k, ContinuousOn (θ k) (c k).coordinateClosure) ∧
          (∀ k, ContinuousOn (θ' k) (c k).coordinateClosure) ∧
        ∀ v : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v →
        (∀ k', ∀ q ∈ (c k').domain,
          chartDivergence (fun x => C₂.coeff k' x *ᵥ surfaceChartCovector v (c k') x) q = 0) →
        ∃ u : R.Y → ℝ, ChartSmoothOn R.F N u ∧
          (∀ i, ∀ z ∈ R.F.openSlice (interior (range R.emb)) i,
            R.F.sqConductivityExpr s u i z = 0) ∧
          (∀ k, ∀ q ∈ (c k).coordinateClosure,
            ‖surfaceChartCovector v (c k) q‖ ≤
              θ k q * R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q))) ∧
          ∀ k y, InnerFacePoint c k y →
            R.F.weightedFieldNorm s u G
                (R.emb ((c k).coordinates.symm (chartProductCoordinates.symm (0, y)))) ≤
              θ' k (chartProductCoordinates.symm (0, y)) *
                ‖surfaceChartCovector v (c k) (chartProductCoordinates.symm (0, y))‖

/-- **The solution transfer with constants from the pointwise comparisons.** -/
theorem secondLemma7SolutionTransferField_of_local
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hS : SecondLemma7SolutionTransferLocal c) : SecondLemma7SolutionTransferField c := by
  intro hA hcover hbd C₂ h₂ R hE
  obtain ⟨N, hN, hMN, s, hs, hs0, hrest⟩ := hS hA hcover hbd C₂ h₂ R hE
  refine ⟨N, hN, hMN, s, hs, hs0, fun G O hG hO hMO hGs hG0 => ?_⟩
  obtain ⟨θ, θ', hθ, hθ', hsol⟩ := hrest G O hG hO hMO hGs hG0
  obtain ⟨a, ha, hθa⟩ := exists_uniform_bound_coordinateClosure hθ
  obtain ⟨b, hb, hθb⟩ := exists_uniform_bound_coordinateClosure hθ'
  refine ⟨a, b, ha, hb, fun v hv hdiv => ?_⟩
  obtain ⟨u, hu, heq, hle, hge⟩ := hsol v hv hdiv
  refine ⟨u, hu, heq, fun k q hq => ?_, fun k y hky => ?_⟩
  · exact (hle k q hq).trans (mul_le_mul_of_nonneg_right (hθa k q hq)
      (R.F.weightedFieldNorm_nonneg s u G _))
  · have hq : chartProductCoordinates.symm (0, y) ∈ (c k).coordinateClosure :=
      face_mem_coordinateClosure (c := c) k hky.mem_ball
    exact (hge k y hky).trans (mul_le_mul_of_nonneg_right (hθb k _ hq) (norm_nonneg _))

/-- **`SecondLemma7ImmersionTransfer`** from the harmonic reading transfer and the pointwise
solution transfer. -/
theorem secondLemma7ImmersionTransfer_of_local
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicReadingTransfer c) (hS : SecondLemma7SolutionTransferLocal c) :
    SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_field hH (secondLemma7SolutionTransferField_of_local hS)

/-- **`SecondLemma7ChartPremise`** from the harmonic reading transfer and the pointwise solution
transfer. -/
theorem secondLemma7ChartPremise_of_local
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hH : SecondLemma7HarmonicReadingTransfer c) (hS : SecondLemma7SolutionTransferLocal c) :
    SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_field hH (secondLemma7SolutionTransferField_of_local hS)

end PLaplaceGenus

#print axioms PLaplaceGenus.secondLemma7SolutionTransferField_of_local
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_local
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_local
