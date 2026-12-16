import SecondLemma7CompareLocal

/-!
# Lemma 7 for surface 2: the comparison premise

`SecondLemma7ComparisonPremise` holds, with comparison functions constant on each closed chart
core: at a point `q` of the closed chart core `K` of `c k`, in a chart `j` of `Y` whose core
interior contains `R.emb (coordinates⁻¹ q)`, `dv = du ∘ D` with `D` the one-sided derivative of
`chart j ∘ R.emb ∘ coordinates⁻¹` (invertible, from the smooth immersion), and
`|s du|_g = s ‖u_z‖ G^{-1/2}` with `‖du‖/4 ≤ ‖u_z‖ ≤ ‖du‖`. The factors `‖D‖`, `‖D⁻¹‖`, `s`, `G`
are locally bounded (above and below), and compactness of `K` gives uniform constants.

* `EnlargedConformalRealization.exists_local_compare` (`SecondLemma7CompareLocal`).
* `EnlargedConformalRealization.exists_uniform_compare` : uniform constant on each closed core.
* `secondLemma7ComparisonPremise` : the premise.
-/

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
set_option linter.unusedSectionVars false

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

namespace EnlargedConformalRealization

variable {c : ι → RelativelyCompactSurfaceChart M} {hA : OrientedSurfaceCover c}
  {Nd : InteriorConformalDensity c} (R : EnlargedConformalRealization hA Nd)

open HolChartFamily in
/-- **Uniform comparison constants on a closed chart core.** -/
theorem exists_uniform_compare (hE : R.IsSmoothImmersion)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {N : Set R.Y} (hN : IsOpen N) (hMN : range R.emb ⊆ N) {s : R.Y → ℝ}
    (hs : ∀ i, ContDiffOn ℝ ∞ (R.F.chartRead s i) (R.F.openSlice N i)) (hs0 : ∀ p ∈ N, 0 < s p)
    {G : R.κ → ℂ → ℝ} {O : R.κ → Set ℂ} (hG : WeightLaw R.F G) (hO : ∀ i, IsOpen (O i))
    (hMO : ∀ i, R.F.coreSlice (range R.emb) i ⊆ O i) (hGc : ∀ i, ContinuousOn (G i) (O i))
    (hG0 : ∀ i, ∀ z ∈ O i, 0 < G i z) (k : ι) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ (c k).coordinateClosure, ∀ v : M → ℝ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v → ∀ u : R.Y → ℝ, ChartSmoothOn R.F N u →
        (∀ x, u (R.emb x) = v x) →
        ‖surfaceChartCovector v (c k) q‖ ≤
            C * R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q)) ∧
          R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q)) ≤
            C * ‖surfaceChartCovector v (c k) q‖ := by
  set P : ℝ → EuclideanSpace ℝ (Fin 2) → Prop := fun C q => ∀ v : M → ℝ,
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ v → ∀ u : R.Y → ℝ, ChartSmoothOn R.F N u →
        (∀ x, u (R.emb x) = v x) →
        ‖surfaceChartCovector v (c k) q‖ ≤
            C * R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q)) ∧
          R.F.weightedFieldNorm s u G (R.emb ((c k).coordinates.symm q)) ≤
            C * ‖surfaceChartCovector v (c k) q‖ with hPdef
  have hmono : ∀ {C C' : ℝ} {q}, C ≤ C' → P C q → P C' q := by
    intro C C' q hCC' hP v hv u hu huv
    obtain ⟨h1, h2⟩ := hP v hv u hu huv
    exact ⟨h1.trans (mul_le_mul_of_nonneg_right hCC' (R.F.weightedFieldNorm_nonneg s u G _)),
      h2.trans (mul_le_mul_of_nonneg_right hCC' (norm_nonneg _))⟩
  show ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ (c k).coordinateClosure, P C q
  refine (c k).isCompact_coordinateClosure.induction_on
    (p := fun t => ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ t, P C q) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
  · rintro t t' htt' ⟨C, hC, hP⟩
    exact ⟨C, hC, fun q hq => hP q (htt' hq)⟩
  · rintro t t' ⟨C, hC, hP⟩ ⟨C', hC', hP'⟩
    refine ⟨max C C', le_max_of_le_left hC, fun q hq => ?_⟩
    rcases hq with hq | hq
    · exact hmono (le_max_left _ _) (hP q hq)
    · exact hmono (le_max_right _ _) (hP' q hq)
  · intro q₀ hq₀
    obtain ⟨C, hC⟩ := R.exists_local_compare hE hc hN hMN hs hs0 hG hO hMO hGc hG0 k hq₀
    exact ⟨{q | P C q}, hC, max C 0, le_max_right _ _,
      fun q hq => hmono (le_max_left _ _) hq⟩

end EnlargedConformalRealization

open HolChartFamily in
/-- **The comparison premise.** -/
theorem secondLemma7ComparisonPremise (c : ι → RelativelyCompactSurfaceChart M) [Fintype ι]
    [CompactSpace M] [ConnectedSpace M] : SecondLemma7ComparisonPremise c := by
  intro hA _ _ C₂ h₂ R hE N hN hMN s hs hs0 G O hG hO hMO hGs hG0
  choose C hC0 hC using fun k => R.exists_uniform_compare hE hA.mem_atlas hN hMN hs hs0 hG hO
    hMO (fun i => (hGs i).continuousOn) hG0 k
  refine ⟨fun k _ => C k, fun k _ => C k, fun k => continuousOn_const,
    fun k => continuousOn_const, fun v hv u hu huv => ⟨fun k q hq => ?_, fun k y hky => ?_⟩⟩
  · exact (hC k q hq v hv u hu huv).1
  · exact (hC k _ (face_mem_coordinateClosure (c := c) k hky.mem_ball) v hv u hu huv).2

/-- **`SecondLemma7ImmersionTransfer` from the extension premise alone.** -/
theorem secondLemma7ImmersionTransfer_of_extensionPremise
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hX : SecondLemma7ExtensionPremise c) : SecondLemma7ImmersionTransfer c :=
  secondLemma7ImmersionTransfer_of_premises hX (secondLemma7ComparisonPremise c)

/-- **`SecondLemma7ChartPremise` from the extension premise alone.** -/
theorem secondLemma7ChartPremise_of_extensionPremise
    {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hX : SecondLemma7ExtensionPremise c) : SecondLemma7ChartPremise c :=
  secondLemma7ChartPremise_of_premises hX (secondLemma7ComparisonPremise c)

end PLaplaceGenus

#print axioms PLaplaceGenus.EnlargedConformalRealization.exists_local_compare
#print axioms PLaplaceGenus.EnlargedConformalRealization.exists_uniform_compare
#print axioms PLaplaceGenus.secondLemma7ComparisonPremise
#print axioms PLaplaceGenus.secondLemma7ImmersionTransfer_of_extensionPremise
#print axioms PLaplaceGenus.secondLemma7ChartPremise_of_extensionPremise
