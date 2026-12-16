import WeightedSecondAssembly

/-!
# A smooth metric weight from finitely many holomorphic functions

For holomorphic functions `g l` near `M` whose chart derivatives have no common zero on the core
slices of `M` (`ChartSubharmonicFamily F M`), `G i z = ∑ l |(g l ∘ (chart i)⁻¹)'(z)|²` obeys the
`(1,1)`-law `WeightLaw F G` on every overlap, is smooth near the core slices of `M` and positive
there; by the law it is also smooth and positive on the interior slices of any `X ⊆ M` covered by
the cores.

* `transition_overlap_inv` : the transition back.
* `norm_deriv_read_sq_law` : the law of `|(g ∘ (chart i)⁻¹)'|²` on an overlap.
* `sumWeight`, `weightLaw_sumWeight`, `contDiffOn_sumWeight`.
* `exists_metricWeight` : a smooth positive metric weight near the core slices of `M`.
* `metricWeight_interiorSlice` : smoothness and positivity on the interior slices of `X`.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

theorem transition_overlap_inv {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) :
    F.transition i j z ∈ F.overlap j i ∧ F.transition j i (F.transition i j z) = z := by
  have h1 := F.symm_transition hz
  refine ⟨⟨F.transition_mem_target hz, ?_⟩, ?_⟩
  · show (F.chart j).symm (F.transition i j z) ∈ (F.chart i).source
    rw [h1]; exact (F.chart i).map_target hz.1
  · show F.chart i ((F.chart j).symm (F.transition i j z)) = z
    rw [h1]; exact (F.chart i).right_inv hz.1

theorem read_eventuallyEq_transition (f : Y → ℂ) {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) :
    (fun w => f ((F.chart i).symm w)) =ᶠ[𝓝 z]
      (fun w => f ((F.chart j).symm w)) ∘ F.transition i j := by
  filter_upwards [(F.isOpen_overlap i j).mem_nhds hz] with w hw
  simp only [Function.comp_apply, F.symm_transition hw]

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y]

theorem norm_deriv_read_sq_law (g : Y → ℂ) {i j : ι} {z : ℂ} (hz : z ∈ F.overlap i j) :
    ‖deriv (fun w => g ((F.chart i).symm w)) z‖ ^ 2 =
      ‖deriv (fun w => g ((F.chart j).symm w)) (F.transition i j z)‖ ^ 2 *
        ‖deriv (F.transition i j) z‖ ^ 2 := by
  obtain ⟨hT, hTT⟩ := transition_overlap_inv hz
  by_cases hd : DifferentiableAt ℂ (fun w => g ((F.chart j).symm w)) (F.transition i j z)
  · rw [(read_eventuallyEq_transition g hz).deriv_eq,
      deriv_comp z hd (F.differentiableAt_transition hz), norm_mul, mul_pow]
  · have hd' : ¬ DifferentiableAt ℂ (fun w => g ((F.chart i).symm w)) z := by
      intro hi
      apply hd
      have hi' : DifferentiableAt ℂ (fun w => g ((F.chart i).symm w))
          (F.transition j i (F.transition i j z)) := by rw [hTT]; exact hi
      exact (hi'.comp _ (F.differentiableAt_transition hT)).congr_of_eventuallyEq
        (read_eventuallyEq_transition g hT)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd']
    simp

/-- The metric weight `∑ l |(g l ∘ (chart i)⁻¹)'|²`. -/
def sumWeight (F : HolChartFamily Y ι) {n : ℕ} (g : Fin n → Y → ℂ) : ι → ℂ → ℝ :=
  fun i z => ∑ l, ‖deriv (fun w => g l ((F.chart i).symm w)) z‖ ^ 2

theorem weightLaw_sumWeight {n : ℕ} (g : Fin n → Y → ℂ) : WeightLaw F (F.sumWeight g) := by
  intro i j z hz
  simp only [sumWeight, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => norm_deriv_read_sq_law (g l) hz

omit [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem contDiffOn_sumWeight {n : ℕ} {g : Fin n → Y → ℂ} {i : ι} {O : Set ℂ} (hO : IsOpen O)
    (hg : ∀ l, DifferentiableOn ℂ (fun z => g l ((F.chart i).symm z)) O) :
    ContDiffOn ℝ ∞ (F.sumWeight g i) O := by
  refine ContDiffOn.sum fun l _ => ?_
  have h1 : ContDiffOn ℂ ∞ (deriv fun z => g l ((F.chart i).symm z)) O :=
    ((hg l).deriv hO).contDiffOn hO
  exact (contDiff_norm_sq ℝ).comp_contDiffOn (h1.restrict_scalars ℝ)

/-- **A smooth positive metric weight** near the core slices of `M`. -/
theorem exists_metricWeight {M : Set Y} (hρ : ChartSubharmonicFamily F M) :
    ∃ (G : ι → ℂ → ℝ) (O : ι → Set ℂ), WeightLaw F G ∧ (∀ i, IsOpen (O i)) ∧
      (∀ i, F.coreSlice M i ⊆ O i) ∧ (∀ i, ContDiffOn ℝ ∞ (G i) (O i)) ∧
      ∀ i, ∀ z ∈ O i, 0 < G i z := by
  obtain ⟨n, g, O, hO, hMO, -, hgd, hgnz⟩ := hρ
  have hs : ∀ i, ContDiffOn ℝ ∞ (F.sumWeight g i) (O i) := fun i =>
    contDiffOn_sumWeight (hO i) fun l => hgd l i
  refine ⟨F.sumWeight g, fun i => O i ∩ F.sumWeight g i ⁻¹' Ioi (0 : ℝ), weightLaw_sumWeight g,
    fun i => (hs i).continuousOn.isOpen_inter_preimage (hO i) isOpen_Ioi,
    fun i z hz => ⟨hMO i hz, ?_⟩, fun i => (hs i).mono inter_subset_left,
    fun i z hz => hz.2⟩
  obtain ⟨l, hl⟩ := hgnz i z hz
  show 0 < ∑ l, ‖deriv (fun w => g l ((F.chart i).symm w)) z‖ ^ 2
  exact Finset.sum_pos' (fun l _ => by positivity)
    ⟨l, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hl) 2⟩

/-- **The metric weight on the interior slices**: smooth and positive there, by the law, if `X`
is covered by the cores and the weight is smooth and positive near the core slices of `X`. -/
theorem metricWeight_interiorSlice {X : Set Y} {G : ι → ℂ → ℝ} {O : ι → Set ℂ}
    (hG : WeightLaw F G) (hO : ∀ i, IsOpen (O i)) (hXO : ∀ i, F.coreSlice X i ⊆ O i)
    (hGs : ∀ i, ContDiffOn ℝ ∞ (G i) (O i)) (hG0 : ∀ i, ∀ z ∈ O i, 0 < G i z)
    (hcov : F.covers X) (i : ι) :
    ∀ z ∈ F.interiorSlice X i, ContDiffAt ℝ ∞ (G i) z ∧ 0 < G i z := by
  intro z hz
  obtain ⟨j, w, hw, hwp⟩ := mem_iUnion.1 (hcov (interior_subset hz.2))
  have hpj : (F.chart i).symm z ∈ (F.chart j).source :=
    F.coreSet_subset_source j ⟨w, hw, hwp⟩
  have hzo : z ∈ F.overlap i j := ⟨hz.1, hpj⟩
  have hTz : F.transition i j z = w := by
    show F.chart j ((F.chart i).symm z) = w
    rw [← hwp]; exact (F.chart j).right_inv (F.core_subset_target j (interior_subset hw))
  have hwO : w ∈ O j := hXO j ⟨interior_subset hw, by
    show (F.chart j).symm w ∈ X
    rw [hwp]; exact interior_subset hz.2⟩
  have hlaw := hG i j z hzo
  refine ⟨?_, ?_⟩
  · have hov := (F.isOpen_overlap i j).mem_nhds hzo
    have hT : ContDiffAt ℝ ∞ (F.transition i j) z :=
      ((((F.differentiableOn_transition i j).contDiffOn (F.isOpen_overlap i j)).contDiffAt
        hov).restrict_scalars ℝ)
    have hdT : ContDiffAt ℝ ∞ (deriv (F.transition i j)) z :=
      (((((F.differentiableOn_transition i j).deriv (F.isOpen_overlap i j)).contDiffOn
        (F.isOpen_overlap i j)).contDiffAt hov).restrict_scalars ℝ)
    have hGj : ContDiffAt ℝ ∞ (G j) (F.transition i j z) := by
      rw [hTz]; exact (hGs j).contDiffAt ((hO j).mem_nhds hwO)
    refine ((hGj.comp z hT).mul ((contDiff_norm_sq ℝ).contDiffAt.comp z hdT)).congr_of_eventuallyEq ?_
    filter_upwards [hov] with w' hw'
    exact hG i j w' hw'
  · rw [hlaw]
    have h1 : 0 < G j (F.transition i j z) := by rw [hTz]; exact hG0 j w hwO
    have h2 : 0 < ‖deriv (F.transition i j) z‖ := norm_pos_iff.2 (F.deriv_transition_ne_zero hzo)
    positivity

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.weightLaw_sumWeight
#print axioms PLaplaceGenus.HolChartFamily.exists_metricWeight
#print axioms PLaplaceGenus.HolChartFamily.metricWeight_interiorSlice
