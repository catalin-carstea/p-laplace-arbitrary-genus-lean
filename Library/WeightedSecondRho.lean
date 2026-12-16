import HolomorphicTraceBoundRho

/-!
# Lemma 7 inputs: constants `K`, `δ` by compactness of the cores

* `continuousOn_laplacian_of_contDiffOn` : `Δf` is continuous on an open set where `f` is `C²`.
* `laplacian_finset_sum` : `Δ` of a finite sum of `C²` functions.
* `exists_laplacian_lower_bound` : for `m i` of class `C²` near compact `Kset i` (finitely many
  charts) there is `K` with `-K ≤ Δ (m i)` on `Kset i` (`m = log |dz|_g`).
* `exists_strictSubharmonic_lower_bound` : for holomorphic `f l i` near `Kset i` whose derivatives
  have no common zero on `Kset i`, `ρ' i = ∑ l |f l i|²` is `C²` there with
  `Δ (ρ' i) = 4 ∑ l |f l i'|² ≥ δ > 0` on `Kset i`.
-/

open Set Filter Function Complex
open scoped Topology Laplacian ContDiff

noncomputable section

namespace PLaplaceGenus

theorem continuousOn_laplacian_of_contDiffOn {f : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f O) : ContinuousOn (Δ f) O := by
  have h1 : ContinuousOn (iteratedFDeriv ℝ 2 f) O :=
    (hf.continuousOn_iteratedFDerivWithin le_rfl hO.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen 2 hO hx).symm)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![1, 1]).continuous.comp_continuousOn
    h1).add ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ
      ![Complex.I, Complex.I]).continuous.comp_continuousOn h1)

theorem laplacian_finset_sum {Λ : Type*} (s : Finset Λ) {g : Λ → ℂ → ℝ} {z : ℂ}
    (hg : ∀ l, ContDiffAt ℝ 2 (g l) z) :
    Δ (fun w => ∑ l ∈ s, g l w) z = ∑ l ∈ s, Δ (g l) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ContDiffAt ℝ 2 (fun w => ∑ l ∈ s, g l w) z :=
      ContDiffAt.sum fun l _ => hg l
    have he : (fun w => ∑ l ∈ insert a s, g l w) = g a + fun w => ∑ l ∈ s, g l w := by
      funext w; simp [Finset.sum_insert ha]
    rw [he, (hg a).laplacian_add hs, ih, Finset.sum_insert ha]

/-- **The constant `K`** of Lemma 7 (`Δ log |dz|_g ≥ -K`) by compactness. -/
theorem exists_laplacian_lower_bound {ι : Type*} [Fintype ι] {Kset O : ι → Set ℂ}
    (hK : ∀ i, IsCompact (Kset i)) (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, Kset i ⊆ O i)
    {m : ι → ℂ → ℝ} (hm : ∀ i, ContDiffOn ℝ 2 (m i) (O i)) :
    ∃ K : ℝ, ∀ i, ∀ z ∈ Kset i, -K ≤ Δ (m i) z := by
  have hb : ∀ i, ∃ C, ∀ z ∈ Kset i, ‖Δ (m i) z‖ ≤ C := fun i =>
    (hK i).exists_bound_of_continuousOn
      ((continuousOn_laplacian_of_contDiffOn (hO i) (hm i)).mono (hKO i))
  choose C hC using hb
  refine ⟨∑ i, |C i|, fun i z hz => ?_⟩
  have h1 : |C i| ≤ ∑ j, |C j| :=
    Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have h2 := (hC i z hz).trans (le_abs_self _)
  rw [Real.norm_eq_abs] at h2
  linarith [neg_abs_le (Δ (m i) z)]

/-- **The strictly subharmonic `ρ` of Lemma 7 in the charts.** If the holomorphic functions
`f l i` (chart readings of finitely many holomorphic functions near `M`) have derivatives with no
common zero on the compact `Kset i`, then `ρ' i = ∑ l |f l i|²` is `C²` on `O i`, and there is
`δ > 0` with `δ ≤ Δ (ρ' i)` on every `Kset i`. -/
theorem exists_strictSubharmonic_lower_bound {ι Λ : Type*} [Fintype ι] [Fintype Λ]
    {Kset O : ι → Set ℂ} (hK : ∀ i, IsCompact (Kset i)) (hO : ∀ i, IsOpen (O i))
    (hKO : ∀ i, Kset i ⊆ O i) {f : Λ → ι → ℂ → ℂ}
    (hf : ∀ l i, DifferentiableOn ℂ (f l i) (O i))
    (hnz : ∀ i, ∀ z ∈ Kset i, ∃ l, deriv (f l i) z ≠ 0) :
    (∀ i, ContDiffOn ℝ 2 (fun w => ∑ l, ‖f l i w‖ ^ 2) (O i)) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, ∀ z ∈ Kset i, δ ≤ Δ (fun w => ∑ l, ‖f l i w‖ ^ 2) z := by
  have hR : ∀ l i, ContDiffOn ℝ 2 (fun w => ‖f l i w‖ ^ 2) (O i) := fun l i =>
    (contDiff_norm_sq ℝ).comp_contDiffOn (((hf l i).contDiffOn (hO i)).restrict_scalars ℝ)
  have hΔ : ∀ i, ∀ z ∈ O i,
      Δ (fun w => ∑ l, ‖f l i w‖ ^ 2) z = ∑ l, 4 * ‖deriv (f l i) z‖ ^ 2 := by
    intro i z hz
    rw [laplacian_finset_sum _ fun l => (hR l i).contDiffAt ((hO i).mem_nhds hz)]
    exact Finset.sum_congr rfl fun l _ => laplacian_normSq_holomorphic (hO i) (hf l i) hz
  refine ⟨fun i => ContDiffOn.sum fun l _ => hR l i, ?_⟩
  have hpos : ∀ i, ∃ δ, 0 < δ ∧ ∀ z ∈ Kset i, δ ≤ ∑ l, 4 * ‖deriv (f l i) z‖ ^ 2 := by
    intro i
    have hc : ContinuousOn (fun z => ∑ l, 4 * ‖deriv (f l i) z‖ ^ 2) (Kset i) := by
      refine continuousOn_finsetSum _ fun l _ => ?_
      exact continuousOn_const.mul
        ((((hf l i).deriv (hO i)).continuousOn.mono (hKO i)).norm.pow 2)
    refine (hK i).exists_forall_le' hc fun z hz => ?_
    obtain ⟨l, hl⟩ := hnz i z hz
    have h1 : 0 < 4 * ‖deriv (f l i) z‖ ^ 2 := by positivity
    exact h1.trans_le (Finset.single_le_sum (f := fun l => 4 * ‖deriv (f l i) z‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ l))
  choose δ hδ0 hδ using hpos
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
  refine ⟨δ i0, hδ0 i0, fun i z hz => ?_⟩
  rw [hΔ i z (hKO i hz)]
  exact (hi0 i (Finset.mem_univ i)).trans (hδ i z hz)

end PLaplaceGenus

#print axioms PLaplaceGenus.continuousOn_laplacian_of_contDiffOn
#print axioms PLaplaceGenus.laplacian_finset_sum
#print axioms PLaplaceGenus.exists_laplacian_lower_bound
#print axioms PLaplaceGenus.exists_strictSubharmonic_lower_bound
