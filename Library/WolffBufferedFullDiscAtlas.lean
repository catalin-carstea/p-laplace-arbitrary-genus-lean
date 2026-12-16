import WolffUniformMarginDevelopingAtlas
import WolffBufferedDevelopingWindows

noncomputable section

open Set Function MeasureTheory TopologicalSpace Metric TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The larger correction graph is covered by full wavelength discs
strictly inside compact cores. The expanded cores keep a uniform
closed-ball margin for the direct H⁴ estimate on those full windows. -/
theorem exists_buffered_fullDisc_atlas :
    ∃ N : ℕ,
      ∀ {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι],
      ∀ {δ h : ℝ}, 0 < δ → 0 < h → 2*h ≤ δ/4 →
      ∀ (μ : Measure M) (κ : M → E), Measurable κ →
      ∀ (e : ι → OpenPartialHomeomorph M E), (∀ i, EqOn (e i) κ (e i).source) →
      (∀ i, Measure.map (e i).symm ((volume : Measure E).restrict (e i).target) =
        μ.restrict (e i).source) →
      ∀ (D G : Opens M), Nonempty D →
      ∀ (Ω W : ι → Opens E) (K : ι → Set E),
      (∀ i, IsCompact (K i)) → (∀ i, (Ω i : Set E) ⊆ K i) →
      (∀ i q, q ∈ K i → closedBall q δ ⊆ W i) →
      (∀ i, (W i : Set E) ⊆ (e i).target) →
      (∀ i, (e i).symm '' (W i : Set E) ⊆ G) →
      ((D : Set M) = ⋃ i, (e i).symm '' (Ω i : Set E)) →
      ∀ (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω),
      (∀ i q, q ∈ Ω i → (A.read i q : M) = (e i).symm q) →
      ∃ (K' : ι → Set E) (S : ι → Finset E) (V : ι → Opens E) (D' : Opens M) (hsub : D ≤ D'),
        D' ≤ G ∧ ((D' : Set M) = ⋃ i, (e i).symm '' (V i : Set E)) ∧ (∀ i, IsCompact (K' i) ∧ (V i : Set E) ⊆ K' i ∧ Ω i ≤ V i ∧
          closure (Ω i : Set E) ⊆ V i ∧ V i ≤ W i ∧
          ∀ q ∈ K' i, closedBall q (δ/2) ⊆ W i) ∧
        (∀ i, ∃ Q : WolffAffineRemainderCover (V i) h (↥(↑(S i) : Set E)),
          Q.center = Subtype.val ∧ (∀ j, Q.rescaled j = discHalfDiscModel 0 2 false) ∧ Q.overlap ≤ N) ∧
        ∃ B : DevelopingScalarAtlas (developingSubdomainMeasure μ D') V,
          (∀ i q, q ∈ V i → (B.read i q : M) = (e i).symm q) ∧
          ∀ i q, q ∈ Ω i → B.read i q = ⟨(A.read i q : M), hsub (A.read i q).property⟩ := by
  obtain ⟨N,hMain⟩ := exists_protected_fullDisc_developingAtlas_of_margin_exact
  refine ⟨N,?_⟩
  intro M ι _ _ _ _ δ h hδ hh hsmall μ κ hκ e he hArea D G hD Ω W K hK hΩK hMargin
    hW hG hCover A hA
  choose K' hK' hIn hRemain using fun i =>
    exists_expanded_developingCore (hK i) hδ (hMargin i)
  let W' (i : ι) : Opens E := ⟨interior (K' i),isOpen_interior⟩
  have hW' (i : ι) : W' i ≤ W i := by
    intro q hq
    exact hRemain i q (interior_subset hq) (mem_closedBall_self (half_pos hδ).le)
  have hMargin' (i : ι) (q : E) (hq : q ∈ K i) : closedBall q (δ/4) ⊆ W' i := by
    have hB : ball q (δ/2) ⊆ K' i := ball_subset_closedBall.trans (hIn i q hq)
    exact (closedBall_subset_ball (by linarith : δ/4 < δ/2)).trans (interior_maximal hB isOpen_ball)
  obtain ⟨S,V,D',hsub,hD'G,hUnion,hw,hDisc,B,hBFull,hB⟩ := hMain hh hsmall μ κ hκ e he hArea D G hD Ω W' K
    hK hΩK hMargin' (fun i => (show (W' i : Set E) ⊆ W i from hW' i).trans (hW i))
    (fun i => (image_mono (hW' i)).trans (hG i)) hCover A hA
  refine ⟨K',S,V,D',hsub,hD'G,hUnion,?_,hDisc,B,hBFull,hB⟩
  intro i
  obtain ⟨_,hSmall,hCl,_,hWide⟩ := hw i
  exact ⟨hK' i,fun q hq => interior_subset (hWide hq),hSmall,hCl,hWide.trans (hW' i),hRemain i⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_buffered_fullDisc_atlas
