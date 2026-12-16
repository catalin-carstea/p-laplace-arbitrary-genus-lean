import WolffProtectedDevelopingAtlas
import WolffSemiclassicalBallCover

noncomputable section

open Set Filter MeasureTheory TopologicalSpace Metric TauCeti

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A common closed-ball margin gives a wavelength budget and an overlap
bound independent even of the chosen compact set and ambient window. -/
theorem exists_protected_fullDisc_cover_of_margin :
    ∃ N : ℕ,
      ∀ {K : Set Plane} {W : Opens Plane} {δ h : ℝ}, IsCompact K →
      (∀ q ∈ K, closedBall q δ ⊆ W) → 0 < h → 2 * h ≤ δ →
      ∃ (S : Finset Plane) (V : Opens Plane),
        (↑S : Set Plane) ⊆ K ∧ K ⊆ V ∧ V ≤ W ∧
        ∃ Q : WolffAffineRemainderCover V h (↥(↑S : Set Plane)),
          Q.center = Subtype.val ∧
          (∀ i, Q.rescaled i = discHalfDiscModel 0 2 false) ∧ Q.overlap ≤ N := by
  classical
  obtain ⟨N, hN⟩ := exists_uniform_boundedMultiplicity_ballCover (E := Plane) 2
  refine ⟨N, ?_⟩
  intro K W δ h hK hMargin hh hsmall
  obtain ⟨S, hSK, hCover, hMultiplicity⟩ := hN hK h hh
  let ι := ↥(↑S : Set Plane)
  let U (i : ι) := discHalfDiscPatch 0 2 h i.val false
  let V : Opens Plane := ⨆ i, U i
  have hKU : ∀ x ∈ K, ∃ i : ι, x ∈ U i := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hCover hx)
    refine ⟨⟨c, hc⟩, ?_⟩
    change x ∈ ball c (h * 2)
    simpa only [mul_comm h] using hxc
  have hV (x : Plane) : x ∈ V ↔ ∃ i : ι, x ∈ U i := by
    change x ∈ (↑(⨆ i, U i) : Set Plane) ↔ _
    rw [Opens.coe_iSup, Set.mem_iUnion]
    rfl
  have hVW : V ≤ W := by
    intro x hx
    obtain ⟨i, hi⟩ := (hV x).mp hx
    change x ∈ ball i.val (h * 2) at hi
    have hr : h * 2 ≤ δ := by simpa only [mul_comm h] using hsmall
    exact hMargin i.val (hSK i.property) (ball_subset_closedBall (ball_subset_ball hr hi))
  have hM : ∀ᵐ x ∂((volume : Measure Plane).restrict V),
      (Finset.univ.filter (fun i : ι => x ∈ ball i.val (h * 2))).card ≤ N := by
    apply Eventually.of_forall
    intro x
    refine (Finset.card_le_card_of_injOn (fun i : ι => i.val) ?_ ?_).trans (hMultiplicity x)
    · intro i hi
      refine Finset.mem_filter.mpr ⟨i.property, ?_⟩
      simpa only [mul_comm h] using (Finset.mem_filter.mp hi).2
    · exact Subtype.val_injective.injOn
  obtain ⟨Q, _, hshape, hcenter, hOverlap⟩ :=
    exists_affineRemainderCover_of_discHalfDisc (Ω := V) 0 2 h hh
      (Subtype.val : ι → Plane) (fun _ => false)
      (by simp) (fun i => le_iSup U i) (fun x => (hV x).mp) N hM
  exact ⟨S, V, hSK, fun x hx => (hV x).mpr (hKU x hx), hVW, Q,
    hcenter, fun i => congrFun hshape i, hOverlap.le⟩

/-- The ambient full-disc atlas construction remains uniform for moving
charts and protected sets. Take the same overlap bound whenever the
chosen windows contain a common closed-ball margin around their protected
sets, and then use 2h at most that margin. -/
theorem exists_protected_fullDisc_developingAtlas_of_margin_exact
    :
    ∃ N : ℕ,
    ∀ {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι],
    ∀ {δ h : ℝ}, 0 < h → 2 * h ≤ δ →
    ∀
    (μ : Measure M) (κ : M → Plane) (_hκ : Measurable κ)
    (e : ι → OpenPartialHomeomorph M Plane) (_he : ∀ i, EqOn (e i) κ (e i).source)
    (_hArea : ∀ i, Measure.map (e i).symm ((volume : Measure Plane).restrict (e i).target) =
      μ.restrict (e i).source)
    (D G : Opens M) (_hD : Nonempty D)
    (Ω W : ι → Opens Plane) (K : ι → Set Plane)
    (_hK : ∀ i, IsCompact (K i))
    (_hΩK : ∀ i, (Ω i : Set Plane) ⊆ K i)
    (_hMargin : ∀ i q, q ∈ K i → closedBall q δ ⊆ W i)
    (_hW : ∀ i, (W i : Set Plane) ⊆ (e i).target)
    (_hG : ∀ i, (e i).symm '' (W i : Set Plane) ⊆ G)
    (_hDcover : (D : Set M) = ⋃ i, (e i).symm '' (Ω i : Set Plane))
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (_hA : ∀ i x, x ∈ Ω i → (A.read i x : M) = (e i).symm x),
      ∃ (S : ι → Finset Plane) (V : ι → Opens Plane) (D' : Opens M) (hsub : D ≤ D'),
        D' ≤ G ∧ ((D' : Set M) = ⋃ i, (e i).symm '' (V i : Set Plane)) ∧ (∀ i, (↑(S i) : Set Plane) ⊆ K i ∧ Ω i ≤ V i ∧
          closure (Ω i : Set Plane) ⊆ V i ∧ K i ⊆ V i ∧ V i ≤ W i) ∧
        (∀ i, ∃ Q : WolffAffineRemainderCover (V i) h (↥(↑(S i) : Set Plane)),
          Q.center = Subtype.val ∧ (∀ j, Q.rescaled j = discHalfDiscModel 0 2 false) ∧ Q.overlap ≤ N) ∧
        ∃ B : DevelopingScalarAtlas (developingSubdomainMeasure μ D') V,
          (∀ i x, x ∈ V i → (B.read i x : M) = (e i).symm x) ∧
          ∀ i x, x ∈ Ω i → B.read i x = ⟨(A.read i x : M), hsub (A.read i x).property⟩ := by
  classical
  obtain ⟨N, hCover⟩ := exists_protected_fullDisc_cover_of_margin
  refine ⟨N, ?_⟩
  intro M ι _ _ _ _ δ h hh hsmall μ κ hκ e he hArea D G hD Ω W K hK hΩK hMargin hW hG
    hDcover A hA
  choose S V hSK hKV hVW hcover using fun i => hCover (hK i) (hMargin i) hh hsmall
  have hVT (i : ι) : (V i : Set Plane) ⊆ (e i).target :=
    (show (V i : Set Plane) ⊆ W i from hVW i).trans (hW i)
  let D' : Opens M := ⟨⋃ i, (e i).symm '' (V i : Set Plane),
    isOpen_iUnion fun i => (e i).isOpen_image_symm_of_subset_target (V i).isOpen (hVT i)⟩
  have hD' : (D' : Set M) = ⋃ i, (e i).symm '' (V i : Set Plane) := rfl
  have hΩV (i : ι) : Ω i ≤ V i := (hΩK i).trans (hKV i)
  have hsub : D ≤ D' := by
    change (D : Set M) ⊆ (D' : Set M)
    rw [hDcover, hD']
    exact iUnion_mono fun i => image_mono (hΩV i)
  have hnonempty : Nonempty D' :=
    hD.map fun x : ↥D => ⟨(x : M), hsub x.property⟩
  have hD'G : D' ≤ G := by
    change (⋃ i, (e i).symm '' (V i : Set Plane)) ⊆ G
    exact iUnion_subset fun i => (image_mono (hVW i)).trans (hG i)
  obtain ⟨B, hB⟩ := exists_developingAtlas_on_window_union μ κ hκ e V hVT he hArea D' hnonempty hD'
  have hClosure (i : ι) : closure (Ω i : Set Plane) ⊆ V i :=
    (closure_minimal (hΩK i) (hK i).isClosed).trans (hKV i)
  refine ⟨S, V, D', hsub, hD'G, hD', fun i => ⟨hSK i, hΩV i, hClosure i, hKV i, hVW i⟩, ?_, B, ?_⟩
  · exact hcover
  · refine ⟨hB,fun i x hx => ?_⟩
    apply Subtype.ext
    exact (hB i x (hΩV i hx)).trans (hA i x hx).symm

/-- The ambient full-disc atlas construction remains uniform for moving
charts and protected sets. Take the same overlap bound whenever the
chosen windows contain a common closed-ball margin around their protected
sets, and then use 2h at most that margin. -/
theorem exists_protected_fullDisc_developingAtlas_of_margin
    :
    ∃ N : ℕ,
    ∀ {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι],
    ∀ {δ h : ℝ}, 0 < h → 2 * h ≤ δ →
    ∀
    (μ : Measure M) (κ : M → Plane) (_hκ : Measurable κ)
    (e : ι → OpenPartialHomeomorph M Plane) (_he : ∀ i, EqOn (e i) κ (e i).source)
    (_hArea : ∀ i, Measure.map (e i).symm ((volume : Measure Plane).restrict (e i).target) =
      μ.restrict (e i).source)
    (D G : Opens M) (_hD : Nonempty D)
    (Ω W : ι → Opens Plane) (K : ι → Set Plane)
    (_hK : ∀ i, IsCompact (K i))
    (_hΩK : ∀ i, (Ω i : Set Plane) ⊆ K i)
    (_hMargin : ∀ i q, q ∈ K i → closedBall q δ ⊆ W i)
    (_hW : ∀ i, (W i : Set Plane) ⊆ (e i).target)
    (_hG : ∀ i, (e i).symm '' (W i : Set Plane) ⊆ G)
    (_hDcover : (D : Set M) = ⋃ i, (e i).symm '' (Ω i : Set Plane))
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω)
    (_hA : ∀ i x, x ∈ Ω i → (A.read i x : M) = (e i).symm x),
      ∃ (S : ι → Finset Plane) (V : ι → Opens Plane) (D' : Opens M) (hsub : D ≤ D'),
        D' ≤ G ∧ (∀ i, (↑(S i) : Set Plane) ⊆ K i ∧ Ω i ≤ V i ∧
          closure (Ω i : Set Plane) ⊆ V i ∧ K i ⊆ V i ∧ V i ≤ W i) ∧
        (∀ i, ∃ Q : WolffAffineRemainderCover (V i) h (↥(↑(S i) : Set Plane)),
          Q.center = Subtype.val ∧ (∀ j, Q.rescaled j = discHalfDiscModel 0 2 false) ∧ Q.overlap ≤ N) ∧
        ∃ B : DevelopingScalarAtlas (developingSubdomainMeasure μ D') V,
          ∀ i x, x ∈ Ω i → B.read i x = ⟨(A.read i x : M), hsub (A.read i x).property⟩ := by
  obtain ⟨N,hMain⟩ := exists_protected_fullDisc_developingAtlas_of_margin_exact
  refine ⟨N,?_⟩
  intro M ι _ _ _ _ δ h hh hsmall μ κ hκ e he hArea D G hD Ω W K hK hΩK hMargin hW hG
    hCover A hA
  obtain ⟨S,V,D',hsub,hD'G,_,hWindow,hDiscs,B,_,hB⟩ :=
    hMain hh hsmall μ κ hκ e he hArea D G hD Ω W K hK hΩK hMargin hW hG hCover A hA
  exact ⟨S,V,D',hsub,hD'G,hWindow,hDiscs,B,hB⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_protected_fullDisc_cover_of_margin
#print axioms PLaplaceGenus.Wolff.exists_protected_fullDisc_developingAtlas_of_margin
#print axioms PLaplaceGenus.Wolff.exists_protected_fullDisc_developingAtlas_of_margin_exact
