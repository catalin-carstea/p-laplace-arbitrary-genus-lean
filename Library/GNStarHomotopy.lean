import GNStarHomotopyLift
import GNStarHomotopyStar
import GNP5LoopsCover

/-!
# Loops over a planar star are captured by its preimage

Let `F : X → ℂ` be continuous and open on a path-connected Hausdorff space, with compact
preimages of compact sets and finite fibres. Let `L = ⋃ c ∈ s, [c₀, c]` be a planar star with
nonempty tip set whose segments meet only at the centre, and suppose `F` is injective near every
point not over `s` (so all branch values are tips). Then `F⁻¹ L` is path connected and every loop
based at a point of `F⁻¹ L` is homotopic to a loop in `F⁻¹ L`
(`starLoopsCapture_of_proper`).

Proof: the straight-line deformation `H` of `ℂ` onto `L` (`exists_star_deformation`) fixes `L`
and does not enter `L` before time `1`; `F` is a covering over `ℂ ∖ L`
(`isCoveringMapOn_of_locInj`), so `H` lifts to a deformation `K` of `X` fixing `F⁻¹ L`
(`exists_lift_deformation`); `K (·, 1)` maps `X` into `F⁻¹ L`.
-/

noncomputable section
open Set Function Filter Topology unitInterval

namespace PLaplaceGenus.GNIntegrate.StarHomotopy

/-- An open map to `ℂ` with compact preimages of compact sets on a nonempty space is
surjective. -/
theorem surjective_of_proper {X : Type*} [TopologicalSpace X] [Nonempty X] {F : X → ℂ}
    (hFc : Continuous F) (hFo : IsOpenMap F) (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L)) :
    Surjective F := by
  have hP : IsProperMap F := isProperMap_iff_isCompact_preimage.2 ⟨hFc, fun K hK => hFp K hK⟩
  have h := IsClopen.eq_univ ⟨hP.isClosedMap.isClosed_range, hFo.isOpen_range⟩ (range_nonempty F)
  exact range_eq_univ.1 h

/-- **Loops over a planar star are captured by its preimage.** The statement is the body of
`StarLoopsCapture F` (`GNStarGraphCapture`), with `StarRaysDisjoint s c₀` unfolded. The
hypothesis `c₀ ∉ s` is not needed. -/
theorem starLoopsCapture_of_proper {X : Type*} [TopologicalSpace X] [T2Space X]
    [PathConnectedSpace X] (F : X → ℂ) (hFc : Continuous F) (hFo : IsOpenMap F)
    (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L)) (hfin : ∀ w : ℂ, (F ⁻¹' {w}).Finite) :
    ∀ (s : Finset ℂ) (c₀ : ℂ), s.Nonempty → c₀ ∉ s →
      (∀ q, F q ∉ (s : Set ℂ) → ∃ U ∈ 𝓝 q, InjOn F U) →
      (∀ c ∈ s, ∀ c' ∈ s, ∀ w ∈ segment ℝ c₀ c, w ∈ segment ℝ c₀ c' → w = c₀ ∨ c = c') →
      IsPathConnected (F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c) ∧
      ∀ x₀ ∈ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c, ∀ γ : Path x₀ x₀, ∃ γ' : Path x₀ x₀,
        range γ' ⊆ F ⁻¹' (⋃ c ∈ s, segment ℝ c₀ c) ∧ γ.Homotopic γ' := by
  intro s c₀ hs _ hinj hdisj
  set L : Set ℂ := ⋃ c ∈ s, segment ℝ c₀ c with hLdef
  have hLc : IsClosed L := by
    refine s.finite_toSet.isClosed_biUnion fun c _ => ?_
    rw [segment_eq_image']
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hsL : (s : Set ℂ) ⊆ L := fun c hc => mem_iUnion₂.2 ⟨c, hc, right_mem_segment ℝ c₀ c⟩
  have hcov : IsCoveringMapOn F Lᶜ :=
    isCoveringMapOn_of_locInj hFc hFo hFp hinj hLc.isOpen_compl
      (disjoint_compl_left.mono_right hsL)
  obtain ⟨H, hH0, hHL, hH1, hHV⟩ := exists_star_deformation s c₀ hs hdisj
  obtain ⟨K, hK0, hKF, hKfix⟩ :=
    exists_lift_deformation hFc hFp hfin hLc hcov H hH0 hHL hHV
  have hK1 : ∀ x, K (x, 1) ∈ F ⁻¹' L := fun x => by
    show F (K (x, 1)) ∈ L
    rw [hKF]
    exact hH1 _
  /- the retraction of a path -/
  let retr : ∀ {x y : X}, x ∈ F ⁻¹' L → y ∈ F ⁻¹' L → Path x y → Path x y :=
    fun {x y} hx hy δ =>
      { toFun := fun u => K (δ u, 1)
        continuous_toFun := K.continuous.comp (δ.continuous.prodMk continuous_const)
        source' := by simp only [δ.source]; exact hKfix x 1 hx
        target' := by simp only [δ.target]; exact hKfix y 1 hy }
  refine ⟨?_, fun x₀ hx₀ γ => ⟨retr hx₀ hx₀ γ, ?_, ⟨?_⟩⟩⟩
  · obtain ⟨x, hx⟩ := surjective_of_proper hFc hFo hFp c₀
    refine isPathConnected_iff.2 ⟨⟨x, ?_⟩, fun x hx y hy => ⟨retr hx hy
      (PathConnectedSpace.somePath x y), fun u => hK1 _⟩⟩
    show F x ∈ L
    rw [hx]
    obtain ⟨c, hc⟩ := hs
    exact mem_iUnion₂.2 ⟨c, hc, left_mem_segment ℝ c₀ c⟩
  · rintro _ ⟨u, rfl⟩
    exact hK1 _
  · exact
      { toFun := fun q => K (γ q.2, q.1)
        continuous_toFun := K.continuous.comp
          ((γ.continuous.comp continuous_snd).prodMk continuous_fst)
        map_zero_left := fun u => hK0 _
        map_one_left := fun u => rfl
        prop' := fun t u hu => by
          rcases hu with rfl | hu
          · simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, γ.source]
            exact hKfix x₀ t hx₀
          · rw [mem_singleton_iff] at hu
            subst hu
            simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, γ.target]
            exact hKfix x₀ t hx₀ }

end PLaplaceGenus.GNIntegrate.StarHomotopy

#print axioms PLaplaceGenus.GNIntegrate.StarHomotopy.surjective_of_proper
#print axioms PLaplaceGenus.GNIntegrate.StarHomotopy.starLoopsCapture_of_proper
