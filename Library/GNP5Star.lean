import GNP5Over
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# Planar stars satisfy the planar hypotheses of `GNChain.P5LoopsOver`

The topological input `GNChain.P5LoopsOver d b F` asks for a compact `L ⊆ ℂ` with empty interior
and no holes. The intended `L` is a star of segments from a centre `c₀` to the finitely many
critical values of `F`. This file proves the planar part for every such star.

* `isPathConnected_compl_of_starConvex`: a bounded star-convex set in a real normed space of
  dimension at least two has path-connected complement. A point outside moves radially away from
  the centre and stays outside, then joins the exterior of a large ball (Tau Ceti
  `isPathConnected_compl_closedBall`).
* `noHoles_of_starConvex`: such a set, if compact, has no holes.
* `interior_segment_eq_empty`: a segment in `ℂ` has empty interior.
* `planarStar_hypotheses`: for a finite `s ⊆ ℂ` and `c₀ ∈ ℂ`, the star
  `⋃ c ∈ s, [c₀, c]` is compact, has empty interior and has no holes.
-/

noncomputable section
open Set Function Metric Topology Module

namespace PLaplaceGenus.GNIntegrate

section Star

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded star-convex set in a real normed space of dimension at least two has
path-connected complement. -/
theorem isPathConnected_compl_of_starConvex (h : 1 < Module.rank ℝ E) {L : Set E} {c : E}
    (hL : StarConvex ℝ c L) (hb : Bornology.IsBounded L) : IsPathConnected Lᶜ := by
  rcases L.eq_empty_or_nonempty with rfl | hne
  · simpa using isPathConnected_univ
  have hc : c ∈ L := hL.mem hne
  obtain ⟨R, hR⟩ := hb.subset_closedBall c
  have hRU : (closedBall c R)ᶜ ⊆ Lᶜ := compl_subset_compl.mpr hR
  have hΩ := TauCeti.isPathConnected_compl_closedBall h c R
  obtain ⟨p₀, hp₀⟩ := hΩ.nonempty
  refine ⟨p₀, hRU hp₀, fun z hz => ?_⟩
  have hzc : z ≠ c := fun e => hz (e ▸ hc)
  have hn : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hzc)
  set S : ℝ := max 1 ((|R| + 1) / ‖z - c‖)
  have hS1 : 1 ≤ S := le_max_left _ _
  set w := c + S • (z - c)
  have hwΩ : w ∈ (closedBall c R)ᶜ := by
    simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, w, add_sub_cancel_left, norm_smul,
      not_le, Real.norm_of_nonneg (zero_le_one.trans hS1)]
    have h2 : (|R| + 1) / ‖z - c‖ ≤ S := le_max_right _ _
    calc R < |R| + 1 := by linarith [le_abs_self R]
      _ = (|R| + 1) / ‖z - c‖ * ‖z - c‖ := by field_simp
      _ ≤ S * ‖z - c‖ := by gcongr
  have hseg : JoinedIn Lᶜ z w := by
    refine JoinedIn.of_segment_subset ?_
    rw [segment_eq_image_lineMap]
    rintro _ ⟨τ, hτ, rfl⟩
    set s : ℝ := 1 + τ * (S - 1)
    have hs1 : 1 ≤ s := by
      have : 0 ≤ τ * (S - 1) := mul_nonneg hτ.1 (by linarith)
      linarith
    have hs0 : s ≠ 0 := by positivity
    have hline : AffineMap.lineMap z w τ = c + s • (z - c) := by
      simp only [AffineMap.lineMap_apply_module, w, s]
      module
    rw [hline]
    intro hmem
    apply hz
    have hab : (1 - 1 / s) + 1 / s = 1 := by ring
    have hmem' := hL hmem (a := 1 - 1 / s) (b := 1 / s)
      (by rw [sub_nonneg, div_le_one (by positivity)]; exact hs1) (by positivity) hab
    convert hmem' using 1
    rw [smul_add, smul_smul, one_div, inv_mul_cancel₀ hs0, one_smul, ← add_assoc, ← add_smul,
      ← one_div, hab, one_smul, add_sub_cancel]
  exact (hseg.trans ((hΩ.joinedIn w hwΩ p₀ hp₀).mono hRU)).symm

/-- A compact star-convex set in a real normed space of dimension at least two has no holes. -/
theorem noHoles_of_starConvex (h : 1 < Module.rank ℝ E) {L : Set E} {c : E}
    (hL : StarConvex ℝ c L) (hK : IsCompact L) : NoHoles L := by
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (zero_lt_one.trans h)
  exact noHoles_of_isPreconnected_compl hK
    (isPathConnected_compl_of_starConvex h hL hK.isBounded).isConnected.isPreconnected

/-- Segments are compact. -/
theorem isCompact_segment' (a b : E) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image (AffineMap.lineMap_continuous)

end Star

/-- A segment in `ℂ` has empty interior. -/
theorem interior_segment_eq_empty (a b : ℂ) : interior (segment ℝ a b) = ∅ := by
  have hE : 1 < finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; norm_num
  let f : ℝ → ℂ := fun t => a + t • (b - a)
  have hf : Differentiable ℝ f :=
    (differentiable_const a).add ((differentiable_id).smul_const (b - a))
  have h := PeriodTopology.interior_range_eq_empty_of_mdifferentiable (X := ℂ) hE
    hf.mdifferentiable
  refine subset_empty_iff.mp ?_
  rw [← h]
  refine interior_mono ?_
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, -, rfl⟩
  refine ⟨t, ?_⟩
  simp only [f, AffineMap.lineMap_apply_module]
  module

/-- **Planar stars.** For a finite set `s ⊆ ℂ` (for instance the critical values of `F`) and a
centre `c₀`, the star `⋃ c ∈ s, [c₀, c]` is compact, has empty interior and has no holes: the
planar hypotheses of `GNChain.P5LoopsOver`. -/
theorem planarStar_hypotheses (s : Finset ℂ) (c₀ : ℂ) :
    IsCompact (⋃ c ∈ s, segment ℝ c₀ c) ∧ interior (⋃ c ∈ s, segment ℝ c₀ c) = ∅ ∧
      NoHoles (⋃ c ∈ s, segment ℝ c₀ c) := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; norm_num
  have hK : IsCompact (⋃ c ∈ s, segment ℝ c₀ c) :=
    s.isCompact_biUnion fun c _ => isCompact_segment' c₀ c
  have hstar : StarConvex ℝ c₀ (⋃ c ∈ s, segment ℝ c₀ c) :=
    starConvex_iUnion fun c => starConvex_iUnion fun _ =>
      (convex_segment c₀ c).starConvex (left_mem_segment ℝ c₀ c)
  refine ⟨hK, ?_, noHoles_of_starConvex hrank hstar hK⟩
  have hnd : IsNowhereDense (⋃ c ∈ s, segment ℝ c₀ c) := by
    have heq : (⋃ c ∈ s, segment ℝ c₀ c) = ⋃ c : (s : Set ℂ), segment ℝ c₀ (c : ℂ) := by
      ext; simp
    rw [heq]
    exact IsNowhereDense.iUnion fun c =>
      ((isCompact_segment' c₀ (c : ℂ)).isClosed.isNowhereDense_iff).mpr
        (interior_segment_eq_empty c₀ c)
  refine subset_empty_iff.mp ?_
  rw [← hnd]
  exact interior_mono subset_closure

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.isPathConnected_compl_of_starConvex
#print axioms PLaplaceGenus.GNIntegrate.noHoles_of_starConvex
#print axioms PLaplaceGenus.GNIntegrate.isCompact_segment'
#print axioms PLaplaceGenus.GNIntegrate.interior_segment_eq_empty
#print axioms PLaplaceGenus.GNIntegrate.planarStar_hypotheses
