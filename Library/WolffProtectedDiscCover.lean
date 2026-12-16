import WolffAffineDiscGeometry
import WolffSemiclassicalBallCover
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

open Set Filter MeasureTheory TopologicalSpace Metric TauCeti

namespace PLaplaceGenus.Wolff

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Surround a protected compact set with a uniformly bounded-overlap family
of full affine discs in a prescribed ambient chart. The union may cross a
boundary inside the protected set. -/
theorem exists_protected_fullDisc_cover {K : Set Plane} {W : Opens Plane}
    (hK : IsCompact K) (hKW : K ⊆ W) :
    ∃ N : ℕ, ∃ h₀ : ℝ, 0 < h₀ ∧
      ∀ {h : ℝ}, 0 < h → h ≤ h₀ →
      ∃ (S : Finset Plane) (V : Opens Plane),
        (↑S : Set Plane) ⊆ K ∧ K ⊆ V ∧ V ≤ W ∧
        ∃ Q : WolffAffineRemainderCover V h (↥(↑S : Set Plane)),
          Q.center = Subtype.val ∧
          (∀ i, Q.rescaled i = discHalfDiscModel 0 2 false) ∧ Q.overlap ≤ N := by
  classical
  obtain ⟨N, hN⟩ := exists_uniform_boundedMultiplicity_ballCover (E := Plane) 2
  obtain ⟨δ, hδ, hδW⟩ := hK.exists_thickening_subset_open W.isOpen hKW
  refine ⟨N, δ / 2, half_pos hδ, ?_⟩
  intro h hh hsmall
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
    have hr : h * 2 ≤ δ := by linarith
    exact hδW ((ball_subset_thickening (hSK i.property) δ) (ball_subset_ball hr hi))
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

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_protected_fullDisc_cover
