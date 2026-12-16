import SurfaceExtensionSublevel
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => (𝓡∂ 2)

variable {M : Type*} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M]

/-- Every open neighborhood of the original closed surface in its signed
extension contains a positive-width compact regular enlargement. Its
strict sublevel is a neighborhood of the whole original surface. -/
theorem Data.exists_compact_enlargedSublevel [ConnectedSpace M] (d : Data M) {U : Set d.Space}
    (hU : IsOpen U) (hFront : range d.inclusion ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ δ < d.a ∧
      IsCompact {z | d.signedDefiningFunction z ≤ δ} ∧
      IsConnected {z | d.signedDefiningFunction z ≤ δ} ∧
      range d.inclusion ⊆ {z | d.signedDefiningFunction z < δ} ∧
      {z | d.signedDefiningFunction z ≤ δ} ⊆ U ∧
      ∀ z, d.signedDefiningFunction z = δ →
        mfderiv (𝓡 2) 𝓘(ℝ) d.signedDefiningFunction z ≠ 0 := by
  let : CompactSpace (Boundary M) :=
    isCompact_iff_compactSpace.mp ((HS).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact
  let A : Set (Boundary M × ℝ) := Subtype.val '' (d.cylMap ⁻¹' U)
  have hA : IsOpen A := (Cylinder M d.a).2.isOpenEmbedding_subtypeVal.isOpenMap _
    (hU.preimage d.cyl_openEmbedding.continuous)
  have hzero : (univ : Set (Boundary M)) ×ˢ ({0} : Set ℝ) ⊆ A := by
    rintro ⟨b,t⟩ ⟨_,ht⟩
    have ht0 : t = 0 := ht
    subst t
    let q : Cylinder M d.a := ⟨(b,0),mem_univ _,by
      exact ⟨neg_lt_zero.mpr d.width_pos,d.width_pos⟩⟩
    have hq : d.cylMap q ∈ range d.inclusion := by
      rw [d.inclusion_sublevel]
      change d.signedDefiningFunction (d.cylMap q) ≤ 0
      rw [d.signedDefiningFunction_cylinder]
      simp [q]
    exact ⟨q,hFront hq,rfl⟩
  obtain ⟨B,V,_,hV,hB,hV₀,hBV⟩ := generalized_tube_lemma
    (isCompact_univ : IsCompact (univ : Set (Boundary M))) isCompact_singleton hA hzero
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hV₀ (mem_singleton 0)))
  let δ := min (d.a/2) (r/2)
  have hδ : 0 < δ := lt_min (half_pos d.width_pos) (half_pos hr)
  have hδa : δ < d.a := (min_le_left _ _).trans_lt (half_lt_self d.width_pos)
  have hδr : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  let T : Set (Boundary M × ℝ) := (univ : Set (Boundary M)) ×ˢ Icc (-δ) 0
  have hTCyl : T ⊆ (Cylinder M d.a : Set (Boundary M × ℝ)) := by
    rintro ⟨b,t⟩ ⟨_,ht⟩
    exact ⟨mem_univ _, (neg_lt_neg hδa).trans_le ht.1, ht.2.trans_lt d.width_pos⟩
  have hT : IsCompact T := isCompact_univ.prod isCompact_Icc
  have hT' : IsCompact (Subtype.val ⁻¹' T : Set (Cylinder M d.a)) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.mpr hTCyl]
    exact hT
  have hTU : d.cylMap '' (Subtype.val ⁻¹' T) ⊆ U := by
    rintro _ ⟨q,hq,rfl⟩
    have ht : q.val.2 ∈ V := by
      apply hrV
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonpos hq.2.2]
      linarith [hq.2.1]
    have hp : q.val ∈ A := hBV ⟨hB (mem_univ _),ht⟩
    obtain ⟨w,hw,he⟩ := hp
    exact (Subtype.ext he : w = q) ▸ hw
  have hRead : {z | d.signedDefiningFunction z ≤ δ} =
      range d.inclusion ∪ d.cylMap '' (Subtype.val ⁻¹' T) := by
    ext z
    change d.signedDefiningFunction z ≤ δ ↔ _
    constructor
    · intro hz
      by_cases hz₀ : d.signedDefiningFunction z ≤ 0
      · exact Or.inl (by rwa [d.inclusion_sublevel])
      · have htime : time z < d.a := by
          change ¬ -time z ≤ 0 at hz₀
          linarith [d.width_pos]
        have hz' : z ∈ range d.cylMap := by
          rwa [d.cyl_range]
        obtain ⟨q,rfl⟩ := hz'
        rw [d.signedDefiningFunction_cylinder] at hz hz₀
        exact Or.inr ⟨q,⟨mem_univ _,by linarith,by linarith⟩,rfl⟩
    · rintro (hz | ⟨q,hq,rfl⟩)
      · rw [d.inclusion_sublevel] at hz
        exact hz.trans hδ.le
      · rw [d.signedDefiningFunction_cylinder]
        linarith [hq.2.1]
  refine ⟨δ,hδ,hδa,?_,?_,?_,?_,?_⟩
  · rw [hRead]
    exact d.compact_inclusion.union (hT'.image d.cyl_openEmbedding.continuous)
  · rw [hRead]
    let F := range d.inclusion
    obtain ⟨x,hx⟩ := (range_nonempty d.inclusion)
    have hF : IsPreconnected F := isPreconnected_range d.smooth_inclusion.continuous
    refine ⟨⟨x,Or.inl hx⟩,isPreconnected_of_forall x ?_⟩
    rintro y (hy | ⟨q,hq,rfl⟩)
    · exact ⟨F,subset_union_left,hx,hy,hF⟩
    · let C (t : Icc (-δ) 0) : Cylinder M d.a :=
        ⟨(q.val.1,t.val),hTCyl ⟨mem_univ _,t.property⟩⟩
      let Z := range (d.cylMap ∘ C)
      have hC : Continuous C :=
        (continuous_const.prodMk continuous_subtype_val).subtype_mk _
      let : PreconnectedSpace (Icc (-δ) (0 : ℝ)) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have hZ : IsPreconnected Z := isPreconnected_range (d.cyl_openEmbedding.continuous.comp hC)
      let o : Icc (-δ) (0 : ℝ) := ⟨0,by linarith [hδ.le],le_rfl⟩
      have ho : d.cylMap (C o) ∈ F := by
        change d.cylMap (C o) ∈ range d.inclusion
        rw [d.inclusion_sublevel]
        change d.signedDefiningFunction (d.cylMap (C o)) ≤ 0
        rw [d.signedDefiningFunction_cylinder]
        simp [C,o]
      have hZsub : Z ⊆ d.cylMap '' (Subtype.val ⁻¹' T) := by
        rintro _ ⟨t,rfl⟩
        exact ⟨C t,⟨mem_univ _,t.property⟩,rfl⟩
      have hyZ : d.cylMap q ∈ Z :=
        ⟨⟨q.val.2,hq.2⟩,congrArg d.cylMap (Subtype.ext rfl)⟩
      exact ⟨F ∪ Z,union_subset_union Subset.rfl hZsub,Or.inl hx,Or.inr hyZ,
        hF.union (d.cylMap (C o)) ho ⟨o,rfl⟩ hZ⟩
  · rw [d.inclusion_sublevel]
    exact fun _ hz => hz.trans_lt hδ
  · rw [hRead]
    exact union_subset hFront hTU
  · intro z hz
    apply d.signedDefiningFunction_mfderiv_ne_zero
    change -time z = δ at hz
    linarith [d.width_pos]

/-- Positive collar levels provide fixed nested domains for the source
and the linear solver, with the whole original surface in the smaller
open domain. The outer closed sublevel stays inside the specified
conformal neighborhood. -/
theorem Data.exists_nested_forcingSublevels [ConnectedSpace M] (d : Data M) {U : Set d.Space}
    (hU : IsOpen U) (hFront : range d.inclusion ⊆ U) :
    ∃ δ₁ δ₂ : ℝ, 0 < δ₁ ∧ δ₁ < δ₂ ∧ δ₂ < d.a ∧
      let D₁ := {x | d.signedDefiningFunction x < δ₁}
      let D₂ := {x | d.signedDefiningFunction x < δ₂}
      IsOpen D₁ ∧ IsOpen D₂ ∧ IsCompact (closure D₁) ∧ closure D₁ ⊆ D₂ ∧
      range d.inclusion ⊆ D₁ ∧ {x | d.signedDefiningFunction x ≤ δ₂} ⊆ U := by
  obtain ⟨δ,hδ,hδa,hc,_,_,hsub,_⟩ := d.exists_compact_enlargedSublevel hU hFront
  let δ₁ := δ / 2
  have h₁₂ : δ₁ < δ := half_lt_self hδ
  have hf := d.smooth_signedDefiningFunction.continuous
  have hclosure : closure {x | d.signedDefiningFunction x < δ₁} ⊆
      {x | d.signedDefiningFunction x ≤ δ₁} :=
    closure_minimal (by
      intro x hx
      change d.signedDefiningFunction x < δ₁ at hx
      exact le_of_lt hx) (isClosed_le hf continuous_const)
  refine ⟨δ₁,δ,half_pos hδ,h₁₂,hδa,isOpen_lt hf continuous_const,
    isOpen_lt hf continuous_const,hc.of_isClosed_subset isClosed_closure ?_,?_,?_,hsub⟩
  · exact hclosure.trans (fun _ hx => hx.trans h₁₂.le)
  · exact hclosure.trans (fun _ hx => hx.trans_lt h₁₂)
  · rw [d.inclusion_sublevel]
    exact fun _ hx => hx.trans_lt (half_pos hδ)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_compact_enlargedSublevel
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_nested_forcingSublevels
