import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Sets.Opens

noncomputable section

open Set TopologicalSpace Topology

namespace PLaplaceGenus

private abbrev Coordinates (d : ℕ) := Fin d → ℝ

private def coordinateBox {d : ℕ} (a b : Coordinates d) : Set (Coordinates d) :=
  Set.univ.pi fun i => Ioo (a i) (b i)

private theorem coordinateBox_open {d : ℕ} (a b : Coordinates d) :
    IsOpen (coordinateBox a b) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

private def intervalCoordinates {a b : ℝ} (hab : a < b) : ℝ ≃ₜ Ioo a b := by
  let r := (b-a)/2
  let c := (a+b)/2
  have hr : 0 < r := by dsimp [r]; linarith
  let e := affineHomeomorph r c hr.ne'
  have himg : e '' Ioo (-1 : ℝ) 1 = Ioo a b := by
    dsimp [e]
    rw [affineHomeomorph_image_Ioo r c (-1) 1 hr]
    have ha : r * (-1) + c = a := by dsimp [r,c]; ring
    have hb : r * 1 + c = b := by dsimp [r,c]; ring
    rw [ha,hb]
  exact (orderIsoIooNegOneOne ℝ).toHomeomorph.trans ((e.image _).trans (Homeomorph.setCongr himg))

private def coordinateBoxHomeomorph {d : ℕ} (a b : Coordinates d) (h : ∀ i, a i < b i) :
    Coordinates d ≃ₜ coordinateBox a b :=
  (Homeomorph.piCongrRight fun i => intervalCoordinates (h i)).trans {
    toFun := fun x => ⟨fun i => x i, fun i _ => (x i).property⟩
    invFun := fun x i => ⟨x.val i, x.property i (mem_univ i)⟩
    left_inv := fun x => by funext i; rfl
    right_inv := fun x => by ext i; rfl
    continuous_toFun := (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)).subtype_mk _
    continuous_invFun := continuous_pi fun i => ((continuous_apply i).comp continuous_subtype_val).subtype_mk _ }

private def subBoxHomeomorph {d : ℕ} (W : Opens (Coordinates d)) {S : Set (Coordinates d)}
    (h : S ⊆ W) : S ≃ₜ (Subtype.val ⁻¹' S : Set W) where
  toFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- Every open subset of finite-dimensional Cartesian coordinates has an
intersection-stable basis of empty or Euclidean open sets. -/
theorem exists_euclideanOpenBoxBasis {d : ℕ} (W : Opens (Coordinates d)) :
    ∃ B : Set (Opens W), Opens.IsBasis B ∧ InfClosed B ∧
      ∀ V ∈ B, V = ⊥ ∨ Nonempty (Coordinates d ≃ₜ V) := by
  let B : Set (Opens W) := {V | ∃ a b : Coordinates d,
    coordinateBox a b ⊆ W ∧ (V : Set W) = Subtype.val ⁻¹' coordinateBox a b}
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [Opens.isBasis_iff_nbhd]
    intro V x hx
    have hOpen : IsOpen (Subtype.val '' (V : Set W) : Set (Coordinates d)) :=
      W.isOpen.isOpenMap_subtype_val _ V.isOpen
    have hImage : x.val ∈ Subtype.val '' (V : Set W) := ⟨x,hx,rfl⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hOpen x.val hImage
    let a : Coordinates d := fun i => x.val i - r
    let b : Coordinates d := fun i => x.val i + r
    have hbox : coordinateBox a b = Metric.ball x.val r := by
      rw [ball_pi _ hr]
      simp only [Real.ball_eq_Ioo]
      rfl
    have hW : coordinateBox a b ⊆ W := fun y hy => by
      obtain ⟨z, _, rfl⟩ := hball (hbox ▸ hy)
      exact z.property
    let U : Opens W := ⟨Subtype.val ⁻¹' coordinateBox a b,
      (coordinateBox_open a b).preimage continuous_subtype_val⟩
    refine ⟨U, ⟨a,b,hW,rfl⟩, ?_,?_⟩
    · change x.val ∈ coordinateBox a b
      rw [hbox]
      exact Metric.mem_ball_self hr
    · intro y hy
      change y.val ∈ coordinateBox a b at hy
      rw [hbox] at hy
      obtain ⟨z, hz, heq⟩ := hball hy
      have hyz : z = y := Subtype.ext heq
      exact hyz ▸ hz
  · rintro U ⟨a,b,hW,hU⟩ V ⟨c,d,hW',hV⟩
    let a' := fun i => max (a i) (c i)
    let b' := fun i => min (b i) (d i)
    have hi : coordinateBox a' b' = coordinateBox a b ∩ coordinateBox c d := by
      ext x
      simp only [coordinateBox, mem_pi, mem_univ, true_implies, mem_Ioo, mem_inter_iff]
      grind
    refine ⟨a',b', hi ▸ Set.inter_subset_left.trans hW,?_⟩
    rw [Opens.coe_inf,hU,hV,hi,preimage_inter]
  · rintro V ⟨a,b,hW,hV⟩
    by_cases h : V = ⊥
    · exact Or.inl h
    · right
      have hnon : (V : Set W).Nonempty := by
        by_contra hn
        exact h (Opens.ext (Set.not_nonempty_iff_eq_empty.mp hn))
      obtain ⟨x,hx⟩ := hnon
      have hx' : x.val ∈ coordinateBox a b := by
        rw [← Set.mem_preimage (f := Subtype.val)]; exact hV ▸ hx
      exact ⟨(coordinateBoxHomeomorph a b (fun i =>
        lt_trans (hx' i (mem_univ i)).1 (hx' i (mem_univ i)).2)).trans
          ((subBoxHomeomorph W hW).trans (Homeomorph.setCongr hV.symm))⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_euclideanOpenBoxBasis
