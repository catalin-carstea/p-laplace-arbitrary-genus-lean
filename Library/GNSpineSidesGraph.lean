import GNSpineSides

/-!
# Spines, V: the two sides of an edge of an embedded smooth graph

For an embedded smooth graph `G` with finitely many edges in a surface, and `K` the union of its
edges, every interior point `p` of an edge has exactly two local sides in `Kᶜ`: connected sets
`Ap, Am ⊆ Kᶜ` with `p` in both closures, and an open neighbourhood `U` of `p` with
`U \ K ⊆ Ap ∪ Am` (`EmbeddedSmoothGraph.exists_two_sides`). This is `exists_two_sides_planar`
read in the chart at `p`.

Consequences for the faces (components of `Kᶜ`) used by `GNSpineFaces`:

* `EmbeddedSmoothGraph.exists_face_of_mem_edge`: every interior edge point lies on the closure of
  a face (the covering hypothesis of `noHoles_of_faceChain`);
* `EmbeddedSmoothGraph.exists_faceAdj`: the two faces at an interior edge point are adjacent
  across it, once the point is deleted;
* `EmbeddedSmoothGraph.face_eq_of_mem_closure`: every face whose closure contains the point is
  one of these two faces.
-/

noncomputable section
open Set Function Topology TauCeti Relation
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

namespace EmbeddedSmoothGraph

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  (G : EmbeddedSmoothGraph X)

/-- The union of the edges of `G`. -/
def support : Set X := ⋃ e, range (G.arc e)

omit [T2Space X] [IsManifold I₂ ∞ X] in
theorem extend_mem_support (e : G.Ed) (t : ℝ) : (G.arc e).extend t ∈ G.support :=
  mem_iUnion.mpr ⟨e, by rw [← Path.extend_range]; exact mem_range_self t⟩

/-- **The two sides of an edge.** At an interior point `p` of an edge of an embedded smooth graph
with finitely many edges, the complement of the graph has two connected local sides `Ap, Am`
accumulating at `p`, which together cover `U \ support` for an open neighbourhood `U` of `p`. -/
theorem exists_two_sides [Finite G.Ed] (e : G.Ed) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ Ap Am U : Set X, IsPreconnected Ap ∧ IsPreconnected Am ∧
      Ap ⊆ G.supportᶜ ∧ Am ⊆ G.supportᶜ ∧
      (G.arc e).extend s₀ ∈ closure Ap ∧ (G.arc e).extend s₀ ∈ closure Am ∧
      IsOpen U ∧ (G.arc e).extend s₀ ∈ U ∧ U \ G.support ⊆ Ap ∪ Am := by
  set γ : ℝ → X := ⇑(G.arc e).extend with hγdef
  set p := γ s₀ with hpdef
  let φ := chartAt EM p
  have hpφ : p ∈ φ.source := mem_chart_source EM p
  let c : ℝ → EM := φ ∘ γ
  -- smoothness and regularity in the chart
  have hext : (extChartAt I₂ p : X → EM) = φ := by
    rw [extChartAt_coe]; rfl
  have hcd : ContDiffAt ℝ ∞ c s₀ := by
    have h1 := (contMDiffAt_extChartAt' (I := I₂) (n := ∞) (x := p) hpφ).comp s₀
      ((G.smooth e) s₀)
    rw [hext] at h1
    exact contMDiffAt_iff_contDiffAt.mp h1
  have hcs : HasStrictDerivAt c (deriv c s₀) s₀ :=
    hcd.hasStrictDerivAt (hcd.differentiableAt (by simp)).hasDerivAt (by simp)
  have hv : deriv c s₀ ≠ 0 := by
    intro h0
    apply G.regular e s₀ hs₀
    have hmd : MDifferentiableAt I₂ 𝓘(ℝ, EM) (extChartAt I₂ p) (γ s₀) :=
      mdifferentiableAt_extChartAt (by simpa using hpφ)
    have hγd : MDifferentiableAt 𝓘(ℝ) I₂ γ s₀ := ((G.smooth e) s₀).mdifferentiableAt (by simp)
    have h2 := (hmd.hasMFDerivAt).comp s₀ (Manifold.hasMFDerivAt_curveVelocity hγd)
    have h3 : HasFDerivAt c ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv I₂ 𝓘(ℝ, EM) (extChartAt I₂ p) (γ s₀) (Manifold.curveVelocity I₂ γ s₀) : EM))
        s₀ := by
      have h4 := hasMFDerivAt_iff_hasFDerivAt.mp h2
      change HasFDerivAt (extChartAt I₂ p ∘ γ) _ s₀
      refine h4.congr_fderiv ?_
      ext1
      exact (mfderiv I₂ 𝓘(ℝ, EM) (extChartAt I₂ p) (γ s₀)).map_smul ((1 : ℝ →L[ℝ] ℝ) 1)
        (Manifold.curveVelocity I₂ γ s₀)
    have h5 : HasFDerivAt c ((1 : ℝ →L[ℝ] ℝ).smulRight (deriv c s₀)) s₀ :=
      (hcd.differentiableAt (by simp)).hasDerivAt.hasFDerivAt
    have h4 := congrArg (fun F : ℝ →L[ℝ] EM => F 1) (h5.unique h3)
    have h6 : mfderiv I₂ 𝓘(ℝ, EM) (extChartAt I₂ p) (γ s₀) (Manifold.curveVelocity I₂ γ s₀)
        = 0 := by
      have h7 : (1 : ℝ) • (mfderiv I₂ 𝓘(ℝ, EM) (extChartAt I₂ p) (γ s₀)
          (Manifold.curveVelocity I₂ γ s₀) : EM) = (1 : ℝ) • deriv c s₀ := h4.symm
      rw [one_smul, one_smul, h0] at h7
      exact h7
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt (I := I₂) (x := p)
      (y := γ s₀) (by simpa using hpφ)
    rw [← hL] at h6
    exact L.injective (h6.trans (map_zero L).symm)
  -- a parameter window inside `(0,1)` mapped into the chart
  have hγc : Continuous γ := (G.arc e).continuous_extend
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ∩ γ ⁻¹' φ.source) :=
    isOpen_Ioo.inter (φ.open_source.preimage hγc)
  obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.mp hopen s₀ ⟨hs₀, hpφ⟩
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hwin : Icc (s₀ - δ) (s₀ + δ) ⊆ Ioo (0 : ℝ) 1 ∩ γ ⁻¹' φ.source := by
    intro t ht
    apply hεs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn c (Icc (s₀ - δ) (s₀ + δ)) :=
    φ.continuousOn.comp hγc.continuousOn fun t ht => (hwin ht).2
  have hinj : InjOn c (Icc (s₀ - δ) (s₀ + δ)) := by
    intro t ht t' ht' h
    have h' : γ t = γ t' := φ.injOn (hwin ht).2 (hwin ht').2 h
    exact (G.embedded e t (hwin ht).1 e t' (Ioo_subset_Icc_self (hwin ht').1) h'.symm).2.symm
  -- the closed set of graph points far from `p`
  let C : Set X := (⋃ e' : {e' // e' ≠ e}, range (G.arc e'.1)) ∪
    γ '' (Icc 0 (s₀ - δ) ∪ Icc (s₀ + δ) 1)
  have hCc : IsClosed C := by
    refine IsClosed.union ?_ ?_
    · exact (isCompact_iUnion fun e' : {e' // e' ≠ e} =>
      isCompact_range (G.arc e'.1).continuous).isClosed
    · exact ((isCompact_Icc.union isCompact_Icc).image hγc).isClosed
  have hpC : p ∉ C := by
    rintro (h | ⟨t, ht, hte⟩)
    · obtain ⟨⟨e', he'⟩, t, ht⟩ := mem_iUnion.mp h
      rw [← Path.extend_extends'] at ht
      exact he' (G.embedded e s₀ hs₀ e' t t.2 ht).1
    · have htI : t ∈ Icc (0 : ℝ) 1 := by
        rcases ht with ht | ht
        · exact ⟨ht.1, by linarith [ht.2, hs₀.2]⟩
        · exact ⟨by linarith [ht.1, hs₀.1], ht.2⟩
      have := (G.embedded e s₀ hs₀ e t htI hte).2
      subst this
      rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  -- the planar data
  let L : Set EM := φ.target ∩ φ.symm ⁻¹' G.support
  let N : Set EM := φ.target ∩ φ.symm ⁻¹' Cᶜ
  have hcs₀ : c s₀ ∈ φ.target := φ.map_source hpφ
  have hsymm₀ : φ.symm (c s₀) = p := φ.left_inv hpφ
  have hN : N ∈ 𝓝 (c s₀) :=
    (φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hCc.isOpen_compl).mem_nhds
      ⟨hcs₀, by simpa [hsymm₀] using hpC⟩
  have hcL : ∀ t ∈ Icc (s₀ - δ) (s₀ + δ), c t ∈ L := by
    intro t ht
    refine ⟨φ.map_source (hwin ht).2, ?_⟩
    change φ.symm (φ (γ t)) ∈ G.support
    rw [φ.left_inv (hwin ht).2]
    exact G.extend_mem_support e t
  have hLN : L ∩ N ⊆ c '' Icc (s₀ - δ) (s₀ + δ) := by
    rintro y ⟨⟨hyT, hyK⟩, -, hyC⟩
    obtain ⟨e', hy'⟩ := mem_iUnion.mp hyK
    by_cases he' : e' = e
    · subst he'
      rw [← (G.arc e').image_extend_of_subset subset_rfl] at hy'
      obtain ⟨t, htI, hte⟩ := hy'
      have htw : t ∈ Icc (s₀ - δ) (s₀ + δ) := by
        by_contra hout
        apply hyC
        refine Or.inr ⟨t, ?_, hte⟩
        rw [mem_Icc, not_and_or, not_le, not_le] at hout
        rcases hout with h | h
        · exact Or.inl ⟨htI.1, h.le⟩
        · exact Or.inr ⟨h.le, htI.2⟩
      refine ⟨t, htw, ?_⟩
      change φ (γ t) = y
      rw [show γ t = φ.symm y from hte, φ.right_inv hyT]
    · exact absurd (Or.inl (mem_iUnion.mpr ⟨⟨e', he'⟩, hy'⟩)) hyC
  obtain ⟨Ap, Am, U, hAp, hAm, hApL, hAmL, hpAp, hpAm, hUo, hpU, hUN, hUL⟩ :=
    exists_two_sides_planar hcs hv hδ hcont hinj hN hcL hLN
  -- pull back by the chart
  have hNT : N ⊆ φ.target := inter_subset_left
  have hcsymm : ContinuousAt φ.symm (c s₀) := φ.continuousAt_symm hcs₀
  have hoff : ∀ y ∈ N \ L, φ.symm y ∉ G.support := fun y hy hK => hy.2 ⟨hNT hy.1, hK⟩
  refine ⟨φ.symm '' Ap, φ.symm '' Am, φ.source ∩ φ ⁻¹' U,
    hAp.image _ (φ.continuousOn_symm.mono ((hApL.trans sdiff_subset).trans hNT)),
    hAm.image _ (φ.continuousOn_symm.mono ((hAmL.trans sdiff_subset).trans hNT)), ?_, ?_, ?_, ?_,
    φ.isOpen_inter_preimage hUo, ⟨hpφ, hpU⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact hoff y (hApL hy)
  · rintro _ ⟨y, hy, rfl⟩; exact hoff y (hAmL hy)
  · rw [← hsymm₀]; exact mem_closure_image hcsymm hpAp
  · rw [← hsymm₀]; exact mem_closure_image hcsymm hpAm
  · rintro x ⟨⟨hxs, hxU⟩, hxK⟩
    have hxL : φ x ∉ L := fun h => hxK (by simpa [φ.left_inv hxs] using h.2)
    rcases hUL ⟨hxU, hxL⟩ with h | h
    · exact Or.inl ⟨φ x, h, φ.left_inv hxs⟩
    · exact Or.inr ⟨φ x, h, φ.left_inv hxs⟩

/-- Every interior edge point lies on the closure of a face of the graph. -/
theorem exists_face_of_mem_edge [Finite G.Ed] (e : G.Ed) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ x ∉ G.support, (G.arc e).extend s₀ ∈ closure (connectedComponentIn G.supportᶜ x) := by
  obtain ⟨Ap, -, -, hAp, -, hApK, -, hpAp, -⟩ := G.exists_two_sides e hs₀
  obtain ⟨x, hx⟩ := (mem_closure_iff_nhds.mp hpAp) univ Filter.univ_mem
  exact ⟨x, hApK hx.2, closure_mono (hAp.subset_connectedComponentIn hx.2 hApK) hpAp⟩

/-- **The faces on the two sides of an edge.** There are points `xp, xm` off the graph such that
every face whose closure contains the interior edge point is the face of `xp` or of `xm`, and both
these closures contain it. -/
theorem exists_two_faces [Finite G.Ed] (e : G.Ed) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ xp ∉ G.support, ∃ xm ∉ G.support,
      (G.arc e).extend s₀ ∈ closure (connectedComponentIn G.supportᶜ xp) ∧
      (G.arc e).extend s₀ ∈ closure (connectedComponentIn G.supportᶜ xm) ∧
      ∀ x ∉ G.support, (G.arc e).extend s₀ ∈ closure (connectedComponentIn G.supportᶜ x) →
        connectedComponentIn G.supportᶜ x = connectedComponentIn G.supportᶜ xp ∨
        connectedComponentIn G.supportᶜ x = connectedComponentIn G.supportᶜ xm := by
  obtain ⟨Ap, Am, U, hAp, hAm, hApK, hAmK, hpAp, hpAm, hUo, hpU, hUK⟩ := G.exists_two_sides e hs₀
  obtain ⟨xp, hxp⟩ := (mem_closure_iff_nhds.mp hpAp) univ Filter.univ_mem
  obtain ⟨xm, hxm⟩ := (mem_closure_iff_nhds.mp hpAm) univ Filter.univ_mem
  have hsubp := hAp.subset_connectedComponentIn hxp.2 hApK
  have hsubm := hAm.subset_connectedComponentIn hxm.2 hAmK
  refine ⟨xp, hApK hxp.2, xm, hAmK hxm.2, closure_mono hsubp hpAp, closure_mono hsubm hpAm, ?_⟩
  intro x hx hpx
  obtain ⟨y, hyU, hyF⟩ := mem_closure_iff.mp hpx U hUo hpU
  have hyK : y ∉ G.support := connectedComponentIn_subset _ _ hyF
  have hxy : connectedComponentIn G.supportᶜ x = connectedComponentIn G.supportᶜ y :=
    connectedComponentIn_eq hyF
  rcases hUK ⟨hyU, hyK⟩ with h | h
  · exact Or.inl (hxy.trans (connectedComponentIn_eq (hsubp h)).symm)
  · exact Or.inr (hxy.trans (connectedComponentIn_eq (hsubm h)).symm)

/-- **Adjacency across a deleted edge point.** If the interior edge point is not in `K'`, the
faces on its two sides are adjacent across `G.support \ K'`. -/
theorem exists_faceAdj [Finite G.Ed] (e : G.Ed) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo (0 : ℝ) 1)
    {K' : Set X} (hp : (G.arc e).extend s₀ ∉ K') :
    ∃ xp ∉ G.support, ∃ xm ∉ G.support, FaceAdj G.support K' xp xm ∧
      ∀ x ∉ G.support, (G.arc e).extend s₀ ∈ closure (connectedComponentIn G.supportᶜ x) →
        connectedComponentIn G.supportᶜ x = connectedComponentIn G.supportᶜ xp ∨
        connectedComponentIn G.supportᶜ x = connectedComponentIn G.supportᶜ xm := by
  obtain ⟨xp, hxp, xm, hxm, hp1, hp2, h⟩ := G.exists_two_faces e hs₀
  exact ⟨xp, hxp, xm, hxm, ⟨_, hp, hp1, hp2⟩, h⟩

end EmbeddedSmoothGraph

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.extend_mem_support
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.exists_two_sides
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.exists_face_of_mem_edge
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.exists_two_faces
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.exists_faceAdj
