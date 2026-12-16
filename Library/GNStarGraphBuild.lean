import GNStarGraphLift

/-!
# Star graphs over a proper map, III: the lifted star as an embedded smooth graph

Under `StarSetup F s c₀` (`GNStarGraphLift`), the lifts of the flat rays `starSeg c₀ c`, one for
each tip `c ∈ s` and each point over `c₀`, are the edges of a graph whose vertices are the points
over `c₀` and over the tips (`StarSetup.starGraph`). Its support is exactly `F⁻¹ L` for the star
`L = ⋃ c ∈ s, [c₀, c]` (`StarSetup.support_starGraph`).

The edges are smooth as soon as lifts of flat rays are smooth (`LiftSmoothness F`, the analytic
input). They are regular on `(0,1)` because `F` is differentiable and the flat ray has nonzero
velocity there (`curveVelocity_ne_zero_of_comp`), injective because the ray is, and their
interiors are disjoint from all other edges because the rays meet only at `c₀` and lifts of a
ray meeting before the tip coincide.

* `EmbeddedSmoothGraph.reflTransGen_of_isPreconnected`: a finite embedded smooth graph with
  injective vertex positions, every vertex on an edge, and preconnected support is connected
  through its edges.
* `StarSetup.starGraphLoops_body`: the conclusion of `GNChain.StarGraphLoops` for any `X`,
  given `StarSetup`, the capture premise and `LiftSmoothness`.
-/

noncomputable section
open Set Function Topology Filter Relation TauCeti
open scoped Manifold ContDiff unitInterval

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section Graph

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace EM X]

namespace EmbeddedSmoothGraph

variable (G : EmbeddedSmoothGraph X)

theorem isClosed_range_arc (e : G.Ed) : IsClosed (range (G.arc e)) :=
  (isCompact_range (G.arc e).continuous).isClosed

omit [T2Space X] in
/-- Two edges through a common point: if the source of one is reached from `r`, so is the
source of the other. -/
theorem src_reach_of_mem {r : G.V} (hpos : Injective G.pos) {e e' : G.Ed} {u u' : I}
    (h : G.arc e' u' = G.arc e u)
    (hr : ReflTransGen (G.KeptAdj univ) r (G.src e)) :
    ReflTransGen (G.KeptAdj univ) r (G.src e') := by
  -- reachability passes along edges
  have hfwd : ∀ f : G.Ed, ReflTransGen (G.KeptAdj univ) r (G.src f) →
      ReflTransGen (G.KeptAdj univ) r (G.tgt f) := fun f hf =>
    hf.tail ⟨f, mem_univ f, Or.inl ⟨rfl, rfl⟩⟩
  have hbwd : ∀ f : G.Ed, ReflTransGen (G.KeptAdj univ) r (G.tgt f) →
      ReflTransGen (G.KeptAdj univ) r (G.src f) := fun f hf =>
    hf.tail ⟨f, mem_univ f, Or.inr ⟨rfl, rfl⟩⟩
  -- the vertex at an endpoint parameter
  have hend : ∀ (f : G.Ed) (w : I), w = 0 ∨ w = 1 →
      ∃ v, G.arc f w = G.pos v ∧ (ReflTransGen (G.KeptAdj univ) r v ↔
        ReflTransGen (G.KeptAdj univ) r (G.src f)) := by
    intro f w hw
    rcases hw with rfl | rfl
    · exact ⟨G.src f, (G.arc f).source, Iff.rfl⟩
    · exact ⟨G.tgt f, (G.arc f).target, ⟨hbwd f, hfwd f⟩⟩
  rcases I_cases u with hu | hu | hu
  · rcases I_cases u' with hu' | hu' | hu'
    · obtain ⟨v, hv, hvr⟩ := hend e u (Or.inl hu)
      obtain ⟨v', hv', hvr'⟩ := hend e' u' (Or.inl hu')
      have : v' = v := hpos (hv'.symm.trans (h.trans hv))
      exact hvr'.mp (this ▸ hvr.mpr hr)
    · obtain ⟨v, hv, hvr⟩ := hend e u (Or.inl hu)
      obtain ⟨v', hv', hvr'⟩ := hend e' u' (Or.inr hu')
      have : v' = v := hpos (hv'.symm.trans (h.trans hv))
      exact hvr'.mp (this ▸ hvr.mpr hr)
    · obtain ⟨he, -⟩ := G.eq_of_arc_eq_interior hu' h.symm
      exact he ▸ hr
  · rcases I_cases u' with hu' | hu' | hu'
    · obtain ⟨v, hv, hvr⟩ := hend e u (Or.inr hu)
      obtain ⟨v', hv', hvr'⟩ := hend e' u' (Or.inl hu')
      have : v' = v := hpos (hv'.symm.trans (h.trans hv))
      exact hvr'.mp (this ▸ hvr.mpr hr)
    · obtain ⟨v, hv, hvr⟩ := hend e u (Or.inr hu)
      obtain ⟨v', hv', hvr'⟩ := hend e' u' (Or.inr hu')
      have : v' = v := hpos (hv'.symm.trans (h.trans hv))
      exact hvr'.mp (this ▸ hvr.mpr hr)
    · obtain ⟨he, -⟩ := G.eq_of_arc_eq_interior hu' h.symm
      exact he ▸ hr
  · obtain ⟨he, -⟩ := G.eq_of_arc_eq_interior hu h
    exact he ▸ hr

/-- **Connectivity of a graph from connectivity of its support.** -/
theorem reflTransGen_of_isPreconnected [Finite G.Ed] (hpos : Injective G.pos)
    (hv : ∀ v, ∃ e, G.src e = v ∨ G.tgt e = v)
    (hS : IsPreconnected (⋃ e, range (G.arc e))) (r v : G.V) :
    ReflTransGen (G.KeptAdj univ) r v := by
  classical
  set R : Set G.V := {w | ReflTransGen (G.KeptAdj univ) r w}
  set A : Set X := ⋃ e ∈ {e | G.src e ∈ R}, range (G.arc e)
  set B : Set X := ⋃ e ∈ {e | G.src e ∉ R}, range (G.arc e)
  have hA : IsClosed A := (toFinite _).isClosed_biUnion fun e _ => G.isClosed_range_arc e
  have hB : IsClosed B := (toFinite _).isClosed_biUnion fun e _ => G.isClosed_range_arc e
  -- every vertex lies on an edge whose source is reached iff the vertex is
  have hvert : ∀ w, ∃ e, G.pos w ∈ range (G.arc e) ∧ (w ∈ R ↔ G.src e ∈ R) := by
    intro w
    obtain ⟨e, he⟩ := hv w
    rcases he with rfl | rfl
    · exact ⟨e, ⟨0, (G.arc e).source⟩, Iff.rfl⟩
    · refine ⟨e, ⟨1, (G.arc e).target⟩, fun h => ?_, fun h => ?_⟩
      · exact (show ReflTransGen _ r (G.tgt e) from h).tail
          ⟨e, mem_univ e, Or.inr ⟨rfl, rfl⟩⟩
      · exact (show ReflTransGen _ r (G.src e) from h).tail
          ⟨e, mem_univ e, Or.inl ⟨rfl, rfl⟩⟩
  have hdisj : ∀ z ∈ A, z ∉ B := by
    intro z hzA hzB
    obtain ⟨e, he, u, hu⟩ := mem_iUnion₂.mp hzA
    obtain ⟨e', he', u', hu'⟩ := mem_iUnion₂.mp hzB
    exact he' (G.src_reach_of_mem hpos (hu'.trans hu.symm) he)
  have hcov : (⋃ e, range (G.arc e)) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨e, he⟩ := mem_iUnion.mp hz
    by_cases hr : G.src e ∈ R
    · exact Or.inl (mem_iUnion₂.mpr ⟨e, hr, he⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨e, hr, he⟩)
  obtain ⟨er, hrer, hrR⟩ := hvert r
  have hrA : G.pos r ∈ A := mem_iUnion₂.mpr ⟨er, hrR.mp ReflTransGen.refl, hrer⟩
  have hBempty : ∀ z ∈ ⋃ e, range (G.arc e), z ∉ B := by
    intro z hz hzB
    obtain ⟨y, -, hyA, hyB⟩ := isPreconnected_closed_iff.mp hS A B hA hB hcov
      ⟨G.pos r, mem_iUnion.mpr ⟨er, hrer⟩, hrA⟩ ⟨z, hz, hzB⟩
    exact hdisj y hyA hyB
  obtain ⟨ev, hvev, hvR⟩ := hvert v
  have hvS : G.pos v ∈ ⋃ e, range (G.arc e) := mem_iUnion.mpr ⟨ev, hvev⟩
  rcases hcov hvS with hvA | hvB
  · obtain ⟨e', he', u', hu'⟩ := mem_iUnion₂.mp hvA
    obtain ⟨u, hu⟩ := hvev
    exact hvR.mpr (G.src_reach_of_mem hpos (hu.trans hu'.symm) he')
  · exact absurd hvB (hBempty _ hvS)

end EmbeddedSmoothGraph

omit [T2Space X] in
/-- A curve whose image under a differentiable `F` has nonzero velocity is regular. -/
theorem curveVelocity_ne_zero_of_comp {γ : ℝ → X} {F : X → ℂ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I₂ γ t) (hF : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) F (γ t)) {v : ℂ}
    (hv : v ≠ 0) (hd : HasDerivAt (F ∘ γ) v t) :
    Manifold.curveVelocity I₂ γ t ≠ 0 := by
  intro h0
  have h1 := TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ
  have h2 := hF.hasMFDerivAt.comp t h1
  have h3 := hasMFDerivAt_iff_hasFDerivAt.mp h2
  have h3' : HasFDerivAt (F ∘ γ) ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv I₂ 𝓘(ℝ, ℂ) F (γ t) (Manifold.curveVelocity I₂ γ t) : ℂ)) t := by
    refine h3.congr_fderiv ?_
    ext1
    exact (mfderiv I₂ 𝓘(ℝ, ℂ) F (γ t)).map_smul ((1 : ℝ →L[ℝ] ℝ) 1)
      (Manifold.curveVelocity I₂ γ t)
  have h5 := congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) (hd.hasFDerivAt.unique h3')
  have h6 : (1 : ℝ) • v = (1 : ℝ) •
      (mfderiv I₂ 𝓘(ℝ, ℂ) F (γ t) (Manifold.curveVelocity I₂ γ t) : ℂ) := h5
  rw [h0, map_zero, smul_zero, one_smul] at h6
  exact hv h6

end Graph

/-- **The analytic input: smoothness of lifts of flat rays.** A continuous lift `ℓ : ℝ → X` of a
flat ray `starSeg c₀ c` (with `c ≠ c₀`) along which `F` is locally injective before the tip is
smooth (including at the tip, where `F` may branch). -/
def LiftSmoothness {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] (F : X → ℂ) : Prop :=
  ∀ (c₀ c : ℂ), c ≠ c₀ → ∀ ℓ : ℝ → X, Continuous ℓ → (∀ t, F (ℓ t) = starSeg c₀ c t) →
    (∀ t < 1, ∃ U ∈ 𝓝 (ℓ t), InjOn F U) → ContMDiff 𝓘(ℝ) I₂ ∞ ℓ

namespace StarSetup

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace EM X]
  {F : X → ℂ} {s : Finset ℂ} {c₀ : ℂ} (h : StarSetup F s c₀)

/-- Vertices of the lifted star: points over the centre and over the tips. -/
def StarV (F : X → ℂ) (s : Finset ℂ) (c₀ : ℂ) : Type := {q : X // F q = c₀ ∨ F q ∈ s}

/-- Edges of the lifted star: a tip and a point over the centre. -/
def StarE (F : X → ℂ) (s : Finset ℂ) (c₀ : ℂ) : Type := Σ _ : {c // c ∈ s}, {x : X // F x = c₀}

include h

omit [T2Space X] [ChartedSpace EM X] in
theorem tip_ne_center {c : ℂ} (hc : c ∈ s) : c ≠ c₀ := fun he => h.center (he ▸ hc)

theorem liftCurve_smooth (hsm : LiftSmoothness F) {c : ℂ} (hc : c ∈ s) (x : X) (hx : F x = c₀) :
    ContMDiff 𝓘(ℝ) I₂ ∞ (h.liftCurve hc x hx) :=
  hsm c₀ c (h.tip_ne_center hc) _ (h.continuous_liftCurve hc x hx) (h.F_liftCurve hc x hx)
    fun t ht => h.locInj _ (by rw [h.F_liftCurve]; exact starSeg_notMem s c₀ h.center h.rays hc ht)

/-- **The lifted star as an embedded smooth graph.** -/
def starGraph (hsm : LiftSmoothness F) (hFd : ∀ q, MDifferentiableAt I₂ 𝓘(ℝ, ℂ) F q) :
    EmbeddedSmoothGraph X :=
  EmbeddedSmoothGraph.ofInjective (V := StarV F s c₀) (Ed := StarE F s c₀) Subtype.val
    (fun e => ⟨e.2.1, Or.inl e.2.2⟩)
    (fun e => ⟨h.liftEnd e.1.2 e.2.1 e.2.2, Or.inr (by rw [h.F_liftEnd]; exact e.1.2)⟩)
    (fun e => h.liftPath e.1.2 e.2.1 e.2.2)
    (fun e => by
      rw [liftPath_extend]
      exact h.liftCurve_smooth hsm e.1.2 e.2.1 e.2.2)
    (fun e t ht => by
      rw [liftPath_extend]
      obtain ⟨v, hv, hd⟩ := hasDerivAt_starSeg_ne c₀ e.1.1 (h.tip_ne_center e.1.2) ht
      refine curveVelocity_ne_zero_of_comp
        ((h.liftCurve_smooth hsm e.1.2 e.2.1 e.2.2).mdifferentiableAt (by simp)) (hFd _) hv ?_
      have : F ∘ h.liftCurve e.1.2 e.2.1 e.2.2 = starSeg c₀ e.1.1 :=
        funext (h.F_liftCurve e.1.2 e.2.1 e.2.2)
      rw [this]
      exact hd)
    (fun e => by
      rw [liftPath_extend]
      intro t ht u hu htu
      have := congrArg F htu
      rw [h.F_liftCurve, h.F_liftCurve] at this
      exact starSeg_injOn c₀ _ (h.tip_ne_center e.1.2) ht hu this)
    (fun e e' hne t ht u hu htu => by
      rw [liftPath_extend, liftPath_extend] at htu
      have hF := congrArg F htu
      rw [h.F_liftCurve, h.F_liftCurve] at hF
      obtain ⟨hcc, rfl⟩ := starSeg_eq_interior s c₀ h.center h.rays e.1.2 e'.1.2 ht hu hF
      obtain ⟨⟨c, hc⟩, ⟨x, hx⟩⟩ := e
      obtain ⟨⟨c', hc'⟩, ⟨x', hx'⟩⟩ := e'
      simp only at hcc
      subst hcc
      have := h.eq_of_liftCurve_eq hc hx' hx ht.2 htu
      subst this
      exact hne rfl)

variable (hsm : LiftSmoothness F) (hFd : ∀ q, MDifferentiableAt I₂ 𝓘(ℝ, ℂ) F q)

theorem starGraph_arc_extend (e : (h.starGraph hsm hFd).Ed) :
    ((h.starGraph hsm hFd).arc e).extend = h.liftCurve e.1.2 e.2.1 e.2.2 :=
  h.liftPath_extend _ _ _

theorem starGraph_arc_apply (e : (h.starGraph hsm hFd).Ed) (u : I) :
    (h.starGraph hsm hFd).arc e u = h.liftCurve e.1.2 e.2.1 e.2.2 u := rfl

theorem finite_V : Finite (h.starGraph hsm hFd).V := by
  have : (F ⁻¹' insert c₀ (s : Set ℂ)).Finite :=
    ((s.finite_toSet.insert c₀)).preimage' fun w _ => h.finite w
  exact this.to_subtype

theorem finite_Ed : Finite (h.starGraph hsm hFd).Ed := by
  have : Finite {x : X // F x = c₀} := (h.finite c₀).to_subtype
  change Finite (Σ _ : {c // c ∈ s}, {x : X // F x = c₀})
  infer_instance

/-- **The support of the lifted star is the preimage of the star.** -/
theorem support_starGraph :
    (⋃ e, range ((h.starGraph hsm hFd).arc e)) = F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c := by
  ext q
  constructor
  · intro hq
    obtain ⟨e, u, rfl⟩ := mem_iUnion.mp hq
    rw [starGraph_arc_apply, mem_preimage, h.F_liftCurve]
    exact mem_iUnion₂.mpr ⟨e.1.1, e.1.2, starSeg_mem_segment _ _ _⟩
  · intro hq
    obtain ⟨c, hc, hqc⟩ := mem_iUnion₂.mp hq
    obtain ⟨t, ht, htq⟩ := exists_starSeg_eq c₀ c hqc
    rcases lt_or_eq_of_le ht.2 with ht1 | rfl
    · obtain ⟨x, hx, hxq⟩ := h.exists_liftCurve_eq hc ht1 htq.symm
      let e : (h.starGraph hsm hFd).Ed := (⟨⟨c, hc⟩, ⟨x, hx⟩⟩ : StarE F s c₀)
      exact mem_iUnion.mpr ⟨e, ⟨t, ht⟩, hxq⟩
    · rw [starSeg_one] at htq
      obtain ⟨x, hx, hxq⟩ := h.exists_liftEnd_eq hc htq.symm
      let e : (h.starGraph hsm hFd).Ed := (⟨⟨c, hc⟩, ⟨x, hx⟩⟩ : StarE F s c₀)
      refine mem_iUnion.mpr ⟨e, 1, ?_⟩
      rw [starGraph_arc_apply]
      simp only [Set.Icc.coe_one]
      rw [h.liftCurve_of_one_le hc x hx le_rfl, hxq]

/-- **The conclusion of `GNChain.StarGraphLoops`, for any `X`.** -/
theorem starGraphLoops_body (hsm : LiftSmoothness F)
    (hFd : ∀ q, MDifferentiableAt I₂ 𝓘(ℝ, ℂ) F q) (hne : s.Nonempty) (hc₀ : ∃ x, F x = c₀)
    (hcap : StarLoopsCapture F) :
    ∃ (G : EmbeddedSmoothGraph X) (_ : Finite G.V) (_ : Finite G.Ed), Injective G.pos ∧
      (∀ e, range (G.arc e) ⊆ F ⁻¹' ⋃ c ∈ s, segment ℝ c₀ c) ∧
      ∃ r : G.V, (∀ v, ReflTransGen (G.KeptAdj univ) r v) ∧
        (∀ e, ∀ t ∈ Ioo (0 : ℝ) 1, (G.arc e).extend t ≠ G.pos r) ∧
        G.pos r ∈ (⋃ e, range (G.arc e)) ∧
        ∀ γ : Path (G.pos r) (G.pos r), ∃ γ' : Path (G.pos r) (G.pos r),
          range γ' ⊆ (⋃ e, range (G.arc e)) ∧ γ.Homotopic γ' := by
  obtain ⟨hpc, hmove⟩ := hcap s c₀ hne h.center h.locInj h.rays
  set G := h.starGraph hsm hFd
  have hsupp := h.support_starGraph hsm hFd
  obtain ⟨c₁, hc₁⟩ := hne
  obtain ⟨x₀, hx₀⟩ := hc₀
  have hpos : Injective G.pos := Subtype.val_injective
  refine ⟨G, h.finite_V hsm hFd, h.finite_Ed hsm hFd, hpos, ?_, ⟨x₀, Or.inl hx₀⟩, ?_, ?_, ?_, ?_⟩
  · intro e
    rw [← hsupp]
    exact subset_iUnion (fun e => range (G.arc e)) e
  · have : Finite G.Ed := h.finite_Ed hsm hFd
    refine G.reflTransGen_of_isPreconnected hpos ?_ ?_ _
    · intro v
      rcases v.2 with hv | hv
      · exact ⟨(⟨⟨c₁, hc₁⟩, ⟨v.1, hv⟩⟩ : StarE F s c₀), Or.inl rfl⟩
      · obtain ⟨x, hx, hxv⟩ := h.exists_liftEnd_eq hv rfl
        exact ⟨(⟨⟨F v.1, hv⟩, ⟨x, hx⟩⟩ : StarE F s c₀), Or.inr (Subtype.ext hxv)⟩
    · rw [hsupp]
      exact hpc.isConnected.isPreconnected
  · intro e t ht
    rw [h.starGraph_arc_extend hsm hFd]
    intro heq
    have := congrArg F heq
    rw [h.F_liftCurve] at this
    exact starSeg_ne_center c₀ _ (h.tip_ne_center e.1.2) ht.1 (this.trans hx₀)
  · rw [hsupp]
    exact mem_iUnion₂.mpr ⟨c₁, hc₁, by
      change F x₀ ∈ segment ℝ c₀ c₁
      rw [hx₀]
      exact left_mem_segment ℝ c₀ c₁⟩
  · intro γ
    rw [hsupp]
    refine hmove x₀ (mem_iUnion₂.mpr ⟨c₁, hc₁, ?_⟩) γ
    rw [hx₀]
    exact left_mem_segment ℝ c₀ c₁

end StarSetup

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.src_reach_of_mem
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.reflTransGen_of_isPreconnected
#print axioms PLaplaceGenus.GNIntegrate.curveVelocity_ne_zero_of_comp
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.starGraph
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.support_starGraph
#print axioms PLaplaceGenus.GNIntegrate.StarSetup.starGraphLoops_body
