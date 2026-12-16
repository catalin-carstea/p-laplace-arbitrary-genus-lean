import GNSpineSegments

/-!
# Spines, VIII: transport by homeomorphisms and diffeomorphisms

The handle-by-handle construction of a spine moves the graph built so far by the ambient
diffeomorphisms of Morse theory (`TauCeti.exists_diffeomorph_sublevel`,
`TauCeti.exists_diffeomorph_sublevel_eq_union_handles`). This file checks that all the spine data
of `GNSpineFaces`–`GNSpineDual` is transported.

* `noHoles_image_homeomorph`, `faceAdj_image_homeomorph`, `reflTransGen_faceAdj_image_homeomorph`:
  no holes and face adjacency are invariant under homeomorphisms.
* `curveVelocity_comp_diffeomorph_ne_zero`: a diffeomorphism keeps regular curves regular.
* `EmbeddedSmoothGraph.map`: the image of an embedded smooth graph under a diffeomorphism, with
  `support_map` and `IsWalkPiece.map`.
-/

noncomputable section
open Set Function Topology TauCeti Relation
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem image_connectedComponentIn_compl (h : X ≃ₜ Y) {K : Set X} {x : X} (hx : x ∉ K) :
    h '' connectedComponentIn Kᶜ x = connectedComponentIn (h '' K)ᶜ (h x) := by
  rw [h.image_connectedComponentIn hx, h.image_compl]

/-- **No holes is a topological invariant.** -/
theorem noHoles_image_homeomorph (h : X ≃ₜ Y) {K : Set X} (hK : NoHoles K) :
    NoHoles (h '' K) := by
  intro y hy hc
  have hx : h.symm y ∉ K := fun hm => hy ⟨_, hm, h.apply_symm_apply y⟩
  apply hK _ hx
  have h1 := image_connectedComponentIn_compl h hx
  rw [h.apply_symm_apply] at h1
  rw [← h.isCompact_image, h.image_closure, h1]
  exact hc

/-- Face adjacency is a topological invariant. -/
theorem faceAdj_image_homeomorph (h : X ≃ₜ Y) {K K' : Set X} {x y : X} (hxy : FaceAdj K K' x y) :
    FaceAdj (h '' K) (h '' K') (h x) (h y) := by
  obtain ⟨p, hp, hpx, hpy⟩ := id hxy
  refine ⟨h p, fun hm => hp ?_, ?_, ?_⟩
  · obtain ⟨q, hq, hqp⟩ := hm
    rwa [h.injective hqp] at hq
  · rw [← image_connectedComponentIn_compl h hxy.not_mem_left, ← h.image_closure]
    exact mem_image_of_mem h hpx
  · rw [← image_connectedComponentIn_compl h hxy.not_mem_right, ← h.image_closure]
    exact mem_image_of_mem h hpy

theorem reflTransGen_faceAdj_image_homeomorph (h : X ≃ₜ Y) {K K' : Set X} {x y : X}
    (hxy : ReflTransGen (FaceAdj K K') x y) :
    ReflTransGen (FaceAdj (h '' K) (h '' K')) (h x) (h y) := by
  induction hxy with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (faceAdj_image_homeomorph h hbc)

end Homeomorph

section Diffeomorph

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  [TopologicalSpace Y] [ChartedSpace EM Y] [IsManifold I₂ ∞ Y]

omit [IsManifold I₂ ∞ X] [IsManifold I₂ ∞ Y] in
/-- **Diffeomorphisms keep curves regular.** -/
theorem curveVelocity_comp_diffeomorph_ne_zero (Ψ : X ≃ₘ^∞⟮I₂, I₂⟯ Y) {γ : ℝ → X} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) I₂ γ t) (hv : Manifold.curveVelocity I₂ γ t ≠ 0) :
    Manifold.curveVelocity I₂ (Ψ ∘ γ) t ≠ 0 := by
  intro h0
  have hΨ : MDifferentiableAt I₂ I₂ Ψ (γ t) := (Ψ.mdifferentiable (by simp)) (γ t)
  have hΨs : MDifferentiableAt I₂ I₂ Ψ.symm (Ψ (γ t)) := (Ψ.symm.mdifferentiable (by simp)) _
  have hcomp := hΨ.comp t hγ
  have h1 := (hΨ.hasMFDerivAt).comp t (Manifold.hasMFDerivAt_curveVelocity hγ)
  have h2 := Manifold.hasMFDerivAt_curveVelocity hcomp
  have h3 := congrArg (fun L => L 1) (h1.mfderiv.symm.trans h2.mfderiv)
  rw [h0] at h3
  -- `mfderiv Ψ` is injective, by the chain rule for `Ψ.symm ∘ Ψ = id`
  have hid : mfderiv I₂ I₂ (Ψ.symm ∘ Ψ) (γ t) = ContinuousLinearMap.id ℝ _ := by
    have : (Ψ.symm ∘ Ψ : X → X) = id := funext Ψ.symm_apply_apply
    rw [this, mfderiv_id]
  have hchain : mfderiv I₂ I₂ (Ψ.symm ∘ Ψ) (γ t) =
      (mfderiv I₂ I₂ Ψ.symm (Ψ (γ t))).comp (mfderiv I₂ I₂ Ψ (γ t)) :=
    mfderiv_comp (γ t) hΨs hΨ
  apply hv
  have h4 := congrArg (fun L => L (Manifold.curveVelocity I₂ γ t)) (hchain.symm.trans hid)
  simp only [ContinuousLinearMap.comp_apply] at h4
  have h4' : Manifold.curveVelocity I₂ γ t = mfderiv I₂ I₂ Ψ.symm (Ψ (γ t))
      (mfderiv I₂ I₂ Ψ (γ t) (Manifold.curveVelocity I₂ γ t)) := h4.symm
  rw [h4']
  have h5 : mfderiv I₂ I₂ Ψ (γ t) (Manifold.curveVelocity I₂ γ t) = 0 := by
    have h6 : mfderiv I₂ I₂ Ψ (γ t) ((1 : ℝ) • Manifold.curveVelocity I₂ γ t) =
        (1 : ℝ) • (0 : TangentSpace I₂ (Ψ (γ t))) := h3
    rwa [one_smul, one_smul] at h6
  rw [h5, map_zero]
  rfl

namespace EmbeddedSmoothGraph

variable (G : EmbeddedSmoothGraph X) (Ψ : X ≃ₘ^∞⟮I₂, I₂⟯ Y)

omit [IsManifold I₂ ∞ X] [IsManifold I₂ ∞ Y] in
theorem extend_map {a b : X} (q : Path a b) (t : ℝ) :
    (q.map Ψ.continuous).extend t = Ψ (q.extend t) := rfl

/-- **The image of an embedded smooth graph under a diffeomorphism.** -/
def map : EmbeddedSmoothGraph Y where
  V := G.V
  Ed := G.Ed
  pos := Ψ ∘ G.pos
  src := G.src
  tgt := G.tgt
  arc e := (G.arc e).map Ψ.continuous
  smooth e := by
    have : ((G.arc e).map Ψ.continuous).extend = Ψ ∘ (G.arc e).extend :=
      funext (extend_map Ψ (G.arc e))
    rw [this]
    exact Ψ.contMDiff.comp (G.smooth e)
  regular e t ht := by
    have : ((G.arc e).map Ψ.continuous).extend = Ψ ∘ (G.arc e).extend :=
      funext (extend_map Ψ (G.arc e))
    rw [this]
    exact curveVelocity_comp_diffeomorph_ne_zero Ψ
      ((G.smooth e t).mdifferentiableAt (by simp)) (G.regular e t ht)
  embedded e s hs e' t ht h := by
    rw [extend_map, extend_map] at h
    exact G.embedded e s hs e' t ht (Ψ.injective h)

omit [IsManifold I₂ ∞ X] [IsManifold I₂ ∞ Y] in
theorem support_map : (G.map Ψ).support = Ψ '' G.support := by
  simp only [support, image_iUnion]
  refine iUnion_congr fun e => ?_
  change range ((G.arc e).map Ψ.continuous) = _
  rw [Path.map_coe, range_comp]

omit [IsManifold I₂ ∞ X] [IsManifold I₂ ∞ Y] in
/-- Walk pieces are transported. -/
theorem IsWalkPiece.map {x y : X} {q : Path x y} {e : G.Ed} {r : Bool}
    (h : G.IsWalkPiece q e r) : (G.map Ψ).IsWalkPiece (q.map Ψ.continuous) e r := by
  intro t
  change Ψ (q.extend t) = Ψ ((G.arc e).extend (edgeParam r t))
  rw [h t]

end EmbeddedSmoothGraph

end Diffeomorph

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.image_connectedComponentIn_compl
#print axioms PLaplaceGenus.GNIntegrate.noHoles_image_homeomorph
#print axioms PLaplaceGenus.GNIntegrate.faceAdj_image_homeomorph
#print axioms PLaplaceGenus.GNIntegrate.reflTransGen_faceAdj_image_homeomorph
#print axioms PLaplaceGenus.GNIntegrate.curveVelocity_comp_diffeomorph_ne_zero
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.map
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.support_map
#print axioms PLaplaceGenus.GNIntegrate.EmbeddedSmoothGraph.IsWalkPiece.map
