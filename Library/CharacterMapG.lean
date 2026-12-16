import CharacterMap

/-!
# The boundary-fixing map `G` from an algebra homomorphism of germ algebras

Lemma "From traces to the boundary-fixing map", second paragraph, in abstract form. Let
`F₁ : HolChartFamily Y₁ ι₁` and `M₁ ⊆ Y₁` satisfy the hypotheses of
`germAlgebra_character_eq_eval` (bundled as `GermSetting F₁ K₁ Ω₁ M₁`), and let
`τ : F₁.germAlgebra M₁ →ₐ[ℂ] (Z → ℂ)` be a unital algebra homomorphism into the functions on an
arbitrary type `Z` (in the application `Z = M₂` and `τ` is the transfer).

* `charMapG_existsUnique` : there is a unique `G : Z → M₁` with `τ u y = u (G y)` for all `u`, `y`.
* `charMapG_continuous` : if every `τ u` is continuous, `G` is continuous.
* `charMapG_eq_of_trace` : if `τ u b = u p` for all `u`, then `G b = p`; in particular
  `charMapG_fixes_boundary` : if `τ` preserves traces along `ι : Z → M₁` on `B`, then `G = ι`
  on `B`.
-/

open Set Filter Function TauCeti Complex
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}

/-- The standing hypotheses of `germAlgebra_character_eq_eval` and
`isClosedEmbedding_germEval`, bundled. -/
structure GermSetting (F : HolChartFamily Y ι) (K Ω M : Set Y) : Prop where
  hK : IsCompact K
  hKc : (Kᶜ).Nonempty
  hF : F.covers K
  hΩ : IsOpen Ω
  hΩK : Ω ⊆ interior K
  hΩc : IsPreconnected Ω
  hMc : IsCompact M
  hMconn : IsPreconnected M
  hMΩ : M ⊆ Ω
  hM : (Ω \ M).Nonempty

variable {F : HolChartFamily Y ι} {K Ω M : Set Y}

theorem GermSetting.exists_source (S : GermSetting F K Ω M) {y : Y} (hy : y ∈ M) :
    ∃ j, y ∈ (F.chart j).source :=
  F.exists_source_of_mem S.hF (interior_subset (S.hΩK (S.hMΩ hy)))

variable [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] [ConnectedSpace Y]
  [Fintype ι]

/-- Evaluation at a point of `M` determines the point. -/
theorem GermSetting.eq_of_forall_germ (S : GermSetting F K Ω M) {p q : M}
    (h : ∀ u : F.germAlgebra M, (u : M → ℂ) p = (u : M → ℂ) q) : p = q :=
  (isClosedEmbedding_germEval S.hK S.hKc S.hF S.hΩ S.hΩK S.hΩc S.hMc S.hMΩ S.hM).injective
    (funext h)

variable {Z : Type*}

/-- **Existence and uniqueness of `G`.** For a unital algebra homomorphism
`τ : germAlgebra F M → (Z → ℂ)`, each `u ↦ τ u y` is a character, hence evaluation at a unique
point `G y ∈ M`. -/
theorem charMapG_existsUnique (S : GermSetting F K Ω M)
    (τ : F.germAlgebra M →ₐ[ℂ] (Z → ℂ)) :
    ∃! G : Z → M, ∀ (y : Z) (u : F.germAlgebra M), τ u y = (u : M → ℂ) (G y) := by
  have h : ∀ y : Z, ∃! p : M, ∀ u : F.germAlgebra M, τ u y = (u : M → ℂ) p := fun y =>
    germAlgebra_character_eq_eval S.hK S.hKc S.hF S.hΩ S.hΩK S.hΩc S.hMc S.hMconn S.hMΩ S.hM
      ((Pi.evalAlgHom ℂ (fun _ : Z => ℂ) y).comp τ)
  choose G hG hGu using h
  exact ⟨G, hG, fun G' hG' => funext fun y => hGu y (G' y) (hG' y)⟩

/-- **`G` is determined pointwise by the traces it reproduces.** -/
theorem charMapG_eq_of_trace (S : GermSetting F K Ω M) {τ : F.germAlgebra M →ₐ[ℂ] (Z → ℂ)}
    {G : Z → M} (hG : ∀ (y : Z) (u : F.germAlgebra M), τ u y = (u : M → ℂ) (G y)) {b : Z}
    {p : M} (hb : ∀ u : F.germAlgebra M, τ u b = (u : M → ℂ) p) : G b = p :=
  S.eq_of_forall_germ fun u => (hG b u).symm.trans (hb u)

/-- **`G` fixes the boundary.** If `τ` preserves traces along `ι : Z → M` on `B ⊆ Z`, then
`G = ι` on `B`. -/
theorem charMapG_fixes_boundary (S : GermSetting F K Ω M)
    {τ : F.germAlgebra M →ₐ[ℂ] (Z → ℂ)} {G : Z → M}
    (hG : ∀ (y : Z) (u : F.germAlgebra M), τ u y = (u : M → ℂ) (G y)) {B : Set Z} {ι' : Z → M}
    (hB : ∀ b ∈ B, ∀ u : F.germAlgebra M, τ u b = (u : M → ℂ) (ι' b)) :
    ∀ b ∈ B, G b = ι' b := fun b hb => charMapG_eq_of_trace S hG (hB b hb)

/-- **`G` is continuous** when every transferred function is continuous: `germEval ∘ G` is the
continuous map `y ↦ (u ↦ τ u y)` into the product, and `germEval` is an embedding. -/
theorem charMapG_continuous [TopologicalSpace Z] (S : GermSetting F K Ω M)
    {τ : F.germAlgebra M →ₐ[ℂ] (Z → ℂ)} (hτ : ∀ u, Continuous (τ u)) {G : Z → M}
    (hG : ∀ (y : Z) (u : F.germAlgebra M), τ u y = (u : M → ℂ) (G y)) : Continuous G := by
  have hE :=
    isClosedEmbedding_germEval S.hK S.hKc S.hF S.hΩ S.hΩK S.hΩc S.hMc S.hMΩ S.hM
  rw [hE.isInducing.continuous_iff]
  have he : F.germEval M ∘ G = fun y u => τ u y := by
    funext y u
    exact (hG y u).symm
  rw [he]
  exact continuous_pi fun u => hτ u

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.charMapG_existsUnique
#print axioms PLaplaceGenus.HolChartFamily.charMapG_eq_of_trace
#print axioms PLaplaceGenus.HolChartFamily.charMapG_fixes_boundary
#print axioms PLaplaceGenus.HolChartFamily.charMapG_continuous
