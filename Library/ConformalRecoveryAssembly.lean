import ConformalRecoveryAssemblyTransfer

/-!
# B5a from three named premises: the conditional caller for `ConformalRecoveryPremiseDN`

`conformalRecoveryPremiseDN_of_transfer` proves `ConformalRecoveryPremiseDN hc horient` (§4 of
`inverse-uniqueness.tex`, Lemmas 9 and 10) from three premises that isolate what is not yet
formalized.

* **(R) `EnlargedRealizationPremise`.** Each smooth density `C` has an enlarged-surface
  realization (`EnlargedConformalRealization`): `M` with the conformal structure `N` of `C` sits
  as a compact domain in an open Riemann surface `Y` with a finite chart family satisfying the
  standing hypotheses of Lemma 10. This is the paper's `M ⊂ X_j` (§1, enlarged surface; B5 plan
  Phase 1, steps 1.2–1.4, and the granted isothermal coordinates at boundary points, statement
  note fact 2). Formalized pieces: `ConformalInterior` (Riemann-surface structure on `M°` and
  `ConformalInterior.mdifferentiableAt_iff_surfaceChart`, which is the shape of `holAt_iff`),
  `SurfaceInwardCollar*` (push-in map).
* **(T) `HolomorphicTransferPremise`.** The conclusion of Lemma 9 (transfer of a holomorphic
  trace): under equal weak DN maps, every germ holomorphic near `M` for structure `1` has a
  continuous function on `M`, holomorphic inside for structure `2`, with the same boundary trace.
  To be discharged by `holomorphicTrace_mdifferentiable_of_strip` (`HolomorphicTraceBridge`) with
  the energy identity (`HolomorphicTraceEnergy*`), the sign test (`HolomorphicTraceSign*`), the
  measured restrictions (`HolomorphicTraceBridgeMeasured`), Lemma 6
  (`exponentialSolutions_smooth`) and Lemma 7 (`WeightedGradientBound*`). Uniqueness of the
  transfer is *not* assumed: it is proved (`EnlargedConformalRealization.eq_of_boundary_eq`,
  maximum principle).
* **(S) `ConformalMapSmoothnessPremise`.** A homeomorphism of `M` fixing `∂M`, mapping interior
  to interior and holomorphic from `N₁` to `N₂` inside is a smooth diffeomorphism. In the paper
  this is the "local inversion" sentence of Lemma 10 (transferred coordinate functions are smooth
  up to the boundary by Lemma 9, so `G` is); classically it is boundary regularity of conformal
  maps (Painlevé–Kellogg). The granted fact 3 of the statement note ("a `C¹` map with
  `Φ^*N₂ = N₁` is smooth up to the boundary") covers it once `Φ` is known to be `C¹` up to the
  boundary.

Derived here from the formalized lemmas: the algebra homomorphism `τ` from uniqueness of
transfers (`transferHom`), `G` and `J` (`charMapG_existsUnique`), their inverse relation
(`charMapG_inverse`, copied as `asmG_inverse`) with its hypotheses (H1)–(H3), `hacc`, `huniq`,
boundary fixing (`charMapG_eq_of_trace`), interior to interior (`asmG_mem_interior`), holomorphy
of `Φ = J` (`asmG_differentiableAt`), and holomorphy ⇒ conformal pullback `Φ^*N₂ = N₁`
(`conformalPullbackEq_of_holomorphicGermPullback`).

All three premises carry the standing hypotheses of `ConformalRecoveryPremiseDN` (compact
connected `M`, inner sources covering `M`, nonempty boundary), so they are only asked in that
setting.
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- Equal weak DN maps is a symmetric relation. -/
theorem sameWeakLinearDN_symm {c : ι → RelativelyCompactSurfaceChart M}
    {hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M}
    {horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det}
    {C₁ C₂ : SurfaceConductivityDensity c} (h : SameWeakLinearDN hc horient C₁ C₂) :
    SameWeakLinearDN hc horient C₂ C₁ := by
  obtain ⟨ρ, hρ, H₁, H₂, Λ, hH₁, hH₂, hΛ₁, hΛ₂⟩ := h
  exact ⟨ρ, hρ, H₂, H₁, Λ, hH₂, hH₁, hΛ₂, hΛ₁⟩

/-- **(R) Enlarged-surface realization.** Every smooth density has an enlarged-surface
realization of its conformal structure. -/
def EnlargedRealizationPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c),
      Nonempty (EnlargedConformalRealization hA
        (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient))

/-- **(T) Transfer of holomorphic traces (conclusion of Lemma 9).** Under equal weak DN maps,
every germ `u` holomorphic near `M` for structure `1` (in any realization) has a continuous
function on `M`, holomorphic inside for structure `2`, whose boundary values are those of `u`. -/
def HolomorphicTransferPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c),
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ (R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
        (u : R₁.F.germAlgebra R₁.img),
        ∃ φ : M → ℂ, Continuous φ ∧
          IsHolInside hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) φ ∧
          ∀ b ∈ (𝓡∂ 2).boundary M, φ b = (u : R₁.img → ℂ) (R₁.homeo b)

/-- **(S) Smoothness of conformal homeomorphisms up to the boundary.** A homeomorphism of `M`
fixing `∂M`, mapping interior points to interior points and holomorphic from `N₁` to `N₂`
inside is a smooth diffeomorphism. -/
def ConformalMapSmoothnessPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
      (Φ Ψ : M → M), Continuous Φ → Continuous Ψ → (∀ x, Ψ (Φ x) = x) → (∀ y, Φ (Ψ y) = y) →
      (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) →
      (∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M) →
      HolomorphicGermPullback hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)
        (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) Φ →
      ∃ Φ' : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, ⇑Φ' = Φ

variable {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **B5a from (R), (T), (S).** -/
theorem conformalRecoveryPremiseDN_of_transfer [CompactSpace M] [ConnectedSpace M]
    (hR : EnlargedRealizationPremise c) (hT : HolomorphicTransferPremise c)
    (hS : ConformalMapSmoothnessPremise c) : ConformalRecoveryPremiseDN hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN
  let hA : OrientedSurfaceCover c := OrientedSurfaceCover.of_innerSource hc horient hcover
  obtain ⟨R₁⟩ := hR hA hcover hbd C₁ h₁
  obtain ⟨R₂⟩ := hR hA hcover hbd C₂ h₂
  have hT₁₂ : TransferExists R₁ (N₂ := C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) :=
    hT hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁
  have hT₂₁ : TransferExists R₂ (N₂ := C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient) :=
    hT hA hcover hbd C₂ C₁ h₂ h₁ (sameWeakLinearDN_symm hDN) R₂
  obtain ⟨Φ, Ψ, hΦc, hΨc, hΨΦ, hΦΨ, hfix, hint, hhol⟩ :=
    exists_holomorphic_homeomorph_of_transfer (R₂ := R₂) hbd hT₁₂ hT₂₁
  obtain ⟨Φ', hΦ'⟩ := hS hA hcover hbd C₁ C₂ h₁ h₂ Φ Ψ hΦc hΨc hΨΦ hΦΨ hfix hint hhol
  subst hΦ'
  exact ⟨Φ', hfix, conformalPullbackEq_of_holomorphicGermPullback hA h₁ h₂ Φ' hint hhol⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.sameWeakLinearDN_symm
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_transfer
