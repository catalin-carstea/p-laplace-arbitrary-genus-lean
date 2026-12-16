import ConformalRecoveryAssembly
import ConformalMapSmoothnessInversion

/-!
# Premise (S) of B5a from boundary-regular holomorphic coordinates and boundary regularity

`ConformalMapSmoothnessPremise` (S) asks that a boundary-fixing holomorphic homeomorphism of `M`
be a smooth diffeomorphism. Following the "local inversion" sentence of Lemma 10 of
`inverse-uniqueness.tex`, this file replaces (S) by two premises that speak about a single
smooth conformal structure and make no reference to any map `Φ`:

* **(S1) `HolomorphicCoordinatePremise`.** At every point `y` of `M` there is a function
  `ℓ : M → ℂ`, smooth up to `∂M`, holomorphic inside, whose chart derivative at `y` is invertible.
  (Lemma 4 of the paper, holomorphic local coordinates from `A_j`, read on `M`.)
* **(S2) `HolomorphicBoundaryRegularityPremise`.** A continuous function on `M`, holomorphic
  inside, whose boundary values are those of a function smooth on `M`, is smooth on `M`.
  (Real and imaginary parts solve the smooth Dirichlet problem: premise (D) plus uniqueness.)

Formalized here:

* `contMDiff_of_holomorphicGermPullback` : under (S1) and (S2), a continuous map fixing `∂M`,
  mapping interior to interior and pulling holomorphic germs back, is smooth. The proof is
  local inversion up to the boundary (`contMDiffAt_of_localCoordinate`, which uses the Seeley
  extension across the flat face and the inverse function theorem).
* `conformalMapSmoothness₂_of_coordinates` : (S1), (S2) give the two-sided form (S₂) of (S),
  in which the inverse `Ψ` also pulls holomorphic germs back.
* `exists_holomorphic_homeomorph_of_transfer₂` : the construction of Lemma 10 from transfers
  (`exists_holomorphic_homeomorph_of_transfer`) also gives holomorphy of the inverse.
* `conformalRecoveryPremiseDN_of_transfer_coordinates` : **B5a from (R), (T), (S1), (S2).**
* `conformalMapSmoothnessPremise_of_pullback` : (S) from (S'), the premise that smooth real
  functions pull back to smooth functions along `Φ` and `Ψ` (`diffeomorphOfCompReal`).
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-! ### The premises -/

/-- **(S1) Holomorphic coordinates smooth up to the boundary.** For every smooth density and
every point `y`, some function smooth on `M` and holomorphic inside has an invertible chart
derivative at `y`. -/
def HolomorphicCoordinatePremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c) (y : M),
      ∃ ℓ : M → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ℓ ∧
        IsHolInside hA (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient) ℓ ∧
        ∃ A : E₂ ≃L[ℝ] ℂ, HasFDerivWithinAt (ℓ ∘ (extChartAt (𝓡∂ 2) y).symm)
          (A : E₂ →L[ℝ] ℂ) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) y y)

/-- **(S2) Boundary regularity of holomorphic functions.** A continuous function on `M`,
holomorphic inside, with the boundary values of a smooth function, is smooth. -/
def HolomorphicBoundaryRegularityPremise (c : ι → RelativelyCompactSurfaceChart M)
    [CompactSpace M] [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c) (φ ψ : M → ℂ), Continuous φ →
      IsHolInside hA (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient) φ →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ ψ → (∀ b ∈ (𝓡∂ 2).boundary M, φ b = ψ b) →
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ

/-- **(S₂) Two-sided form of (S).** As `ConformalMapSmoothnessPremise`, with the inverse `Ψ`
also pulling holomorphic germs back. -/
def ConformalMapSmoothnessPremise₂ (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
      (Φ Ψ : M → M), Continuous Φ → Continuous Ψ → (∀ x, Ψ (Φ x) = x) → (∀ y, Φ (Ψ y) = y) →
      (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) →
      (∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M) →
      HolomorphicGermPullback hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)
        (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) Φ →
      HolomorphicGermPullback hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient)
        (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient) Ψ →
      ∃ Φ' : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, ⇑Φ' = Φ

/-- **(S') Smooth functions pull back smoothly.** As `ConformalMapSmoothnessPremise`, with
conclusion that smooth real functions pull back to smooth functions along `Φ` and `Ψ`. -/
def ConformalMapPullbackPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
      (Φ Ψ : M → M), Continuous Φ → Continuous Ψ → (∀ x, Ψ (Φ x) = x) → (∀ y, Φ (Ψ y) = y) →
      (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) →
      (∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M) →
      HolomorphicGermPullback hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)
        (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) Φ →
      (∀ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (f ∘ Φ)) ∧
      (∀ f : M → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (f ∘ Ψ))

/-- **(S') ⇒ (S).** -/
theorem conformalMapSmoothnessPremise_of_pullback {c : ι → RelativelyCompactSurfaceChart M}
    [CompactSpace M] [ConnectedSpace M] (hS' : ConformalMapPullbackPremise c) :
    ConformalMapSmoothnessPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ Φ Ψ hΦc hΨc hΨΦ hΦΨ hfix hint hhol
  obtain ⟨hΦ, hΨ⟩ := hS' hA hcover hbd C₁ C₂ h₁ h₂ Φ Ψ hΦc hΨc hΨΦ hΦΨ hfix hint hhol
  exact ⟨diffeomorphOfCompReal Φ Ψ hΦc hΨc hΨΦ hΦΨ hΦ hΨ, rfl⟩

/-! ### Smoothness by local inversion -/

/-- **Smoothness of a holomorphic map fixing the boundary.** Under (S1) for `C₂` and (S2) for
`C₁`, a continuous map fixing `∂M`, mapping interior to interior and pulling `N₂`-holomorphic
germs back to `N₁`-holomorphic germs, is smooth up to the boundary. -/
theorem contMDiff_of_holomorphicGermPullback {c : ι → RelativelyCompactSurfaceChart M}
    [CompactSpace M] [ConnectedSpace M]
    (hS1 : HolomorphicCoordinatePremise c) (hS2 : HolomorphicBoundaryRegularityPremise c)
    (hA : OrientedSurfaceCover c) (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (Φ : M → M) (hΦc : Continuous Φ) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (hint : ∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M)
    (hhol : HolomorphicGermPullback hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)
      (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) Φ) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Φ := by
  refine contMDiff_of_localCoordinates (F := ℂ) hΦc fun x => ?_
  obtain ⟨ℓ, hℓ, hℓhol, A, hA'⟩ := hS1 hA hcover hbd C₂ h₂ (Φ x)
  refine ⟨ℓ, hℓ, ⟨A, hA'⟩, ?_⟩
  have hhol' : IsHolInside hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)
      (ℓ ∘ Φ) := fun z hz => hhol z hz (hint z hz) ℓ (hℓhol (Φ z) (hint z hz))
  exact hS2 hA hcover hbd C₁ h₁ (ℓ ∘ Φ) ℓ (hℓ.continuous.comp hΦc) hhol' hℓ
    (fun b hb => by simp [hfix b hb]) x

/-- **(S1) ∧ (S2) ⇒ (S₂).** -/
theorem conformalMapSmoothness₂_of_coordinates {c : ι → RelativelyCompactSurfaceChart M}
    [CompactSpace M] [ConnectedSpace M]
    (hS1 : HolomorphicCoordinatePremise c) (hS2 : HolomorphicBoundaryRegularityPremise c) :
    ConformalMapSmoothnessPremise₂ c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ Φ Ψ hΦc hΨc hΨΦ hΦΨ hfix hint hΦhol hΨhol
  have hΨfix : ∀ x ∈ (𝓡∂ 2).boundary M, Ψ x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    exact hΨΦ x
  have hΨint : ∀ y ∈ (𝓡∂ 2).interior M, Ψ y ∈ (𝓡∂ 2).interior M := by
    intro y hy
    have hu : Ψ y ∈ (𝓡∂ 2).interior M ∪ (𝓡∂ 2).boundary M := by
      rw [ModelWithCorners.interior_union_boundary_eq_univ]; trivial
    rcases hu with h | h
    · exact h
    · have hyb : y ∈ (𝓡∂ 2).boundary M := by
        have := hfix _ h
        rw [hΦΨ] at this
        rw [this]; exact h
      exact absurd hyb (Set.disjoint_left.1 (ModelWithCorners.disjoint_interior_boundary) hy)
  have hΦs := contMDiff_of_holomorphicGermPullback hS1 hS2 hA hcover hbd C₁ C₂ h₁ h₂ Φ hΦc
    hfix hint hΦhol
  have hΨs := contMDiff_of_holomorphicGermPullback hS1 hS2 hA hcover hbd C₂ C₁ h₂ h₁ Ψ hΨc
    hΨfix hΨint hΨhol
  exact ⟨⟨⟨Φ, Ψ, hΨΦ, hΦΨ⟩, hΦs, hΨs⟩, rfl⟩

/-! ### Holomorphy of the inverse in Lemma 10 -/

open HolChartFamily EnlargedConformalRealization

variable {c : ι → RelativelyCompactSurfaceChart M}
  {hA : OrientedSurfaceCover c} {N₁ N₂ : InteriorConformalDensity c}
  {R₁ : EnlargedConformalRealization hA N₁} {R₂ : EnlargedConformalRealization hA N₂}

/-- **Lemma 10 from transfers, two-sided.** As `exists_holomorphic_homeomorph_of_transfer`,
with holomorphy of the inverse and the reading of transfers through `Φ` and `Ψ`: the transfer
of a germ `v` of structure `2` is `v ∘ Φ`, that of a germ `u` of structure `1` is `u ∘ Ψ`. -/
theorem exists_holomorphic_homeomorph_of_transfer₂ (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT₁₂ : TransferExists R₁ (N₂ := N₂)) (hT₂₁ : TransferExists R₂ (N₂ := N₁)) :
    ∃ Φ Ψ : M → M, Continuous Φ ∧ Continuous Ψ ∧ (∀ x, Ψ (Φ x) = x) ∧ (∀ y, Φ (Ψ y) = y) ∧
      (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M) ∧
      HolomorphicGermPullback hA N₁ N₂ Φ ∧ HolomorphicGermPullback hA N₂ N₁ Ψ ∧
      (∀ (v : R₂.F.germAlgebra R₂.img) (x : M), R₂.germOnM v (Φ x) = transferFun hT₂₁ v x) ∧
      (∀ (u : R₁.F.germAlgebra R₁.img) (y : M), R₁.germOnM u (Ψ y) = transferFun hT₁₂ u y) := by
  obtain ⟨b₀, hb₀⟩ := hbd
  set τ := transferHom R₂ ⟨b₀, hb₀⟩ hT₁₂
  set τ' := transferHom R₁ ⟨b₀, hb₀⟩ hT₂₁
  obtain ⟨G, hG, -⟩ := charMapG_existsUnique R₁.setting τ
  obtain ⟨J, hJ, -⟩ := charMapG_existsUnique R₂.setting τ'
  have hτc := continuous_transferHom (R₂ := R₂) ⟨b₀, hb₀⟩ hT₁₂
  have hτ'c := continuous_transferHom (R₂ := R₁) ⟨b₀, hb₀⟩ hT₂₁
  have hGc := charMapG_continuous R₁.setting hτc hG
  have hJc := charMapG_continuous R₂.setting hτ'c hJ
  have hτhol := holOnInterior_transferHom (R₂ := R₂) ⟨b₀, hb₀⟩ hT₁₂
  have hτ'hol := holOnInterior_transferHom (R₂ := R₁) ⟨b₀, hb₀⟩ hT₂₁
  have hGb : ∀ b ∈ (𝓡∂ 2).boundary M, G (R₂.homeo b) = R₁.homeo b := fun b hb =>
    charMapG_eq_of_trace R₁.setting hG fun u => transferHom_boundary ⟨b₀, hb₀⟩ hT₁₂ hb u
  have hJb : ∀ b ∈ (𝓡∂ 2).boundary M, J (R₁.homeo b) = R₂.homeo b := fun b hb =>
    charMapG_eq_of_trace R₂.setting hJ fun u => transferHom_boundary ⟨b₀, hb₀⟩ hT₂₁ hb u
  set g : R₂.Y → R₁.Y := Function.extend Subtype.val (fun y : R₂.img => (G y : R₁.Y))
    (fun _ => R₁.emb b₀) with hgdef
  set j : R₁.Y → R₂.Y := Function.extend Subtype.val (fun x : R₁.img => (J x : R₂.Y))
    (fun _ => R₂.emb b₀) with hjdef
  have hg : ∀ x : R₂.img, g x = G x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hj : ∀ x : R₁.img, j x = J x := fun x => Subtype.val_injective.extend_apply _ _ x
  have hacc₁ := fun p (hp : p ∈ R₁.img) => mem_closure_diff_singleton R₁.subset_closure_interior hp
  have hacc₂ := fun p (hp : p ∈ R₂.img) => mem_closure_diff_singleton R₂.subset_closure_interior hp
  have hτnc := transferHom_nonconst (R₂ := R₂) ⟨b₀, hb₀⟩ hT₁₂
  have hτ'nc := transferHom_nonconst (R₂ := R₁) ⟨b₀, hb₀⟩ hT₂₁
  obtain ⟨hGJ, hJG⟩ := asmG_inverse R₁.setting R₂.setting hG hJ hτc hτ'c hτhol hτ'hol
    hτnc hτ'nc hacc₁ hacc₂ hg hj (B₁ := R₁.homeo '' (𝓡∂ 2).boundary M)
    (B₂ := R₂.homeo '' (𝓡∂ 2).boundary M)
    (by rintro _ ⟨b, hb, rfl⟩; rw [hJb b hb, hGb b hb])
    (by rintro _ ⟨b, hb, rfl⟩; rw [hGb b hb, hJb b hb])
    (img_uniq R₁ ⟨b₀, hb₀⟩) (img_uniq R₂ ⟨b₀, hb₀⟩)
  refine ⟨fun x => R₂.homeo.symm (J (R₁.homeo x)), fun y => R₁.homeo.symm (G (R₂.homeo y)),
    R₂.homeo.symm.continuous.comp (hJc.comp R₁.homeo.continuous),
    R₁.homeo.symm.continuous.comp (hGc.comp R₂.homeo.continuous), ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro x; simp [hGJ]
  · intro y; simp [hJG]
  · intro x hx; simp [hJb x hx]
  · intro x hx
    have hxi : R₁.emb x ∈ interior R₁.img := (R₁.mem_interior_iff x).1 hx
    obtain ⟨i, hi⟩ := R₁.setting.exists_source (interior_subset hxi)
    have hjx := asmG_mem_interior R₂.setting hJ hJc hτ'hol hτ'nc hacc₂ hj hxi hi
    rw [R₂.mem_interior_iff, R₂.emb_homeo_symm]
    have e : j (R₁.emb x) = (J (R₁.homeo x) : R₂.Y) := hj (R₁.homeo x)
    rwa [← e]
  · intro x hx hΦx f hf
    have hxi : R₁.emb x ∈ interior R₁.img := (R₁.mem_interior_iff x).1 hx
    have e : j (R₁.emb x) = R₂.emb (R₂.homeo.symm (J (R₁.homeo x))) := by
      rw [R₂.emb_homeo_symm]; exact hj (R₁.homeo x)
    have hf₂ : R₂.F.HolAt (R₂.ext f) (j (R₁.emb x)) := by
      rw [e]; exact (R₂.holAt_ext_iff f _ hΦx).2 hf
    obtain ⟨k, hk⟩ := R₂.setting.exists_source (show j (R₁.emb x) ∈ R₂.img by
      rw [e]; exact mem_range_self _)
    have hcomp : R₁.F.HolAt (R₂.ext f ∘ j) (R₁.emb x) :=
      HolAt.comp_of_chartDifferentiable hf₂ (asm_continuousAt_of_restrict_eq hJc hj hxi) hk
        fun i hi => asmG_differentiableAt R₂.setting hJ hJc hτ'hol hj hxi hk hi
    have h₁ := (R₁.holAt_iff x hx _).1 hcomp
    have hfun : (fun y : ConformalInterior hA N₁ => (R₂.ext f ∘ j) (R₁.emb y.val)) =
        fun y => f (R₂.homeo.symm (J (R₁.homeo y.val))) := by
      funext y
      have e' : j (R₁.emb y.val) = R₂.emb (R₂.homeo.symm (J (R₁.homeo y.val))) := by
        rw [R₂.emb_homeo_symm]; exact hj (R₁.homeo y.val)
      simp only [Function.comp_apply, e', ext_emb]
    rwa [hfun] at h₁
  · intro y hy hΨy f hf
    have hyi : R₂.emb y ∈ interior R₂.img := (R₂.mem_interior_iff y).1 hy
    have e : g (R₂.emb y) = R₁.emb (R₁.homeo.symm (G (R₂.homeo y))) := by
      rw [R₁.emb_homeo_symm]; exact hg (R₂.homeo y)
    have hf₁ : R₁.F.HolAt (R₁.ext f) (g (R₂.emb y)) := by
      rw [e]; exact (R₁.holAt_ext_iff f _ hΨy).2 hf
    obtain ⟨k, hk⟩ := R₁.setting.exists_source (show g (R₂.emb y) ∈ R₁.img by
      rw [e]; exact mem_range_self _)
    have hcomp : R₂.F.HolAt (R₁.ext f ∘ g) (R₂.emb y) :=
      HolAt.comp_of_chartDifferentiable hf₁ (asm_continuousAt_of_restrict_eq hGc hg hyi) hk
        fun i hi => asmG_differentiableAt R₁.setting hG hGc hτhol hg hyi hk hi
    have h₂ := (R₂.holAt_iff y hy _).1 hcomp
    have hfun : (fun z : ConformalInterior hA N₂ => (R₁.ext f ∘ g) (R₂.emb z.val)) =
        fun z => f (R₁.homeo.symm (G (R₂.homeo z.val))) := by
      funext z
      have e' : g (R₂.emb z.val) = R₁.emb (R₁.homeo.symm (G (R₂.homeo z.val))) := by
        rw [R₁.emb_homeo_symm]; exact hg (R₂.homeo z.val)
      simp only [Function.comp_apply, e', ext_emb]
    rwa [hfun] at h₂
  · intro v x
    change (v : R₂.img → ℂ) (R₂.homeo (R₂.homeo.symm (J (R₁.homeo x)))) = _
    rw [Homeomorph.apply_symm_apply, ← hJ]
    change transferFun hT₂₁ v (R₁.homeo.symm (R₁.homeo x)) = _
    rw [Homeomorph.symm_apply_apply]
  · intro u y
    change (u : R₁.img → ℂ) (R₁.homeo (R₁.homeo.symm (G (R₂.homeo y)))) = _
    rw [Homeomorph.apply_symm_apply, ← hG]
    change transferFun hT₁₂ u (R₂.homeo.symm (R₂.homeo y)) = _
    rw [Homeomorph.symm_apply_apply]

/-! ### B5a from (R), (T), (S1), (S2) -/

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **B5a from (R), (T), (S₂).** -/
theorem conformalRecoveryPremiseDN_of_transfer₂ [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hR : EnlargedRealizationPremise c) (hT : HolomorphicTransferPremise c)
    (hS : ConformalMapSmoothnessPremise₂ c) : ConformalRecoveryPremiseDN hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN
  let hA : OrientedSurfaceCover c := OrientedSurfaceCover.of_innerSource hc horient hcover
  obtain ⟨R₁⟩ := hR hA hcover hbd C₁ h₁
  obtain ⟨R₂⟩ := hR hA hcover hbd C₂ h₂
  have hT₁₂ : TransferExists R₁ (N₂ := C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) :=
    hT hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁
  have hT₂₁ : TransferExists R₂ (N₂ := C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient) :=
    hT hA hcover hbd C₂ C₁ h₂ h₁ (sameWeakLinearDN_symm hDN) R₂
  obtain ⟨Φ, Ψ, hΦc, hΨc, hΨΦ, hΦΨ, hfix, hint, hhol, hhol', -, -⟩ :=
    exists_holomorphic_homeomorph_of_transfer₂ (R₁ := R₁) (R₂ := R₂) hbd hT₁₂ hT₂₁
  obtain ⟨Φ', hΦ'⟩ := hS hA hcover hbd C₁ C₂ h₁ h₂ Φ Ψ hΦc hΨc hΨΦ hΦΨ hfix hint hhol hhol'
  subst hΦ'
  exact ⟨Φ', hfix, conformalPullbackEq_of_holomorphicGermPullback hA h₁ h₂ Φ' hint hhol⟩

/-- **B5a from (R), (T), (S1), (S2).** -/
theorem conformalRecoveryPremiseDN_of_transfer_coordinates [Fintype ι] [CompactSpace M] [ConnectedSpace M]
    (hR : EnlargedRealizationPremise c) (hT : HolomorphicTransferPremise c)
    (hS1 : HolomorphicCoordinatePremise c) (hS2 : HolomorphicBoundaryRegularityPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_transfer₂ hc horient hR hT
    (conformalMapSmoothness₂_of_coordinates hS1 hS2)

end PLaplaceGenus

#print axioms PLaplaceGenus.conformalMapSmoothnessPremise_of_pullback
#print axioms PLaplaceGenus.contMDiff_of_holomorphicGermPullback
#print axioms PLaplaceGenus.conformalMapSmoothness₂_of_coordinates
#print axioms PLaplaceGenus.exists_holomorphic_homeomorph_of_transfer₂
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_transfer₂
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_transfer_coordinates
