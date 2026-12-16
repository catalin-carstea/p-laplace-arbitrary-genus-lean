import ConformalRecoveryAssemblyRealization

/-!
# From transfers of holomorphic traces to a holomorphic homeomorphism (Lemma 10)

Let `R₁`, `R₂` be enlarged-surface realizations of `(M, N₁)` and `(M, N₂)`, with nonempty
boundary. Suppose transfers exist in both directions (the conclusion of Lemma 9): every germ
`u` holomorphic near `M` for structure `1` has a continuous function on `M`, holomorphic inside
for structure `2`, with the same boundary trace, and symmetrically.

* `transferHom` : the transfer is a unital algebra homomorphism `A₁ →ₐ[ℂ] (M₂' → ℂ)`, by
  uniqueness of boundary values (`EnlargedConformalRealization.eq_of_boundary_eq`, the maximum
  principle). This is "Transfer preserves addition, multiplication and constants by uniqueness".
* `exists_holomorphic_homeomorph_of_transfer` : there are mutually inverse continuous maps
  `Φ Ψ : M → M`, `Φ` fixing `∂M`, mapping interior points to interior points, and pulling
  `N₂`-holomorphic germs back to `N₁`-holomorphic germs (`HolomorphicGermPullback`).
  Here `Φ = J` read on `M`, where `G`, `J` are the maps of `charMapG_existsUnique` for the two
  transfers; `asmG_inverse` (`charMapG_inverse`) makes them inverse, `charMapG_eq_of_trace`
  fixes the boundary, `asmG_mem_interior` keeps interior points inside and
  `asmG_differentiableAt` makes `J` holomorphic. The hypotheses (H1)–(H3), `hacc` and `huniq`
  of `charMapG_inverse` are derived here: (H3) from the identity theorem
  (`eventually_eq_zero_of_isPreconnected`) and uniqueness of boundary values.
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

open HolChartFamily

/-- A function continuous on `M'`, contained in the closure of its interior, and constant on the
interior is constant on `M'`. -/
theorem eqOn_of_eqOn_interior {Y : Type*} [TopologicalSpace Y] {M' : Set Y}
    (hcl : M' ⊆ closure (interior M')) {H : Y → ℂ} (hHc : ContinuousOn H M') {a : ℂ}
    (hint : ∀ y ∈ interior M', H y = a) : ∀ y ∈ M', H y = a := by
  intro y hy
  have hcw : ContinuousWithinAt H (interior M') y := (hHc y hy).mono interior_subset
  have hmem := hcw.mem_closure_image (hcl hy)
  have hsub : H '' interior M' ⊆ {a} := by
    rintro _ ⟨z, hz, rfl⟩
    exact hint z hz
  have := closure_mono hsub hmem
  rwa [closure_singleton] at this

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  {hA : OrientedSurfaceCover c} {N₁ N₂ : InteriorConformalDensity c}

namespace EnlargedConformalRealization

/-- The restriction of a germ to `M`, read through the embedding. -/
def germOnM (R : EnlargedConformalRealization hA N₁) (u : R.F.germAlgebra R.img) : M → ℂ :=
  fun x => (u : R.img → ℂ) (R.homeo x)

theorem continuous_germOnM (R : EnlargedConformalRealization hA N₁) (u : R.F.germAlgebra R.img) :
    Continuous (R.germOnM u) :=
  (continuous_germAlgebra_apply (fun _ hy => R.setting.exists_source hy) u).comp
    R.homeo.continuous

theorem isHolInside_germOnM (R : EnlargedConformalRealization hA N₁)
    (u : R.F.germAlgebra R.img) : IsHolInside hA N₁ (R.germOnM u) := by
  obtain ⟨f, V, -, hMV, hf, hu⟩ := u.2
  have h := R.isHolInside_of_holAt (f := f) fun y hy => hf y (hMV (interior_subset hy))
  have he : R.germOnM u = fun x => f (R.emb x) := funext fun x => hu (R.homeo x)
  rw [he]
  exact h

end EnlargedConformalRealization

open EnlargedConformalRealization

variable (R₁ : EnlargedConformalRealization hA N₁) (R₂ : EnlargedConformalRealization hA N₂)

/-- The transfer hypothesis (conclusion of Lemma 9) from `R₁` to structure `2`. -/
def TransferExists : Prop :=
  ∀ u : R₁.F.germAlgebra R₁.img, ∃ φ : M → ℂ, Continuous φ ∧ IsHolInside hA N₂ φ ∧
    ∀ b ∈ (𝓡∂ 2).boundary M, φ b = R₁.germOnM u b

variable {R₁ R₂}

/-- The chosen transferred function. -/
def transferFun (hT : TransferExists R₁ (N₂ := N₂)) (u : R₁.F.germAlgebra R₁.img) : M → ℂ :=
  (hT u).choose

theorem transferFun_spec (hT : TransferExists R₁ (N₂ := N₂)) (u : R₁.F.germAlgebra R₁.img) :
    Continuous (transferFun hT u) ∧ IsHolInside hA N₂ (transferFun hT u) ∧
      ∀ b ∈ (𝓡∂ 2).boundary M, transferFun hT u b = R₁.germOnM u b :=
  (hT u).choose_spec

/-- **Uniqueness of transfers.** -/
theorem transferFun_eq (R₂ : EnlargedConformalRealization hA N₂)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty) (hT : TransferExists R₁ (N₂ := N₂))
    (u : R₁.F.germAlgebra R₁.img) {φ : M → ℂ} (hφc : Continuous φ) (hφ : IsHolInside hA N₂ φ)
    (htr : ∀ b ∈ (𝓡∂ 2).boundary M, φ b = R₁.germOnM u b) : transferFun hT u = φ :=
  R₂.eq_of_boundary_eq hbd (transferFun_spec hT u).1 hφc (transferFun_spec hT u).2.1 hφ
    fun b hb => ((transferFun_spec hT u).2.2 b hb).trans (htr b hb).symm

/-- **The transfer is a unital algebra homomorphism** `A₁ → (M₂' → ℂ)`. -/
def transferHom (R₂ : EnlargedConformalRealization hA N₂) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT : TransferExists R₁ (N₂ := N₂)) : R₁.F.germAlgebra R₁.img →ₐ[ℂ] (R₂.img → ℂ) where
  toFun u y := transferFun hT u (R₂.homeo.symm y)
  map_one' := by
    funext y
    rw [transferFun_eq R₂ hbd hT 1 continuous_const (isHolInside_const 1) (fun b _ => by
      simp [germOnM])]
    rfl
  map_mul' u v := by
    funext y
    rw [transferFun_eq R₂ hbd hT (u * v)
      ((transferFun_spec hT u).1.mul (transferFun_spec hT v).1)
      ((transferFun_spec hT u).2.1.mul (transferFun_spec hT v).2.1) (fun b hb => by
        simp only [germOnM, Subalgebra.coe_mul, Pi.mul_apply]
        rw [(transferFun_spec hT u).2.2 b hb, (transferFun_spec hT v).2.2 b hb]
        rfl)]
    rfl
  map_zero' := by
    funext y
    rw [transferFun_eq R₂ hbd hT 0 continuous_const (isHolInside_const 0) (fun b _ => by
      simp [germOnM])]
    rfl
  map_add' u v := by
    funext y
    rw [transferFun_eq R₂ hbd hT (u + v)
      ((transferFun_spec hT u).1.add (transferFun_spec hT v).1)
      ((transferFun_spec hT u).2.1.add (transferFun_spec hT v).2.1) (fun b hb => by
        simp only [germOnM, Subalgebra.coe_add, Pi.add_apply]
        rw [(transferFun_spec hT u).2.2 b hb, (transferFun_spec hT v).2.2 b hb]
        rfl)]
    rfl
  commutes' r := by
    funext y
    rw [transferFun_eq R₂ hbd hT (algebraMap ℂ _ r) continuous_const (isHolInside_const r)
      (fun b _ => by simp [germOnM])]
    rfl

theorem transferHom_apply (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT : TransferExists R₁ (N₂ := N₂)) (u : R₁.F.germAlgebra R₁.img) (y : R₂.img) :
    transferHom R₂ hbd hT u y = transferFun hT u (R₂.homeo.symm y) := rfl

/-- The transferred functions are continuous (H1). -/
theorem continuous_transferHom (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT : TransferExists R₁ (N₂ := N₂)) (u : R₁.F.germAlgebra R₁.img) :
    Continuous (transferHom R₂ hbd hT u) :=
  (transferFun_spec hT u).1.comp R₂.homeo.symm.continuous

/-- The transferred functions are holomorphic inside (H2). -/
theorem holOnInterior_transferHom (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT : TransferExists R₁ (N₂ := N₂)) (u : R₁.F.germAlgebra R₁.img) :
    R₂.F.AsmHolOnInterior R₂.img (transferHom R₂ hbd hT u) :=
  ⟨R₂.ext (transferFun hT u), fun y => (R₂.ext_img _ y).symm,
    R₂.holAt_ext_of_isHolInside (transferFun_spec hT u).2.1⟩

/-- Boundary traces: at `b ∈ ∂M` the transfer of `u` takes the value of `u`. -/
theorem transferHom_boundary (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT : TransferExists R₁ (N₂ := N₂)) {b : M} (hb : b ∈ (𝓡∂ 2).boundary M)
    (u : R₁.F.germAlgebra R₁.img) :
    transferHom R₂ hbd hT u (R₂.homeo b) = (u : R₁.img → ℂ) (R₁.homeo b) := by
  rw [transferHom_apply, Homeomorph.symm_apply_apply]
  exact (transferFun_spec hT u).2.2 b hb

/-- (H3): a transferred function locally constant at an interior point comes from a constant. -/
theorem transferHom_nonconst (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT : TransferExists R₁ (N₂ := N₂)) (u : R₁.F.germAlgebra R₁.img) (f : R₂.Y → ℂ)
    (hf : ∀ x : R₂.img, transferHom R₂ hbd hT u x = f x) (y : R₂.Y) (hy : y ∈ interior R₂.img)
    (hloc : ∀ᶠ x in 𝓝 y, f x = f y) :
    ∀ x x' : R₁.img, (u : R₁.img → ℂ) x = (u : R₁.img → ℂ) x' := by
  set φ := transferFun hT u
  set f₀ := R₂.ext φ
  have hf₀ : ∀ x : R₂.img, f₀ x = f x := fun x => by
    rw [← hf x, transferHom_apply]
    exact R₂.ext_img _ x
  have hloc' : ∀ᶠ x in 𝓝 y, f₀ x - f y = 0 := by
    filter_upwards [hloc, isOpen_interior.mem_nhds hy] with x hx hxi
    rw [hf₀ ⟨x, interior_subset hxi⟩, hx, sub_self]
  have hcov : ∀ z ∈ interior R₂.img, ∃ j, z ∈ (R₂.F.chart j).source := fun z hz =>
    R₂.setting.exists_source (interior_subset hz)
  have hhol := R₂.holAt_ext_of_isHolInside (transferFun_spec hT u).2.1
  have hid := eventually_eq_zero_of_isPreconnected (b := fun x => f₀ x - f y) isOpen_interior
    R₂.isPreconnected_interior hcov (fun z hz => (hhol z hz).sub (holAt_const (f y) z)) hy hloc'
  have hconst := eqOn_of_eqOn_interior R₂.subset_closure_interior
    (R₂.continuousOn_ext (transferFun_spec hT u).1) (a := f y)
    fun z hz => sub_eq_zero.mp (hid z hz).self_of_nhds
  have hφ : ∀ x : M, φ x = f y := fun x => by
    have := hconst (R₂.emb x) (mem_range_self x)
    rwa [ext_emb] at this
  have hu : R₁.germOnM u = fun _ => f y :=
    R₁.eq_of_boundary_eq hbd (R₁.continuous_germOnM u) continuous_const
      (R₁.isHolInside_germOnM u) (isHolInside_const _)
      fun b hb => ((transferFun_spec hT u).2.2 b hb).symm.trans (hφ b)
  intro x x'
  have e : ∀ p : R₁.img, (u : R₁.img → ℂ) p = f y := fun p => by
    have := congrFun hu (R₁.homeo.symm p)
    simpa [germOnM] using this
  rw [e x, e x']

/-- Uniqueness of boundary values on the image `M'` (`huniq` of `charMapG_inverse`). -/
theorem img_uniq (R : EnlargedConformalRealization hA N₁) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (φ ψ : R.img → ℂ) (hφc : Continuous φ) (hψc : Continuous ψ)
    (hφ : R.F.AsmHolOnInterior R.img φ) (hψ : R.F.AsmHolOnInterior R.img ψ)
    (h : ∀ b ∈ R.homeo '' (𝓡∂ 2).boundary M, φ b = ψ b) : φ = ψ := by
  obtain ⟨f, hf, hfh⟩ := hφ
  obtain ⟨g, hg, hgh⟩ := hψ
  have hf' : (fun x => φ (R.homeo x)) = fun x => f (R.emb x) := funext fun x => hf _
  have hg' : (fun x => ψ (R.homeo x)) = fun x => g (R.emb x) := funext fun x => hg _
  have hφM : IsHolInside hA N₁ (fun x => φ (R.homeo x)) := by
    rw [hf']; exact R.isHolInside_of_holAt hfh
  have hψM : IsHolInside hA N₁ (fun x => ψ (R.homeo x)) := by
    rw [hg']; exact R.isHolInside_of_holAt hgh
  have e := R.eq_of_boundary_eq hbd (hφc.comp R.homeo.continuous) (hψc.comp R.homeo.continuous)
    hφM hψM fun b hb => h _ ⟨b, hb, rfl⟩
  funext p
  have := congrFun e (R.homeo.symm p)
  simpa using this

/-- **Lemma 10 from transfers.** Transfers in both directions give a holomorphic homeomorphism
of `M` fixing the boundary. -/
theorem exists_holomorphic_homeomorph_of_transfer (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (hT₁₂ : TransferExists R₁ (N₂ := N₂)) (hT₂₁ : TransferExists R₂ (N₂ := N₁)) :
    ∃ Φ Ψ : M → M, Continuous Φ ∧ Continuous Ψ ∧ (∀ x, Ψ (Φ x) = x) ∧ (∀ y, Φ (Ψ y) = y) ∧
      (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      (∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M) ∧
      HolomorphicGermPullback hA N₁ N₂ Φ := by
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
  -- boundary values of `G` and `J`
  have hGb : ∀ b ∈ (𝓡∂ 2).boundary M, G (R₂.homeo b) = R₁.homeo b := fun b hb =>
    charMapG_eq_of_trace R₁.setting hG fun u => transferHom_boundary ⟨b₀, hb₀⟩ hT₁₂ hb u
  have hJb : ∀ b ∈ (𝓡∂ 2).boundary M, J (R₁.homeo b) = R₂.homeo b := fun b hb =>
    charMapG_eq_of_trace R₂.setting hJ fun u => transferHom_boundary ⟨b₀, hb₀⟩ hT₂₁ hb u
  -- extensions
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
    R₁.homeo.symm.continuous.comp (hGc.comp R₂.homeo.continuous), ?_, ?_, ?_, ?_, ?_⟩
  · intro x; simp [hGJ]
  · intro y; simp [hJG]
  · intro x hx; simp [hJb x hx]
  · -- interior points go to interior points
    intro x hx
    have hxi : R₁.emb x ∈ interior R₁.img := (R₁.mem_interior_iff x).1 hx
    obtain ⟨i, hi⟩ := R₁.setting.exists_source (interior_subset hxi)
    have hjx := asmG_mem_interior R₂.setting hJ hJc hτ'hol hτ'nc hacc₂ hj hxi hi
    rw [R₂.mem_interior_iff, R₂.emb_homeo_symm]
    have e : j (R₁.emb x) = (J (R₁.homeo x) : R₂.Y) := hj (R₁.homeo x)
    rwa [← e]
  · -- holomorphic germs pull back
    intro x hx hΦx f hf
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

end PLaplaceGenus

#print axioms PLaplaceGenus.transferHom
#print axioms PLaplaceGenus.transferHom_nonconst
#print axioms PLaplaceGenus.img_uniq
#print axioms PLaplaceGenus.exists_holomorphic_homeomorph_of_transfer
