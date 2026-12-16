import GNIntegrateChain

/-!
# Gunning–Narasimhan E3: a nowhere-vanishing holomorphic `1`-form from typed analytic inputs

Stage E3 of the chain (`GNChain.P3 d b J`): the punctured double `S = Punctured d b` carries a
nowhere-vanishing holomorphic `1`-form for `J`. Classical route (Forster §26,
Gunning–Narasimhan): take a holomorphic `1`-form `η ≢ 0` whose zeros lie in a compact set,
divide out its zeros by a smooth function `g` which is holomorphic and zero-free outside a
compact set (the zeros' degree is pushed to the puncture), and correct the resulting smooth
nowhere-vanishing `(1,0)`-form `ψ` by a factor `e^u`, where `u` solves a compactly supported
`∂̄`-problem.

Conventions are those of `GNIntegrate`: complex `1`-forms are `RoughForm I₂ X ℂ 1`, evaluated
by `ev1`; type `(1,0)` means `ψ (J v) = i · ψ v`; `cDeriv u` is the real derivative of
`u : X → ℂ`; `ev2` evaluates complex `2`-forms. For a function `u` and a `(1,0)`-form `ψ` the
wedge `du ∧ ψ (v, w) = du(v) ψ(w) − du(w) ψ(v)` equals `∂̄u ∧ ψ`, since `∂u ∧ ψ = 0`
(`mul_sub_mul_eq_zero_of_cr`). Hence, for a nowhere-vanishing `(1,0)`-form `ψ`, the equation
`du ∧ ψ = σ` for a `2`-form `σ` *is* the Dolbeault equation `∂̄u = β` for the unique
`(0,1)`-form `β` with `β ∧ ψ = σ`; it is stated in this frame-relative form, which avoids
dividing forms.

## Typed inputs
* `DbarFrameSolvable Jf` (**I1**): for every smooth nowhere-vanishing `(1,0)`-form `ψ` and every
  smooth compactly supported complex `2`-form `σ` there is a smooth `u` with `du ∧ ψ = σ`
  (compactly supported Dolbeault solvability on the open surface).
* `HolOneFormZerosCompact Jf` (**I2**): a holomorphic `1`-form `η`, not identically zero, which
  is nonzero outside a compact set.
* `ZeroCancellationPremise Jf` (**T**): for every such `η` there are a smooth `g`, holomorphic and
  zero-free outside a compact set, and a smooth nowhere-vanishing `(1,0)`-form `ψ`, with
  `η = g ψ`.

## Proved
* `exists_holomorphic_nowhereVanishing_of_frame`: I1 and a smooth nowhere-vanishing
  `(1,0)`-form closed outside a compact set give a nowhere-vanishing holomorphic `1`-form
  (`θ = e^u ψ` with `du ∧ ψ = −dψ`; the twisting step is `isHolomorphicOneForm_expMul_of_wedge`).
* `frame_of_zeroCancellation`: a factorization `η = g ψ` as in T makes `ψ` closed outside the
  compact set.
* `zeroCancellation_of_nowhereVanishing`: T holds trivially when `η` has no zeros.
* `exists_holomorphic_nowhereVanishing_of_I1_I2_T` and, on the punctured double,
  `GNChain.p3_of_I1_I2_T` (**P3 from I1, I2, T**), and `GNChain.p3_of_I1_frame`.
* `frame_of_nowhereVanishing`, `holOneFormZerosCompact_of_nowhereVanishing`: the frame premise
  and I2 are necessary for P3.

`GNNonvanishingDbar` derives the frame form of I1 from the standard statement
`∂̄u = β` (`DbarSolvable`) and gives `GNChain.p3_of_dbar_I2_T`.
-/

noncomputable section
open Set Function Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNNonvanishing

section Forms

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
variable (Jf : X → EM →L[ℝ] EM)

/-- A complex `1`-form of type `(1,0)` for `Jf`: `ψ (J v) = i · ψ v`. -/
def IsTypeOneZero (ψ : RoughForm I₂ X ℂ 1) : Prop :=
  ∀ q v, ev1 ψ q (Jf q v) = Complex.I * ev1 ψ q v

/-- A smooth nowhere-vanishing `(1,0)`-form (a smooth frame of the canonical bundle). -/
def IsSmoothFrame (ψ : RoughForm I₂ X ℂ 1) : Prop :=
  IsSmoothForm I₂ ∞ ψ ∧ IsTypeOneZero Jf ψ ∧ IsNowhereVanishing ψ

/-- A `1`-form which is closed outside a compact set. -/
def ClosedOffCompact (ψ : RoughForm I₂ X ℂ 1) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, mextDeriv ψ q = 0

/-- **Input I1 (compactly supported Dolbeault solvability, frame form).** For every smooth
nowhere-vanishing `(1,0)`-form `ψ` and every smooth complex `2`-form `σ` vanishing outside a
compact set, there is a smooth `u : X → ℂ` with `du ∧ ψ = σ`, i.e. `∂̄u = β` for the
`(0,1)`-form `β = σ / ψ`. -/
def DbarFrameSolvable : Prop :=
  ∀ ψ : RoughForm I₂ X ℂ 1, IsSmoothFrame Jf ψ →
    ∀ σ : RoughForm I₂ X ℂ 2, IsSmoothForm I₂ ∞ σ →
      (∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, σ q = 0) →
      ∃ u : X → ℂ, ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ u ∧
        ∀ q v w, cDeriv (I := I₂) u q v * ev1 ψ q w - cDeriv (I := I₂) u q w * ev1 ψ q v =
          ev2 σ q v w

/-- **Input I2.** A holomorphic `1`-form, not identically zero, which is nonzero outside a
compact set (so its zeros, isolated, are finitely many). -/
def HolOneFormZerosCompact : Prop :=
  ∃ η : RoughForm I₂ X ℂ 1, IsHolomorphicOneForm Jf η ∧ (∃ q v, ev1 η q v ≠ 0) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, ∀ v, v ≠ 0 → ev1 η q v ≠ 0

/-- Zero cancellation for one form `η`: `η = g ψ` with `ψ` a smooth frame and `g` smooth,
holomorphic and zero-free outside a compact set. -/
def ZeroCancellation (η : RoughForm I₂ X ℂ 1) : Prop :=
  ∃ (g : X → ℂ) (ψ : RoughForm I₂ X ℂ 1), ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ g ∧ IsSmoothFrame Jf ψ ∧
    (∀ q v, ev1 η q v = g q * ev1 ψ q v) ∧
    ∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, g q ≠ 0 ∧
      ∀ v, cDeriv (I := I₂) g q (Jf q v) = Complex.I * cDeriv (I := I₂) g q v

/-- **Input T (topology of the zeros).** Every holomorphic `1`-form as in I2 admits a zero
cancellation. -/
def ZeroCancellationPremise : Prop :=
  ∀ η : RoughForm I₂ X ℂ 1, IsHolomorphicOneForm Jf η → (∃ q v, ev1 η q v ≠ 0) →
    (∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, ∀ v, v ≠ 0 → ev1 η q v ≠ 0) → ZeroCancellation Jf η

variable {Jf}

omit [IsManifold I₂ ∞ X] in
theorem ev2_neg (σ : RoughForm I₂ X ℂ 2) (q : X) (v w : EM) :
    ev2 (-σ) q v w = -ev2 σ q v w :=
  rfl

omit [IsManifold I₂ ∞ X] in
theorem roughForm_one_ext {α β : RoughForm I₂ X ℂ 1} (h : ∀ q v, ev1 α q v = ev1 β q v) :
    α = β := by
  funext q
  ext u
  have hu : u = ![u 0] := by funext i; fin_cases i; rfl
  rw [hu]
  exact h q (u 0)

omit [IsManifold I₂ ∞ X] in
theorem roughForm_two_apply_eq_zero {ψ : RoughForm I₂ X ℂ 2} {q : X}
    (h : ∀ v w, ev2 ψ q v w = 0) : ψ q = 0 := by
  ext u
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu]
  exact h (u 0) (u 1)

/-- **Twisting a frame by a `∂̄`-solution.** If `ψ` is a smooth nowhere-vanishing `(1,0)`-form and
`u` is smooth with `du ∧ ψ = −dψ`, then `θ = e^u ψ` is a nowhere-vanishing holomorphic `1`-form:
`dθ = e^u (du ∧ ψ + dψ) = 0`. -/
theorem isHolomorphicOneForm_expMul_of_wedge {ψ : RoughForm I₂ X ℂ 1} (hψ : IsSmoothFrame Jf ψ)
    {u : X → ℂ} (hu : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ u)
    (hdu : ∀ q v w, cDeriv (I := I₂) u q v * ev1 ψ q w - cDeriv (I := I₂) u q w * ev1 ψ q v =
      -ev2 (mextDeriv ψ) q v w) :
    IsHolomorphicOneForm Jf (expMul u ψ) ∧ IsNowhereVanishing (expMul u ψ) := by
  obtain ⟨hs, hcr, hnv⟩ := hψ
  refine ⟨⟨isSmoothForm_expMul hu hs, ev2_ext fun q v w => ?_, fun q v => ?_⟩,
    isNowhereVanishing_expMul u hnv⟩
  · have hd : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) u q := (hu q).mdifferentiableAt (by simp)
    have he : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) (fun y => Complex.exp (u y)) q :=
      ((((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp_contMDiff
        hu) q).mdifferentiableAt (by simp)
    have hL := mextDeriv_fun_smul_apply (I := I₂) (φ := ψ) (c := fun y => Complex.exp (u y))
      (hs.of_le (by simp)) he v w
    have h1 := hdu q v w
    change ev2 (mextDeriv (fun y => Complex.exp (u y) • ψ y)) q v w = 0
    rw [hL, cDeriv_exp_comp hd, cDeriv_exp_comp hd]
    linear_combination Complex.exp (u q) * h1
  · rw [ev1_expMul, ev1_expMul, hcr]
    ring

/-- **I1 + a frame closed off a compact set ⟹ a nowhere-vanishing holomorphic `1`-form.**
With `du ∧ ψ = −dψ` (I1 applied to `σ = −dψ`, compactly supported), `θ = e^u ψ`. -/
theorem exists_holomorphic_nowhereVanishing_of_frame (hD : DbarFrameSolvable Jf)
    {ψ : RoughForm I₂ X ℂ 1} (hψ : IsSmoothFrame Jf ψ) (hc : ClosedOffCompact ψ) :
    ∃ θ : RoughForm I₂ X ℂ 1, IsHolomorphicOneForm Jf θ ∧ IsNowhereVanishing θ := by
  obtain ⟨K, hK, hKψ⟩ := hc
  have hσs : IsSmoothForm I₂ ∞ (-mextDeriv ψ) :=
    (isSmoothForm_mextDeriv hψ.1 (by simp)).neg
  obtain ⟨u, hu, hdu⟩ := hD ψ hψ (-mextDeriv ψ) hσs
    ⟨K, hK, fun q hq => by simp [hKψ q hq]⟩
  exact ⟨expMul u ψ, isHolomorphicOneForm_expMul_of_wedge hψ hu fun q v w => by
    rw [hdu q v w, ev2_neg]⟩

/-- **T ⟹ a frame closed off a compact set.** If `η = g ψ` with `η` holomorphic, `ψ` a smooth
`(1,0)`-frame and `g` holomorphic and zero-free outside a compact `K`, then `dψ = 0` outside
`K`: there `0 = dη = dg ∧ ψ + g dψ` and `dg ∧ ψ = 0` (both of type `(1,0)`). -/
theorem frame_of_zeroCancellation (hJ : ∀ q v, Jf q (Jf q v) = -v)
    {η : RoughForm I₂ X ℂ 1} (hη : IsHolomorphicOneForm Jf η) (hT : ZeroCancellation Jf η) :
    ∃ ψ : RoughForm I₂ X ℂ 1, IsSmoothFrame Jf ψ ∧ ClosedOffCompact ψ := by
  obtain ⟨g, ψ, hg, hψ, hfac, K, hK, hgK⟩ := hT
  refine ⟨ψ, hψ, K, hK, fun q hq => ?_⟩
  have hηeq : η = fun y => g y • ψ y := roughForm_one_ext fun y v => hfac y v
  obtain ⟨hgne, hgcr⟩ := hgK q hq
  have hd : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) g q := (hg q).mdifferentiableAt (by simp)
  refine roughForm_two_apply_eq_zero fun v w => ?_
  have hL := mextDeriv_fun_smul_apply (I := I₂) (φ := ψ) (c := g) (hψ.1.of_le (by simp)) hd v w
  have h0 : ev2 (mextDeriv η) q v w = 0 := by rw [hη.2.1]; rfl
  have hcr := mul_sub_mul_eq_zero_of_cr (hJ q) (α := cDeriv (I := I₂) g q)
    (β := ev1Lin ψ q) hgcr (fun v => by simp only [ev1Lin_apply]; exact hψ.2.1 q v) v w
  simp only [ev1Lin_apply] at hcr
  rw [hηeq, hL, hcr, zero_add] at h0
  exact (mul_eq_zero.mp h0).resolve_left hgne

omit [IsManifold I₂ ∞ X] in
theorem cDeriv_const (c : ℂ) (q : X) : cDeriv (I := I₂) (fun _ : X => c) q = 0 := by
  unfold cDeriv
  exact mfderiv_const

/-- T is trivial for a nowhere-vanishing holomorphic `1`-form (`g = 1`, `ψ = η`). -/
theorem zeroCancellation_of_nowhereVanishing {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) (hnv : IsNowhereVanishing η) : ZeroCancellation Jf η := by
  refine ⟨fun _ => 1, η, contMDiff_const, ⟨hη.1, hη.2.2, hnv⟩, fun q v => by simp, ∅,
    isCompact_empty, fun q _ => ⟨one_ne_zero, fun v => ?_⟩⟩
  simp [cDeriv_const]

/-- Conversely, a nowhere-vanishing holomorphic `1`-form is itself a smooth frame closed
everywhere: the frame premise of `exists_holomorphic_nowhereVanishing_of_frame` is necessary. -/
theorem frame_of_nowhereVanishing {θ : RoughForm I₂ X ℂ 1} (hθ : IsHolomorphicOneForm Jf θ)
    (hnv : IsNowhereVanishing θ) : IsSmoothFrame Jf θ ∧ ClosedOffCompact θ :=
  ⟨⟨hθ.1, hθ.2.2, hnv⟩, ∅, isCompact_empty, fun q _ => by rw [hθ.2.1]; rfl⟩

/-- A nowhere-vanishing holomorphic `1`-form on a nonempty surface satisfies I2. -/
theorem holOneFormZerosCompact_of_nowhereVanishing [Nonempty X] {θ : RoughForm I₂ X ℂ 1}
    (hθ : IsHolomorphicOneForm Jf θ) (hnv : IsNowhereVanishing θ) :
    HolOneFormZerosCompact Jf := by
  have he : (e₀ : EM) ≠ 0 := by
    intro h; have := congrArg (fun u : EM => u 0) h; simp at this
  exact ⟨θ, hθ, ⟨Classical.arbitrary X, e₀, hnv _ _ he⟩, ∅, isCompact_empty,
    fun q _ v hv => hnv q v hv⟩

/-- **I1 + I2 + T ⟹ a nowhere-vanishing holomorphic `1`-form.** -/
theorem exists_holomorphic_nowhereVanishing_of_I1_I2_T (hJ : ∀ q v, Jf q (Jf q v) = -v)
    (h1 : DbarFrameSolvable Jf) (h2 : HolOneFormZerosCompact Jf) (hT : ZeroCancellationPremise Jf) :
    ∃ θ : RoughForm I₂ X ℂ 1, IsHolomorphicOneForm Jf θ ∧ IsNowhereVanishing θ := by
  obtain ⟨η, hη, hne, hK⟩ := h2
  obtain ⟨ψ, hψ, hc⟩ := frame_of_zeroCancellation hJ hη (hT η hη hne hK)
  exact exists_holomorphic_nowhereVanishing_of_frame h1 hψ hc

end Forms

/-! ### On the punctured double -/

namespace GNChain

open SurfaceDouble SurfaceExtension GNIntegrate.GNChain

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **P3 from I1 and a frame closed off a compact set.** -/
theorem p3_of_I1_frame (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (h1 : DbarFrameSolvable (doubleJ b J))
    (hψ : ∃ ψ : RoughForm I₂ (Punctured d b) ℂ 1,
      IsSmoothFrame (doubleJ b J) ψ ∧ ClosedOffCompact ψ) :
    P3 d b J := by
  obtain ⟨ψ, hψ, hc⟩ := hψ
  exact exists_holomorphic_nowhereVanishing_of_frame h1 hψ hc

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **P3 from I1, I2 and T** on the punctured double. -/
theorem p3_of_I1_I2_T (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (h1 : DbarFrameSolvable (doubleJ b J)) (h2 : HolOneFormZerosCompact (doubleJ b J))
    (hT : ZeroCancellationPremise (doubleJ b J)) :
    P3 d b J :=
  exists_holomorphic_nowhereVanishing_of_I1_I2_T (fun q v => hJ q.val v) h1 h2 hT

end GNChain

end PLaplaceGenus.GNIntegrate.GNNonvanishing

#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.isHolomorphicOneForm_expMul_of_wedge
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.exists_holomorphic_nowhereVanishing_of_frame
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.frame_of_zeroCancellation
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.zeroCancellation_of_nowhereVanishing
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.frame_of_nowhereVanishing
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.holOneFormZerosCompact_of_nowhereVanishing
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.exists_holomorphic_nowhereVanishing_of_I1_I2_T
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.GNChain.p3_of_I1_frame
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.GNChain.p3_of_I1_I2_T
