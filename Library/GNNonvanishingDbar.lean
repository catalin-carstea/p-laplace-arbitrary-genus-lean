import GNNonvanishing

/-!
# E3: the standard `∂̄`-premise implies the frame form of input I1

`GNNonvanishing.DbarFrameSolvable` states compactly supported Dolbeault solvability relative to a
nowhere-vanishing `(1,0)`-frame `ψ` (`du ∧ ψ = σ`). Here it is derived from the standard form

* `DbarSolvable Jf`: for every smooth compactly supported `(0,1)`-form `β`
  (`β (J v) = −i β v`) there is a smooth `u` with `∂̄u = β`, where
  `∂̄u (v) = (du(v) + i du(J v)) / 2` (`dbar`).

The `(0,1)`-form solving `β ∧ ψ = σ` is `β = f · ψ̄` with
`f = σ / (ψ̄ ∧ ψ)`, a ratio of `2`-forms; `ψ̄ ∧ ψ` is nowhere zero because `ψ` is injective on
every tangent plane. Its smoothness is read in the tangent-bundle trivializations
(`isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply`), where `f` is a quotient of two
smooth functions with nonvanishing denominator.
-/

noncomputable section
open Set Function Topology TauCeti
open scoped Manifold ContDiff Topology ComplexConjugate

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNNonvanishing

/-! ### Linear algebra on the plane -/

/-- The determinant of two plane vectors. -/
def det2 (v w : EM) : ℝ := v 0 * w 1 - v 1 * w 0

/-- An alternating complex `2`-form on the plane is a multiple of the determinant. -/
theorem alt2_apply (A : EM [⋀^Fin 2]→L[ℝ] ℂ) (v w : EM) :
    A ![v, w] = (det2 v w : ℂ) * A ![e₀, e₁] := by
  have hl : ∀ x y w : EM, A ![x + y, w] = A ![x, w] + A ![y, w] := fun x y w =>
    A.toAlternatingMap.map_vecCons_add ![w] x y
  have hs : ∀ (c : ℝ) (x w : EM), A ![c • x, w] = (c : ℂ) * A ![x, w] := fun c x w => by
    rw [← Complex.real_smul]
    exact A.toAlternatingMap.map_vecCons_smul ![w] c x
  have hsw : ∀ x y : EM, A ![x, y] = -A ![y, x] := fun x y => by
    have h := A.map_swap ![y, x] (i := 0) (j := 1) (by decide)
    have he : (![y, x] ∘ Equiv.swap (0 : Fin 2) 1) = ![x, y] := by
      funext i; fin_cases i <;> rfl
    rw [he] at h
    exact h
  have hz : ∀ x : EM, A ![x, x] = 0 := fun x =>
    A.map_eq_zero_of_eq ![x, x] (i := 0) (j := 1) rfl (by decide)
  have h1 : A ![v, w] = (v 0 : ℂ) * A ![e₀, w] + (v 1 : ℂ) * A ![e₁, w] := by
    conv_lhs => rw [eq_single_add' v]
    rw [hl, hs, hs]
  have h2 : ∀ x : EM, A ![x, w] = -((w 0 : ℂ) * A ![e₀, x] + (w 1 : ℂ) * A ![e₁, x]) := by
    intro x
    rw [hsw x w]
    conv_lhs => rw [eq_single_add' w]
    rw [hl, hs, hs]
  rw [h1, h2 e₀, h2 e₁, hz, hz, hsw e₁ e₀, det2]
  push_cast
  ring

/-- The `2`-form `ψ̄ ∧ ψ` of a real linear map `L : ℝ² → ℂ`. -/
def omega (L : EM →L[ℝ] ℂ) (v w : EM) : ℂ := conj (L v) * L w - conj (L w) * L v

theorem omega_apply (L : EM →L[ℝ] ℂ) (v w : EM) :
    omega L v w = (det2 v w : ℂ) * omega L e₀ e₁ := by
  have hL : ∀ x : EM, L x = (x 0 : ℂ) * L e₀ + (x 1 : ℂ) * L e₁ := fun x => by
    conv_lhs => rw [eq_single_add' x]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  simp only [omega, det2]
  rw [hL v, hL w]
  simp only [map_add, map_mul, Complex.conj_ofReal]
  push_cast
  ring

/-- `ψ̄ ∧ ψ ≠ 0` for an injective real linear map `ℝ² → ℂ`. -/
theorem omega_ne_zero (L : EM →L[ℝ] ℂ) (hL : ∀ v, v ≠ 0 → L v ≠ 0) : omega L e₀ e₁ ≠ 0 := by
  intro h0
  set a := L e₀
  set b := L e₁
  have ha : a ≠ 0 := hL e₀ (by
    intro h; have := congrArg (fun u : EM => u 0) h; simp at this)
  set t := conj a * b
  have ht : conj t = t := by
    have : t - conj t = 0 := by
      simpa [omega, t, a, b, map_mul, mul_comm] using h0
    exact (sub_eq_zero.mp this).symm
  have htr : (t.re : ℂ) = t := Complex.conj_eq_iff_re.mp ht
  have hna : (Complex.normSq a : ℂ) ≠ 0 := by
    exact_mod_cast (Complex.normSq_pos.mpr ha).ne'
  have hb : b = ((t.re / Complex.normSq a : ℝ) : ℂ) * a := by
    have hmul : a * t = (Complex.normSq a : ℂ) * b := by
      rw [show t = conj a * b from rfl, ← Complex.mul_conj]
      ring
    symm
    calc ((t.re / Complex.normSq a : ℝ) : ℂ) * a = t * a / (Complex.normSq a : ℂ) := by
          push_cast; rw [htr]; ring
      _ = b := by rw [div_eq_iff hna, mul_comm t a, hmul]; ring
  set c : ℝ := t.re / Complex.normSq a
  have hv : c • e₀ - e₁ ≠ 0 := by
    intro h; have := congrArg (fun u : EM => u 1) h; simp at this
  apply hL _ hv
  rw [map_sub, map_smul, Complex.real_smul]
  change (c : ℂ) * a - b = 0
  rw [hb, sub_self]

/-! ### The standard `∂̄`-premise -/

section Construction

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

variable (Jf : X → EM →L[ℝ] EM)

/-- `∂̄u (v) = (du(v) + i du(J v)) / 2`. -/
def dbar (u : X → ℂ) (q : X) (v : EM) : ℂ :=
  (cDeriv (I := I₂) u q v + Complex.I * cDeriv (I := I₂) u q (Jf q v)) / 2

/-- A complex `1`-form of type `(0,1)` for `Jf`: `β (J v) = −i · β v`. -/
def IsTypeZeroOne (β : RoughForm I₂ X ℂ 1) : Prop :=
  ∀ q v, ev1 β q (Jf q v) = -Complex.I * ev1 β q v

/-- **Input I1, standard form (compactly supported Dolbeault solvability).** For every smooth
`(0,1)`-form `β` vanishing outside a compact set there is a smooth `u` with `∂̄u = β`. -/
def DbarSolvable : Prop :=
  ∀ β : RoughForm I₂ X ℂ 1, IsSmoothForm I₂ ∞ β → IsTypeZeroOne Jf β →
    (∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, β q = 0) →
    ∃ u : X → ℂ, ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ u ∧ ∀ q v, dbar Jf u q v = ev1 β q v

variable {Jf}

/-- The pointwise complex conjugate of a complex `1`-form. -/
def conjForm (ψ : RoughForm I₂ X ℂ 1) : RoughForm I₂ X ℂ 1 :=
  fun q => (Complex.conjCLE : ℂ →L[ℝ] ℂ).compContinuousAlternatingMap (ψ q)

/-- The ratio `σ / (ψ̄ ∧ ψ)` of a complex `2`-form by `ψ̄ ∧ ψ`, read on the frame `e₀, e₁`. -/
def ratio (ψ : RoughForm I₂ X ℂ 1) (σ : RoughForm I₂ X ℂ 2) (q : X) : ℂ :=
  ev2 σ q e₀ e₁ / omega (ev1Lin ψ q) e₀ e₁

/-- The `(0,1)`-form `β = (σ / (ψ̄ ∧ ψ)) ψ̄`, solving `β ∧ ψ = σ`. -/
def betaOf (ψ : RoughForm I₂ X ℂ 1) (σ : RoughForm I₂ X ℂ 2) : RoughForm I₂ X ℂ 1 :=
  fun q => ratio ψ σ q • conjForm ψ q

omit [IsManifold I₂ ∞ X] in
theorem betaOf_apply (ψ : RoughForm I₂ X ℂ 1) (σ : RoughForm I₂ X ℂ 2) (q : X)
    (v : Fin 1 → EM) : betaOf ψ σ q v = ratio ψ σ q * conj (ψ q v) :=
  rfl

omit [IsManifold I₂ ∞ X] in
theorem ev1_betaOf (ψ : RoughForm I₂ X ℂ 1) (σ : RoughForm I₂ X ℂ 2) (q : X) (v : EM) :
    ev1 (betaOf ψ σ) q v = ratio ψ σ q * conj (ev1 ψ q v) :=
  rfl

omit [IsManifold I₂ ∞ X] in
/-- `β ∧ ψ = σ`. -/
theorem betaOf_wedge {ψ : RoughForm I₂ X ℂ 1} (hnv : IsNowhereVanishing ψ)
    (σ : RoughForm I₂ X ℂ 2) (q : X) (v w : EM) :
    ev1 (betaOf ψ σ) q v * ev1 ψ q w - ev1 (betaOf ψ σ) q w * ev1 ψ q v = ev2 σ q v w := by
  have hne : omega (ev1Lin ψ q) e₀ e₁ ≠ 0 :=
    omega_ne_zero _ fun v hv => by rw [ev1Lin_apply]; exact hnv q v hv
  have h1 : ev1 (betaOf ψ σ) q v * ev1 ψ q w - ev1 (betaOf ψ σ) q w * ev1 ψ q v =
      ratio ψ σ q * omega (ev1Lin ψ q) v w := by
    simp only [ev1_betaOf, omega, ev1Lin_apply]
    ring
  have h2 : ev2 σ q v w = (det2 v w : ℂ) * ev2 σ q e₀ e₁ := alt2_apply (σ q) v w
  rw [h1, omega_apply, ratio, h2]
  field_simp

omit [IsManifold I₂ ∞ X] in
theorem isTypeZeroOne_betaOf {ψ : RoughForm I₂ X ℂ 1} (hcr : IsTypeOneZero Jf ψ)
    (σ : RoughForm I₂ X ℂ 2) : IsTypeZeroOne Jf (betaOf ψ σ) := fun q v => by
  rw [ev1_betaOf, ev1_betaOf, hcr, map_mul, Complex.conj_I]
  ring

omit [IsManifold I₂ ∞ X] in
theorem betaOf_eq_zero {ψ : RoughForm I₂ X ℂ 1} {σ : RoughForm I₂ X ℂ 2} {q : X}
    (hq : σ q = 0) : betaOf ψ σ q = 0 := by
  have : ratio ψ σ q = 0 := by
    simp [ratio, ev2, hq]
  ext v
  exact (betaOf_apply ψ σ q v).trans (by rw [this, zero_mul]; rfl)

end Construction

/-! ### Smoothness of `β` -/

section Smooth

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

omit [IsManifold I₂ ∞ X] in
theorem contMDiffAt_mul' {g h : X → ℂ} {x : X} (hg : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ g x)
    (hh : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ h x) : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => g y * h y) x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt (hg.prodMk_space hh)

omit [IsManifold I₂ ∞ X] in
theorem contMDiffAt_div' {g h : X → ℂ} {x : X} (hg : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ g x)
    (hh : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ h x) (hx : h x ≠ 0) :
    ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => g y / h y) x := by
  have hi : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => (h y)⁻¹) x :=
    ((contDiffAt_inv ℂ hx).restrict_scalars ℝ).comp_contMDiffAt hh
  simpa only [div_eq_mul_inv] using contMDiffAt_mul' hg hi

omit [IsManifold I₂ ∞ X] in
theorem contMDiffAt_conj' {g : X → ℂ} {x : X} (hg : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ g x) :
    ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => conj (g y)) x :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffAt.comp_contMDiffAt hg

/-- `σ / (ψ̄ ∧ ψ)` is smooth for smooth `σ` and a smooth nowhere-vanishing `ψ`. -/
theorem contMDiff_ratio {ψ : RoughForm I₂ X ℂ 1} (hψ : IsSmoothForm I₂ ∞ ψ)
    (hnv : IsNowhereVanishing ψ) {σ : RoughForm I₂ X ℂ 2} (hσ : IsSmoothForm I₂ ∞ σ) :
    ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ (ratio ψ σ) := by
  intro x
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply] at hψ hσ
  have hA := hψ x ![e₀]
  have hB := hψ x ![e₁]
  have hN := hσ x ![e₀, e₁]
  set e := trivializationAt EM (TangentSpace I₂ : X → Type) x with he
  set T : ∀ y : X, EM →L[ℝ] EM := fun y => e.symmL ℝ y with hTdef
  have hTinj : ∀ y ∈ e.baseSet, ∀ v : EM, v ≠ 0 → T y v ≠ 0 := fun y hy v hv h => hv (by
    rw [← e.continuousLinearMapAt_symmL (R := ℝ) hy v]
    exact (congrArg (e.continuousLinearMapAt ℝ y) h).trans (map_zero _))
  have h1 : ∀ (y : X) (a : EM), (T y ∘ ![a]) = ![T y a] := fun y a => by
    funext i; fin_cases i; rfl
  have h2 : ∀ (y : X) (a b : EM), (T y ∘ ![a, b]) = ![T y a, T y b] := fun y a b => by
    funext i; fin_cases i <;> rfl
  set A : X → ℂ := fun y => ψ y (T y ∘ ![e₀]) with hAdef
  set B : X → ℂ := fun y => ψ y (T y ∘ ![e₁]) with hBdef
  set N : X → ℂ := fun y => σ y (T y ∘ ![e₀, e₁]) with hNdef
  have hAe : ∀ y, A y = ev1Lin ψ y (T y e₀) := fun y => by
    rw [ev1Lin_apply]; exact congrArg (ψ y) (h1 y e₀)
  have hBe : ∀ y, B y = ev1Lin ψ y (T y e₁) := fun y => by
    rw [ev1Lin_apply]; exact congrArg (ψ y) (h1 y e₁)
  have hNe : ∀ y, N y = (det2 (T y e₀) (T y e₁) : ℂ) * ev2 σ y e₀ e₁ := fun y => by
    exact (congrArg (σ y) (h2 y e₀ e₁)).trans (alt2_apply (σ y) _ _)
  set D : X → ℂ := fun y => conj (A y) * B y - conj (B y) * A y with hDdef
  have hD : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ D x :=
    (contMDiffAt_mul' (contMDiffAt_conj' hA) hB).sub (contMDiffAt_mul' (contMDiffAt_conj' hB) hA)
  have hDe : ∀ y, D y = (det2 (T y e₀) (T y e₁) : ℂ) * omega (ev1Lin ψ y) e₀ e₁ := fun y => by
    rw [← omega_apply]
    simp only [hDdef, hAe, hBe, omega]
  have hDne : ∀ y ∈ e.baseSet, D y ≠ 0 := fun y hy => by
    have := omega_ne_zero ((ev1Lin ψ y).comp (T y)) fun v hv => by
      rw [ContinuousLinearMap.comp_apply, ev1Lin_apply]
      exact hnv y _ (hTinj y hy v hv)
    simpa only [hDdef, hAe, hBe, omega, ContinuousLinearMap.comp_apply] using this
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt EM (TangentSpace I₂ : X → Type) x
  refine (contMDiffAt_div' hN hD (hDne x hx)).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
  have hne := hDne y hy
  rw [hDe] at hne
  have hdet : (det2 (T y e₀) (T y e₁) : ℂ) ≠ 0 := left_ne_zero_of_mul hne
  show ratio ψ σ y = N y / D y
  rw [ratio, hNe, hDe, mul_div_mul_left _ _ hdet]

/-- `β = (σ / (ψ̄ ∧ ψ)) ψ̄` is smooth. -/
theorem isSmoothForm_betaOf {ψ : RoughForm I₂ X ℂ 1} (hψ : IsSmoothForm I₂ ∞ ψ)
    (hnv : IsNowhereVanishing ψ) {σ : RoughForm I₂ X ℂ 2} (hσ : IsSmoothForm I₂ ∞ σ) :
    IsSmoothForm I₂ ∞ (betaOf ψ σ) := by
  have hr := contMDiff_ratio hψ hnv hσ
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply] at hψ ⊢
  intro x v
  exact contMDiffAt_mul' (hr x) (contMDiffAt_conj' (hψ x v))

variable {Jf : X → EM →L[ℝ] EM}

/-- **Standard I1 ⟹ frame I1.** Compactly supported solvability of `∂̄u = β` for smooth
`(0,1)`-forms gives the frame form `du ∧ ψ = σ`: apply it to `β = (σ / (ψ̄ ∧ ψ)) ψ̄`, and use
`du = ∂u + ∂̄u` with `∂u ∧ ψ = 0`. -/
theorem dbarFrameSolvable_of_dbarSolvable (hJ : ∀ q v, Jf q (Jf q v) = -v)
    (hD : DbarSolvable Jf) : DbarFrameSolvable Jf := by
  intro ψ hψ σ hσ hσK
  obtain ⟨hs, hcr, hnv⟩ := hψ
  obtain ⟨K, hK, hσK⟩ := hσK
  obtain ⟨u, hu, hdu⟩ := hD (betaOf ψ σ) (isSmoothForm_betaOf hs hnv hσ)
    (isTypeZeroOne_betaOf hcr σ) ⟨K, hK, fun q hq => betaOf_eq_zero (hσK q hq)⟩
  refine ⟨u, hu, fun q v w => ?_⟩
  set A := cDeriv (I := I₂) u q with hAdef
  let P : EM →L[ℝ] ℂ := (1 / 2 : ℂ) • (A - Complex.I • A.comp (Jf q))
  have hP : ∀ v, P v = (A v - Complex.I * A (Jf q v)) / 2 := fun v => by
    simp only [P, smul_apply, sub_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  have hPcr : ∀ v, P (Jf q v) = Complex.I * P v := fun v => by
    rw [hP, hP, hJ, map_neg]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hAv : ∀ v, A v = P v + ev1 (betaOf ψ σ) q v := fun v => by
    rw [← hdu, hP, dbar]
    ring
  have hz := mul_sub_mul_eq_zero_of_cr (hJ q) hPcr (β := ev1Lin ψ q)
    (fun v => by simp only [ev1Lin_apply]; exact hcr q v) v w
  simp only [ev1Lin_apply] at hz
  have hw := betaOf_wedge hnv σ q v w
  rw [hAv v, hAv w]
  linear_combination hz + hw

end Smooth

/-! ### P3 on the punctured double from the standard `∂̄`-premise -/

namespace GNChain

open SurfaceDouble SurfaceExtension GNIntegrate.GNChain

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M]

/-- **P3 from the standard I1, I2 and T** on the punctured double. -/
theorem p3_of_dbar_I2_T (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (h1 : DbarSolvable (doubleJ b J)) (h2 : HolOneFormZerosCompact (doubleJ b J))
    (hT : ZeroCancellationPremise (doubleJ b J)) :
    P3 d b J :=
  exists_holomorphic_nowhereVanishing_of_I1_I2_T (fun q v => hJ q.val v)
    (dbarFrameSolvable_of_dbarSolvable (fun q v => hJ q.val v) h1) h2 hT

end GNChain

end PLaplaceGenus.GNIntegrate.GNNonvanishing

#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.alt2_apply
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.omega_apply
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.omega_ne_zero
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.betaOf_wedge
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.isTypeZeroOne_betaOf
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.contMDiff_ratio
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.isSmoothForm_betaOf
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.dbarFrameSolvable_of_dbarSolvable
#print axioms PLaplaceGenus.GNIntegrate.GNNonvanishing.GNChain.p3_of_dbar_I2_T
