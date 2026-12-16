import GNZeroCancelLocal
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Gunning–Narasimhan E3, input T: zero cancellation from a smooth divisor function

`ZeroCancellationPremise Jf` (input **T** of `GNNonvanishing`) asks, for a holomorphic
`1`-form `η ≢ 0` which is nonzero outside a compact set, for a factorization `η = g ψ` with
`ψ` a smooth frame of type `(1,0)` and `g` smooth, holomorphic and zero-free outside a
compact set.

By `GNZeroCancelLocal`, on a connected surface with Cauchy–Riemann coordinates, `η` has
finitely many zeros `z`, and in a coordinate `e` at `z` its coefficient is
`(w - e z)^{m z} · a(w)` with `a (e z) ≠ 0`. What remains is purely about functions:

* `DivisorFunctionPremise Jf`: for every finite set `Z` and multiplicities `m`, a smooth `g`
  which is zero-free off `Z`, holomorphic outside a compact set, and equal to
  `(e - e z)^{m z} · u` near each `z ∈ Z` (for every Cauchy–Riemann coordinate `e` at `z`),
  with `u` smooth at `z` and `u z ≠ 0`. (Classically: the line bundle of the divisor
  `∑ m z · z` is smoothly trivial on the open surface, with a trivialization holomorphic at
  infinity; Forster §26 / Gunning–Narasimhan: the degree is pushed to the end.)

## Main result
* `zeroCancellationPremise_of_divisorFunction`: `HasCRCoords Jf` and
  `DivisorFunctionPremise Jf` give `ZeroCancellationPremise Jf` on a connected Hausdorff
  surface. The frame is `ψ = η / g` off the zeros and `(a ∘ e)/u · de` at a zero.
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNZeroCancel

open GNNonvanishing

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X]
variable {Jf : X → EM →L[ℝ] EM}

variable (Jf) in
/-- **Smooth divisor functions.** For every finite set `Z` of points with multiplicities `m`
there is a smooth function `g`, zero-free off `Z`, holomorphic outside a compact set, and
equal to `(e - e z)^{m z} · u` near each `z ∈ Z`, for every Cauchy–Riemann coordinate `e`
at `z`, with `u` smooth at `z` and `u z ≠ 0`. -/
def DivisorFunctionPremise : Prop :=
  ∀ (Z : Finset X) (m : X → ℕ), ∃ g : X → ℂ, ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ g ∧
    (∀ q ∉ Z, g q ≠ 0) ∧
    (∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, ∀ v,
      cDeriv (I := I₂) g q (Jf q v) = Complex.I * cDeriv (I := I₂) g q v) ∧
    ∀ z ∈ Z, ∀ e : OpenPartialHomeomorph X ℂ, IsCRCoord Jf e → z ∈ e.source →
      ∃ u : X → ℂ, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ u z ∧ u z ≠ 0 ∧
        ∀ᶠ y in 𝓝 z, g y = (e y - e z) ^ m z * u y

/-- A value of a `1`-form is determined by its values on single vectors. -/
theorem alternating_one_ext {A B : EM [⋀^Fin 1]→L[ℝ] ℂ} (h : ∀ v : EM, A ![v] = B ![v]) :
    A = B := by
  ext u
  have hu : u = ![u 0] := by funext i; fin_cases i; rfl
  rw [hu]
  exact h (u 0)

theorem cDeriv_ne_zero {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) {x : X}
    (hx : x ∈ e.source) {v : EM} (hv : v ≠ 0) : cDeriv (I := I₂) e x v ≠ 0 := by
  intro h0
  set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm (e x)
  have hS : S (cDeriv (I := I₂) e (e.symm (e x)) v) = v := he.mfderiv_symm_cDeriv (e.map_source hx) v
  have h0' : cDeriv (I := I₂) e (e.symm (e x)) v = 0 := by rw [e.left_inv hx]; exact h0
  rw [h0', map_zero] at hS
  exact hv hS.symm

/-- Off its zeros a `(1,0)`-form is injective. -/
theorem ev1_ne_zero_of_not_isZeroAt {η : RoughForm I₂ X ℂ 1}
    (hcr : ∀ q v, ev1 η q (Jf q v) = Complex.I * ev1 η q v)
    {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) {x : X} (hx : x ∈ e.source)
    (hη : ¬IsZeroAt η x) {v : EM} (hv : v ≠ 0) : ev1 η x v ≠ 0 := by
  rw [ev1_eq_coeff_mul hcr he hx]
  exact mul_ne_zero (fun h => hη ((isZeroAt_iff_coeff hcr he hx).mpr h)) (cDeriv_ne_zero he hx hv)

theorem cDeriv_eq_of_eqOn {F f : X → ℂ} {W : Set X} (hW : IsOpen W) (hFW : EqOn F f W) {y : X}
    (hy : y ∈ W) : cDeriv (I := I₂) F y = cDeriv (I := I₂) f y := by
  unfold cDeriv
  exact (Filter.eventuallyEq_of_mem (hW.mem_nhds hy) hFW).mfderiv_eq

variable [IsManifold I₂ ∞ X] [T2Space X]

/-- A function smooth on an open set agrees near a point of it with a globally smooth
function (multiply by a smooth bump function). -/
theorem exists_contMDiff_eqOn {s : Set X} (hs : IsOpen s) {f : X → ℂ}
    (hf : ContMDiffOn I₂ 𝓘(ℝ, ℂ) ∞ f s) {z : X} (hz : z ∈ s) :
    ∃ F : X → ℂ, ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ F ∧ ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ EqOn F f W := by
  obtain ⟨φ, -, hφ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I₂) z).mem_iff.mp
    (hs.mem_nhds hz)
  refine ⟨fun x => φ x • f x, contMDiff_of_tsupport fun x hx => ?_, ?_⟩
  · have hxs : x ∈ s := hφ (tsupport_smul_subset_left _ _ hx)
    exact φ.contMDiffAt.smul ((hf x hxs).contMDiffAt (hs.mem_nhds hxs))
  · obtain ⟨W, hW1, hWo, hzW⟩ := eventually_nhds_iff.mp φ.eventuallyEq_one
    exact ⟨W, hWo, hzW, fun x hx => by simp [hW1 x hx]⟩

/-- **T from smooth divisor functions.** On a connected Hausdorff surface with
Cauchy–Riemann coordinates, smooth divisor functions give zero cancellation for every
holomorphic `1`-form which is not identically zero and nonzero outside a compact set. -/
theorem zeroCancellationPremise_of_divisorFunction [ConnectedSpace X] (hC : HasCRCoords Jf)
    (hD : DivisorFunctionPremise Jf) : ZeroCancellationPremise Jf := by
  classical
  intro η hη hne ⟨K, hK, hKη⟩
  obtain ⟨hfin, -⟩ := finite_zeros hη hC hne hK hKη
  set Z : Finset X := hfin.toFinset
  have hZ : ∀ y, y ∈ Z ↔ IsZeroAt η y := fun y => by simp [Z]
  have hC' := hC
  choose E hEq hE using hC'
  choose m a ha ha0 hma using fun q => exists_pow_mul_coeff hη hC hne (hE q) (hEq q)
  obtain ⟨g, hg, hgZ, ⟨K', hK', hgcr⟩, hgloc⟩ := hD Z m
  choose! u hu hu0 hgu using fun q (hq : q ∈ Z) => hgloc q hq (E q) (hE q) (hEq q)
  choose Fb hFb W hW hqW hFW using fun q =>
    exists_contMDiff_eqOn (E q).open_source (hE q).contMDiffOn (hEq q)
  set D : X → RoughForm I₂ X ℂ 1 := fun q => mextDeriv (RoughForm.ofFunction I₂ (Fb q))
  have hDs : ∀ q, IsSmoothForm I₂ ∞ (D q) := fun q =>
    isSmoothForm_mextDeriv (isSmoothForm_ofFunction_iff.mpr (hFb q)) (by simp)
  have hDev : ∀ q y, y ∈ W q → ∀ v, ev1 (D q) y v = cDeriv (I := I₂) (E q) y v := by
    intro q y hy v
    have h := mextDeriv_ofFunction_apply (I := I₂) (Fb q) y v
    have h2 := cDeriv_eq_of_eqOn (hW q) (hFW q) hy
    rw [← h2]
    exact h
  set c : X → X → ℂ := fun q y => a q (E q y) * (u q y)⁻¹
  set ψ : RoughForm I₂ X ℂ 1 := fun y => if y ∈ Z then c y y • D y y else (g y)⁻¹ • η y
  have hψZ : ∀ y ∈ Z, ψ y = c y y • D y y := fun y hy => by simp only [ψ, hy, ↓reduceIte]
  have hψn : ∀ y ∉ Z, ψ y = (g y)⁻¹ • η y := fun y hy => by simp only [ψ, hy, ↓reduceIte]
  -- multiplicities at zeros are positive and `g` vanishes there
  have hm : ∀ q ∈ Z, m q ≠ 0 := by
    intro q hq h0
    have h1 := (hma q).self_of_nhds
    rw [h0, pow_zero, one_mul] at h1
    exact ha0 q ((isZeroAt_iff_coeff hη.2.2 (hE q) (hEq q)).mp ((hZ q).mp hq) ▸ h1.symm)
  have hg0 : ∀ q ∈ Z, g q = 0 := by
    intro q hq
    rw [(hgu q hq).self_of_nhds, sub_self, zero_pow (hm q hq), zero_mul]
  -- the local form of `ψ` near a zero
  have hloc : ∀ x ∈ Z, ∀ᶠ y in 𝓝 x, ψ y = c x y • D x y := by
    intro x hx
    have hS5 : ∀ᶠ y in 𝓝 x, y ∈ Z → y = x := by
      have hcl : IsClosed ((Z : Set X) \ {x}) :=
        (Z.finite_toSet.subset sdiff_subset).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with y hy hyZ
      by_contra hne'
      exact hy ⟨hyZ, hne'⟩
    filter_upwards [(E x).open_source.mem_nhds (hEq x), (hW x).mem_nhds (hqW x), hgu x hx,
      ((E x).continuousAt (hEq x)).eventually (hma x), hS5] with y hy1 hy2 hy3 hy4 hy5
    by_cases hyZ : y ∈ Z
    · have := hy5 hyZ
      subst this
      exact hψZ y hyZ
    · rw [hψn y hyZ]
      apply alternating_one_ext
      intro v
      have hgy : g y ≠ 0 := hgZ y hyZ
      change (g y)⁻¹ * ev1 η y v = c x y * ev1 (D x) y v
      rw [hDev x y hy2, ev1_eq_coeff_mul hη.2.2 (hE x) hy1, hy4]
      rw [hy3] at hgy ⊢
      have hp : (E x y - E x x) ^ m x ≠ 0 := left_ne_zero_of_mul hgy
      have hu' : u x y ≠ 0 := right_ne_zero_of_mul hgy
      simp only [c]
      field_simp
  refine ⟨g, ψ, hg, ⟨?_, ?_, ?_⟩, ?_, K' ∪ (Z : Set X), hK'.union Z.finite_toSet.isCompact,
    fun q hq => ⟨hgZ q fun h => hq (Or.inr h), hgcr q fun h => hq (Or.inl h)⟩⟩
  · -- smoothness
    rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
    intro x v
    have hηr := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp hη.1) x v
    by_cases hx : x ∈ Z
    · have hDr := (isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp (hDs x)) x v
      have hEx : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (E x) x :=
        (hE x).contMDiffOn.contMDiffAt ((E x).open_source.mem_nhds (hEq x))
      have ha' : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => a x (E x y)) x :=
        ((ha x).contDiffAt.restrict_scalars ℝ).comp_contMDiffAt hEx
      have hui : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => (u x y)⁻¹) x :=
        (contDiffAt_inv ℝ (hu0 x hx)).comp_contMDiffAt (hu x hx)
      have hc : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (c x) x :=
        (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt (ha'.prodMk_space hui)
      have hprod := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
        (hc.prodMk_space hDr)
      refine hprod.congr_of_eventuallyEq ?_
      filter_upwards [hloc x hx] with y hy
      rw [hy]
      rfl
    · have hgx : g x ≠ 0 := hgZ x hx
      have hgi : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => (g y)⁻¹) x :=
        (contDiffAt_inv ℝ hgx).comp_contMDiffAt (hg x)
      have hprod := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
        (hgi.prodMk_space hηr)
      refine hprod.congr_of_eventuallyEq ?_
      have hcl : IsClosed (Z : Set X) := Z.finite_toSet.isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
      rw [hψn y hy]
      rfl
  · -- type `(1,0)`
    intro y v
    by_cases hy : y ∈ Z
    · change ev1 (fun y => ψ y) y (Jf y v) = Complex.I * ev1 (fun y => ψ y) y v
      simp only [ev1, hψZ y hy]
      change c y y * ev1 (D y) y (Jf y v) = Complex.I * (c y y * ev1 (D y) y v)
      rw [hDev y y (hqW y), hDev y y (hqW y), (hE y).cr y (hEq y)]
      ring
    · simp only [ev1, hψn y hy]
      change (g y)⁻¹ * ev1 η y (Jf y v) = Complex.I * ((g y)⁻¹ * ev1 η y v)
      rw [hη.2.2]
      ring
  · -- nowhere vanishing
    intro y v hv
    by_cases hy : y ∈ Z
    · simp only [ev1, hψZ y hy]
      change c y y * ev1 (D y) y v ≠ 0
      rw [hDev y y (hqW y)]
      refine mul_ne_zero (mul_ne_zero ?_ (inv_ne_zero (hu0 y hy))) (cDeriv_ne_zero (hE y) (hEq y) hv)
      exact ha0 y
    · simp only [ev1, hψn y hy]
      change (g y)⁻¹ * ev1 η y v ≠ 0
      exact mul_ne_zero (inv_ne_zero (hgZ y hy))
        (ev1_ne_zero_of_not_isZeroAt hη.2.2 (hE y) (hEq y) (fun h => hy ((hZ y).mpr h)) hv)
  · -- factorization
    intro y v
    by_cases hy : y ∈ Z
    · rw [hg0 y hy, zero_mul]
      exact (hZ y).mp hy v
    · simp only [ev1, hψn y hy]
      change ev1 η y v = g y * ((g y)⁻¹ * ev1 η y v)
      rw [← mul_assoc, mul_inv_cancel₀ (hgZ y hy), one_mul]

end PLaplaceGenus.GNIntegrate.GNZeroCancel

#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.exists_contMDiff_eqOn
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.zeroCancellationPremise_of_divisorFunction
