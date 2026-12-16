import GNNonvanishing
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Gunning–Narasimhan E3, input T: the zeros of a holomorphic `1`-form

Local structure of a holomorphic `1`-form `η` (`IsHolomorphicOneForm Jf η`: smooth, closed,
type `(1,0)`) in a Cauchy–Riemann coordinate `e` (`IsCRCoord Jf e`: a chart into `ℂ`,
smooth with smooth inverse, `de ∘ J = i · de`).

* `ev1_eq_coeff_mul`: `η = c(e) · de` on the chart, with the coefficient
  `coeff η e w = η_{e⁻¹ w}(d(e⁻¹)_w 1)`;
* `analyticOnNhd_coeff`: the coefficient is analytic on the chart target (it is locally the
  complex derivative of `F ∘ e⁻¹` for a local primitive `F` of `η`);
* `eventually_ne_zero_of_connected`: on a connected surface with Cauchy–Riemann coordinates
  around every point, the zeros of a holomorphic `1`-form which is not identically zero are
  isolated (identity theorem);
* `finite_zeros`: if moreover `η` is nonzero outside a compact set, it has finitely many
  zeros;
* `exists_pow_mul_coeff`: at each zero the coefficient is `(w - e q)^m · u(w)` with `u`
  analytic and `u (e q) ≠ 0`.
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNZeroCancel

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X]
variable {Jf : X → EM →L[ℝ] EM}

variable (Jf) in
/-- A **Cauchy–Riemann coordinate** for `Jf`: a chart into `ℂ`, smooth with smooth inverse,
whose derivative satisfies `de ∘ J = i · de`. -/
structure IsCRCoord (e : OpenPartialHomeomorph X ℂ) : Prop where
  contMDiffOn : ContMDiffOn I₂ 𝓘(ℝ, ℂ) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) I₂ ∞ e.symm e.target
  cr : ∀ x ∈ e.source, ∀ v : EM,
    cDeriv (I := I₂) e x (Jf x v) = Complex.I * cDeriv (I := I₂) e x v

variable (Jf) in
/-- Every point lies in a Cauchy–Riemann coordinate. -/
def HasCRCoords : Prop :=
  ∀ q : X, ∃ e : OpenPartialHomeomorph X ℂ, q ∈ e.source ∧ IsCRCoord Jf e

/-- `η` vanishes at `q`. -/
def IsZeroAt (η : RoughForm I₂ X ℂ 1) (q : X) : Prop := ∀ v : EM, ev1 η q v = 0

namespace IsCRCoord

variable {e : OpenPartialHomeomorph X ℂ}

theorem mdifferentiableAt (he : IsCRCoord Jf e) {x : X} (hx : x ∈ e.source) :
    MDifferentiableAt I₂ 𝓘(ℝ, ℂ) e x :=
  (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)

theorem mdifferentiableAt_symm (he : IsCRCoord Jf e) {z : ℂ} (hz : z ∈ e.target) :
    MDifferentiableAt 𝓘(ℝ, ℂ) I₂ e.symm z :=
  (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)

theorem cDeriv_mfderiv_symm (he : IsCRCoord Jf e) {z : ℂ} (hz : z ∈ e.target) (w : ℂ) :
    cDeriv (I := I₂) e (e.symm z) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) w) = w := by
  have hx : e.symm z ∈ e.source := e.map_target hz
  have hcomp := mfderiv_comp z (he.mdifferentiableAt hx) (he.mdifferentiableAt_symm hz)
  have hid : (e ∘ e.symm) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun z' hz' => e.right_inv hz'
  have h := hid.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
  rw [hcomp, mfderiv_id] at h
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h

theorem mfderiv_symm_cDeriv (he : IsCRCoord Jf e) {z : ℂ} (hz : z ∈ e.target) (v : EM) :
    (mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) (cDeriv (I := I₂) e (e.symm z) v) = v := by
  have hx : e.symm z ∈ e.source := e.map_target hz
  have hez : e (e.symm z) = z := e.right_inv hz
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℂ) I₂ e.symm (e (e.symm z)) := by
    rw [hez]; exact he.mdifferentiableAt_symm hz
  have hcomp := mfderiv_comp (e.symm z) hsymm (he.mdifferentiableAt hx)
  have hid : (e.symm ∘ e) =ᶠ[𝓝 (e.symm z)] id :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun x' hx' => e.left_inv hx'
  have h := hid.mfderiv_eq (I := I₂) (I' := I₂)
  rw [hcomp, mfderiv_id] at h
  have h' := congrArg (fun L : EM →L[ℝ] EM => L v) h
  simp only [comp_apply] at h'
  rw [hez] at h'
  exact h'

/-- The inverse of a Cauchy–Riemann coordinate intertwines `i` with `J`. -/
theorem mfderiv_symm_I_mul (he : IsCRCoord Jf e) {z : ℂ} (hz : z ∈ e.target) (w : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) (Complex.I * w) =
      Jf (e.symm z) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) w) := by
  set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z
  have hTS : ∀ u, cDeriv (I := I₂) e (e.symm z) (S u) = u := he.cDeriv_mfderiv_symm hz
  have hST : ∀ v, S (cDeriv (I := I₂) e (e.symm z) v) = v := he.mfderiv_symm_cDeriv hz
  have hcr := he.cr _ (e.map_target hz) (S w)
  rw [hTS] at hcr
  rw [← hcr]
  exact hST _

end IsCRCoord

/-! ### The coefficient of a `(1,0)`-form in a Cauchy–Riemann coordinate -/

/-- The coefficient of `η` in the coordinate `e`: `η = coeff η e (e x) · de`. -/
def coeff (η : RoughForm I₂ X ℂ 1) (e : OpenPartialHomeomorph X ℂ) (w : ℂ) : ℂ :=
  ev1 η (e.symm w) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm w : ℂ →L[ℝ] EM) (1 : ℂ))

/-- A `J`-complex-linear real form on `ℂ`, read through an `ℝ`-linear `S` intertwining `i`
and `J`, is multiplication by its value on `1`. -/
theorem ev1_comp_eq_mul {η : RoughForm I₂ X ℂ 1} {y : X}
    (hcr : ∀ v, ev1 η y (Jf y v) = Complex.I * ev1 η y v) (S : ℂ →L[ℝ] EM)
    (hS : S Complex.I = Jf y (S 1)) (a : ℂ) :
    ev1 η y (S a) = a * ev1 η y (S 1) := by
  have ha : a = (a.re : ℝ) • (1 : ℂ) + (a.im : ℝ) • Complex.I := by
    apply Complex.ext <;> simp
  have hlin : ev1 η y (S a) = (a.re : ℝ) • ev1 η y (S 1) + (a.im : ℝ) • ev1 η y (S Complex.I) := by
    conv_lhs => rw [ha]
    rw [map_add, map_smul, map_smul, ← ev1Lin_apply, map_add, map_smul, map_smul,
      ev1Lin_apply, ev1Lin_apply]
  rw [hlin, hS, hcr]
  conv_rhs => rw [ha]
  simp only [Complex.real_smul]
  ring

theorem ev1_eq_coeff_mul {η : RoughForm I₂ X ℂ 1}
    (hcr : ∀ q v, ev1 η q (Jf q v) = Complex.I * ev1 η q v)
    {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) {x : X} (hx : x ∈ e.source) (v : EM) :
    ev1 η x v = coeff η e (e x) * cDeriv (I := I₂) e x v := by
  have hz : e x ∈ e.target := e.map_source hx
  have hxx : e.symm (e x) = x := e.left_inv hx
  set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm (e x)
  have hS : S Complex.I = Jf x (S 1) := by
    have := he.mfderiv_symm_I_mul hz 1
    rw [mul_one, hxx] at this
    exact this
  have hv : S (cDeriv (I := I₂) e x v) = v := by
    have := he.mfderiv_symm_cDeriv hz v
    rwa [hxx] at this
  have key := ev1_comp_eq_mul (hcr x) S hS (cDeriv (I := I₂) e x v)
  rw [hv] at key
  rw [key, coeff, hxx, mul_comm]
  rfl

theorem isZeroAt_iff_coeff {η : RoughForm I₂ X ℂ 1}
    (hcr : ∀ q v, ev1 η q (Jf q v) = Complex.I * ev1 η q v)
    {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) {x : X} (hx : x ∈ e.source) :
    IsZeroAt η x ↔ coeff η e (e x) = 0 := by
  constructor
  · intro h
    have := h ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm (e x) : ℂ →L[ℝ] EM) (1 : ℂ))
    show ev1 η (e.symm (e x)) _ = 0
    rw [e.left_inv hx]
    exact this
  · intro h v
    rw [ev1_eq_coeff_mul hcr he hx, h, zero_mul]

variable [IsManifold I₂ ∞ X] [T2Space X]

/-- A smooth closed complex `1`-form has a smooth primitive near every point. -/
theorem exists_local_primitive {η : RoughForm I₂ X ℂ 1} (hη : IsSmoothForm I₂ ∞ η)
    (hcl : mextDeriv η = 0) (x : X) :
    ∃ F : X → ℂ, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ F ∧
      ∀ y ∈ U, ∀ v, cDeriv (I := I₂) F y v = ev1 η y v := by
  obtain ⟨g, hg, U, hx, hgU⟩ := exists_contMDiff_isPrimitiveOn (by simp : 1 ≤ (⊤ : ℕ∞)) hη hcl x
  refine ⟨g, U, hgU.isOpen, hx, hg, fun y hy v => ?_⟩
  have h := mextDeriv_ofFunction_apply (I := I₂) g y v
  rw [hgU.mextDeriv_eq y hy] at h
  exact h.symm

/-- **The coefficient is holomorphic.** Near each point of the target it is the complex
derivative of `F ∘ e⁻¹`, `F` a local primitive of `η`. -/
theorem differentiableAt_coeff {η : RoughForm I₂ X ℂ 1} (hη : IsHolomorphicOneForm Jf η)
    {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) {z : ℂ} (hz : z ∈ e.target) :
    DifferentiableAt ℂ (coeff η e) z := by
  obtain ⟨F, U, hU, hxU, hF, hdF⟩ := exists_local_primitive hη.1 hη.2.1 (e.symm z)
  set W : Set ℂ := e.target ∩ e.symm ⁻¹' U
  have hW : IsOpen W := e.isOpen_inter_preimage_symm hU
  have hzW : z ∈ W := ⟨hz, hxU⟩
  set G : ℂ → ℂ := F ∘ e.symm
  -- on `W`, `G` is complex differentiable with derivative `coeff η e`
  have hG : ∀ w ∈ W, HasDerivAt G (coeff η e w) w := by
    intro w hw
    have h1 := he.mdifferentiableAt_symm hw.1
    have hFd : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) F (e.symm w) :=
      (hF (e.symm w)).mdifferentiableAt (by simp)
    have h2 := hFd.comp w h1
    have hdr : DifferentiableAt ℝ G w := mdifferentiableAt_iff_differentiableAt.mp h2
    have hcomp := mfderiv_comp w hFd h1
    set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm w
    have hval (u : ℂ) : fderiv ℝ G w u = ev1 η (e.symm w) (S u) := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp
      rw [mfderiv_eq_fderiv] at this
      exact this.trans (hdF _ hw.2 _)
    have hS : S Complex.I = Jf (e.symm w) (S 1) := by
      have := he.mfderiv_symm_I_mul hw.1 1
      rwa [mul_one] at this
    have hI : fderiv ℝ G w Complex.I = Complex.I • fderiv ℝ G w 1 := by
      rw [hval, hval, smul_eq_mul, hS, hη.2.2]
    let K := (fderiv ℝ G w).complexOfReal hI
    have hK : K.restrictScalars ℝ = fderiv ℝ G w := rfl
    have hFD := hasFDerivAt_of_restrictScalars ℝ hdr.hasFDerivAt hK
    have hK1 : K 1 = coeff η e w := by
      change fderiv ℝ G w 1 = _
      rw [hval]; rfl
    have := hFD.hasDerivAt
    rwa [hK1] at this
  have hGd : DifferentiableOn ℂ G W := fun w hw => (hG w hw).differentiableAt.differentiableWithinAt
  have hderiv : DifferentiableOn ℂ (deriv G) W := hGd.deriv hW
  have heq : deriv G =ᶠ[𝓝 z] coeff η e :=
    Filter.eventuallyEq_of_mem (hW.mem_nhds hzW) fun w hw => (hG w hw).deriv
  exact ((hderiv z hzW).differentiableAt (hW.mem_nhds hzW)).congr_of_eventuallyEq heq.symm

theorem analyticOnNhd_coeff {η : RoughForm I₂ X ℂ 1} (hη : IsHolomorphicOneForm Jf η)
    {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) :
    AnalyticOnNhd ℂ (coeff η e) e.target := by
  have hd : DifferentiableOn ℂ (coeff η e) e.target := fun z hz =>
    (differentiableAt_coeff hη he hz).differentiableWithinAt
  exact hd.analyticOnNhd e.open_target

/-- **Local dichotomy.** At each point a holomorphic `1`-form either vanishes on a
neighborhood, or has no zeros on a punctured neighborhood. -/
theorem eventually_isZeroAt_or_eventually_ne {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) (hC : HasCRCoords Jf) (q : X) :
    (∀ᶠ y in 𝓝 q, IsZeroAt η y) ∨ ∀ᶠ y in 𝓝[≠] q, ¬IsZeroAt η y := by
  obtain ⟨e, hq, he⟩ := hC q
  have hz : e q ∈ e.target := e.map_source hq
  have hcont : ContinuousAt e q := e.continuousAt hq
  have hsrc : ∀ᶠ y in 𝓝 q, y ∈ e.source := e.open_source.mem_nhds hq
  rcases (analyticOnNhd_coeff hη he (e q) hz).eventually_eq_zero_or_eventually_ne_zero with h | h
  · left
    filter_upwards [hsrc, hcont.eventually h] with y hy hy0
    exact (isZeroAt_iff_coeff hη.2.2 he hy).mpr hy0
  · right
    have hT : Tendsto e (𝓝[≠] q) (𝓝[≠] (e q)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin] with y hy hyq
      exact fun h' => hyq (e.injOn hy hq h')
    filter_upwards [nhdsWithin_le_nhds hsrc, hT.eventually h] with y hy hy0
    exact fun h' => hy0 ((isZeroAt_iff_coeff hη.2.2 he hy).mp h')

/-- **Identity theorem.** On a connected surface with Cauchy–Riemann coordinates, a
holomorphic `1`-form which is not identically zero vanishes on no open set. -/
theorem not_eventually_isZeroAt [ConnectedSpace X] {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) (hC : HasCRCoords Jf) (hne : ∃ q v, ev1 η q v ≠ 0)
    (q : X) : ¬∀ᶠ y in 𝓝 q, IsZeroAt η y := by
  set A : Set X := {q | ∀ᶠ y in 𝓝 q, IsZeroAt η y}
  have hAo : IsOpen A := isOpen_iff_mem_nhds.mpr fun q hq => hq.eventually_nhds
  have hAc : IsClosed A := by
    refine isClosed_iff_clusterPt.mpr fun q hq => ?_
    by_cases hqA : q ∈ A
    · exact hqA
    rcases eventually_isZeroAt_or_eventually_ne hη hC q with h | h
    · exact h
    · exfalso
      have hfreq : ∃ᶠ y in 𝓝[≠] q, y ∈ A := by
        rw [Filter.frequently_iff]
        intro U hU
        obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hU
        have := (clusterPt_principal_iff_frequently.mp hq).and_eventually hV
        obtain ⟨y, hyA, hyV⟩ := this.exists
        exact ⟨y, hVU ⟨hyV, fun hyq => hqA (hyq ▸ hyA)⟩, hyA⟩
      obtain ⟨y, hy1, hy2⟩ := (hfreq.and_eventually h).exists
      exact hy2 hy1.self_of_nhds
  rcases isClopen_iff.mp ⟨hAc, hAo⟩ with h | h
  · intro hq
    exact (show q ∈ (∅ : Set X) from h ▸ hq)
  · exfalso
    obtain ⟨q', v, hv⟩ := hne
    exact hv ((show q' ∈ A from h ▸ mem_univ q').self_of_nhds v)

/-- **Isolated zeros.** On a connected surface with Cauchy–Riemann coordinates, a holomorphic
`1`-form which is not identically zero has isolated zeros. -/
theorem eventually_ne_zero_of_connected [ConnectedSpace X] {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) (hC : HasCRCoords Jf) (hne : ∃ q v, ev1 η q v ≠ 0)
    (q : X) : ∀ᶠ y in 𝓝[≠] q, ¬IsZeroAt η y :=
  (eventually_isZeroAt_or_eventually_ne hη hC q).resolve_left
    (not_eventually_isZeroAt hη hC hne q)

/-- A neighborhood of `q` containing no zero other than `q`. -/
theorem exists_nhds_isZeroAt_subset [ConnectedSpace X] {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) (hC : HasCRCoords Jf) (hne : ∃ q v, ev1 η q v ≠ 0)
    (q : X) : ∃ U ∈ 𝓝 q, ∀ y ∈ U, IsZeroAt η y → y = q := by
  have h := eventually_ne_zero_of_connected hη hC hne q
  obtain ⟨U, hU, hUq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  refine ⟨U, hU, fun y hy hz => ?_⟩
  by_contra hyq
  exact hUq ⟨hy, hyq⟩ hz

/-- **Finitely many zeros.** A holomorphic `1`-form, not identically zero and nonzero outside
a compact set, on a connected surface with Cauchy–Riemann coordinates, has finitely many
zeros, all in the compact set. -/
theorem finite_zeros [ConnectedSpace X] {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) (hC : HasCRCoords Jf) (hne : ∃ q v, ev1 η q v ≠ 0)
    {K : Set X} (hK : IsCompact K) (hKη : ∀ q ∉ K, ∀ v, v ≠ 0 → ev1 η q v ≠ 0) :
    {q | IsZeroAt η q}.Finite ∧ {q | IsZeroAt η q} ⊆ K := by
  have he : (e₀ : EM) ≠ 0 := by
    intro h; have := congrArg (fun u : EM => u 0) h; simp at this
  have hsub : {q | IsZeroAt η q} ⊆ K := fun q hq => by
    by_contra hqK
    exact hKη q hqK e₀ he (hq e₀)
  choose U hU hUq using exists_nhds_isZeroAt_subset hη hC hne
  obtain ⟨t, -, htK⟩ := hK.elim_nhds_subcover U fun q _ => hU q
  refine ⟨t.finite_toSet.subset fun q hq => ?_, hsub⟩
  obtain ⟨y, hy, hqy⟩ := mem_iUnion₂.mp (htK (hsub hq))
  rw [hUq y q hqy hq]
  exact hy

/-- **Order of a zero.** In a Cauchy–Riemann coordinate at any point, the coefficient of
`η` is `(w - e q)^m · u(w)` near `e q` with `u` analytic and `u (e q) ≠ 0`; `m = 0` exactly
when `q` is not a zero. -/
theorem exists_pow_mul_coeff [ConnectedSpace X] {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) (hC : HasCRCoords Jf) (hne : ∃ q v, ev1 η q v ≠ 0)
    {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) {q : X} (hq : q ∈ e.source) :
    ∃ m : ℕ, ∃ u : ℂ → ℂ, AnalyticAt ℂ u (e q) ∧ u (e q) ≠ 0 ∧
      ∀ᶠ w in 𝓝 (e q), coeff η e w = (w - e q) ^ m * u w := by
  have hz : e q ∈ e.target := e.map_source hq
  have han := analyticOnNhd_coeff hη he (e q) hz
  have hnot : ¬∀ᶠ w in 𝓝 (e q), coeff η e w = 0 := by
    intro h
    -- then `η` vanishes on a neighborhood of `q`, against the identity theorem
    apply not_eventually_isZeroAt hη hC hne q
    filter_upwards [e.open_source.mem_nhds hq, (e.continuousAt hq).eventually h] with y hy hy0
    exact (isZeroAt_iff_coeff hη.2.2 he hy).mpr hy0
  obtain ⟨m, u, hu, hu0, hequ⟩ := han.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hnot
  exact ⟨m, u, hu, hu0, hequ.mono fun w hw => by rw [hw, smul_eq_mul]⟩

end PLaplaceGenus.GNIntegrate.GNZeroCancel

#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.ev1_eq_coeff_mul
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.analyticOnNhd_coeff
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.not_eventually_isZeroAt
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.eventually_ne_zero_of_connected
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.finite_zeros
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.exists_pow_mul_coeff
