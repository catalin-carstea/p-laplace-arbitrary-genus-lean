import GNPrivateLoops
import DevelopingPrimitiveFromGenerators

/-!
# Gunning–Narasimhan E6: integrating a holomorphic `1`-form with vanishing periods

Stage E6 of the manuscript route (`lem:frame`, TeX lines 1125–1160) for the punctured double
`S = Punctured d b`. A *holomorphic `1`-form* for an almost complex structure `J` is represented
as a complex-valued rough `1`-form `η : RoughForm (𝓡 2) S ℂ 1` (Tau Ceti's differential forms)
which is smooth, closed (`mextDeriv η = 0`) and complex linear for `J`
(`η (J v) = i · η v`). It is *nowhere vanishing* when `η_q` is injective on every tangent plane
(equivalently `η_q ≠ 0`, the forms being complex lines).

* `mextDeriv_fun_smul_apply`: Leibniz rule `d(c η)(v, w) = dc(v) η(w) − dc(w) η(v) + c dη(v, w)`.
* `mul_sub_mul_eq_zero_of_cr`: two `J`-complex-linear forms on the plane have `α ∧ β = 0`.
* `isHolomorphicOneForm_expMul`: `e^h η` is again a holomorphic `1`-form when `h` is a
  holomorphic function (smooth, `dh ∘ J = i · dh`); it is nowhere vanishing with `η`.
* `exists_holomorphic_primitive_of_generatorPeriods` (**E6**): a holomorphic `1`-form whose
  periods vanish on a generating family of based loops is `dF` for a holomorphic `F`.
* `exists_crImmersion_of_generatorPeriods`: if moreover the form is nowhere vanishing,
  `κ = (Re F, Im F)` is a smooth map with injective derivative and the Cauchy–Riemann identity
  for `J`: exactly the body of `GNReadout.GNImmersionPremise` (`planeDeriv` is `mfderiv`).
The typed premises of stages E3 and E5 and the chain on the punctured double are in
`GNIntegrateChain`; the reduction of E5 to a Runge premise is in `GNIntegrateRunge` and
`GNIntegratePeriodMap`.
-/

noncomputable section
open Set Function Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section Leibniz
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

omit [IsManifold I 1 M] in
theorem mfderiv_eq_fderiv_comp_extChartAt_symm {c : M → ℂ} {x : M}
    (hc : MDifferentiableAt I 𝓘(ℝ, ℂ) c x) :
    mfderiv I 𝓘(ℝ, ℂ) c x = fderiv ℝ (c ∘ (extChartAt I x).symm) (extChartAt I x x) ∧
      DifferentiableAt ℝ (c ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  have h1 := hc.mfderiv
  have h2 := hc.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp, I.range_eq_univ, fderivWithin_univ, differentiableWithinAt_univ] at h1 h2
  exact ⟨h1, h2⟩

/-- The derivative of a complex function, as a real linear map on the model space. -/
def cDeriv (c : M → ℂ) (x : M) : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) c x

/-- A complex `1`-form evaluated on one model vector. -/
def ev1 (φ : RoughForm I M ℂ 1) (x : M) (v : E) : ℂ := φ x ![v]

/-- A complex `1`-form at a point, as a real linear map on the model space. -/
def ev1Lin (φ : RoughForm I M ℂ 1) (x : M) : E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ E ℂ (0 : Fin 1)).symm (φ x)

omit [I.Boundaryless] [IsManifold I 1 M] in
theorem ev1Lin_apply (φ : RoughForm I M ℂ 1) (x : M) (v : E) : ev1Lin φ x v = ev1 φ x v := by
  change (φ x) (fun _ => v) = (φ x) ![v]
  congr 1
  funext i
  fin_cases i
  rfl

/-- A complex `2`-form evaluated on two model vectors. -/
def ev2 (ψ : RoughForm I M ℂ 2) (x : M) (v w : E) : ℂ := ψ x ![v, w]

/-- **Leibniz rule** for a complex function times a complex `1`-form. -/
theorem mextDeriv_fun_smul_apply {φ : RoughForm I M ℂ 1} {c : M → ℂ} {x : M}
    (hφ : IsSmoothForm I 1 φ) (hc : MDifferentiableAt I 𝓘(ℝ, ℂ) c x) (v w : E) :
    ev2 (I := I) (mextDeriv (fun y => c y • φ y)) x v w =
      cDeriv (I := I) c x v * ev1 φ x w - cDeriv (I := I) c x w * ev1 φ x v +
        c x * ev2 (mextDeriv φ) x v w := by
  set z₀ := extChartAt I x x
  set c' : E → ℂ := c ∘ (extChartAt I x).symm
  set A := φ.inChartAt x
  have hInC : RoughForm.inChartAt (I := I) (fun y => c y • φ y) x = fun z => c' z • A z := by
    funext z
    ext u
    simp only [RoughForm.inChartAt_apply]
    rfl
  have hA : DifferentiableAt ℝ A z₀ :=
    φ.differentiableAt_inChartAt ((hφ.contMDiff x).mdifferentiableAt one_ne_zero)
  obtain ⟨hcd, hc'⟩ := mfderiv_eq_fderiv_comp_extChartAt_symm hc
  have hcA : DifferentiableAt ℝ (fun z => c' z • A z) z₀ := hc'.smul hA
  have hA0 : A z₀ = φ x := φ.inChartAt_extChartAt_self x
  have hc0 : c' z₀ = c x := by simp [c', z₀]
  have r0 : Fin.removeNth 0 ![v, w] = ![w] := by ext i; fin_cases i; rfl
  have r1 : Fin.removeNth 1 ![v, w] = ![v] := by ext i; fin_cases i; rfl
  have hprod (u : Fin 1 → E) : (fun z => (c' z • A z) u) = fun z => c' z * A z u := by
    funext z; simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have hder (u : Fin 1 → E) (m : E) :
      fderiv ℝ (fun z => (c' z • A z) u) z₀ m =
        c' z₀ * fderiv ℝ A z₀ m u + A z₀ u * fderiv ℝ c' z₀ m := by
    rw [hprod u]
    have hAu := hA.continuousAlternatingMap_apply_const u
    have := (hc'.hasFDerivAt.mul hAu.hasFDerivAt).fderiv
    rw [show (fun z => c' z * A z u) = c' * (fun z => A z u) from rfl, this,
      add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, fderiv_continuousAlternatingMap_apply_const_apply hA]
  have key : extDeriv (fun z => c' z • A z) z₀ ![v, w] =
      fderiv ℝ c' z₀ v * A z₀ ![w] - fderiv ℝ c' z₀ w * A z₀ ![v] +
        c' z₀ * extDeriv A z₀ ![v, w] := by
    rw [extDeriv_apply hcA, extDeriv_apply hA, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul,
      neg_smul, r0, r1, Matrix.cons_val_zero, Matrix.cons_val_one, hder,
      fderiv_continuousAlternatingMap_apply_const_apply hA]
    ring
  have e1 : ev2 (I := I) (mextDeriv (fun y => c y • φ y)) x v w =
      extDeriv (fun z => c' z • A z) z₀ ![v, w] := by
    simp only [ev2, mextDeriv_def, I.range_eq_univ, extDerivWithin_univ, hInC]
    rfl
  have e2 : ev2 (mextDeriv φ) x v w = extDeriv A z₀ ![v, w] := by
    simp only [ev2, mextDeriv_def, I.range_eq_univ, extDerivWithin_univ]
    rfl
  rw [e1, e2, key, hA0, hc0]
  simp only [cDeriv, ev1, hcd]
  rfl

end Leibniz

/-! ### Linear algebra of `J`-complex-linear forms on the plane -/

abbrev e₀ : EM := EuclideanSpace.single 0 1
abbrev e₁ : EM := EuclideanSpace.single 1 1

theorem eq_single_add' (v : EM) : v = v 0 • e₀ + v 1 • e₁ := by
  ext i
  fin_cases i <;> simp

/-- Two `J`-complex-linear real forms on the plane are proportional: the complex `2`-form
`α ∧ β` vanishes. -/
theorem mul_sub_mul_eq_zero_of_cr {J : EM →L[ℝ] EM} (hJ : ∀ v, J (J v) = -v)
    {α β : EM →L[ℝ] ℂ} (hα : ∀ v, α (J v) = Complex.I * α v)
    (hβ : ∀ v, β (J v) = Complex.I * β v) (v w : EM) :
    α v * β w - α w * β v = 0 := by
  have hB : ∀ v w : EM, α v * β w - α w * β v =
      ((v 0 * w 1 - v 1 * w 0 : ℝ) : ℂ) * (α e₀ * β e₁ - α e₁ * β e₀) := by
    intro v w
    conv_lhs => rw [eq_single_add' v, eq_single_add' w]
    simp only [map_add, map_smul, Complex.real_smul]
    push_cast
    ring
  set C := α e₀ * β e₁ - α e₁ * β e₀
  have h0 := hB e₀ (J e₀)
  rw [hα, hβ] at h0
  have hz : ((J e₀ 1 : ℝ) : ℂ) * C = 0 := by
    have : α e₀ * (Complex.I * β e₀) - Complex.I * α e₀ * β e₀ = 0 := by ring
    rw [this] at h0
    simpa using h0.symm
  by_cases hC : C = 0
  · rw [hB, hC, mul_zero]
  exfalso
  have h1 : J e₀ 1 = 0 := by exact_mod_cast (mul_eq_zero.mp hz).resolve_right hC
  have hJe : J e₀ = J e₀ 0 • e₀ := by
    rw [eq_single_add' (J e₀), h1]; simp
  have h2 := hJ e₀
  rw [hJe, map_smul, hJe, smul_smul] at h2
  have h3 := congrArg (fun u : EM => u 0) h2
  simp at h3
  nlinarith [sq_nonneg (J e₀ 0)]


/-! ### Holomorphic functions and `1`-forms -/

section Forms

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

/-- The real-and-imaginary-part isometry `ℂ → ℝ²`. -/
def reIm : ℂ →L[ℝ] EM :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem reIm_apply_zero (z : ℂ) : reIm z 0 = z.re := by
  simp [reIm, Complex.orthonormalBasisOneI_repr_apply]

theorem reIm_apply_one (z : ℂ) : reIm z 1 = z.im := by
  simp [reIm, Complex.orthonormalBasisOneI_repr_apply]

theorem reIm_injective : Injective reIm :=
  Complex.orthonormalBasisOneI.repr.injective

omit [IsManifold I₂ ∞ X] in
theorem mfderiv_reIm_comp {u : X → ℂ} {q : X} (hu : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) u q)
    (v : EM) : mfderiv I₂ I₂ (reIm ∘ u) q v = reIm (cDeriv (I := I₂) u q v) := by
  have h := (reIm.hasMFDerivAt (x := u q)).comp q hu.hasMFDerivAt
  rw [h.mfderiv]
  rfl

omit [IsManifold I₂ ∞ X] in
theorem cDeriv_exp_comp {h : X → ℂ} {q : X} (hh : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) h q) (v : EM) :
    cDeriv (I := I₂) (fun y => Complex.exp (h y)) q v =
      Complex.exp (h q) * cDeriv (I := I₂) h q v := by
  have he : HasFDerivAt (𝕜 := ℝ) Complex.exp
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (h q))).restrictScalars ℝ))
      (h q) := (Complex.hasDerivAt_exp (h q)).hasFDerivAt.restrictScalars ℝ
  have hc := he.hasMFDerivAt.comp q hh.hasMFDerivAt
  rw [cDeriv, show (fun y => Complex.exp (h y)) = Complex.exp ∘ h from rfl, hc.mfderiv]
  change (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp (h q)))
    (cDeriv (I := I₂) h q v) = _
  simp [mul_comm]

variable (Jf : X → EM →L[ℝ] EM)

/-- A holomorphic function for the almost complex structure `Jf`: smooth with complex-linear
derivative, `dh (J v) = i · dh v`. -/
def IsHolomorphicFun (h : X → ℂ) : Prop :=
  ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ h ∧ ∀ q v, cDeriv (I := I₂) h q (Jf q v) = Complex.I * cDeriv (I := I₂) h q v

/-- A holomorphic `1`-form for `Jf`: a smooth closed complex `1`-form of type `(1,0)`,
`η (J v) = i · η v`. -/
def IsHolomorphicOneForm (η : RoughForm I₂ X ℂ 1) : Prop :=
  IsSmoothForm I₂ ∞ η ∧ mextDeriv η = 0 ∧ ∀ q v, ev1 η q (Jf q v) = Complex.I * ev1 η q v

/-- A nowhere-vanishing `1`-form: injective on every tangent plane. -/
def IsNowhereVanishing (η : RoughForm I₂ X ℂ 1) : Prop :=
  ∀ q v, v ≠ 0 → ev1 η q v ≠ 0

/-- The form `e^h η`. -/
def expMul (h : X → ℂ) (η : RoughForm I₂ X ℂ 1) : RoughForm I₂ X ℂ 1 :=
  fun q => Complex.exp (h q) • η q

omit [IsManifold I₂ ∞ X] in
theorem ev1_expMul (h : X → ℂ) (η : RoughForm I₂ X ℂ 1) (q : X) (v : EM) :
    ev1 (expMul h η) q v = Complex.exp (h q) * ev1 η q v :=
  rfl

variable {Jf}

theorem isSmoothForm_expMul {h : X → ℂ} (hh : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ h)
    {η : RoughForm I₂ X ℂ 1} (hη : IsSmoothForm I₂ ∞ η) : IsSmoothForm I₂ ∞ (expMul h η) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply] at hη ⊢
  intro x v
  have he : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ (fun q => Complex.exp (h q)) :=
    ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp_contMDiff hh
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
    ((he x).prodMk_space (hη x v))

omit [IsManifold I₂ ∞ X] in
theorem isNowhereVanishing_expMul (h : X → ℂ) {η : RoughForm I₂ X ℂ 1}
    (hη : IsNowhereVanishing η) : IsNowhereVanishing (expMul h η) := fun q v hv => by
  rw [ev1_expMul]
  exact mul_ne_zero (Complex.exp_ne_zero _) (hη q v hv)

omit [IsManifold I₂ ∞ X] in
theorem ev2_ext {ψ : RoughForm I₂ X ℂ 2} (h : ∀ q v w, ev2 ψ q v w = 0) : ψ = 0 := by
  funext q
  ext u
  have hu : u = ![u 0, u 1] := by ext i; fin_cases i <;> rfl
  rw [hu]
  exact h q (u 0) (u 1)

/-- **`e^h η` is a holomorphic `1`-form** for holomorphic `h` and a holomorphic `1`-form `η`,
when `J² = -1`. -/
theorem isHolomorphicOneForm_expMul (hJ : ∀ q v, Jf q (Jf q v) = -v) {h : X → ℂ}
    (hh : IsHolomorphicFun Jf h) {η : RoughForm I₂ X ℂ 1} (hη : IsHolomorphicOneForm Jf η) :
    IsHolomorphicOneForm Jf (expMul h η) := by
  obtain ⟨hhs, hhcr⟩ := hh
  obtain ⟨hηs, hηc, hηcr⟩ := hη
  refine ⟨isSmoothForm_expMul hhs hηs, ev2_ext fun q v w => ?_, fun q v => ?_⟩
  · have hd : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) h q := (hhs q).mdifferentiableAt (by simp)
    have he : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) (fun y => Complex.exp (h y)) q :=
      ((((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp_contMDiff
        hhs) q).mdifferentiableAt (by simp)
    have hL := mextDeriv_fun_smul_apply (I := I₂) (φ := η) (c := fun y => Complex.exp (h y))
      (hηs.of_le (by simp)) he v w
    have h0 : ev2 (mextDeriv η) q v w = 0 := by rw [hηc]; rfl
    have hcr := mul_sub_mul_eq_zero_of_cr (hJ q)
      (α := cDeriv (I := I₂) (fun y => Complex.exp (h y)) q) (β := (ev1Lin η q))
      (fun u => by simp only [cDeriv_exp_comp hd, hhcr]; ring)
      (fun u => by simp only [ev1Lin_apply, hηcr]) v w
    simp only [ev1Lin_apply] at hcr
    change ev2 (mextDeriv (fun y => Complex.exp (h y) • η y)) q v w = 0
    rw [hL, h0, mul_zero, add_zero]
    exact hcr
  · rw [ev1_expMul, ev1_expMul, hηcr]
    ring

end Forms

/-! ### E6: the primitive and the immersion -/

/-- The derivative of a map into the plane, as a linear map of the plane (the same definition as
`PLaplaceGenus.ComplexAtlas.planeDeriv`, which lives in the A.1 bridge environment). -/
def planeD {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] (f : X → EM) (q : X) :
    EM →L[ℝ] EM :=
  mfderiv I₂ I₂ f q

section E6

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X] [T2Space X]
  {Jf : X → EM →L[ℝ] EM}

omit [IsManifold I₂ ∞ X] [T2Space X] in
/-- A smooth primitive `F` of a nowhere-vanishing `J`-complex-linear `1`-form gives
`κ = (Re F, Im F)`: smooth, with injective derivative and the Cauchy–Riemann identity. -/
theorem crImmersion_of_primitive {η : RoughForm I₂ X ℂ 1}
    (hcr : ∀ q v, ev1 η q (Jf q v) = Complex.I * ev1 η q v) (hnv : IsNowhereVanishing η)
    {F : X → ℂ} (hF : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ F) (hdF : ∀ q v, cDeriv (I := I₂) F q v = ev1 η q v) :
    ContMDiff I₂ I₂ ∞ (reIm ∘ F) ∧ (∀ q, Injective (mfderiv I₂ I₂ (reIm ∘ F) q)) ∧
      ∀ q v, planeD (reIm ∘ F) q (Jf q v) 0 = -(planeD (reIm ∘ F) q v 1) ∧
        planeD (reIm ∘ F) q (Jf q v) 1 = planeD (reIm ∘ F) q v 0 := by
  have hD (q : X) (v : EM) : planeD (reIm ∘ F) q v = reIm (ev1 η q v) := by
    exact (mfderiv_reIm_comp ((hF q).mdifferentiableAt (by simp)) v).trans
      (congrArg reIm (hdF q v))
  refine ⟨reIm.contMDiff.comp hF, fun q (v w : EM) hvw => ?_, fun q v => ?_⟩
  · have hvw' : planeD (reIm ∘ F) q v = planeD (reIm ∘ F) q w := hvw
    rw [hD, hD] at hvw'
    replace hvw := hvw' 
    have h := reIm_injective hvw
    by_contra hne
    apply hnv q (v - w) (sub_ne_zero.mpr hne)
    rw [← ev1Lin_apply, map_sub, ev1Lin_apply, ev1Lin_apply, h, sub_self]
  · rw [hD, hD, hcr, reIm_apply_zero, reIm_apply_one, reIm_apply_zero, reIm_apply_one]
    simp

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **E6 (primitive).** A holomorphic `1`-form whose periods vanish on a family of based loops
generating the fundamental group is `dF` for a holomorphic function `F`. -/
theorem exists_holomorphic_primitive_of_generatorPeriods {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) {ι : Type*} (o : X) (γ : ι → Path o o)
    (hGen : Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤)
    (hPer : ∀ i, pathClassIntegral η ⟦γ i⟧ = 0) :
    ∃ F : X → ℂ, IsHolomorphicFun Jf F ∧ ∀ q v, cDeriv (I := I₂) F q v = ev1 η q v := by
  obtain ⟨u, hu, hdu⟩ :=
    exists_developingPrimitive_of_generatorPeriods η hη.1 hη.2.1 o γ hGen hPer
  have hdu' (q : X) (v : EM) : cDeriv (I := I₂) u q v = ev1 η q v := hdu q v
  refine ⟨u, ⟨hu, fun q v => ?_⟩, hdu'⟩
  rw [hdu', hdu', hη.2.2]

/-- **E6 (immersion).** A nowhere-vanishing holomorphic `1`-form with vanishing periods on a
generating family of based loops integrates to a holomorphic immersion `F`;
`κ = (Re F, Im F)` is smooth with injective derivative and satisfies the Cauchy–Riemann
identity for `J`. -/
theorem exists_crImmersion_of_generatorPeriods {η : RoughForm I₂ X ℂ 1}
    (hη : IsHolomorphicOneForm Jf η) (hnv : IsNowhereVanishing η) {ι : Type*} (o : X)
    (γ : ι → Path o o)
    (hGen : Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤)
    (hPer : ∀ i, pathClassIntegral η ⟦γ i⟧ = 0) :
    ∃ κ : X → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (Jf q v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (Jf q v) 1 = planeD κ q v 0 := by
  obtain ⟨F, ⟨hF, -⟩, hdF⟩ := exists_holomorphic_primitive_of_generatorPeriods hη o γ hGen hPer
  exact ⟨reIm ∘ F, crImmersion_of_primitive hη.2.2 hnv hF hdF⟩

end E6

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.mextDeriv_fun_smul_apply
#print axioms PLaplaceGenus.GNIntegrate.mul_sub_mul_eq_zero_of_cr
#print axioms PLaplaceGenus.GNIntegrate.isHolomorphicOneForm_expMul
#print axioms PLaplaceGenus.GNIntegrate.isNowhereVanishing_expMul
#print axioms PLaplaceGenus.GNIntegrate.crImmersion_of_primitive
#print axioms PLaplaceGenus.GNIntegrate.exists_holomorphic_primitive_of_generatorPeriods
#print axioms PLaplaceGenus.GNIntegrate.exists_crImmersion_of_generatorPeriods
