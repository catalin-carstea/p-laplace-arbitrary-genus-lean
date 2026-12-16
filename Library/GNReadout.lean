import GNDoubleComplexAtlas
import Topology.WolffSmoothDevelopingCoframe

/-!
# Gunning–Narasimhan E7: the conformal readout of a holomorphic immersion

Manuscript `lem:frame` / `eq:frame` (TeX lines 1125–1160). Let `κ = (Re F, Im F)` be a smooth
map of an open subset `U` of a surface `X` into the plane with injective derivative and the
Cauchy–Riemann identity for `J` (`dκ (J v) = R (dκ v)`, `R (a, b) = (-b, a)`), and let `g`
be a smooth metric with `J` a `g`-isometry and `J² = -1`. Then

* `g = e^{2λ} κ^*(dx² + dy²)` for a smooth `λ : U → ℝ`, and
  `λ q = ½ log (g(v, v) / ‖dκ v‖²)` for every nonzero `v` (`conformalFactor`, `inner_eq`,
  `conformalFactor_eq_log`);
* `dx ∧ dy (dκ v, dκ (J v)) = ‖dκ v‖² > 0` for `v ≠ 0` (`det2_cr_eq`, `det2_cr_pos`);
* the inverse developing vectors `q ↦ (dκ_q)⁻¹ a` are smooth vector fields (Wolff consumer).

The smoothness of `λ` uses the smooth vector field `Y = (dκ)⁻¹ e₀` of the Wolff consumer:
`e^{2λ} = g(Y, Y)` since `‖dκ Y‖ = 1`.

On the punctured double this gives the conditional caller
`readout_of_gnImmersionPremise`, whose only open premise is `GNImmersionPremise d b J`, the
existence of the holomorphic immersion.
-/

open Set Function Topology Bundle TopologicalSpace
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace

noncomputable section

namespace PLaplaceGenus.ComplexAtlas.GNReadout

open PLaplaceGenus.ComplexAtlas.GNDouble

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

/-! ### Plane linear algebra -/

theorem inner_EM (x y : EM) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

section Linear

variable {D J : EM →L[ℝ] EM}

/-- In a Cauchy–Riemann frame `(e, J e)`: `‖D e‖² v = ⟪D v, D e⟫ e + det2 (D e) (D v) J e`. -/
theorem smul_eq_frame (hD : Injective D)
    (hcr : ∀ v, D (J v) 0 = -(D v 1) ∧ D (J v) 1 = D v 0) (e v : EM) :
    ⟪D e, D e⟫ • v = ⟪D v, D e⟫ • e + det2 (D e) (D v) • J e := by
  apply hD
  have h0 := (hcr e).1
  have h1 := (hcr e).2
  simp only [map_smul, map_add]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h0,
      inner_EM, det2]
    ring
  · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h1,
      inner_EM, det2]
    ring

/-- A symmetric `J`-invariant bilinear form is proportional to the pull-back by an injective
Cauchy–Riemann map `D` of the Euclidean product. -/
theorem bilin_mul_inner_eq (hD : Injective D)
    (hcr : ∀ v, D (J v) 0 = -(D v 1) ∧ D (J v) 1 = D v 0) (hJ : ∀ v, J (J v) = -v)
    (B : EM →L[ℝ] EM →L[ℝ] ℝ) (hBs : ∀ v w, B v w = B w v)
    (hBJ : ∀ v w, B (J v) (J w) = B v w) (e v w : EM) :
    B v w * ⟪D e, D e⟫ = B e e * ⟪D v, D w⟫ := by
  by_cases hc : ⟪D e, D e⟫ = 0
  · have he : e = 0 := hD (by rw [inner_self_eq_zero.mp hc, map_zero])
    simp [he]
  have hJe : B e (J e) = 0 := by
    have h := hBJ e (J e)
    rw [hJ, map_neg, hBs (J e) e] at h
    linarith
  have hJe' : B (J e) e = 0 := by rw [hBs]; exact hJe
  have hJJ : B (J e) (J e) = B e e := hBJ e e
  have key : ⟪D e, D e⟫ * ⟪D e, D e⟫ * B v w =
      ⟪D e, D e⟫ * (B e e * ⟪D v, D w⟫) := by
    have hs : B (⟪D e, D e⟫ • v) (⟪D e, D e⟫ • w) = ⟪D e, D e⟫ * ⟪D e, D e⟫ * B v w := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [← hs, smul_eq_frame hD hcr e v, smul_eq_frame hD hcr e w]
    simp only [map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hJe, hJe', hJJ]
    simp only [inner_EM, det2]
    ring
  have h := mul_left_cancel₀ hc (show ⟪D e, D e⟫ * (⟪D e, D e⟫ * B v w) =
    ⟪D e, D e⟫ * (B e e * ⟪D v, D w⟫) by rw [← mul_assoc]; exact key)
  rw [← h]
  ring

/-- Orientation of a Cauchy–Riemann frame: `dx ∧ dy (D v, D (J v)) = ‖D v‖²`. -/
theorem det2_cr_eq (hcr : ∀ v, D (J v) 0 = -(D v 1) ∧ D (J v) 1 = D v 0) (v : EM) :
    det2 (D v) (D (J v)) = ‖D v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_EM, det2, (hcr v).1, (hcr v).2]
  ring

theorem det2_cr_pos (hD : Injective D)
    (hcr : ∀ v, D (J v) 0 = -(D v 1) ∧ D (J v) 1 = D v 0) {v : EM} (hv : v ≠ 0) :
    0 < det2 (D v) (D (J v)) := by
  rw [det2_cr_eq hcr]
  have : D v ≠ 0 := fun h => hv (hD (by rw [h, map_zero]))
  positivity

end Linear

/-! ### The metric along the inverse developing vectors -/

section Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

/-- The inverse developing vector `(dκ_q)⁻¹ a` of an immersion of an open subset `U`. -/
def invDev {U : Opens X} (κ : U → EM) (a : EM) (q : U) : EM :=
  invFun (mfderiv I₂ I₂ κ q) a

omit [IsManifold I₂ ∞ X] in
theorem mfderiv_invDev {U : Opens X} {κ : U → EM} {q : U}
    (hImm : Injective (mfderiv I₂ I₂ κ q)) (a : EM) : mfderiv I₂ I₂ κ q (invDev κ a q) = a :=
  rightInverse_invFun (LinearMap.injective_iff_surjective.mp hImm) a

/-- The Wolff consumer on an open subset of a boundaryless surface. -/
theorem contMDiff_invDev {U : Opens X} {κ : U → EM} (hκ : ContMDiff I₂ I₂ ∞ κ)
    (hImm : ∀ q, Injective (mfderiv I₂ I₂ κ q)) (a : EM) :
    ContMDiff I₂ (𝓡 2).tangent ∞ (fun q => (⟨q, invDev κ a q⟩ : TangentBundle I₂ U)) :=
  contMDiffOn_univ.mp <| PLaplaceGenus.Wolff.contMDiffOn_inverseDevelopingVector κ hκ isOpen_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun q _ => hImm q) a

/-- The inverse developing vector, pushed into the tangent bundle of the ambient surface. -/
theorem contMDiff_invDev_ambient {U : Opens X} {κ : U → EM} (hκ : ContMDiff I₂ I₂ ∞ κ)
    (hImm : ∀ q, Injective (mfderiv I₂ I₂ κ q)) (a : EM) :
    ContMDiff I₂ (𝓡 2).tangent ∞
      (fun q : U => (⟨q.val, invDev κ a q⟩ : TangentBundle I₂ X)) := by
  have h := (contMDiff_subtype_val (U := U) (I := I₂) (n := ∞)).contMDiff_tangentMap
    (m := ∞) (by simp) |>.comp (contMDiff_invDev hκ hImm a)
  convert h using 1
  funext q
  simp only [Function.comp_apply, tangentMap]
  congr 1
  rw [TauCeti.Manifold.mfderiv_subtype_val]
  rfl

/-- A smooth metric of the ambient surface, evaluated on two smooth vector fields over an
open subset, is smooth. -/
theorem contMDiff_metric_apply (g : ContMDiffRiemannianMetric I₂ ∞ EM
      (TangentSpace I₂ : X → Type _)) {U : Opens X} {v w : U → EM}
    (hv : ContMDiff I₂ (𝓡 2).tangent ∞ (fun q : U => (⟨q.val, v q⟩ : TangentBundle I₂ X)))
    (hw : ContMDiff I₂ (𝓡 2).tangent ∞ (fun q : U => (⟨q.val, w q⟩ : TangentBundle I₂ X))) :
    ContMDiff I₂ 𝓘(ℝ) ∞ (fun q : U => g.inner q.val (v q) (w q)) := by
  intro q
  have hg : ContMDiffAt I₂ ((𝓡 2).prod 𝓘(ℝ, EM →L[ℝ] EM →L[ℝ] ℝ)) ∞
      (fun m : U => TotalSpace.mk' (EM →L[ℝ] EM →L[ℝ] ℝ)
        (E := fun x : X => TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x →L[ℝ] ℝ)
        m.val (g.inner m.val)) q :=
    (g.contMDiff.comp contMDiff_subtype_val) q
  have : ContMDiffAt I₂ ((𝓡 2).prod 𝓘(ℝ)) ∞
      (fun m : U => TotalSpace.mk' ℝ (E := Bundle.Trivial X ℝ) m.val
        (g.inner m.val (v m) (w m))) q := by
    apply ContMDiffWithinAt.clm_bundle_apply₂ (F₁ := EM) (F₂ := EM)
    · exact hg
    · exact hv q
    · exact hw q
  simp only [contMDiffAt_totalSpace_iff] at this
  exact this.2

end Manifold

/-! ### The conformal factor -/

section Conformal

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : X → Type _))
  {U : Opens X} {κ : U → EM}

/-- The first coordinate vector of the plane. -/
abbrev e₀ : EM := EuclideanSpace.single 0 1

theorem inner_e₀ : ⟪e₀, e₀⟫ = 1 := by simp

/-- The conformal factor `λ = ½ log g(Y, Y)` with `Y = (dκ)⁻¹ e₀` (so `‖dκ Y‖ = 1`). -/
def conformalFactor (κ : U → EM) (q : U) : ℝ :=
  Real.log (g.inner q.val (invDev κ e₀ q) (invDev κ e₀ q)) / 2

theorem metric_invDev_pos (hImm : ∀ q, Injective (mfderiv I₂ I₂ κ q)) (q : U) :
    0 < g.inner q.val (invDev κ e₀ q) (invDev κ e₀ q) := by
  apply g.pos
  intro h
  have h2 : planeDeriv κ q (invDev κ e₀ q) = 0 := by rw [h]; exact map_zero _
  rw [show planeDeriv κ q (invDev κ e₀ q) = e₀ from mfderiv_invDev (hImm q) e₀] at h2
  exact absurd h2 (by simp)

theorem exp_two_mul_conformalFactor (hImm : ∀ q, Injective (mfderiv I₂ I₂ κ q)) (q : U) :
    Real.exp (2 * conformalFactor g κ q) = g.inner q.val (invDev κ e₀ q) (invDev κ e₀ q) := by
  rw [conformalFactor, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (metric_invDev_pos g hImm q)]

/-- **Smoothness of the conformal factor.** -/
theorem contMDiff_conformalFactor (hκ : ContMDiff I₂ I₂ ∞ κ)
    (hImm : ∀ q, Injective (mfderiv I₂ I₂ κ q)) :
    ContMDiff I₂ 𝓘(ℝ) ∞ (conformalFactor g κ) := by
  have hY := contMDiff_invDev_ambient hκ hImm e₀
  have hgY := contMDiff_metric_apply g hY hY
  intro q
  have hlog : ContDiffAt ℝ ∞ (fun t : ℝ => Real.log t / 2)
      (g.inner q.val (invDev κ e₀ q) (invDev κ e₀ q)) :=
    (Real.contDiffAt_log.2 (metric_invDev_pos g hImm q).ne').div_const 2
  exact ContDiffAt.comp_contMDiffAt
    (f := fun q : U => g.inner q.val (invDev κ e₀ q) (invDev κ e₀ q)) hlog (hgY q)

variable {J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
  (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)}

/-- **Conformality** `g = e^{2λ} κ^*(dx² + dy²)`. -/
theorem inner_eq_exp_conformalFactor (hJ : ∀ z v, J z (J z v) = -v)
    (hJg : ∀ z v w, g.inner z (J z v) (J z w) = g.inner z v w)
    (hImm : ∀ q, Injective (mfderiv I₂ I₂ κ q))
    (hcr : ∀ q v, planeDeriv κ q (J q.val v) 0 = -(planeDeriv κ q v 1) ∧
      planeDeriv κ q (J q.val v) 1 = planeDeriv κ q v 0) (q : U) (v w : EM) :
    g.inner q.val v w =
      Real.exp (2 * conformalFactor g κ q) * ⟪mfderiv I₂ I₂ κ q v, mfderiv I₂ I₂ κ q w⟫ := by
  have h := bilin_mul_inner_eq (D := planeDeriv κ q) (J := (J q.val : EM →L[ℝ] EM)) (hImm q)
    (hcr q) (hJ q.val) (g.inner q.val) (g.symm q.val) (hJg q.val) (invDev κ e₀ q) v w
  have hY : planeDeriv κ q (invDev κ e₀ q) = e₀ := mfderiv_invDev (hImm q) e₀
  rw [hY, inner_e₀, mul_one] at h
  rw [exp_two_mul_conformalFactor g hImm q]
  exact h

/-- The conformal factor read from any nonzero vector: `λ = ½ log (g(v, v) / ‖dκ v‖²)`. -/
theorem conformalFactor_eq_log (hJ : ∀ z v, J z (J z v) = -v)
    (hJg : ∀ z v w, g.inner z (J z v) (J z w) = g.inner z v w)
    (hImm : ∀ q, Injective (mfderiv I₂ I₂ κ q))
    (hcr : ∀ q v, planeDeriv κ q (J q.val v) 0 = -(planeDeriv κ q v 1) ∧
      planeDeriv κ q (J q.val v) 1 = planeDeriv κ q v 0) (q : U) {v : EM} (hv : v ≠ 0) :
    conformalFactor g κ q =
      Real.log (g.inner q.val v v / ‖mfderiv I₂ I₂ κ q v‖ ^ 2) / 2 := by
  have hD : mfderiv I₂ I₂ κ q v ≠ 0 := fun h => hv (hImm q (by rw [h]; exact (map_zero _).symm))
  have hn : (0 : ℝ) < ‖(mfderiv I₂ I₂ κ q v : EM)‖ ^ 2 := by positivity
  rw [inner_eq_exp_conformalFactor g hJ hJg hImm hcr q v v, real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ hn.ne', Real.log_exp]
  ring

end Conformal

/-! ### Positivity -/

section Positivity

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  {J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
    (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)}
  {U : Opens X} {κ : U → EM}

/-- `dx ∧ dy (dκ v, dκ (J v)) = ‖dκ v‖²`. -/
theorem det2_planeDeriv_eq
    (hcr : ∀ q v, planeDeriv κ q (J q.val v) 0 = -(planeDeriv κ q v 1) ∧
      planeDeriv κ q (J q.val v) 1 = planeDeriv κ q v 0) (q : U) (v : EM) :
    det2 (planeDeriv κ q v) (planeDeriv κ q (J q.val v)) = ‖planeDeriv κ q v‖ ^ 2 :=
  det2_cr_eq (J := (J q.val : EM →L[ℝ] EM)) (hcr q) v

/-- **Positivity** `dx ∧ dy (dκ v, dκ (J v)) > 0` for `v ≠ 0`. -/
theorem det2_planeDeriv_pos (hImm : ∀ q, Injective (mfderiv I₂ I₂ κ q))
    (hcr : ∀ q v, planeDeriv κ q (J q.val v) 0 = -(planeDeriv κ q v 1) ∧
      planeDeriv κ q (J q.val v) 1 = planeDeriv κ q v 0) (q : U) {v : EM} (hv : v ≠ 0) :
    0 < det2 (planeDeriv κ q v) (planeDeriv κ q (J q.val v)) :=
  det2_cr_pos (J := (J q.val : EM →L[ℝ] EM)) (hImm q) (hcr q) hv

end Positivity

/-! ### The conditional caller on the punctured double -/

section Double

open PLaplaceGenus.SurfaceDouble SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] [T2Space M]

/-- **The open premise (Gunning–Narasimhan).** A smooth map of the punctured double into the
plane with injective derivative satisfying the Cauchy–Riemann equations for `J`, i.e.
`κ = (Re F, Im F)` for a holomorphic immersion `F` of the Riemann surface of `J`. -/
def GNImmersionPremise (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) : Prop :=
  ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
    ∀ q v, planeDeriv κ q (J q.val v) 0 = -(planeDeriv κ q v 1) ∧
      planeDeriv κ q (J q.val v) 1 = planeDeriv κ q v 0

/-- **Conformal readout (conditional caller).** For a smooth metric `g` of the double and a
`g`-isometric `J` with `J² = -1`, a holomorphic immersion `κ` of the punctured double gives a
smooth `λ` with `g = e^{2λ} κ^*(dx² + dy²)`, `λ = ½ log (g(v, v)/‖dκ v‖²)` for every
`v ≠ 0`, `dx ∧ dy (dκ v, dκ (J v)) = ‖dκ v‖² > 0`, and smooth inverse developing vectors
(the input of the Wolff dual-coframe consumer) on the whole punctured double. -/
theorem readout_of_gnImmersionPremise (d : Data M) (b : Boundary M)
    (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : Space d → Type _))
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (hJg : ∀ z v w, g.inner z (J z v) (J z w) = g.inner z v w)
    (hF : GNImmersionPremise d b J) :
    ∃ (κ : Punctured d b → EM) (lam : Punctured d b → ℝ),
      ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      (∀ q v, planeDeriv κ q (J q.val v) 0 = -(planeDeriv κ q v 1) ∧
        planeDeriv κ q (J q.val v) 1 = planeDeriv κ q v 0) ∧
      ContMDiff I₂ 𝓘(ℝ) ∞ lam ∧
      (∀ q v w, g.inner q.val v w =
        Real.exp (2 * lam q) * ⟪mfderiv I₂ I₂ κ q v, mfderiv I₂ I₂ κ q w⟫) ∧
      (∀ q (v : EM), v ≠ 0 →
        lam q = Real.log (g.inner q.val v v / ‖mfderiv I₂ I₂ κ q v‖ ^ 2) / 2) ∧
      (∀ q (v : EM), det2 (planeDeriv κ q v) (planeDeriv κ q (J q.val v)) =
        ‖planeDeriv κ q v‖ ^ 2) ∧
      (∀ q (v : EM), v ≠ 0 → 0 < det2 (planeDeriv κ q v) (planeDeriv κ q (J q.val v))) ∧
      ∀ a : EM, ContMDiff I₂ (𝓡 2).tangent ∞
        (fun q => (⟨q, invFun (mfderiv I₂ I₂ κ q) a⟩ : TangentBundle I₂ (Punctured d b))) := by
  obtain ⟨κ, hκ, hImm, hcr⟩ := hF
  exact ⟨κ, conformalFactor g κ, hκ, hImm, hcr, contMDiff_conformalFactor g hκ hImm,
    inner_eq_exp_conformalFactor g hJ hJg hImm hcr,
    fun q _ hv => conformalFactor_eq_log g hJ hJg hImm hcr q hv,
    det2_planeDeriv_eq hcr, fun q _ hv => det2_planeDeriv_pos hImm hcr q hv,
    contMDiff_invDev hκ hImm⟩

variable [CompactSpace M] [Nonempty (Boundary M)]
  [RiemannianBundle (TangentSpace HS : M → Type _)]
  [IsContMDiffRiemannianBundle HS ∞ EM (TangentSpace HS : M → Type _)]

/-- **E7 instantiated.** For the extended metric `g`, area form `G` and positive rotation `J`
of `exists_metric_positiveRotation_double`, the Gunning–Narasimhan premise for `J` yields the
conformal readout of `eq:frame` on the whole punctured double. -/
theorem exists_readout_puncturedDouble (d : Data M) (A : AreaFormOn HS M univ)
    (b : Boundary M) :
    ∃ (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : Space d → Type _))
      (G : AreaFormOn I₂ (Space d) univ)
      (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
        (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)),
      (∀ x v w, g.inner (front d x) (mfderiv HS I₂ (front d) x v)
          (mfderiv HS I₂ (front d) x w) = ⟪v, w⟫) ∧
      (∀ i z, z ∈ orientationRegion d i →
        SameOrientation (G.form z) ((orientationRegionArea d A i).form z)) ∧
      (∀ z v, J z (J z v) = -v) ∧
      (∀ z v w, g.inner z (J z v) (J z w) = g.inner z v w) ∧
      (∀ z v, v ≠ 0 → 0 < G.form z v (J z v)) ∧
      (GNImmersionPremise d b J →
        ∃ (κ : Punctured d b → EM) (lam : Punctured d b → ℝ),
          ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
          (∀ q v, planeDeriv κ q (J q.val v) 0 = -(planeDeriv κ q v 1) ∧
            planeDeriv κ q (J q.val v) 1 = planeDeriv κ q v 0) ∧
          ContMDiff I₂ 𝓘(ℝ) ∞ lam ∧
          (∀ q v w, g.inner q.val v w =
            Real.exp (2 * lam q) * ⟪mfderiv I₂ I₂ κ q v, mfderiv I₂ I₂ κ q w⟫) ∧
          (∀ q (v : EM), v ≠ 0 →
            lam q = Real.log (g.inner q.val v v / ‖mfderiv I₂ I₂ κ q v‖ ^ 2) / 2) ∧
          (∀ q (v : EM), det2 (planeDeriv κ q v) (planeDeriv κ q (J q.val v)) =
            ‖planeDeriv κ q v‖ ^ 2) ∧
          (∀ q (v : EM), v ≠ 0 → 0 < det2 (planeDeriv κ q v) (planeDeriv κ q (J q.val v))) ∧
          ∀ a : EM, ContMDiff I₂ (𝓡 2).tangent ∞
            (fun q => (⟨q, invFun (mfderiv I₂ I₂ κ q) a⟩ :
              TangentBundle I₂ (Punctured d b)))) := by
  obtain ⟨g, G, J, hg, hG, hsq, hmetric, -, hpos⟩ := exists_metric_positiveRotation_double d A
  exact ⟨g, G, J, hg, hG, hsq, hmetric, hpos,
    readout_of_gnImmersionPremise d b g J hsq hmetric⟩

end Double

end PLaplaceGenus.ComplexAtlas.GNReadout
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.bilin_mul_inner_eq
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.contMDiff_metric_apply
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.contMDiff_conformalFactor
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.inner_eq_exp_conformalFactor
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.conformalFactor_eq_log
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.det2_planeDeriv_pos
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.readout_of_gnImmersionPremise
#print axioms PLaplaceGenus.ComplexAtlas.GNReadout.exists_readout_puncturedDouble
