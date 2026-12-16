import ReconstructionSchauderFaceAbsorb

/-!
# Reconstruction, G1 face premise: symmetric coefficients and the face trace of `f`

The constant-coefficient premise `ReconstructionFlatDivergenceSchauderConstFacePremise` is reduced
to the case `ReconstructionFlatDivergenceSchauderTraceFacePremise` where

* the constant matrix `A` is symmetric, `A₀₁ = A₁₀`, and
* the field `f` satisfies `A₀₀ f₁ = A₁₀ f₀` on the face,

which is the case where the oblique odd reflection fixing `A` works
(`ReconstructionSchauderFaceReflect`).

* `rs_weak_symm`: for `ψ` continuously differentiable on an open set and a test function `χ`
  supported there, `∫ ∂₀χ ∂₁ψ = ∫ ∂₁χ ∂₀ψ` (symmetry of the second weak derivatives).
* Symmetrization: the antisymmetric part `K ξ = (c ξ₁, -c ξ₀)` of `A` drops out of the weak
  equation by `rs_weak_symm` applied to `w`, and does not change the quadratic form.
* Trace correction: for `h(t) = f₁ - m₁ f₀` at the face point `(0, t)` (`m₁ = A₁₀ / A₀₀`, `t`
  clamped to the face portion of the patch) and its primitive `H`, the d'Alembert function
  `ψ(x) = (H(x₁ + x₀) - H(x₁ - x₀)) / 2` has `∇ψ = ((h(x₁+x₀) + h(x₁-x₀))/2,
  (h(x₁+x₀) - h(x₁-x₀))/2)`. The field `G = (-∂₁ψ, ∂₀ψ)` is weakly divergence free
  (`rs_weak_symm`), `β`-Hölder with constant `2 [h]_β`, and `G = (0, h)` on the face. Replacing
  `f` by `f - G` gives the trace condition.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology Distributions

namespace PLaplaceGenus

open TauCeti

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- **Symmetry of the weak second derivatives.** -/
theorem rs_weak_symm {U : Set ChartPlane} (hU : IsOpen U) {ψ : ChartPlane → ℝ}
    {G : ChartPlane → Covector}
    (hd : ∀ x ∈ U, DifferentiableAt ℝ ψ x ∧ chartDifferential ψ x = G x)
    (hG : ContinuousOn G U) {χ : ChartPlane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ U) :
    ∫ x, fderiv ℝ χ x (e 0) * G x 1 = ∫ x, fderiv ℝ χ x (e 1) * G x 0 := by
  set Ω : TopologicalSpace.Opens ChartPlane := ⟨U, hU⟩
  have hfd : ∀ x ∈ U, fderiv ℝ ψ x = rbLin (G x) := fun x hx => by
    rw [rb_fderiv_eq_rbLin, (hd x hx).2]
  have hfc : ContinuousOn (fderiv ℝ ψ) U :=
    (rbLin.continuous.comp_continuousOn hG).congr fun x hx => hfd x hx
  have hW : HasWeakFDerivOn volume Ω ψ (fderiv ℝ ψ) :=
    hasWeakFDerivOn_of_differentiableOn (hfc.locallyIntegrableOn hU.measurableSet)
      fun x hx => (hd x hx).1
  have hχ1 : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  let φ : Fin 2 → 𝓓(Ω, ℝ) := fun i =>
    ⟨fun x => fderiv ℝ χ x (e i), hχ1.clm_apply contDiff_const, HasCompactSupport.fderiv_apply ℝ hχc (e i),
      (tsupport_fderiv_apply_subset ℝ _).trans hχs⟩
  have hsym : ∀ x, fderiv ℝ (fun y => fderiv ℝ χ y (e 0)) x (e 1) =
      fderiv ℝ (fun y => fderiv ℝ χ y (e 1)) x (e 0) := fun x => by
    have h2 : DifferentiableAt ℝ (fderiv ℝ χ) x := (hχ1.differentiable (by simp)) x
    rw [fderiv_clm_apply h2 (differentiableAt_const _),
      fderiv_clm_apply h2 (differentiableAt_const _)]
    have hs := (hχ.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)) (e 1) (e 0)
    simp only [EuclideanSpace.basisFun_apply] at hs
    simp [hs]
  have hw : ∀ (i j : Fin 2), ∫ x, lineDeriv ℝ (φ i : ChartPlane → ℝ) x (e j) • ψ x =
      -∫ x, (φ i : ChartPlane → ℝ) x • fderiv ℝ ψ x (e j) := fun i j =>
    ((hasWeakLineDerivOn_iff_testFunction.1 ((hasWeakFDerivOn_iff.1 hW) (e j))).2.2.2 (φ i))
  have hld : ∀ i j x, lineDeriv ℝ (φ i : ChartPlane → ℝ) x (e j) =
      fderiv ℝ (fun y => fderiv ℝ χ y (e i)) x (e j) := fun i j x =>
    ((hχ1.clm_apply contDiff_const).differentiable (by simp) x).lineDeriv_eq_fderiv
  have h01 := hw 0 1
  have h10 := hw 1 0
  simp only [hld, smul_eq_mul] at h01 h10
  have hL : (fun x => fderiv ℝ (fun y => fderiv ℝ χ y (e 0)) x (e 1) * ψ x) =
      fun x => fderiv ℝ (fun y => fderiv ℝ χ y (e 1)) x (e 0) * ψ x := by
    funext x; rw [hsym]
  rw [hL, h10, neg_inj] at h01
  have hpt : ∀ (i j : Fin 2) x, (φ i : ChartPlane → ℝ) x * fderiv ℝ ψ x (e j) =
      fderiv ℝ χ x (e i) * G x j := fun i j x => by
    show fderiv ℝ χ x (e i) * fderiv ℝ ψ x (e j) = fderiv ℝ χ x (e i) * G x j
    by_cases hx : x ∈ U
    · rw [hfd x hx, rbLin_apply_basis]
    · have : x ∉ tsupport χ := fun h => hx (hχs h)
      simp [fderiv_of_notMem_tsupport ℝ this]
  simp only [hpt] at h01
  exact h01.symm


/-- A test function supported in a patch has compact support. -/
theorem rs_hasCompactSupport {q₀ : ChartPlane} {r : ℝ} {χ : ChartPlane → ℝ}
    (hχs : tsupport χ ⊆ rrPatch q₀ r) : HasCompactSupport χ :=
  (isCompact_closedBall q₀ r).of_isClosed_subset (isClosed_tsupport χ)
    (hχs.trans fun _ hx => ball_subset_closedBall hx.1)

/-- Pairing a differential with a covector, in coordinates. -/
theorem rs_clm_toLp (L : ChartPlane →L[ℝ] ℝ) (v : Covector) :
    L (WithLp.toLp 2 v) = L (e 0) * v 0 + L (e 1) * v 1 := by
  have hv : (WithLp.toLp 2 v : ChartPlane) = v 0 • e 0 + v 1 • e 1 := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply]
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (v 0), mul_comm (v 1)]

/-- Integrals of a pairing against a test function supported in a patch. -/
theorem rs_patch_integral_eq {q₀ : ChartPlane} {r : ℝ} {χ : ChartPlane → ℝ}
    (hχs : tsupport χ ⊆ rrPatch q₀ r) (V : ChartPlane → ChartPlane) :
    ∫ x in rrPatch q₀ r, fderiv ℝ χ x (V x) = ∫ x, fderiv ℝ χ x (V x) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp [fderiv_of_notMem_tsupport ℝ fun h => hx (hχs h)]

theorem rs_integrable_pair {q₀ : ChartPlane} {r : ℝ} {χ : ChartPlane → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ rrPatch q₀ r) {V : ChartPlane → ChartPlane}
    (hV : ContinuousOn V (rrPatch q₀ r)) : Integrable fun x => fderiv ℝ χ x (V x) := by
  have hdχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  exact rb_integrable_of_tsupport (rs_hasCompactSupport hχs)
    ((hdχ.continuousOn.clm_apply hV).mono hχs)
    fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]

/-- The rotation `ξ ↦ (ξ₁, -ξ₀)`. -/
def rsJ : Covector →L[ℝ] Covector :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (Pi.single 0 1) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (Pi.single 1 1)

theorem rsJ_apply_zero (ξ : Covector) : rsJ ξ 0 = ξ 1 := by simp [rsJ]
theorem rsJ_apply_one (ξ : Covector) : rsJ ξ 1 = -ξ 0 := by simp [rsJ]

theorem rs_norm_rsJ_le : ‖rsJ‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  fin_cases i
  · simpa [rsJ_apply_zero] using norm_le_pi_norm ξ 1
  · simpa [rsJ_apply_one] using norm_le_pi_norm ξ 0

/-- The entry `A_{ij} = (A e_j)_i`. -/
abbrev rsEnt (A : Covector →L[ℝ] Covector) (i j : Fin 2) : ℝ := A (Pi.single j 1) i

theorem rs_abs_ent_le (A : Covector →L[ℝ] Covector) (i j : Fin 2) : |rsEnt A i j| ≤ ‖A‖ := by
  rw [← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ i).trans ((A.le_opNorm _).trans ?_)
  have : ‖(Pi.single j 1 : Covector)‖ = 1 := by
    rw [Pi.norm_single, norm_one]
  rw [this, mul_one]

/-- The symmetric part of `A`. -/
def rsSym (A : Covector →L[ℝ] Covector) : Covector →L[ℝ] Covector :=
  A - ((rsEnt A 0 1 - rsEnt A 1 0) / 2) • rsJ

theorem rsSym_symm (A : Covector →L[ℝ] Covector) : rsEnt (rsSym A) 0 1 = rsEnt (rsSym A) 1 0 := by
  simp only [rsEnt, rsSym, sub_apply, smul_apply]
  simp [rsJ_apply_zero, rsJ_apply_one]
  ring

theorem rsSym_dot (A : Covector →L[ℝ] Covector) (ξ : Covector) : rsSym A ξ ⬝ᵥ ξ = A ξ ⬝ᵥ ξ := by
  simp only [rsSym, sub_apply, smul_apply]
  simp [dotProduct, Fin.sum_univ_two, rsJ_apply_zero, rsJ_apply_one]
  ring

theorem rs_norm_rsSym_le (A : Covector →L[ℝ] Covector) : ‖rsSym A‖ ≤ 2 * ‖A‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs]
  have h1 : |(rsEnt A 0 1 - rsEnt A 1 0) / 2| ≤ ‖A‖ := by
    rw [abs_div, abs_two, div_le_iff₀ two_pos]
    linarith [abs_sub (rsEnt A 0 1) (rsEnt A 1 0), rs_abs_ent_le A 0 1, rs_abs_ent_le A 1 0]
  have h2 := rs_norm_rsJ_le
  nlinarith [norm_nonneg rsJ, abs_nonneg ((rsEnt A 0 1 - rsEnt A 1 0) / 2)]

/-- **Symmetrization** of a constant coefficient. -/
theorem rs_symmetrize {β : ℝ≥0} (hβ : 0 < β) {lam Lam : ℝ} {q₀ : ChartPlane} {A : Covector →L[ℝ] Covector}
    {f g : ChartPlane → Covector} {w : ChartPlane → ℝ} {M Kg : ℝ≥0}
    (d : RSZeroData β lam Lam 1 q₀ (fun _ => A) f g w M Kg) :
    RSZeroData β lam (2 * Lam.toNNReal) 1 q₀ (fun _ => rsSym A) f g w M Kg := by
  refine ⟨fun q hq ξ => (d.ell q hq ξ).trans_eq (rsSym_dot A ξ).symm, fun q hq => ?_,
    HolderOnWith.of_dist_le fun x _ y _ => by simp only [dist_self]; positivity,
    d.fbd, d.fhol, d.wcont, d.wbd, d.wdiff, d.ghol, d.face, fun χ hχ hχs => ?_⟩
  · exact (rs_norm_rsSym_le A).trans (by
      have := (d.abd q hq).trans (Real.le_coe_toNNReal Lam)
      linarith)
  · have hw := d.weak χ hχ hχs
    set c : ℝ := (rsEnt A 0 1 - rsEnt A 1 0) / 2
    have hgc : ContinuousOn g (rrPatch q₀ 1) :=
      (d.ghol.continuousOn hβ).mono (rrPatch_subset_rrClosedPatch q₀ 1)
    have hfc : ContinuousOn f (rrPatch q₀ 1) :=
      (d.fhol.continuousOn hβ).mono (rrPatch_subset_rrClosedPatch q₀ 1)
    have hsplit : ∀ x, fderiv ℝ χ x (WithLp.toLp 2 (rsSym A (g x) + f x)) =
        fderiv ℝ χ x (WithLp.toLp 2 (A (g x) + f x)) -
          c * (fderiv ℝ χ x (e 0) * g x 1 - fderiv ℝ χ x (e 1) * g x 0) := fun x => by
      rw [rs_clm_toLp (fderiv ℝ χ x) (rsSym A (g x) + f x),
        rs_clm_toLp (fderiv ℝ χ x) (A (g x) + f x)]
      simp only [rsSym, sub_apply, smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, rsJ_apply_zero, rsJ_apply_one]
      ring
    rw [rs_patch_integral_eq hχs] at hw ⊢
    simp_rw [hsplit]
    have hdχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
    have hχc := rs_hasCompactSupport hχs
    have hI : ∀ i j : Fin 2, Integrable fun x => fderiv ℝ χ x (e i) * g x j := fun i j =>
      rb_integrable_of_tsupport hχc
        (((hdχ.clm_apply continuous_const).continuousOn.mul
          ((continuous_apply j).comp_continuousOn hgc)).mono hχs)
        fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
    have hV : ContinuousOn (fun x => WithLp.toLp 2 (A (g x) + f x) : ChartPlane → ChartPlane)
        (rrPatch q₀ 1) :=
      (PiLp.continuous_toLp 2 _).comp_continuousOn
        ((A.continuous.comp_continuousOn hgc).add hfc)
    have hK : Integrable fun x => fderiv ℝ χ x (e 0) * g x 1 - fderiv ℝ χ x (e 1) * g x 0 :=
      (hI 0 1).sub (hI 1 0)
    have hJ : Integrable fun x =>
        c * (fderiv ℝ χ x (e 0) * g x 1 - fderiv ℝ χ x (e 1) * g x 0) := hK.const_mul c
    rw [integral_sub (rs_integrable_pair hχ hχs hV) hJ, hw,
      integral_const_mul, integral_sub (hI 0 1) (hI 1 0),
      rs_weak_symm (isOpen_rrPatch q₀ 1) d.wdiff hgc hχ hχc hχs]
    simp

/-! ### The trace correction -/

/-- The face point `(0, t)`, with `t` clamped to the face portion of the unit patch at `q₀`. -/
def rsFacePt (q₀ : ChartPlane) (t : ℝ) : ChartPlane :=
  WithLp.toLp 2 ![0, max (q₀ 1 - 1) (min t (q₀ 1 + 1))]

theorem rs_dist_eq_two (x y : ChartPlane) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

theorem rs_abs_coord_le_dist (x y : ChartPlane) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  have := PiLp.norm_apply_le (p := 2) (x - y) i
  rw [dist_eq_norm]
  simpa using this

theorem rs_clamp_lip (a b t t' : ℝ) :
    |max a (min t b) - max a (min t' b)| ≤ |t - t'| := by
  rw [max_comm a, max_comm a]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

theorem rsFacePt_mem {q₀ : ChartPlane} (hq₀ : q₀ 0 = 0) (t : ℝ) :
    rsFacePt q₀ t ∈ rrClosedPatch q₀ 1 := by
  refine ⟨?_, by simp [rsFacePt]⟩
  rw [mem_closedBall, rs_dist_eq_two]
  simp only [rsFacePt, hq₀, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  rw [Real.sqrt_sq_eq_abs, abs_le]
  constructor
  · linarith [le_max_left (q₀ 1 - 1) (min t (q₀ 1 + 1))]
  · have : max (q₀ 1 - 1) (min t (q₀ 1 + 1)) ≤ q₀ 1 + 1 :=
      max_le (by linarith) (min_le_right _ _)
    linarith

theorem rsFacePt_dist (q₀ : ChartPlane) (t t' : ℝ) :
    dist (rsFacePt q₀ t) (rsFacePt q₀ t') ≤ |t - t'| := by
  rw [rs_dist_eq_two]
  simp only [rsFacePt, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add]
  rw [Real.sqrt_sq_eq_abs]
  exact rs_clamp_lip _ _ _ _

theorem rsFacePt_eq {q₀ q : ChartPlane} (hq : q ∈ rrClosedPatch q₀ 1) (h0 : q 0 = 0) :
    rsFacePt q₀ (q 1) = q := by
  have h1 := (rs_abs_coord_le_dist q q₀ 1).trans hq.1
  rw [abs_le] at h1
  have hc : max (q₀ 1 - 1) (min (q 1) (q₀ 1 + 1)) = q 1 := by
    rw [min_eq_left (by linarith), max_eq_right (by linarith)]
  ext i
  fin_cases i
  · simp [rsFacePt, h0]
  · simp [rsFacePt, hc]

/-- The face datum `h(t) = f₁ - m f₀` at the clamped face point. -/
def rsTraceFun (q₀ : ChartPlane) (m : ℝ) (f : ChartPlane → Covector) (t : ℝ) : ℝ :=
  f (rsFacePt q₀ t) 1 - m * f (rsFacePt q₀ t) 0

theorem rs_abs_traceFun_le {q₀ : ChartPlane} (hq₀ : q₀ 0 = 0) {m : ℝ}
    {f : ChartPlane → Covector} {M : ℝ} (hf : ∀ q ∈ rrClosedPatch q₀ 1, ‖f q‖ ≤ M) (t : ℝ) :
    |rsTraceFun q₀ m f t| ≤ (1 + |m|) * M := by
  have h := hf _ (rsFacePt_mem hq₀ t)
  have h0 : |f (rsFacePt q₀ t) 0| ≤ M := (norm_le_pi_norm _ 0).trans h
  have h1 : |f (rsFacePt q₀ t) 1| ≤ M := (norm_le_pi_norm _ 1).trans h
  unfold rsTraceFun
  calc |f (rsFacePt q₀ t) 1 - m * f (rsFacePt q₀ t) 0|
      ≤ |f (rsFacePt q₀ t) 1| + |m| * |f (rsFacePt q₀ t) 0| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ M + |m| * M := by gcongr
    _ = (1 + |m|) * M := by ring

theorem rs_traceFun_holder {β : ℝ≥0} {q₀ : ChartPlane} (hq₀ : q₀ 0 = 0) {m : ℝ}
    {f : ChartPlane → Covector} {M : ℝ≥0} (hf : HolderOnWith M β f (rrClosedPatch q₀ 1))
    (t t' : ℝ) :
    |rsTraceFun q₀ m f t - rsTraceFun q₀ m f t'| ≤ (1 + |m|) * M * |t - t'| ^ (β : ℝ) := by
  have h := (hf.dist_le (rsFacePt_mem hq₀ t) (rsFacePt_mem hq₀ t')).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (rsFacePt_dist q₀ t t')
      β.coe_nonneg) M.coe_nonneg)
  rw [dist_eq_norm] at h
  have h0 : |f (rsFacePt q₀ t) 0 - f (rsFacePt q₀ t') 0| ≤ M * |t - t'| ^ (β : ℝ) :=
    (norm_le_pi_norm (f (rsFacePt q₀ t) - f (rsFacePt q₀ t')) 0).trans h
  have h1 : |f (rsFacePt q₀ t) 1 - f (rsFacePt q₀ t') 1| ≤ M * |t - t'| ^ (β : ℝ) :=
    (norm_le_pi_norm (f (rsFacePt q₀ t) - f (rsFacePt q₀ t')) 1).trans h
  unfold rsTraceFun
  have he : f (rsFacePt q₀ t) 1 - m * f (rsFacePt q₀ t) 0 -
      (f (rsFacePt q₀ t') 1 - m * f (rsFacePt q₀ t') 0) =
      (f (rsFacePt q₀ t) 1 - f (rsFacePt q₀ t') 1) -
        m * (f (rsFacePt q₀ t) 0 - f (rsFacePt q₀ t') 0) := by ring
  rw [he]
  calc _ ≤ |f (rsFacePt q₀ t) 1 - f (rsFacePt q₀ t') 1| +
        |m| * |f (rsFacePt q₀ t) 0 - f (rsFacePt q₀ t') 0| := by
        rw [← abs_mul]; exact abs_sub _ _
    _ ≤ M * |t - t'| ^ (β : ℝ) + |m| * (M * |t - t'| ^ (β : ℝ)) := by gcongr
    _ = _ := by ring

theorem rs_traceFun_continuous {β : ℝ≥0} (hβ : 0 < β) {q₀ : ChartPlane} (hq₀ : q₀ 0 = 0)
    {m : ℝ} {f : ChartPlane → Covector} {M : ℝ≥0}
    (hf : HolderOnWith M β f (rrClosedPatch q₀ 1)) : Continuous (rsTraceFun q₀ m f) := by
  have hH : HolderOnWith ((1 + |m|) * M).toNNReal β (rsTraceFun q₀ m f) univ :=
    HolderOnWith.of_dist_le fun t _ t' _ => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact rs_traceFun_holder hq₀ hf t t'
  exact continuousOn_univ.1 (hH.continuousOn hβ)

/-- The d'Alembert correction field `G = (-(h(u) - h(s))/2, (h(u) + h(s))/2)`, `u = x₁ + x₀`,
`s = x₁ - x₀`. -/
def rsTraceField (h : ℝ → ℝ) (x : ChartPlane) : Covector :=
  ![-((h (x 1 + x 0) - h (x 1 - x 0)) / 2), (h (x 1 + x 0) + h (x 1 - x 0)) / 2]

/-- The correction field is weakly divergence free. -/
theorem rs_traceField_weak {h : ℝ → ℝ} (hc : Continuous h) {q₀ : ChartPlane} {r : ℝ}
    {χ : ChartPlane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ rrPatch q₀ r) :
    ∫ x in rrPatch q₀ r, fderiv ℝ χ x (WithLp.toLp 2 (rsTraceField h x)) = 0 := by
  set H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, h s
  have hH : ∀ t, HasDerivAt H (h t) t := fun t => (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  set ℓp : ChartPlane →L[ℝ] ℝ := EuclideanSpace.proj 1 + EuclideanSpace.proj 0
  set ℓm : ChartPlane →L[ℝ] ℝ := EuclideanSpace.proj 1 - EuclideanSpace.proj 0
  set ψ : ChartPlane → ℝ := fun x => (H (ℓp x) - H (ℓm x)) / 2
  set D : ChartPlane → Covector := fun x =>
    ![(h (ℓp x) + h (ℓm x)) / 2, (h (ℓp x) - h (ℓm x)) / 2]
  have hℓ : ∀ x : ChartPlane, ℓp x = x 1 + x 0 ∧ ℓm x = x 1 - x 0 := fun x => by
    simp [ℓp, ℓm]
  have hℓe : ℓp (e 0) = 1 ∧ ℓp (e 1) = 1 ∧ ℓm (e 0) = -1 ∧ ℓm (e 1) = 1 := by
    simp [ℓp, ℓm, EuclideanSpace.basisFun_apply]
  have hd : ∀ x ∈ (univ : Set ChartPlane), DifferentiableAt ℝ ψ x ∧
      chartDifferential ψ x = D x := fun x _ => by
    have hp := (hH (ℓp x)).comp_hasFDerivAt x ℓp.hasFDerivAt
    have hm := (hH (ℓm x)).comp_hasFDerivAt x ℓm.hasFDerivAt
    have hψ : HasFDerivAt ψ ((1 / 2 : ℝ) • (h (ℓp x) • ℓp - h (ℓm x) • ℓm)) x := by
      have := (hp.sub hm).const_smul (1 / 2 : ℝ)
      convert this using 1
      funext y
      simp only [ψ, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, smul_eq_mul]
      ring
    refine ⟨hψ.differentiableAt, ?_⟩
    funext i
    simp only [chartDifferential, hψ.fderiv, smul_apply, sub_apply, smul_eq_mul]
    obtain ⟨h1, h2, h3, h4⟩ := hℓe
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, h1, h3, D, Matrix.cons_val_zero]; ring
    · simp only [Fin.mk_one, Fin.isValue, h2, h4, D, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
  have hDc : Continuous D := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ((hc.comp ℓp.continuous).add (hc.comp ℓm.continuous)).div_const 2
    · exact ((hc.comp ℓp.continuous).sub (hc.comp ℓm.continuous)).div_const 2
  have hχc := rs_hasCompactSupport hχs
  have hsym := rs_weak_symm isOpen_univ hd hDc.continuousOn hχ hχc (subset_univ _)
  have hpt : ∀ x, fderiv ℝ χ x (WithLp.toLp 2 (rsTraceField h x)) =
      -(fderiv ℝ χ x (e 0) * D x 1) + fderiv ℝ χ x (e 1) * D x 0 := fun x => by
    rw [rs_clm_toLp]
    simp only [rsTraceField, D, (hℓ x).1, (hℓ x).2, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hdχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hI : ∀ i j : Fin 2, Integrable fun x => fderiv ℝ χ x (e i) * D x j := fun i j =>
    rb_integrable_of_tsupport hχc
      ((hdχ.clm_apply continuous_const).mul ((continuous_apply j).comp hDc)).continuousOn
      fun x hx => by simp [fderiv_of_notMem_tsupport ℝ hx]
  rw [rs_patch_integral_eq hχs]
  simp_rw [hpt]
  have hN : Integrable fun x => -(fderiv ℝ χ x (e 0) * D x 1) := (hI 0 1).neg
  rw [integral_add hN (hI 1 0), integral_neg, hsym]
  simp
end PLaplaceGenus

#print axioms PLaplaceGenus.rs_weak_symm
#print axioms PLaplaceGenus.rs_symmetrize
#print axioms PLaplaceGenus.rs_traceField_weak
#print axioms PLaplaceGenus.rs_traceFun_holder
