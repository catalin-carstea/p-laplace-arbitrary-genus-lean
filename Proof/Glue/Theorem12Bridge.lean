import Proof.Glue.ImmersionDeveloping
import CoordinatePiola
import FluxFrechet
import SurfaceConformalDevelopingMetric
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

/-!
# Bridges from the Wolff ambient endpoint to the form of Theorem 1.2

* `fluxVector_flip`, `coordinateDivergence_flip`, `gradient_comp_planeFlip`: the divergence
  equation is invariant under the plane reflection `(x, y) ↦ (x, -y)`;
* `chartEquation_of_positive`: the endpoint states the equation only in parametrisations with
  positive developing Jacobian; this gives it in every chart of the developed open set, with the
  coordinate matrix of the conformal developing metric;
* `exists_unit_of_le_norm_mgradient`: a lower bound on the length of the gradient gives unit
  vectors with the same lower bound on the differential.
-/

noncomputable section

open Set Function Topology Filter Matrix TauCeti Bundle
open scoped Manifold ContDiff Topology RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false

namespace PLaplaceGenus.ImmersionGlue

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HS" => (𝓡∂ 2)
local notation "IA" => (𝓡 2)
local notation "IR" => 𝓘(ℝ, ℝ)

/-! ## The reflection matrix -/

/-- The matrix of `planeFlip`. -/
def flipMat : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

theorem flipMat_mul_flipMat : flipMat * flipMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flipMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem flipMat_inv : flipMat⁻¹ = flipMat := Matrix.inv_eq_left_inv flipMat_mul_flipMat

theorem flipMat_transpose : flipMatᵀ = flipMat := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flipMat]

theorem det_flipMat : flipMat.det = -1 := by simp [flipMat, Matrix.det_fin_two]

theorem dotProduct_flipMat (x y : Fin 2 → ℝ) :
    (flipMat *ᵥ x) ⬝ᵥ (flipMat *ᵥ y) = x ⬝ᵥ y := by
  simp [flipMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fluxVector_flip (p : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) (a : Fin 2 → ℝ) :
    fluxVector p (flipMat * G * flipMat) (flipMat *ᵥ a) = flipMat *ᵥ fluxVector p G a := by
  have hinv : (flipMat * G * flipMat)⁻¹ = flipMat * G⁻¹ * flipMat := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, flipMat_inv, ← Matrix.mul_assoc]
  have hdet : (flipMat * G * flipMat).det = G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, det_flipMat]; ring
  have hv : (flipMat * G⁻¹ * flipMat) *ᵥ (flipMat *ᵥ a) = flipMat *ᵥ (G⁻¹ *ᵥ a) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, flipMat_mul_flipMat, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
  have hlen : lengthSq (flipMat * G * flipMat) (flipMat *ᵥ a) = lengthSq G a := by
    unfold lengthSq
    rw [hinv, hv, dotProduct_flipMat]
  unfold fluxVector
  rw [hdet, hlen, hinv, hv, Matrix.mulVec_smul]

/-! ## The reflection as an equivalence -/

theorem planeFlip_planeFlip (v : E) : planeFlip (planeFlip v) = v := by
  ext i; fin_cases i <;> simp [planeFlip_apply]

/-- `planeFlip` as a continuous linear equivalence. -/
def flipEquiv : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.equivOfInverse planeFlip planeFlip planeFlip_planeFlip planeFlip_planeFlip

theorem coe_flipEquiv : ⇑flipEquiv = ⇑planeFlip := rfl

theorem ofLp_planeFlip (v : E) : WithLp.ofLp (planeFlip v) = flipMat *ᵥ WithLp.ofLp v := by
  ext i; fin_cases i <;> simp [planeFlip_apply, flipMat, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem toLp_flipMat_mulVec (y : Fin 2 → ℝ) :
    (WithLp.toLp 2 (flipMat *ᵥ y) : E) = planeFlip (WithLp.toLp 2 y) := by
  ext i; fin_cases i <;> simp [planeFlip_apply, flipMat, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

theorem euclideanJacobian_planeFlip : euclideanJacobian planeFlip = flipMat := by
  unfold euclideanJacobian planeFlip flipMat
  simp only [LinearMap.coe_toContinuousLinearMap]
  exact LinearMap.toMatrix_toLin _ _ _

theorem euclideanJacobian_comp_planeFlip (A : E →L[ℝ] E) :
    euclideanJacobian (A.comp planeFlip) = euclideanJacobian A * flipMat := by
  rw [← euclideanJacobian_planeFlip]
  unfold euclideanJacobian
  exact LinearMap.toMatrix_comp _ _ _ (A : E →ₗ[ℝ] E) (planeFlip : E →ₗ[ℝ] E)

/-! ## Divergence and gradient under the reflection -/

theorem coordinateDivergence_congr {V V' : E → E} {z : E} (h : V =ᶠ[𝓝 z] V') :
    coordinateDivergence V z = coordinateDivergence V' z := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (fun y => V y i) =ᶠ[𝓝 z] (fun y => V' y i) := h.mono fun y hy => congrArg (fun v : E => v i) hy
  rw [hi.fderiv_eq]

theorem planeFlip_basis0 :
    planeFlip (EuclideanSpace.basisFun (Fin 2) ℝ 0) = EuclideanSpace.basisFun (Fin 2) ℝ 0 := by
  ext i; fin_cases i <;> simp [planeFlip_apply]

theorem planeFlip_basis1 :
    planeFlip (EuclideanSpace.basisFun (Fin 2) ℝ 1) = -EuclideanSpace.basisFun (Fin 2) ℝ 1 := by
  ext i; fin_cases i <;> simp [planeFlip_apply]

theorem coordinateDivergence_flip (V : E → E) (z : E) :
    coordinateDivergence (fun w => planeFlip (V (planeFlip w))) z =
      coordinateDivergence V (planeFlip z) := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum, Fin.sum_univ_two,
    Fin.sum_univ_two]
  have h0 : (fun w => planeFlip (V (planeFlip w)) 0) = (fun y => V y 0) ∘ flipEquiv := by
    funext w; simp [planeFlip_apply, coe_flipEquiv]
  have h1 : (fun w => planeFlip (V (planeFlip w)) 1) =
      -((fun y => V y 1) ∘ flipEquiv) := by
    funext w; simp [planeFlip_apply, coe_flipEquiv]
  rw [h0, h1, fderiv_neg, flipEquiv.comp_right_fderiv, flipEquiv.comp_right_fderiv]
  simp only [neg_apply, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, coe_flipEquiv, planeFlip_basis0,
    planeFlip_basis1, map_neg, neg_neg]

theorem inner_planeFlip_left (a v : E) : ⟪planeFlip a, v⟫ = ⟪a, planeFlip v⟫ := by
  have h := inner_planeFlip a (planeFlip v)
  rwa [planeFlip_planeFlip] at h

theorem gradient_comp_planeFlip (f : E → ℝ) (z : E) :
    gradient (f ∘ planeFlip) z = planeFlip (gradient f (planeFlip z)) := by
  apply ext_inner_right ℝ
  intro v
  have hc : (f ∘ planeFlip) = f ∘ flipEquiv := rfl
  rw [inner_planeFlip_left, gradient, gradient, InnerProductSpace.toDual_symm_apply,
    InnerProductSpace.toDual_symm_apply, hc, flipEquiv.comp_right_fderiv]
  rfl

/-! ## The coordinate matrix of the conformal developing metric -/

section Chart

variable {W : Type} [TopologicalSpace W] [ChartedSpace E W] [IsManifold IA ∞ W]

theorem mfderiv_comp_chart_symm (κW : W → E) (hκ : ContMDiff IA IA ∞ κW)
    {e : OpenPartialHomeomorph W E} (he : e ∈ atlas E W) {w : E} (hw : w ∈ e.target) (v : E) :
    mfderiv IA IA κW (e.symm w) (mfderiv IA IA e.symm w v) = fderiv ℝ (κW ∘ e.symm) w v := by
  have he' := IsManifold.subset_maximalAtlas (I := IA) (n := 1) he
  have h := mfderiv_comp_apply w (hκ.mdifferentiableAt (x := e.symm w) (by simp))
    (mdifferentiableAt_symm_of_mem_maximalAtlas he' hw) v
  rw [← h, mfderiv_eq_fderiv]
  rfl

theorem gram_chart (κW : W → E) (hκ : ContMDiff IA IA ∞ κW)
    (hImm : ∀ y, Injective (mfderiv IA IA κW y)) (lf : W → ℝ) (hlf : ContMDiff IA IR ∞ lf)
    {e : OpenPartialHomeomorph W E} (he : e ∈ atlas E W) {w : E} (hw : w ∈ e.target) :
    (Matrix.of fun k l => (surfaceConformalDevelopingMetric κW hκ hImm lf hlf).inner (e.symm w)
        (mfderiv IA IA e.symm w (EuclideanSpace.single k 1))
        (mfderiv IA IA e.symm w (EuclideanSpace.single l 1))) =
      Real.exp (2 * lf (e.symm w)) •
        ((euclideanJacobian (fderiv ℝ (κW ∘ e.symm) w))ᵀ *
          euclideanJacobian (fderiv ℝ (κW ∘ e.symm) w)) := by
  ext k l
  rw [Matrix.of_apply, surfaceConformalDevelopingMetric_inner,
    mfderiv_comp_chart_symm κW hκ he hw, mfderiv_comp_chart_symm κW hκ he hw]
  simp [euclideanJacobian, Matrix.mul_apply, LinearMap.toMatrix_apply, PiLp.inner_apply,
    Fin.sum_univ_two]
  ring

theorem injective_fderiv_chart (κW : W → E) (hκ : ContMDiff IA IA ∞ κW)
    (hImm : ∀ y, Injective (mfderiv IA IA κW y))
    {e : OpenPartialHomeomorph W E} (he : e ∈ atlas E W) {w : E} (hw : w ∈ e.target) :
    Injective (fderiv ℝ (κW ∘ e.symm) w) := by
  have he' := IsManifold.subset_maximalAtlas (I := IA) (n := 1) he
  have hsD := mdifferentiableAt_symm_of_mem_maximalAtlas he' hw
  have heD := mdifferentiableAt_of_mem_maximalAtlas he' (e.map_target hw)
  -- `mfderiv e.symm` has a left inverse
  have hev : (e ∘ e.symm) =ᶠ[𝓝 w] id := by
    filter_upwards [e.open_target.mem_nhds hw] with y hy
    exact e.right_inv hy
  have hleft : ∀ v, mfderiv IA IA e (e.symm w) (mfderiv IA IA e.symm w v) = v := by
    intro v
    have h := mfderiv_comp_apply w heD hsD v
    rw [← h, hev.mfderiv_eq, mfderiv_id]
    rfl
  intro a b hab
  have h : mfderiv IA IA e.symm w a = mfderiv IA IA e.symm w b := by
    apply hImm
    rw [mfderiv_comp_chart_symm κW hκ he hw, mfderiv_comp_chart_symm κW hκ he hw]
    exact hab
  rw [← hleft a, ← hleft b, h]

theorem det_euclideanJacobian (A : E →L[ℝ] E) : (euclideanJacobian A).det = A.det := by
  unfold euclideanJacobian
  rw [LinearMap.det_toMatrix]

set_option maxHeartbeats 4000000 in
/-- **The equation in every chart.** -/
theorem chartEquation_of_positive (κW : W → E) (hκ : ContMDiff IA IA ∞ κW)
    (hImm : ∀ y, Injective (mfderiv IA IA κW y)) (lf : W → ℝ) (hlf : ContMDiff IA IR ∞ lf)
    (σW u : W → ℝ) (p : ℝ)
    (hEq : ∀ (O : TopologicalSpace.Opens E) (r : E → W), ContMDiffOn IA IA ∞ r O →
      (∀ q ∈ O, 0 < (euclideanJacobian (fderiv ℝ (κW ∘ r) q)).det) →
      ∀ q ∈ O, coordinateDivergence (fun z => WithLp.toLp 2
        (σW (r z) • fluxVector p (Real.exp (2 * lf (r z)) •
          ((euclideanJacobian (fderiv ℝ (κW ∘ r) z))ᵀ * euclideanJacobian (fderiv ℝ (κW ∘ r) z)))
          (WithLp.ofLp (gradient (u ∘ r) z)))) q = 0)
    {e : OpenPartialHomeomorph W E} (he : e ∈ atlas E W) {z : E} (hz : z ∈ e.target) :
    coordinateDivergence (fun w => WithLp.toLp 2
      (σW (e.symm w) • fluxVector p
        (Matrix.of fun k l => (surfaceConformalDevelopingMetric κW hκ hImm lf hlf).inner (e.symm w)
          (mfderiv IA IA e.symm w (EuclideanSpace.single k 1))
          (mfderiv IA IA e.symm w (EuclideanSpace.single l 1)))
        (WithLp.ofLp (gradient (u ∘ e.symm) w)))) z = 0 := by
  have he' := IsManifold.subset_maximalAtlas (I := IA) (n := ∞) he
  have hT : IsOpen e.target := e.open_target
  set P : E → Matrix (Fin 2) (Fin 2) ℝ := fun w => euclideanJacobian (fderiv ℝ (κW ∘ e.symm) w)
    with hPdef
  have hsmooth : ContMDiffOn IA IA ∞ e.symm e.target := contMDiffOn_symm_of_mem_maximalAtlas he'
  have hKd : ContDiffOn ℝ ∞ (κW ∘ e.symm) e.target :=
    (hκ.comp_contMDiffOn hsmooth).contDiffOn
  have hcontP : ContinuousOn (fun w => (P w).det) e.target := by
    have h := (ContinuousLinearMap.continuous_det).comp_continuousOn
      (hKd.continuousOn_fderiv_of_isOpen hT (by simp))
    refine h.congr fun w _ => ?_
    simp only [hPdef, det_euclideanJacobian, Function.comp_apply]
  have hne : ∀ w ∈ e.target, (P w).det ≠ 0 := by
    intro w hw h0
    rw [hPdef, det_euclideanJacobian] at h0
    have hker := (LinearMap.det_eq_zero_iff_ker_ne_bot).1 h0
    exact hker (LinearMap.ker_eq_bot.mpr (injective_fderiv_chart κW hκ hImm he hw))
  -- the reference field agrees near `z` with the endpoint field for `r = e.symm`
  have hGz : ∀ w ∈ e.target, (Matrix.of fun k l =>
      (surfaceConformalDevelopingMetric κW hκ hImm lf hlf).inner (e.symm w)
        (mfderiv IA IA e.symm w (EuclideanSpace.single k 1))
        (mfderiv IA IA e.symm w (EuclideanSpace.single l 1))) =
      Real.exp (2 * lf (e.symm w)) • ((P w)ᵀ * P w) :=
    fun w hw => gram_chart κW hκ hImm lf hlf he hw
  rcases lt_or_gt_of_ne (hne z hz) with hneg | hpos
  · -- negative orientation: reparametrise by the reflection
    let O : TopologicalSpace.Opens E :=
      ⟨planeFlip ⁻¹' (e.target ∩ (fun w => (P w).det) ⁻¹' Iio 0),
        (hcontP.isOpen_inter_preimage hT isOpen_Iio).preimage planeFlip.continuous⟩
    have hFz : planeFlip z ∈ O := by
      change planeFlip (planeFlip z) ∈ e.target ∩ (fun w => (P w).det) ⁻¹' Iio 0
      rw [planeFlip_planeFlip]
      exact ⟨hz, hneg⟩
    have hr : ContMDiffOn IA IA ∞ (e.symm ∘ planeFlip) O :=
      hsmooth.comp ((planeFlip.contDiff (n := ∞)).contMDiff.contMDiffOn) fun q hq => hq.1
    have hJr : ∀ q, euclideanJacobian (fderiv ℝ (κW ∘ e.symm ∘ planeFlip) q) =
        P (planeFlip q) * flipMat := by
      intro q
      have hc : (κW ∘ e.symm ∘ planeFlip) = (κW ∘ e.symm) ∘ flipEquiv := rfl
      rw [hc, flipEquiv.comp_right_fderiv]
      exact euclideanJacobian_comp_planeFlip _
    have hposO : ∀ q ∈ O, 0 < (euclideanJacobian (fderiv ℝ (κW ∘ e.symm ∘ planeFlip) q)).det := by
      intro q hq
      rw [hJr, Matrix.det_mul, det_flipMat]
      have : (P (planeFlip q)).det < 0 := hq.2
      linarith
    have h := hEq O (e.symm ∘ planeFlip) hr hposO (planeFlip z) hFz
    rw [← planeFlip_planeFlip z, ← coordinateDivergence_flip]
    rw [← h]
    refine coordinateDivergence_congr ?_
    have hmem : planeFlip ⁻¹' e.target ∈ 𝓝 (planeFlip z) :=
      planeFlip.continuous.continuousAt.preimage_mem_nhds
        (by rw [planeFlip_planeFlip]; exact hT.mem_nhds hz)
    filter_upwards [hmem] with q hq
    simp only [Function.comp_apply]
    have hg : gradient (u ∘ e.symm ∘ planeFlip) q = planeFlip (gradient (u ∘ e.symm) (planeFlip q)) :=
      gradient_comp_planeFlip (u ∘ e.symm) q
    rw [hGz _ hq, hJr, hg, ofLp_planeFlip]
    have hmat : (P (planeFlip q) * flipMat)ᵀ * (P (planeFlip q) * flipMat) =
        flipMat * ((P (planeFlip q))ᵀ * P (planeFlip q)) * flipMat := by
      rw [Matrix.transpose_mul, flipMat_transpose, Matrix.mul_assoc, Matrix.mul_assoc,
        Matrix.mul_assoc]
    have hs : ∀ (a : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ),
        a • (flipMat * X * flipMat) = flipMat * (a • X) * flipMat := fun a X => by
      rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [hmat, hs, fluxVector_flip, ← Matrix.mulVec_smul,
      toLp_flipMat_mulVec]
  · -- positive orientation: the chart itself
    let O : TopologicalSpace.Opens E :=
      ⟨e.target ∩ (fun w => (P w).det) ⁻¹' Ioi 0, hcontP.isOpen_inter_preimage hT isOpen_Ioi⟩
    have h := hEq O e.symm (hsmooth.mono inter_subset_left) (fun q hq => hq.2) z ⟨hz, hpos⟩
    rw [← h]
    refine coordinateDivergence_congr ?_
    filter_upwards [hT.mem_nhds hz] with q hq
    rw [hGz q hq]

end Chart

/-! ## Unit vectors from a gradient bound -/

theorem exists_unit_of_le_norm_mgradient {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]
    (g : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (f : M → ℝ) {ε : ℝ} (hε : 0 < ε) (x : M)
    (h : letI : RiemannianBundle (TangentSpace HS : M → Type) := ⟨g.toRiemannianMetric⟩
      ε ≤ ‖Manifold.mgradient HS f x‖) :
    ∃ v : TangentSpace HS x, g.inner x v v ≤ 1 ∧ ε ≤ mfderiv HS IR f x v := by
  let : RiemannianBundle (TangentSpace HS : M → Type) := ⟨g.toRiemannianMetric⟩
  set G0 := Manifold.mgradient HS f x
  have hn : 0 < ‖G0‖ := lt_of_lt_of_le hε h
  refine ⟨‖G0‖⁻¹ • G0, ?_, ?_⟩
  · have h1 : g.inner x (‖G0‖⁻¹ • G0) (‖G0‖⁻¹ • G0) = ⟪‖G0‖⁻¹ • G0, ‖G0‖⁻¹ • G0⟫ := rfl
    rw [h1, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    rfl
  · have h2 : mfderiv HS IR f x (‖G0‖⁻¹ • G0) = mvfderiv HS f x (‖G0‖⁻¹ • G0) := rfl
    rw [h2, ← Manifold.inner_mgradient, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖G0‖⁻¹ * ‖G0‖ ^ 2 = ‖G0‖ := by field_simp
    rw [this]
    exact h

end PLaplaceGenus.ImmersionGlue

#print axioms PLaplaceGenus.ImmersionGlue.chartEquation_of_positive
#print axioms PLaplaceGenus.ImmersionGlue.exists_unit_of_le_norm_mgradient
