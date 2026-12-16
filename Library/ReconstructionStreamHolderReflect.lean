import ReconstructionGradientHolderStream
import ReconstructionSchauderFaceSymm

/-!
# Stream-function `C^α` estimate: the folded conjugate problem

For the stream-function premise `ReconstructionFlatStreamHolderPremise` we fold the patch across
the face: `rshHat x = (|x₀|, x₁)`. With `v = w - φ` (zero on the face), the odd reflection
`rshOdd v` is `C¹` on the folded domain `rshHat ⁻¹' B(q₀, r)` (its tangential derivative vanishes
on the face), so its gradient is weakly curl free there. The even reflection `S ∘ rshHat` of the
stream function is Lipschitz and, off the face, `∇(S ∘ rshHat) = rghRot (â ∇(rshOdd v) + f̂)` with
the reflected coefficients `â` and field `f̂`. Solving for the gradient of `rshOdd v` writes the
curl-free condition as an interior divergence-form equation for `S ∘ rshHat` with the measurable
elliptic coefficients `-rsJ â⁻¹ rsJ` (discontinuous across the face) and bounded field
`rsJ â⁻¹ f̂`.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-! ### Covector algebra -/

/-- Reflection of covectors `(ξ₀, ξ₁) ↦ (-ξ₀, ξ₁)`. -/
def rshR : Covector →L[ℝ] Covector :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin !![(-1 : ℝ), 0; 0, 1])

@[simp] theorem rshR_apply_zero (ξ : Covector) : rshR ξ 0 = -ξ 0 := by
  simp [rshR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem rshR_apply_one (ξ : Covector) : rshR ξ 1 = ξ 1 := by
  simp [rshR, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem rsh_cov_ext {ξ η : Covector} (h0 : ξ 0 = η 0) (h1 : ξ 1 = η 1) : ξ = η := by
  funext i; fin_cases i
  · exact h0
  · exact h1

theorem rshR_rshR (ξ : Covector) : rshR (rshR ξ) = ξ := rsh_cov_ext (by simp) (by simp)

theorem rsh_abs_coord_le (ξ : Covector) (i : Fin 2) : |ξ i| ≤ ‖ξ‖ := by
  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm ξ i

theorem rsh_norm_le_of_coord {ξ : Covector} {c : ℝ} (hc : 0 ≤ c) (h0 : |ξ 0| ≤ c)
    (h1 : |ξ 1| ≤ c) : ‖ξ‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg hc).2 fun i => ?_
  fin_cases i
  · simpa [Real.norm_eq_abs] using h0
  · simpa [Real.norm_eq_abs] using h1

theorem rshR_norm (ξ : Covector) : ‖rshR ξ‖ = ‖ξ‖ := by
  have h : ∀ ζ : Covector, ‖rshR ζ‖ ≤ ‖ζ‖ := fun ζ =>
    rsh_norm_le_of_coord (norm_nonneg _) (by simpa using rsh_abs_coord_le ζ 0)
      (by simpa using rsh_abs_coord_le ζ 1)
  exact le_antisymm (h ξ) (by simpa [rshR_rshR] using h (rshR ξ))

theorem rshR_dot (ξ η : Covector) : rshR ξ ⬝ᵥ η = ξ ⬝ᵥ rshR η := by
  simp [dotProduct, Fin.sum_univ_two]

theorem rsh_abs_dot_le (ξ η : Covector) : |ξ ⬝ᵥ η| ≤ 2 * ‖ξ‖ * ‖η‖ := by
  simp only [dotProduct, Fin.sum_univ_two]
  calc |ξ 0 * η 0 + ξ 1 * η 1| ≤ |ξ 0| * |η 0| + |ξ 1| * |η 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ ‖ξ‖ * ‖η‖ + ‖ξ‖ * ‖η‖ := by
        gcongr <;> exact rsh_abs_coord_le _ _
    _ = 2 * ‖ξ‖ * ‖η‖ := by ring

theorem rsh_rsJ_norm (ξ : Covector) : ‖rsJ ξ‖ = ‖ξ‖ := by
  refine le_antisymm (rsh_norm_le_of_coord (norm_nonneg _) ?_ ?_)
    (rsh_norm_le_of_coord (norm_nonneg _) ?_ ?_)
  · simpa [rsJ_apply_zero] using rsh_abs_coord_le ξ 1
  · simpa [rsJ_apply_one] using rsh_abs_coord_le ξ 0
  · simpa [rsJ_apply_one] using rsh_abs_coord_le (rsJ ξ) 1
  · simpa [rsJ_apply_zero] using rsh_abs_coord_le (rsJ ξ) 0

theorem rsh_rsJ_rghRot (ξ : Covector) : rsJ (rghRot ξ) = ξ :=
  rsh_cov_ext (by simp [rsJ_apply_zero, rghRot_apply_one])
    (by simp [rsJ_apply_one, rghRot_apply_zero])

theorem rsh_rsJ_dot (ξ η : Covector) : rsJ ξ ⬝ᵥ η = -(ξ ⬝ᵥ rsJ η) := by
  simp [dotProduct, Fin.sum_univ_two, rsJ_apply_zero, rsJ_apply_one]

theorem rsh_rghRot_rshR (ξ : Covector) : rghRot (rshR ξ) = -rshR (rghRot ξ) :=
  rsh_cov_ext (by simp [rghRot_apply_zero]) (by simp [rghRot_apply_one])

/-! ### Elliptic operators and their conjugate -/

/-- An elliptic operator is injective, with `‖η‖ ≤ (2/λ) ‖B η‖`. -/
theorem rsh_norm_le_of_elliptic {B : Covector →L[ℝ] Covector} {lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ B η ⬝ᵥ η) (η : Covector) :
    ‖η‖ ≤ 2 / lam * ‖B η‖ := by
  have h1 := (le_abs_self _).trans (rsh_abs_dot_le (B η) η)
  have h2 := (hB η).trans h1
  rcases (norm_nonneg η).eq_or_lt with h | h
  · rw [← h]; positivity
  · rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
    nlinarith

theorem rsh_isUnit_of_elliptic {B : Covector →L[ℝ] Covector} {lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ B η ⬝ᵥ η) : IsUnit B := by
  have hinj : Function.Injective B := by
    intro x y hxy
    have h := rsh_norm_le_of_elliptic hlam hB (x - y)
    rw [map_sub, hxy, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h)
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hinj, ?_⟩
  exact LinearMap.injective_iff_surjective (f := (B : Covector →ₗ[ℝ] Covector)) |>.1 hinj

/-- The conjugate coefficient `-J B⁻¹ J`. -/
def rshConj (B : Covector →L[ℝ] Covector) : Covector →L[ℝ] Covector :=
  -(rsJ.comp ((Ring.inverse B).comp rsJ))

theorem rsh_inverse_apply {B : Covector →L[ℝ] Covector} (hB : IsUnit B) (η : Covector) :
    Ring.inverse B (B η) = η := by
  have := congrArg (fun T : Covector →L[ℝ] Covector => T η) (Ring.inverse_mul_cancel B hB)
  simpa using this

theorem rsh_apply_inverse {B : Covector →L[ℝ] Covector} (hB : IsUnit B) (η : Covector) :
    B (Ring.inverse B η) = η := by
  have := congrArg (fun T : Covector →L[ℝ] Covector => T η) (Ring.mul_inverse_cancel B hB)
  simpa using this

/-- **The conjugate equation, pointwise.** If `ξ = rghRot (B G + f)` then
`rshConj B ξ + J B⁻¹ f = -J G`. -/
theorem rsh_conj_identity {B : Covector →L[ℝ] Covector} (hB : IsUnit B) (G f : Covector) :
    rshConj B (rghRot (B G + f)) + rsJ (Ring.inverse B f) = -rsJ G := by
  simp only [rshConj, neg_apply, ContinuousLinearMap.comp_apply,
    rsh_rsJ_rghRot, map_add, rsh_inverse_apply hB]
  abel

theorem rsh_norm_inverse_le {B : Covector →L[ℝ] Covector} {lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ B η ⬝ᵥ η) (ζ : Covector) :
    ‖Ring.inverse B ζ‖ ≤ 2 / lam * ‖ζ‖ := by
  have h := rsh_norm_le_of_elliptic hlam hB (Ring.inverse B ζ)
  rwa [rsh_apply_inverse (rsh_isUnit_of_elliptic hlam hB)] at h

theorem rsh_norm_rshConj_le {B : Covector →L[ℝ] Covector} {lam : ℝ} (hlam : 0 < lam)
    (hB : ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ B η ⬝ᵥ η) : ‖rshConj B‖ ≤ 2 / lam := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  simp only [rshConj, neg_apply, ContinuousLinearMap.comp_apply, norm_neg,
    rsh_rsJ_norm]
  exact (rsh_norm_inverse_le hlam hB _).trans_eq (by rw [rsh_rsJ_norm])

/-- Ellipticity of the conjugate coefficient. -/
theorem rsh_rshConj_elliptic {B : Covector →L[ℝ] Covector} {lam Lam : ℝ} (hlam : 0 < lam)
    (hLam : 0 < Lam) (hB : ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ B η ⬝ᵥ η) (hBL : ‖B‖ ≤ Lam)
    (ξ : Covector) : lam / Lam ^ 2 * ‖ξ‖ ^ 2 ≤ rshConj B ξ ⬝ᵥ ξ := by
  have hu := rsh_isUnit_of_elliptic hlam hB
  set η := Ring.inverse B (rsJ ξ) with hη
  have hBη : B η = rsJ ξ := rsh_apply_inverse hu _
  have hval : rshConj B ξ ⬝ᵥ ξ = B η ⬝ᵥ η := by
    simp only [rshConj, neg_apply, ContinuousLinearMap.comp_apply, ← hη]
    rw [neg_dotProduct, rsh_rsJ_dot, neg_neg, hBη, dotProduct_comm]
  have hn : ‖ξ‖ ≤ Lam * ‖η‖ := by
    rw [← rsh_rsJ_norm ξ, ← hBη]
    exact (B.le_opNorm η).trans (mul_le_mul_of_nonneg_right hBL (norm_nonneg _))
  rw [hval]
  refine le_trans ?_ (hB η)
  have h2 : ‖ξ‖ ^ 2 ≤ Lam ^ 2 * ‖η‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hn 2
    rwa [mul_pow] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hlam.le]

/-! ### The fold map and the folded domain -/

/-- The fold `x ↦ (|x₀|, x₁)`. -/
def rshHat (x : ChartPlane) : ChartPlane := if 0 ≤ x 0 then x else rsRefl 0 x

theorem rshHat_of_nonneg {x : ChartPlane} (h : 0 ≤ x 0) : rshHat x = x := by
  simp [rshHat, h]

theorem rshHat_of_neg {x : ChartPlane} (h : x 0 < 0) : rshHat x = rsRefl 0 x := by
  simp [rshHat, not_le.2 h]

theorem rshHat_zero (x : ChartPlane) : rshHat x 0 = |x 0| := by
  unfold rshHat; split_ifs with h
  · exact (abs_of_nonneg h).symm
  · rw [rsRefl_apply_zero, abs_of_neg (not_le.1 h)]

theorem rshHat_one (x : ChartPlane) : rshHat x 1 = x 1 := by
  unfold rshHat; split_ifs <;> simp [rsRefl_apply_one]

theorem rshHat_dist_le (x y : ChartPlane) : dist (rshHat x) (rshHat y) ≤ dist x y := by
  rw [rs_dist_eq_two, rs_dist_eq_two, rshHat_zero, rshHat_zero, rshHat_one, rshHat_one]
  apply Real.sqrt_le_sqrt
  have h := abs_abs_sub_abs_le (x 0) (y 0)
  have h2 : (|x 0| - |y 0|) ^ 2 ≤ (x 0 - y 0) ^ 2 := by
    rw [← sq_abs (|x 0| - |y 0|), ← sq_abs (x 0 - y 0)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  linarith

theorem rshHat_lipschitz : LipschitzWith 1 rshHat :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using rshHat_dist_le x y

theorem rshHat_nonneg (x : ChartPlane) : 0 ≤ rshHat x 0 := by
  rw [rshHat_zero]; exact abs_nonneg _

/-- The folded domain `rshHat ⁻¹' B(q₀, r)`. -/
def rshDom (q₀ : ChartPlane) (r : ℝ) : Set ChartPlane := rshHat ⁻¹' ball q₀ r

theorem rshDom_isOpen (q₀ : ChartPlane) (r : ℝ) : IsOpen (rshDom q₀ r) :=
  isOpen_ball.preimage rshHat_lipschitz.continuous

theorem rshHat_mem_closedPatch {q₀ x : ChartPlane} {r : ℝ} (hx : x ∈ rshDom q₀ r) :
    rshHat x ∈ rrClosedPatch q₀ r :=
  ⟨ball_subset_closedBall hx, rshHat_nonneg x⟩

theorem rshHat_mem_patch {q₀ x : ChartPlane} {r : ℝ} (hx : x ∈ rshDom q₀ r) (h0 : x 0 ≠ 0) :
    rshHat x ∈ rrPatch q₀ r :=
  ⟨hx, show 0 < rshHat x 0 by rw [rshHat_zero]; exact abs_pos.2 h0⟩

theorem rsh_mem_dom_of_nonneg {q₀ x : ChartPlane} {r : ℝ} (hx : x ∈ ball q₀ r) (h0 : 0 ≤ x 0) :
    x ∈ rshDom q₀ r := by
  show rshHat x ∈ ball q₀ r
  rwa [rshHat_of_nonneg h0]

theorem rsh_cthickening_subset {q₀ : ChartPlane} {r : ℝ} (hr : 0 < r) :
    cthickening (r / 4) (rrClosedPatch q₀ (r / 2)) ⊆ rshDom q₀ r := by
  intro z hz
  rcases (rrClosedPatch q₀ (r / 2)).eq_empty_or_nonempty with hK | hK
  · rw [hK, cthickening_empty] at hz; exact hz.elim
  obtain ⟨y, hy, hyz⟩ := IsCompact.exists_infDist_eq_dist (rb_isCompact_rrClosedPatch q₀ (r / 2)) hK z
  have hzy : dist z y ≤ r / 4 := by
    rw [← hyz, Metric.infDist]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (mem_cthickening_iff.1 hz)
  show rshHat z ∈ ball q₀ r
  rw [mem_ball]
  have h1 := rshHat_dist_le z y
  rw [rshHat_of_nonneg hy.2] at h1
  have h2 : dist y q₀ ≤ r / 2 := hy.1
  calc dist (rshHat z) q₀ ≤ dist (rshHat z) y + dist y q₀ := dist_triangle _ _ _
    _ < r := by linarith

/-! ### Odd reflection of a function vanishing on the face -/

/-- The data of a function vanishing on the face, `C¹` up to the face. -/
structure RshFace (q₀ : ChartPlane) (r : ℝ) (v : ChartPlane → ℝ) (G : ChartPlane → Covector) :
    Prop where
  q0 : 0 ≤ q₀ 0
  r0 : 0 < r
  cont : ContinuousOn v (rrClosedPatch q₀ r)
  diff : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ v q ∧ chartDifferential v q = G q
  gcont : ContinuousOn G (rrClosedPatch q₀ r)
  face : ∀ q ∈ rrClosedPatch q₀ r, q 0 = 0 → v q = 0

/-- The odd reflection. -/
def rshOdd (v : ChartPlane → ℝ) (x : ChartPlane) : ℝ :=
  if 0 ≤ x 0 then v x else -v (rsRefl 0 x)

/-- The reflection of covector fields matching `rshOdd` (and the reflected flux field). -/
def rshOddG (G : ChartPlane → Covector) (x : ChartPlane) : Covector :=
  if 0 ≤ x 0 then G x else -rshR (G (rsRefl 0 x))

/-- The reflected coefficients. -/
def rshCoef (a : ChartPlane → Covector →L[ℝ] Covector) (x : ChartPlane) :
    Covector →L[ℝ] Covector :=
  if 0 ≤ x 0 then a x else rshR.comp ((a (rsRefl 0 x)).comp rshR)

theorem rsh_rsSt_zero (ξ : Covector) : rsSt 0 ξ = rshR ξ :=
  rsh_cov_ext (by simp [rsSt]) (by simp [rsSt])

theorem rsh_rbLin_comp (ξ : Covector) : (rbLin ξ).comp (rsRefl 0) = rbLin (rshR ξ) := by
  rw [rbLin_comp_rsRefl, rsh_rsSt_zero]

theorem rsh_dist_rsRefl_le {q₀ x : ChartPlane} (hq₀ : 0 ≤ q₀ 0) (hx : x 0 ≤ 0) :
    dist (rsRefl 0 x) q₀ ≤ dist x q₀ := by
  have h := rshHat_dist_le x q₀
  rw [rshHat_of_nonneg hq₀] at h
  rcases hx.lt_or_eq with hx | hx
  · rwa [rshHat_of_neg hx] at h
  · rw [rsRefl_face hx]

/-- The tangential derivative vanishes on the face. -/
theorem RshFace.g_one {q₀ : ChartPlane} {r : ℝ} {v : ChartPlane → ℝ}
    {G : ChartPlane → Covector} (d : RshFace q₀ r v G) {x : ChartPlane} (hx : x ∈ ball q₀ r)
    (hx0 : x 0 = 0) : G x 1 = 0 := by
  have hxK : x ∈ rrClosedPatch q₀ r := ⟨ball_subset_closedBall hx, hx0.symm.le⟩
  have hW := rb_hasFDerivWithinAt_of_chartDifferential d.q0 d.r0 d.cont d.diff d.gcont x hxK
  set ℓ : ℝ → ChartPlane := fun t => x + t • e 1
  have hℓ : HasDerivAt ℓ (e 1) 0 := by
    simpa [ℓ] using ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add x
  set ε := r - dist x q₀
  have hε : 0 < ε := by have := mem_ball.1 hx; simp only [ε]; linarith
  have hmem : ∀ t ∈ ball (0 : ℝ) ε, ℓ t ∈ rrClosedPatch q₀ r := by
    intro t ht
    rw [mem_ball, Real.dist_eq, sub_zero] at ht
    refine ⟨?_, by simp [ℓ, hx0]⟩
    rw [mem_closedBall]
    calc dist (ℓ t) q₀ ≤ dist (ℓ t) x + dist x q₀ := dist_triangle _ _ _
      _ = |t| + dist x q₀ := by
          simp [ℓ, dist_eq_norm, norm_smul]
      _ ≤ r := by simp only [ε] at ht; linarith
  have hnhds : ℓ ⁻¹' rrClosedPatch q₀ r ∈ 𝓝 (0 : ℝ) :=
    Filter.mem_of_superset (ball_mem_nhds 0 hε) hmem
  have hℓ0 : ℓ 0 = x := by simp [ℓ]
  have hW' : HasFDerivWithinAt v (rbLin (G x)) (rrClosedPatch q₀ r) (ℓ 0) := by
    rw [hℓ0]; exact hW
  have hc : HasDerivWithinAt (v ∘ ℓ) (rbLin (G x) (e 1)) (ℓ ⁻¹' rrClosedPatch q₀ r) 0 :=
    hW'.comp_hasDerivWithinAt 0 hℓ.hasDerivWithinAt (mapsTo_preimage _ _)
  have hd := hc.hasDerivAt hnhds
  have hz : (v ∘ ℓ) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [ball_mem_nhds (0 : ℝ) hε] with t ht
    exact d.face _ (hmem t ht) (by simp [ℓ, hx0])
  have h0 := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz
  rw [rbLin_apply_basis] at hd
  exact hd.unique h0

theorem RshFace.hasFDerivAt {q₀ : ChartPlane} {r : ℝ} {v : ChartPlane → ℝ}
    {G : ChartPlane → Covector} (d : RshFace q₀ r v G) {x : ChartPlane}
    (hx : x ∈ rshDom q₀ r) : HasFDerivAt (rshOdd v) (rbLin (rshOddG G x)) x := by
  rcases lt_trichotomy (x 0) 0 with hx0 | hx0 | hx0
  · -- lower half
    have hSx : rsRefl 0 x ∈ rrPatch q₀ r := by
      have := rshHat_mem_patch hx hx0.ne
      rwa [rshHat_of_neg hx0] at this
    obtain ⟨hdw, hgw⟩ := d.diff _ hSx
    have hw : HasFDerivAt v (rbLin (G (rsRefl 0 x))) (rsRefl 0 x) := by
      rw [← hgw, ← rb_fderiv_eq_rbLin]; exact hdw.hasFDerivAt
    have hc := (hw.comp x (rsRefl 0).hasFDerivAt).neg
    rw [rsh_rbLin_comp, ← map_neg] at hc
    have hG : rshOddG G x = -rshR (G (rsRefl 0 x)) := by
      simp [rshOddG, not_le.2 hx0]
    rw [hG]
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds
      (show x ∈ {b : ChartPlane | b 0 < 0} from hx0)] with y hy
    simp [rshOdd, not_le.2 (show y 0 < 0 from hy)]
  · -- face point
    have hxb : x ∈ ball q₀ r := by
      have : rshHat x = x := rshHat_of_nonneg hx0.ge
      exact this ▸ hx
    have hxK : x ∈ rrClosedPatch q₀ r := ⟨ball_subset_closedBall hxb, hx0.ge⟩
    have hW := rb_hasFDerivWithinAt_of_chartDifferential d.q0 d.r0 d.cont d.diff d.gcont x hxK
    have hg1 := d.g_one hxb hx0
    have hG : rshOddG G x = G x := by simp [rshOddG, hx0]
    rw [hG]
    set U : Set ChartPlane := ball q₀ r ∩ {y | 0 ≤ y 0}
    set L : Set ChartPlane := ball q₀ r ∩ {y | y 0 ≤ 0}
    have hU : HasFDerivWithinAt (rshOdd v) (rbLin (G x)) U x := by
      have h1 : HasFDerivWithinAt v (rbLin (G x)) U x :=
        hW.mono fun y hy => ⟨ball_subset_closedBall hy.1, hy.2⟩
      refine h1.congr (fun y hy => ?_) ?_
      · simp [rshOdd, show 0 ≤ y 0 from hy.2]
      · simp [rshOdd, hx0]
    have hL : HasFDerivWithinAt (rshOdd v) (rbLin (G x)) L x := by
      have hmaps : MapsTo (rsRefl 0) L (rrClosedPatch q₀ r) := by
        intro y hy
        refine ⟨?_, by simp [rsRefl_apply_zero, show y 0 ≤ 0 from hy.2]⟩
        rw [mem_closedBall]
        exact (rsh_dist_rsRefl_le d.q0 hy.2).trans (mem_ball.1 hy.1).le
      have hW' : HasFDerivWithinAt v (rbLin (G x)) (rrClosedPatch q₀ r) (rsRefl 0 x) := by
        rw [rsRefl_face hx0]; exact hW
      have hc := (hW'.comp x (rsRefl 0).hasFDerivAt.hasFDerivWithinAt hmaps).neg
      rw [rsh_rbLin_comp, ← map_neg] at hc
      have hneg : -rshR (G x) = G x := rsh_cov_ext (by simp) (by simp [hg1])
      rw [hneg] at hc
      refine hc.congr (fun y hy => ?_) ?_
      · rcases (show y 0 ≤ 0 from hy.2).lt_or_eq with hy0 | hy0
        · simp [rshOdd, not_le.2 hy0]
        · have hyK : y ∈ rrClosedPatch q₀ r := ⟨ball_subset_closedBall hy.1, hy0.symm.le⟩
          simp [rshOdd, hy0, rsRefl_face hy0, d.face y hyK hy0]
      · simp [rshOdd, hx0, rsRefl_face hx0, d.face x hxK hx0]
    have hUL : U ∪ L = ball q₀ r := by
      ext y
      show (y ∈ ball q₀ r ∧ 0 ≤ y 0) ∨ (y ∈ ball q₀ r ∧ y 0 ≤ 0) ↔ y ∈ ball q₀ r
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; rcases le_total 0 (y 0) with h' | h'
        · exact Or.inl ⟨h, h'⟩
        · exact Or.inr ⟨h, h'⟩
    have := hU.union hL
    rw [hUL] at this
    exact this.hasFDerivAt (isOpen_ball.mem_nhds hxb)
  · -- upper half
    have hxP : x ∈ rrPatch q₀ r := by
      have := rshHat_mem_patch hx hx0.ne'
      rwa [rshHat_of_nonneg hx0.le] at this
    obtain ⟨hdw, hgw⟩ := d.diff _ hxP
    have hw : HasFDerivAt v (rbLin (G x)) x := by
      rw [← hgw, ← rb_fderiv_eq_rbLin]; exact hdw.hasFDerivAt
    have hG : rshOddG G x = G x := by simp [rshOddG, hx0.le]
    rw [hG]
    refine hw.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
      (show x ∈ {b : ChartPlane | 0 < b 0} from hx0)] with y hy
    simp [rshOdd, (show 0 < y 0 from hy).le]

theorem rshHat_of_nonpos {x : ChartPlane} (h : x 0 ≤ 0) : rshHat x = rsRefl 0 x := by
  rcases h.lt_or_eq with h | h
  · exact rshHat_of_neg h
  · rw [rshHat_of_nonneg h.ge, rsRefl_face h]

theorem rsh_refl_mem_closedPatch {q₀ x : ChartPlane} {r : ℝ} (hx : x ∈ rshDom q₀ r)
    (h : x 0 ≤ 0) : rsRefl 0 x ∈ rrClosedPatch q₀ r := by
  rw [← rshHat_of_nonpos h]; exact rshHat_mem_closedPatch hx

theorem rsh_mem_closedPatch_of_nonneg {q₀ x : ChartPlane} {r : ℝ} (hx : x ∈ rshDom q₀ r)
    (h : 0 ≤ x 0) : x ∈ rrClosedPatch q₀ r := by
  rw [← rshHat_of_nonneg h]; exact rshHat_mem_closedPatch hx

theorem RshFace.continuousOn_oddG {q₀ : ChartPlane} {r : ℝ} {v : ChartPlane → ℝ}
    {G : ChartPlane → Covector} (d : RshFace q₀ r v G) :
    ContinuousOn (rshOddG G) (rshDom q₀ r) := by
  have hcl1 : closure {x : ChartPlane | 0 ≤ x 0} ⊆ {x | 0 ≤ x 0} :=
    closure_minimal subset_rfl (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0))
  have hcl2 : closure {x : ChartPlane | ¬ 0 ≤ x 0} ⊆ {x | x 0 ≤ 0} :=
    closure_minimal (fun x hx => (not_le.1 hx).le)
      (isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const)
  show ContinuousOn (fun x => if 0 ≤ x 0 then G x else -rshR (G (rsRefl 0 x))) _
  refine ContinuousOn.if (fun x hx => ?_) ?_ ?_
  · rw [frontier_eq_closure_inter_closure] at hx
    have h1 := hcl1 hx.2.1
    have h2 : x 0 ≤ 0 := hcl2 (by have := hx.2.2; rwa [Set.compl_ofPred] at this)
    have h0 : x 0 = 0 := le_antisymm h2 h1
    have hxb : x ∈ ball q₀ r := (rshHat_of_nonneg h1) ▸ hx.1
    rw [rsRefl_face h0]
    exact rsh_cov_ext (by simp) (by simp [d.g_one hxb h0])
  · exact d.gcont.mono fun x hx => rsh_mem_closedPatch_of_nonneg hx.1 (hcl1 hx.2)
  · exact (rshR.continuous.comp_continuousOn (d.gcont.comp (rsRefl 0).continuous.continuousOn
      fun x (hx : x ∈ rshDom q₀ r ∩ closure {a : ChartPlane | ¬ 0 ≤ a 0}) =>
      rsh_refl_mem_closedPatch hx.1 (hcl2 hx.2))).neg

theorem rsh_chartDifferential_of_hasFDerivAt {u : ChartPlane → ℝ} {ξ : Covector}
    {x : ChartPlane} (h : HasFDerivAt u (rbLin ξ) x) : chartDifferential u x = ξ := by
  funext i
  show fderiv ℝ u x (e i) = ξ i
  rw [h.fderiv, rbLin_apply_basis]

theorem rsh_clm_toLp_rsJ (L : ChartPlane →L[ℝ] ℝ) (ξ : Covector) :
    L (WithLp.toLp 2 (rsJ ξ)) = L (e 0) * ξ 1 - L (e 1) * ξ 0 := by
  rw [rs_clm_toLp, rsJ_apply_zero, rsJ_apply_one]; ring

/-- **The odd reflection has a weakly curl-free gradient** on the folded domain. -/
theorem RshFace.curl {q₀ : ChartPlane} {r : ℝ} {v : ChartPlane → ℝ}
    {G : ChartPlane → Covector} (d : RshFace q₀ r v G) {χ : ChartPlane → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχs : tsupport χ ⊆ rshDom q₀ r) :
    ∫ x, fderiv ℝ χ x (WithLp.toLp 2 (rsJ (rshOddG G x))) = 0 := by
  have hGc := d.continuousOn_oddG
  have hsym := rs_weak_symm (rshDom_isOpen q₀ r) (ψ := rshOdd v) (G := rshOddG G)
    (fun x hx => ⟨(d.hasFDerivAt hx).differentiableAt,
      rsh_chartDifferential_of_hasFDerivAt (d.hasFDerivAt hx)⟩) hGc hχ hχc hχs
  have hdχ : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hint : ∀ i j : Fin 2, Integrable fun x => fderiv ℝ χ x (e i) * rshOddG G x j := by
    intro i j
    refine rb_integrable_of_tsupport hχc ?_ fun x hx => by
      simp [fderiv_of_notMem_tsupport ℝ hx]
    exact ((hdχ.clm_apply continuous_const).continuousOn.mul
      ((continuous_apply j).comp_continuousOn hGc)).mono hχs
  simp only [rsh_clm_toLp_rsJ]
  rw [integral_sub (hint 0 1) (hint 1 0), hsym, sub_self]

/-! ### The reflected stream function -/

theorem rsh_stream_grad {q₀ : ChartPlane} {r : ℝ} {S : ChartPlane → ℝ}
    {a : ChartPlane → Covector →L[ℝ] Covector} {G f : ChartPlane → Covector}
    (hS : ∀ q ∈ rrPatch q₀ r, DifferentiableAt ℝ S q ∧
      chartDifferential S q = rghRot (a q (G q) + f q))
    {x : ChartPlane} (hx : x ∈ rshDom q₀ r) (hx0 : x 0 ≠ 0) :
    DifferentiableAt ℝ (S ∘ rshHat) x ∧
      chartDifferential (S ∘ rshHat) x = rghRot (rshCoef a x (rshOddG G x) + rshOddG f x) := by
  have hP := rshHat_mem_patch hx hx0
  obtain ⟨hd, hg⟩ := hS _ hP
  have hw : HasFDerivAt S (rbLin (rghRot (a (rshHat x) (G (rshHat x)) + f (rshHat x))))
      (rshHat x) := by
    rw [← hg, ← rb_fderiv_eq_rbLin]; exact hd.hasFDerivAt
  rcases lt_or_gt_of_ne hx0 with hx0 | hx0
  · rw [rshHat_of_neg hx0] at hw
    have hc := hw.comp x (rsRefl 0).hasFDerivAt
    rw [rsh_rbLin_comp] at hc
    have hev : S ∘ rshHat =ᶠ[𝓝 x] S ∘ rsRefl 0 := by
      filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds
        (show x ∈ {b : ChartPlane | b 0 < 0} from hx0)] with y hy
      simp [rshHat_of_neg (show y 0 < 0 from hy)]
    have hc' := hc.congr_of_eventuallyEq hev
    refine ⟨hc'.differentiableAt, ?_⟩
    rw [rsh_chartDifferential_of_hasFDerivAt hc']
    have hA : rshCoef a x = rshR.comp ((a (rsRefl 0 x)).comp rshR) := by
      simp [rshCoef, not_le.2 hx0]
    have hG : rshOddG G x = -rshR (G (rsRefl 0 x)) := by simp [rshOddG, not_le.2 hx0]
    have hf : rshOddG f x = -rshR (f (rsRefl 0 x)) := by simp [rshOddG, not_le.2 hx0]
    rw [hA, hG, hf]
    simp only [ContinuousLinearMap.comp_apply, map_neg, rshR_rshR]
    rw [← map_neg (rshR), ← map_neg (rshR), ← map_add, rsh_rghRot_rshR, ← neg_add, map_neg, map_neg, neg_neg]
  · rw [rshHat_of_nonneg hx0.le] at hw
    have hev : S ∘ rshHat =ᶠ[𝓝 x] S := by
      filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
        (show x ∈ {b : ChartPlane | 0 < b 0} from hx0)] with y hy
      simp [rshHat_of_nonneg (show 0 < y 0 from hy).le]
    have hc' := hw.congr_of_eventuallyEq hev
    refine ⟨hc'.differentiableAt, ?_⟩
    rw [rsh_chartDifferential_of_hasFDerivAt hc']
    simp [rshCoef, rshOddG, hx0.le]

/-! ### The reflected coefficients -/

theorem rsh_coef_elliptic {q₀ : ChartPlane} {r lam : ℝ}
    {a : ChartPlane → Covector →L[ℝ] Covector}
    (hell : ∀ q ∈ rrClosedPatch q₀ r, ∀ η : Covector, lam * ‖η‖ ^ 2 ≤ a q η ⬝ᵥ η)
    {x : ChartPlane} (hx : x ∈ rshDom q₀ r) (η : Covector) :
    lam * ‖η‖ ^ 2 ≤ rshCoef a x η ⬝ᵥ η := by
  unfold rshCoef
  split_ifs with h
  · exact hell x (rsh_mem_closedPatch_of_nonneg hx h) η
  · have := hell _ (rsh_refl_mem_closedPatch hx (not_le.1 h).le) (rshR η)
    rw [rshR_norm] at this
    simpa [rshR_dot] using this

theorem rsh_coef_norm_le {q₀ : ChartPlane} {r Lam : ℝ}
    {a : ChartPlane → Covector →L[ℝ] Covector}
    (hbd : ∀ q ∈ rrClosedPatch q₀ r, ‖a q‖ ≤ Lam) {x : ChartPlane} (hx : x ∈ rshDom q₀ r) :
    ‖rshCoef a x‖ ≤ Lam := by
  unfold rshCoef
  split_ifs with h
  · exact hbd x (rsh_mem_closedPatch_of_nonneg hx h)
  · have hb := hbd _ (rsh_refl_mem_closedPatch hx (not_le.1 h).le)
    refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hb) fun ξ => ?_
    simp only [ContinuousLinearMap.comp_apply, rshR_norm]
    refine ((a _).le_opNorm _).trans ?_
    rw [rshR_norm]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem rsh_oddG_norm_le {q₀ : ChartPlane} {r B : ℝ} {f : ChartPlane → Covector}
    (hbd : ∀ q ∈ rrClosedPatch q₀ r, ‖f q‖ ≤ B) {x : ChartPlane} (hx : x ∈ rshDom q₀ r) :
    ‖rshOddG f x‖ ≤ B := by
  unfold rshOddG
  split_ifs with h
  · exact hbd x (rsh_mem_closedPatch_of_nonneg hx h)
  · rw [norm_neg, rshR_norm]; exact hbd _ (rsh_refl_mem_closedPatch hx (not_le.1 h).le)

theorem rsh_coef_continuousAt {q₀ : ChartPlane} {r : ℝ}
    {a : ChartPlane → Covector →L[ℝ] Covector} (ha : ContinuousOn a (rrClosedPatch q₀ r))
    {x : ChartPlane} (hx : x ∈ rshDom q₀ r) (hx0 : x 0 ≠ 0) : ContinuousAt (rshCoef a) x := by
  have hP := rshHat_mem_patch hx hx0
  have haP : ContinuousAt a (rshHat x) :=
    (ha.mono (rrPatch_subset_rrClosedPatch q₀ r)).continuousAt
      ((isOpen_rrPatch q₀ r).mem_nhds hP)
  rcases lt_or_gt_of_ne hx0 with hx0 | hx0
  · rw [rshHat_of_neg hx0] at haP
    have hT : Continuous fun B : Covector →L[ℝ] Covector => rshR.comp (B.comp rshR) :=
      continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
    have hc : ContinuousAt (fun y => rshR.comp ((a (rsRefl 0 y)).comp rshR)) x :=
      hT.continuousAt.comp (haP.comp (rsRefl 0).continuous.continuousAt)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds
      (show x ∈ {b : ChartPlane | b 0 < 0} from hx0)] with y hy
    simp [rshCoef, not_le.2 (show y 0 < 0 from hy)]
  · rw [rshHat_of_nonneg hx0.le] at haP
    refine haP.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
      (show x ∈ {b : ChartPlane | 0 < b 0} from hx0)] with y hy
    simp [rshCoef, (show 0 < y 0 from hy).le]

theorem rsh_oddG_continuousAt {q₀ : ChartPlane} {r : ℝ} {f : ChartPlane → Covector}
    (hf : ContinuousOn f (rrClosedPatch q₀ r))
    {x : ChartPlane} (hx : x ∈ rshDom q₀ r) (hx0 : x 0 ≠ 0) : ContinuousAt (rshOddG f) x := by
  have hP := rshHat_mem_patch hx hx0
  have hfP : ContinuousAt f (rshHat x) :=
    (hf.mono (rrPatch_subset_rrClosedPatch q₀ r)).continuousAt
      ((isOpen_rrPatch q₀ r).mem_nhds hP)
  rcases lt_or_gt_of_ne hx0 with hx0 | hx0
  · rw [rshHat_of_neg hx0] at hfP
    have hc : ContinuousAt (fun y => -rshR (f (rsRefl 0 y))) x :=
      (rshR.continuous.continuousAt.comp (hfP.comp (rsRefl 0).continuous.continuousAt)).neg
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const).mem_nhds
      (show x ∈ {b : ChartPlane | b 0 < 0} from hx0)] with y hy
    simp [rshOddG, not_le.2 (show y 0 < 0 from hy)]
  · rw [rshHat_of_nonneg hx0.le] at hfP
    refine hfP.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
      (show x ∈ {b : ChartPlane | 0 < b 0} from hx0)] with y hy
    simp [rshOddG, (show 0 < y 0 from hy).le]

end PLaplaceGenus

#print axioms PLaplaceGenus.RshFace.curl
#print axioms PLaplaceGenus.RshFace.hasFDerivAt
#print axioms PLaplaceGenus.rsh_stream_grad
#print axioms PLaplaceGenus.rsh_rshConj_elliptic
#print axioms PLaplaceGenus.rsh_conj_identity
#print axioms PLaplaceGenus.rsh_cthickening_subset
