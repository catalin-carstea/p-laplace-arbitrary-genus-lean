import ReconstructionSchauderFaceTrace
import ReconstructionSchauderFaceCutoff

/-!
# Reconstruction, G1 face premise: the oblique reflection

For `m : ℝ` the oblique reflection `S x = x - 2 x₀ (1, m)` is a linear involution fixing the face,
with `|det S| = 1`. For a symmetric constant matrix with `A₁₀ = m A₀₀` it satisfies
`A Sᵀ = S A`, so the odd reflection `-w ∘ S` of a solution solves the same equation with the
reflected field `-S f ∘ S`.

This file collects the elementary geometry: coordinates, norm bounds, measure preservation, the
covector actions `rsSv` (`S` on covectors) and `rsSt` (`Sᵀ`), a gluing lemma for Hölder bounds
across the face, and a Taylor criterion for differentiability.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

open TauCeti

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The vector `(1, m)`. -/
def rsReflVec (m : ℝ) : ChartPlane := WithLp.toLp 2 ![1, m]

/-- The oblique reflection `S x = x - 2 x₀ (1, m)`. -/
def rsRefl (m : ℝ) : ChartPlane →L[ℝ] ChartPlane :=
  ContinuousLinearMap.id ℝ ChartPlane -
    (2 : ℝ) • (EuclideanSpace.proj (0 : Fin 2)).smulRight (rsReflVec m)

theorem rsRefl_apply_zero (m : ℝ) (x : ChartPlane) : rsRefl m x 0 = -x 0 := by
  simp [rsRefl, rsReflVec]; ring

theorem rsRefl_apply_one (m : ℝ) (x : ChartPlane) : rsRefl m x 1 = x 1 - 2 * m * x 0 := by
  simp [rsRefl, rsReflVec]; ring

theorem rs_chart_ext {x y : ChartPlane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem rsRefl_invol (m : ℝ) (x : ChartPlane) : rsRefl m (rsRefl m x) = x :=
  rs_chart_ext (by simp [rsRefl_apply_zero])
    (by simp only [rsRefl_apply_one, rsRefl_apply_zero]; ring)

theorem rsRefl_face {m : ℝ} {x : ChartPlane} (hx : x 0 = 0) : rsRefl m x = x :=
  rs_chart_ext (by simp [rsRefl_apply_zero, hx]) (by simp [rsRefl_apply_one, hx])

theorem rs_abs_coord_le_norm (x : ChartPlane) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa using rs_abs_coord_le_dist x 0 i

theorem rs_norm_eq_two (x : ChartPlane) : ‖x‖ = √(x 0 ^ 2 + x 1 ^ 2) := by
  simpa using rs_dist_eq_two x 0

theorem rs_norm_rsRefl_le (m : ℝ) (x : ChartPlane) : ‖rsRefl m x‖ ≤ (2 + 4 * |m|) * ‖x‖ := by
  rw [rs_norm_eq_two, rsRefl_apply_zero, rsRefl_apply_one]
  have h0 := rs_abs_coord_le_norm x 0
  have h1 := rs_abs_coord_le_norm x 1
  have hm := abs_nonneg m
  have hx := norm_nonneg x
  have hb : |x 1 - 2 * m * x 0| ≤ (1 + 2 * |m|) * ‖x‖ := by
    calc |x 1 - 2 * m * x 0| ≤ |x 1| + 2 * |m| * |x 0| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ ‖x‖ + 2 * |m| * ‖x‖ := by gcongr
      _ = _ := by ring
  have ha : (-x 0) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [neg_sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hb2 : (x 1 - 2 * m * x 0) ^ 2 ≤ ((1 + 2 * |m|) * ‖x‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [mul_nonneg hm hx, mul_nonneg (mul_nonneg hm hm) (mul_nonneg hx hx)]

theorem rs_dist_rsRefl_le (m : ℝ) (x y : ChartPlane) :
    dist (rsRefl m x) (rsRefl m y) ≤ (2 + 4 * |m|) * dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact rs_norm_rsRefl_le m _

/-- `S` as a homeomorphism. -/
def rsReflHomeo (m : ℝ) : ChartPlane ≃ₜ ChartPlane where
  toFun := rsRefl m
  invFun := rsRefl m
  left_inv := rsRefl_invol m
  right_inv := rsRefl_invol m
  continuous_toFun := (rsRefl m).continuous
  continuous_invFun := (rsRefl m).continuous

theorem rsRefl_measurableEmbedding (m : ℝ) : MeasurableEmbedding (rsRefl m) :=
  (rsReflHomeo m).measurableEmbedding

theorem rsRefl_measurePreserving (m : ℝ) :
    MeasurePreserving (rsRefl m) volume volume := by
  set L : ChartPlane →ₗ[ℝ] ChartPlane := (rsRefl m : ChartPlane →ₗ[ℝ] ChartPlane)
  have hLL : L ∘ₗ L = LinearMap.id := by
    ext x : 1
    exact rsRefl_invol m x
  have hdet : LinearMap.det L * LinearMap.det L = 1 := by
    rw [← LinearMap.det_comp, hLL, LinearMap.det_id]
  have habs : |LinearMap.det L| = 1 := by
    have h2 : |LinearMap.det L| ^ 2 = 1 := by rw [sq_abs, sq, hdet]
    have h0 := abs_nonneg (LinearMap.det L)
    nlinarith
  have hne : LinearMap.det L ≠ 0 := fun h => by simp [h] at habs
  refine ⟨(rsRefl m).continuous.measurable, ?_⟩
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure ChartPlane)) hne
  rw [abs_inv, habs, inv_one, ENNReal.ofReal_one, one_smul] at this
  exact this

/-! ### Covector actions -/

/-- `S` acting on covector components. -/
def rsSv (m : ℝ) (ξ : Covector) : Covector := ![-ξ 0, ξ 1 - 2 * m * ξ 0]

/-- The transpose `Sᵀ`. -/
def rsSt (m : ℝ) (ξ : Covector) : Covector := ![-ξ 0 - 2 * m * ξ 1, ξ 1]

theorem rsRefl_toLp (m : ℝ) (ξ : Covector) :
    rsRefl m (WithLp.toLp 2 ξ) = WithLp.toLp 2 (rsSv m ξ) :=
  rs_chart_ext (by simp [rsRefl_apply_zero, rsSv]) (by simp [rsRefl_apply_one, rsSv])

theorem rs_rbLin_apply (ξ : Covector) (x : ChartPlane) : rbLin ξ x = ξ 0 * x 0 + ξ 1 * x 1 := by
  have := rs_clm_toLp (rbLin ξ) (WithLp.ofLp x)
  simp only [WithLp.toLp_ofLp, rbLin_apply_basis] at this
  exact this

theorem rbLin_comp_rsRefl (m : ℝ) (ξ : Covector) :
    (rbLin ξ).comp (rsRefl m) = rbLin (rsSt m ξ) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, rs_rbLin_apply, rsRefl_apply_zero,
    rsRefl_apply_one, rsSt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem rs_neg_rsSt_of_one {m : ℝ} {ξ : Covector} (h : ξ 1 = 0) : -rsSt m ξ = ξ := by
  funext i
  fin_cases i <;> simp [rsSt, h]

theorem rs_neg_rsSv_of_trace {m : ℝ} {ξ : Covector} (h : ξ 1 = m * ξ 0) : -rsSv m ξ = ξ := by
  funext i
  fin_cases i
  · simp [rsSv]
  · simp [rsSv, h]; ring

theorem rs_norm_rsSt_le (m : ℝ) (ξ : Covector) : ‖rsSt m ξ‖ ≤ (1 + 2 * |m|) * ‖ξ‖ := by
  have h0 : |ξ 0| ≤ ‖ξ‖ := norm_le_pi_norm ξ 0
  have h1 : |ξ 1| ≤ ‖ξ‖ := norm_le_pi_norm ξ 1
  have hm := abs_nonneg m
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [rsSt, Fin.zero_eta, Matrix.cons_val_zero]
    calc |-ξ 0 - 2 * m * ξ 1| ≤ |ξ 0| + 2 * |m| * |ξ 1| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_neg, abs_mul, abs_mul, abs_two]
      _ ≤ ‖ξ‖ + 2 * |m| * ‖ξ‖ := by gcongr
      _ = _ := by ring
  · simp only [rsSt, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    nlinarith [norm_nonneg ξ]

theorem rs_norm_rsSv_le (m : ℝ) (ξ : Covector) : ‖rsSv m ξ‖ ≤ (1 + 2 * |m|) * ‖ξ‖ := by
  have h0 : |ξ 0| ≤ ‖ξ‖ := norm_le_pi_norm ξ 0
  have h1 : |ξ 1| ≤ ‖ξ‖ := norm_le_pi_norm ξ 1
  have hm := abs_nonneg m
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp only [rsSv, Fin.zero_eta, Matrix.cons_val_zero, abs_neg]
    nlinarith [norm_nonneg ξ]
  · simp only [rsSv, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    calc |ξ 1 - 2 * m * ξ 0| ≤ |ξ 1| + 2 * |m| * |ξ 0| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_two]
      _ ≤ ‖ξ‖ + 2 * |m| * ‖ξ‖ := by gcongr
      _ = _ := by ring

theorem rsSt_sub (m : ℝ) (a b : Covector) : rsSt m a - rsSt m b = rsSt m (a - b) := by
  funext i
  fin_cases i <;> simp [rsSt]
  ring

theorem rsSv_sub (m : ℝ) (a b : Covector) : rsSv m a - rsSv m b = rsSv m (a - b) := by
  funext i
  fin_cases i <;> simp [rsSv] <;> ring

theorem rs_dist_neg_rsSt_le (m : ℝ) (a b : Covector) :
    dist (-rsSt m a) (-rsSt m b) ≤ (1 + 2 * |m|) * dist a b := by
  rw [dist_neg_neg, dist_eq_norm, dist_eq_norm, rsSt_sub]
  exact rs_norm_rsSt_le m _

theorem rs_dist_neg_rsSv_le (m : ℝ) (a b : Covector) :
    dist (-rsSv m a) (-rsSv m b) ≤ (1 + 2 * |m|) * dist a b := by
  rw [dist_neg_neg, dist_eq_norm, dist_eq_norm, rsSv_sub]
  exact rs_norm_rsSv_le m _

/-- Entries of a matrix action. -/
theorem rs_clm_apply_ent (A : Covector →L[ℝ] Covector) (ξ : Covector) (i : Fin 2) :
    A ξ i = rsEnt A i 0 * ξ 0 + rsEnt A i 1 * ξ 1 := by
  have hξ : ξ = ξ 0 • (Pi.single 0 1 : Covector) + ξ 1 • (Pi.single 1 1 : Covector) := by
    funext j
    fin_cases j <;> simp
  conv_lhs => rw [hξ]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rsEnt]
  ring

/-- `A Sᵀ = S A` for a symmetric matrix with `A₁₀ = m A₀₀`. -/
theorem rs_clm_rsSt {A : Covector →L[ℝ] Covector} {m : ℝ} (hs : rsEnt A 0 1 = rsEnt A 1 0)
    (hm : m * rsEnt A 0 0 = rsEnt A 1 0) (ξ : Covector) : A (rsSt m ξ) = rsSv m (A ξ) := by
  funext i
  rw [rs_clm_apply_ent A (rsSt m ξ) i]
  fin_cases i
  · simp only [Fin.zero_eta, rsSt, rsSv, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [rs_clm_apply_ent A ξ 0, hs, ← hm]; ring
  · simp only [Fin.mk_one, rsSt, rsSv, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [rs_clm_apply_ent A ξ 0, rs_clm_apply_ent A ξ 1, hs, ← hm]; ring

/-! ### Gluing Hölder bounds across the face -/

theorem rs_glue_holder {B : Set ChartPlane} (hB : Convex ℝ B) {u : ChartPlane → Covector}
    {K₁ K₂ β : ℝ} (hβ : 0 ≤ β) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (hP : ∀ x ∈ B, ∀ y ∈ B, 0 ≤ x 0 → 0 ≤ y 0 → dist (u x) (u y) ≤ K₁ * dist x y ^ β)
    (hN : ∀ x ∈ B, ∀ y ∈ B, x 0 ≤ 0 → y 0 ≤ 0 → dist (u x) (u y) ≤ K₂ * dist x y ^ β) :
    ∀ x ∈ B, ∀ y ∈ B, dist (u x) (u y) ≤ (K₁ + K₂) * dist x y ^ β := by
  have hd : ∀ x y : ChartPlane, 0 ≤ dist x y ^ β := fun x y => Real.rpow_nonneg dist_nonneg _
  have mixed : ∀ x ∈ B, ∀ y ∈ B, 0 ≤ x 0 → y 0 < 0 →
      dist (u x) (u y) ≤ (K₁ + K₂) * dist x y ^ β := by
    intro x hx y hy hx0 hy0
    set t : ℝ := x 0 / (x 0 - y 0)
    have hden : 0 < x 0 - y 0 := by linarith
    have ht0 : 0 ≤ t := div_nonneg hx0 hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
    set z : ChartPlane := x + t • (y - x)
    have hz0 : z 0 = 0 := by
      simp only [z, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, t]
      field_simp
      ring
    have hzs : z ∈ segment ℝ x y :=
      ⟨1 - t, t, by linarith, ht0, by ring, by simp only [z]; module⟩
    have hzB : z ∈ B := hB.segment_subset hx hy hzs
    have hxz : dist x z ≤ dist x y := by
      have := segment_subset_closedBall_left x y hzs
      rw [mem_closedBall, dist_comm] at this; exact this
    have hzy : dist z y ≤ dist x y := by
      have := segment_subset_closedBall_right x y hzs
      rw [mem_closedBall] at this; exact this
    calc dist (u x) (u y) ≤ dist (u x) (u z) + dist (u z) (u y) := dist_triangle _ _ _
      _ ≤ K₁ * dist x z ^ β + K₂ * dist z y ^ β :=
          add_le_add (hP x hx z hzB hx0 hz0.ge) (hN z hzB y hy hz0.le hy0.le)
      _ ≤ K₁ * dist x y ^ β + K₂ * dist x y ^ β := by
          gcongr
      _ = _ := by ring
  intro x hx y hy
  by_cases hx0 : 0 ≤ x 0 <;> by_cases hy0 : 0 ≤ y 0
  · exact (hP x hx y hy hx0 hy0).trans (by nlinarith [hd x y])
  · exact mixed x hx y hy hx0 (not_le.1 hy0)
  · rw [dist_comm, dist_comm x]
    exact mixed y hy x hx hy0 (not_le.1 hx0)
  · exact (hN x hx y hy (not_le.1 hx0).le (not_le.1 hy0).le).trans (by nlinarith [hd x y])

/-! ### A Taylor criterion for differentiability -/

theorem rs_hasFDerivAt_of_taylor {ψ : ChartPlane → ℝ} {L : ChartPlane →L[ℝ] ℝ} {x : ChartPlane}
    {C β : ℝ} (hβ : 0 < β)
    (h : ∀ᶠ y in 𝓝 x, ‖ψ y - ψ x - L (y - x)‖ ≤ C * ‖y - x‖ ^ β * ‖y - x‖) :
    HasFDerivAt ψ L x := by
  refine HasFDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε => ?_)
  have hc : Continuous fun y : ChartPlane => C * ‖y - x‖ ^ β :=
    continuous_const.mul ((continuous_norm.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ => Or.inr hβ.le)
  have h0 : (fun y : ChartPlane => C * ‖y - x‖ ^ β) x = 0 := by
    simp [Real.zero_rpow hβ.ne']
  have hev : ∀ᶠ y in 𝓝 x, C * ‖y - x‖ ^ β < ε :=
    (hc.tendsto x).eventually (gt_mem_nhds (show (fun y : ChartPlane => C * ‖y - x‖ ^ β) x < ε by rw [h0]; exact hε))
  filter_upwards [h, hev] with y hy hy'
  exact hy.trans (mul_le_mul_of_nonneg_right hy'.le (norm_nonneg _))

end PLaplaceGenus

#print axioms PLaplaceGenus.rsRefl_measurePreserving
#print axioms PLaplaceGenus.rs_glue_holder
#print axioms PLaplaceGenus.rs_hasFDerivAt_of_taylor
#print axioms PLaplaceGenus.rs_clm_rsSt
