import MetricSupport.ConformalEnergy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Order.Compact

noncomputable section

namespace PLaplaceGenus

open Matrix Filter
open scoped Matrix.Norms.Elementwise NNReal Topology

/-- Upper-triangular factor of a real two-by-two positive-definite matrix. -/
def cholesky₂ (A : Mat₂) : Mat₂ :=
  !![Real.sqrt (A 0 0), A 0 1 / Real.sqrt (A 0 0);
     0, Real.sqrt A.det / Real.sqrt (A 0 0)]

set_option backward.isDefEq.respectTransparency false in
theorem cholesky₂_transpose_mul {A : Mat₂} (hA : A.PosDef) :
    (cholesky₂ A)ᵀ * cholesky₂ A = A := by
  have hfirst : 0 < A 0 0 := hA.diag_pos
  have hsym : A 1 0 = A 0 1 := by
    simpa using congrArg (fun M : Mat₂ => M 0 1) hA.isHermitian.eq
  have hfirst_sq := Real.sq_sqrt hfirst.le
  have hdet_sq := Real.sq_sqrt hA.det_pos.le
  rw [det_fin_two, hsym] at hdet_sq
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;>
    simp [cholesky₂]
  · nlinarith
  · field_simp [Real.sqrt_ne_zero'.2 hfirst]
  · rw [hsym]
    field_simp [Real.sqrt_ne_zero'.2 hfirst]
  · field_simp [Real.sqrt_ne_zero'.2 hfirst]
    rw [det_fin_two, hsym]
    nlinarith

/-- The chart factor absorbs the metric, positive weight, and area density
into a Euclidean p-energy. -/
def energyFactor (p σ : ℝ) (G : Mat₂) : Mat₂ :=
  ((σ * Real.sqrt G.det) ^ p⁻¹) • cholesky₂ G⁻¹

private theorem norm_cholesky₂_mulVec {A : Mat₂} (hA : A.PosDef) (v : Covector) :
    ‖WithLp.toLp 2 (cholesky₂ A *ᵥ v)‖ = Real.sqrt (v ⬝ᵥ A *ᵥ v) := by
  let B := cholesky₂ A
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (B *ᵥ v)
  change ‖w‖ = _
  have hsq : ‖w‖ ^ (2 : ℕ) = v ⬝ᵥ A *ᵥ v := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    change (B *ᵥ v) ⬝ᵥ star (B *ᵥ v) = _
    rw [star_trivial, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
      cholesky₂_transpose_mul hA]
    exact dotProduct_comm _ _
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The p-th power of the factored Euclidean norm equals the weighted
energy density, including at a zero differential. -/
theorem norm_energyFactor_rpow {p σ : ℝ} (hp : 0 < p) (hσ : 0 < σ)
    {G : Mat₂} (hG : G.PosDef) (v : Covector) :
    ‖WithLp.toLp 2 (energyFactor p σ G *ᵥ v)‖ ^ p = σ * energyDensity p G v := by
  let c := σ * Real.sqrt G.det
  have hc : 0 < c := mul_pos hσ (Real.sqrt_pos.2 hG.det_pos)
  have hq : 0 ≤ lengthSq G v := by
    by_cases hv : v = 0
    · simp [lengthSq, hv]
    · exact (by simpa [lengthSq] using hG.inv.dotProduct_mulVec_pos hv :
        0 < lengthSq G v).le
  change ‖WithLp.toLp 2 ((c ^ p⁻¹ • cholesky₂ G⁻¹) *ᵥ v)‖ ^ p = _
  rw [smul_mulVec]
  change ‖c ^ p⁻¹ • WithLp.toLp 2 (cholesky₂ G⁻¹ *ᵥ v)‖ ^ p = _
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hc.le _),
    norm_cholesky₂_mulVec hG.inv]
  change (c ^ p⁻¹ * Real.sqrt (lengthSq G v)) ^ p = _
  rw [Real.mul_rpow (Real.rpow_nonneg hc.le _) (Real.sqrt_nonneg _),
    ← Real.rpow_mul hc.le, inv_mul_cancel₀ hp.ne', Real.rpow_one,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hq,
    show 1 / 2 * p = p / 2 by ring, energyDensity]
  dsimp only [c]
  ring

/-- The factor identity remains valid when a partition weight vanishes. -/
theorem norm_energyFactor_rpow_of_nonneg {p σ : ℝ} (hp : 0 < p) (hσ : 0 ≤ σ)
    {G : Mat₂} (hG : G.PosDef) (v : Covector) :
    ‖WithLp.toLp 2 (energyFactor p σ G *ᵥ v)‖ ^ p = σ * energyDensity p G v := by
  rcases hσ.eq_or_lt with hzero | hpos
  · rw [← hzero]
    simp [energyFactor, Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']
  · exact norm_energyFactor_rpow hp hpos hG v

/-- The chart factor is invertible for positive weight and positive-definite
metric. This gives the pointwise inverse used in the coercivity estimate. -/
theorem energyFactor_det_pos {p σ : ℝ} (hσ : 0 < σ)
    {G : Mat₂} (hG : G.PosDef) : 0 < (energyFactor p σ G).det := by
  have h00 : 0 < G⁻¹ 0 0 := hG.inv.diag_pos
  have hroot : Real.sqrt (G⁻¹ 0 0) ≠ 0 := (Real.sqrt_pos.2 h00).ne'
  have hc : 0 < σ * Real.sqrt G.det := mul_pos hσ (Real.sqrt_pos.2 hG.det_pos)
  have htri : (cholesky₂ G⁻¹).det = Real.sqrt G⁻¹.det := by
    rw [det_fin_two]
    simp [cholesky₂]
    field_simp
  rw [energyFactor, det_smul, htri]
  exact mul_pos (pow_pos (Real.rpow_pos_of_pos hc _) _) (Real.sqrt_pos.2 hG.inv.det_pos)

/-- The Euclidean operator associated to the metric factor. -/
def energyFactorCLM (p σ : ℝ) (G : Mat₂) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (Matrix.toEuclideanLin (energyFactor p σ G)).toContinuousLinearMap

theorem energyFactorCLM_injective {p σ : ℝ} (hσ : 0 < σ)
    {G : Mat₂} (hG : G.PosDef) : Function.Injective (energyFactorCLM p σ G) := by
  intro a b hab
  apply WithLp.ofLp_injective 2
  have hunit : IsUnit (energyFactor p σ G).det :=
    isUnit_iff_ne_zero.mpr (energyFactor_det_pos (p := p) hσ hG).ne'
  have heq := congrArg (WithLp.ofLp (p := 2)) hab
  change (energyFactor p σ G) *ᵥ WithLp.ofLp a = (energyFactor p σ G) *ᵥ WithLp.ofLp b at heq
  exact mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr hunit) heq

/-- The inverse matrix of the factor bounds the original differential in
terms of its transformed length. -/
theorem norm_le_energyFactorCLM {p σ : ℝ} (hσ : 0 < σ)
    {G : Mat₂} (hG : G.PosDef) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ≤ ‖(Matrix.toEuclideanLin (energyFactor p σ G)⁻¹).toContinuousLinearMap‖ *
      ‖energyFactorCLM p σ G v‖ := by
  let B := energyFactor p σ G
  let inverseMap := (Matrix.toEuclideanLin B⁻¹).toContinuousLinearMap
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (energyFactor_det_pos (p := p) hσ hG).ne'
  have hid : inverseMap (energyFactorCLM p σ G v) = v := by
    apply WithLp.ofLp_injective 2
    change B⁻¹ *ᵥ (B *ᵥ WithLp.ofLp v) = WithLp.ofLp v
    rw [mulVec_mulVec, B.nonsing_inv_mul hunit, one_mulVec]
  simpa only [hid] using inverseMap.le_opNorm (energyFactorCLM p σ G v)

private theorem continuousAt_cholesky₂ {A : Mat₂} (ha : 0 < A 0 0) :
    ContinuousAt cholesky₂ A := by
  have hroot : Continuous (fun M : Mat₂ => Real.sqrt (M 0 0)) :=
    Real.continuous_sqrt.comp (continuous_id.matrix_elem 0 0)
  have hdet : Continuous (fun M : Mat₂ => Real.sqrt M.det) :=
    Real.continuous_sqrt.comp continuous_id.matrix_det
  have hne := (Real.sqrt_pos.2 ha).ne'
  apply continuousAt_pi.2
  intro i
  apply continuousAt_pi.2
  intro j
  fin_cases i <;> fin_cases j
  · simpa [cholesky₂] using hroot.continuousAt
  · have h := (continuous_id.matrix_elem 0 1).continuousAt.div hroot.continuousAt hne
    change ContinuousAt (fun M : Mat₂ => M 0 1 / Real.sqrt (M 0 0)) A at h
    simpa [cholesky₂] using h
  · simpa [cholesky₂] using (continuousAt_const (y := (0 : ℝ)) (x := A))
  · have h := hdet.continuousAt.div hroot.continuousAt hne
    change ContinuousAt (fun M : Mat₂ => Real.sqrt M.det / Real.sqrt (M 0 0)) A at h
    simpa [cholesky₂] using h

/-- The factor depends continuously on the coefficients at an elliptic
metric and a positive exponent. -/
theorem continuousAt_energyFactor {p : ℝ} (hp : 0 < p) {σ : ℝ}
    {G : Mat₂} (hG : G.PosDef) :
    ContinuousAt (fun z : ℝ × Mat₂ => energyFactor p z.1 z.2) (σ, G) := by
  have hinvBase : ContinuousAt Inv.inv G := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hG.det_pos.ne'
  have htriBase : ContinuousAt (fun M : Mat₂ => cholesky₂ M⁻¹) G :=
    (continuousAt_cholesky₂ (A := G⁻¹) hG.inv.diag_pos).comp hinvBase
  have htri : ContinuousAt (fun z : ℝ × Mat₂ => cholesky₂ z.2⁻¹) (σ, G) :=
    ContinuousAt.comp (f := Prod.snd) (g := fun M : Mat₂ => cholesky₂ M⁻¹)
      htriBase continuous_snd.continuousAt
  have hc : Continuous (fun z : ℝ × Mat₂ => z.1 * Real.sqrt z.2.det) :=
    continuous_fst.mul (Real.continuous_sqrt.comp continuous_snd.matrix_det)
  exact ((Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).comp hc).continuousAt.smul htri

private theorem continuous_matrix_asCLM :
    Continuous (fun M : Mat₂ => (Matrix.toEuclideanLin M).toContinuousLinearMap) := by
  let equiv : Mat₂ ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap
  exact equiv.toLinearMap.continuous_of_finiteDimensional

private theorem cholesky₂_zero : cholesky₂ 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cholesky₂]

private theorem cholesky₂_transpose_mul_or_zero {A : Mat₂} (h : A.PosDef ∨ A = 0) :
    (cholesky₂ A)ᵀ * cholesky₂ A = A := by
  rcases h with h | rfl
  · exact cholesky₂_transpose_mul h
  · simp [cholesky₂_zero]

private theorem cholesky₂_entry_bound {A : Mat₂} (h : A.PosDef ∨ A = 0) (i j : Fin 2) :
    |cholesky₂ A i j| ≤ Real.sqrt (A j j) := by
  have heq := congrArg (fun M : Mat₂ => M j j) (cholesky₂_transpose_mul_or_zero h)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at heq
  have hs : (cholesky₂ A i j)^2 ≤ A j j := by
    fin_cases i
    · change (cholesky₂ A 0 j)^2 ≤ A j j
      nlinarith [sq_nonneg (cholesky₂ A 1 j)]
    · change (cholesky₂ A 1 j)^2 ≤ A j j
      nlinarith [sq_nonneg (cholesky₂ A 0 j)]
  have ha : 0 ≤ A j j := le_trans (sq_nonneg _) hs
  have hr := Real.sq_sqrt ha
  have hr0 := Real.sqrt_nonneg (A j j)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (cholesky₂ A i j + Real.sqrt (A j j)), sq_nonneg (cholesky₂ A i j - Real.sqrt (A j j))]

/-- The Cholesky factor extends continuously along positive definite matrices to zero. -/
theorem cholesky₂_continuousOn : ContinuousOn cholesky₂ {A : Mat₂ | A.PosDef ∨ A = 0} := by
  intro A hA
  rcases hA with hA | rfl
  · exact (continuousAt_cholesky₂ hA.diag_pos).continuousWithinAt
  · apply continuousWithinAt_pi.2
    intro i
    apply continuousWithinAt_pi.2
    intro j
    change Tendsto (fun M : Mat₂ => cholesky₂ M i j) (𝓝[{M : Mat₂ | M.PosDef ∨ M = 0}] 0) (𝓝 (cholesky₂ 0 i j))
    rw [cholesky₂_zero]
    simp only [Matrix.zero_apply]
    apply squeeze_zero_norm'
    · filter_upwards [self_mem_nhdsWithin] with M hM
      simpa [Real.norm_eq_abs] using cholesky₂_entry_bound hM i j
    · have h : ContinuousWithinAt (fun M : Mat₂ => Real.sqrt (M j j)) {M : Mat₂ | M.PosDef ∨ M = 0} 0 :=
        (Real.continuous_sqrt.comp (continuous_id.matrix_elem j j)).continuousAt.continuousWithinAt
      simpa [ContinuousWithinAt] using h

/-- The Euclidean squared norm of the Cholesky factor represents its quadratic form. -/
theorem norm_cholesky₂_clm_sq {A : Mat₂} (hA : A.PosDef ∨ A = 0)
    (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(Matrix.toEuclideanLin (cholesky₂ A)).toContinuousLinearMap v‖ ^ (2 : ℕ) =
      (WithLp.ofLp v) ⬝ᵥ A *ᵥ (WithLp.ofLp v) := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  change (cholesky₂ A *ᵥ WithLp.ofLp v) ⬝ᵥ star (cholesky₂ A *ᵥ WithLp.ofLp v) = _
  rw [star_trivial, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    cholesky₂_transpose_mul_or_zero hA]
  exact dotProduct_comm _ _

#print axioms cholesky₂_continuousOn
#print axioms norm_cholesky₂_clm_sq
/-- Operator norm continuity for the Cholesky factor, including its value at zero. -/
theorem cholesky₂_clm_continuousOn : ContinuousOn
    (fun A : Mat₂ => (Matrix.toEuclideanLin (cholesky₂ A)).toContinuousLinearMap)
    {A : Mat₂ | A.PosDef ∨ A = 0} :=
  continuous_matrix_asCLM.comp_continuousOn cholesky₂_continuousOn

/-- Continuity in operator norm at positive-definite metric data. -/
theorem continuousAt_energyFactorCLM {p : ℝ} (hp : 0 < p) {σ : ℝ} {G : Mat₂}
    (hG : G.PosDef) :
    ContinuousAt (fun z : ℝ × Mat₂ => energyFactorCLM p z.1 z.2) (σ, G) :=
  continuous_matrix_asCLM.continuousAt.comp (continuousAt_energyFactor hp hG)

/-- Compact families of elliptic metrics and positive weights give uniform
upper and lower bounds for the field acting on chart gradients. -/
theorem exists_energyFactor_bounds {p : ℝ} (hp : 0 < p)
    {K : Set (ℝ × Mat₂)} (hK : IsCompact K)
    (hdata : ∀ z ∈ K, 0 < z.1 ∧ z.2.PosDef) :
    ∃ upper lower : ℝ≥0, ∀ z ∈ K,
      ‖energyFactorCLM p z.1 z.2‖ ≤ upper ∧
        ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ (lower : ℝ) * ‖energyFactorCLM p z.1 z.2 v‖ := by
  let factor := fun z : ℝ × Mat₂ => energyFactor p z.1 z.2
  let inverseMap := fun z : ℝ × Mat₂ => (Matrix.toEuclideanLin (factor z)⁻¹).toContinuousLinearMap
  have hupper : ContinuousOn (fun z => ‖energyFactorCLM p z.1 z.2‖) K := by
    intro z hz
    exact (continuousAt_energyFactorCLM hp (hdata z hz).2 (σ := z.1)).norm.continuousWithinAt
  have hlower : ContinuousOn (fun z => ‖inverseMap z‖) K := by
    intro z hz
    have hfactor := continuousAt_energyFactor hp (hdata z hz).2 (σ := z.1)
    have hdet := energyFactor_det_pos (p := p) (hdata z hz).1 (hdata z hz).2
    have hinv : ContinuousAt (fun z => (factor z)⁻¹) z := by
      apply (continuousAt_matrix_inv (factor z) ?_).comp hfactor
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet.ne'
    exact (continuous_matrix_asCLM.continuousAt.comp hinv).norm.continuousWithinAt
  obtain ⟨a, ha⟩ := (hK.image_of_continuousOn hupper).bddAbove
  obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hlower).bddAbove
  refine ⟨a.toNNReal, b.toNNReal, fun z hz => ⟨?_, ?_⟩⟩
  · exact (ha (Set.mem_image_of_mem _ hz)).trans (Real.le_coe_toNNReal _)
  · intro v
    exact (norm_le_energyFactorCLM (hdata z hz).1 (hdata z hz).2 v).trans
      (mul_le_mul_of_nonneg_right
        ((hb (Set.mem_image_of_mem _ hz)).trans (Real.le_coe_toNNReal _)) (norm_nonneg _))

end PLaplaceGenus
