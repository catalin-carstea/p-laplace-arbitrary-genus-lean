import SurfaceHalfPlaneFreeze

open Filter Set MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := ℝ × ℝ

set_option maxHeartbeats 1400000 in
private theorem dualCost_integrable {Q : ℝ × ℝ → ℝ × ℝ}
    (hQ : ContinuousOn Q closedPhysicalHalfPlane) (hQk : HasCompactSupport Q)
    {A B C : ℝ × ℝ → ℝ} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C)
    (hSPD : ∀ q, 0 < A q * C q - B q ^ 2) :
    Integrable (fun q => halfPlaneRealDualDensity (A q) (B q) (C q) (Q q)) halfPlaneMeasure := by
  have hQ₁ := hQ.fst
  have hQ₂ := hQ.snd
  have h : ContinuousOn (fun q => halfPlaneRealDualDensity (A q) (B q) (C q) (Q q))
      closedPhysicalHalfPlane := by
    unfold halfPlaneRealDualDensity
    apply ContinuousOn.div
    · exact (((hC.continuousOn.mul (hQ₂.pow 2)).sub
        ((((continuous_const.mul hB).continuousOn).mul hQ₂).mul hQ₁)).add
          (hA.continuousOn.mul (hQ₁.pow 2)))
    · exact ((hA.mul hC).sub (hB.pow 2)).continuousOn
    · exact fun q _ => (hSPD q).ne'
  refine integrable_halfPlane_of_continuousOn_hasCompactSupport h (HasCompactSupport.intro hQk ?_)
  intro q hq
  have hq0 := Function.notMem_support.mp fun h => hq (subset_tsupport _ h)
  simp [hq0, halfPlaneRealDualDensity]

set_option maxHeartbeats 1800000 in
theorem halfPlaneCutoffStreamRealCurrent_cost_le {a b c : ℝ} (hc : 0 < c)
    (hd : 0 < a * c - b ^ 2) (η : SchwartzMap ℝ ℂ) {R : ℝ} (hR : 0 < R) :
    let g := angularSchwartzFourier η
    (∫ q, halfPlaneRealDualDensity a b c (halfPlaneCutoffStreamRealCurrent a b c g R q)
      ∂halfPlaneMeasure) ≤
      ∫ q : ℝ × ℝ,
        halfPlaneDualEnergyDensity a b c (halfPlaneCutoffStreamFlux a b c g R q.2 q.1)
          ∂halfPlaneMeasure := by
  intro g
  have hgS := schwartz_moment_tangent g
  have hgT := schwartz_moment_inward (a := a) (b := b) hc g
  have hJ := continuousOn_halfPlaneCutoffStreamRealCurrent hc g.integrable hgS hgT R
  have hJk := hasCompactSupport_halfPlaneCutoffStreamRealCurrent hR a b c g
  have hreal := dualCost_integrable hJ hJk continuous_const continuous_const continuous_const
    (fun _ => hd)
  let Q := halfPlaneCutoffStreamChartCurrent a b c g R
  have hQ := continuousOn_halfPlaneCutoffStreamChartCurrent hc g.integrable hgS hgT R
  have hQk := hasCompactSupport_halfPlaneCutoffStreamChartCurrent hR a b c g
  let L := fun q => halfPlaneDualEnergyDensity a b c (Q q).swap
  have hL : ContinuousOn L closedPhysicalHalfPlane := by
    have hQ₁ := hQ.fst
    have hQ₂ := hQ.snd
    unfold L halfPlaneDualEnergyDensity
    simp only [Prod.swap]
    have hq₂ : ContinuousOn (fun q => ‖(Q q).2‖ ^ (2 : ℕ)) closedPhysicalHalfPlane := hQ₂.norm.pow 2
    have hq₁ : ContinuousOn (fun q => ‖(Q q).1‖ ^ (2 : ℕ)) closedPhysicalHalfPlane := hQ₁.norm.pow 2
    have hm : ContinuousOn (fun q => Complex.re (conj (Q q).2 * (Q q).1)) closedPhysicalHalfPlane :=
      Complex.continuous_re.comp_continuousOn ((Complex.continuous_conj.comp_continuousOn hQ₂).mul hQ₁)
    exact (((hq₂.const_mul c).sub (hm.const_mul (2 * b))).add (hq₁.const_mul a)).div_const _
  have hLk : HasCompactSupport L := HasCompactSupport.intro hQk fun q hq => by
    have hq0 : Q q = 0 := by exact image_eq_zero_of_notMem_tsupport hq
    change halfPlaneDualEnergyDensity a b c (Q q).swap = 0
    rw [hq0]
    simp [halfPlaneDualEnergyDensity, Prod.swap]
  have hLI := integrable_halfPlane_of_continuousOn_hasCompactSupport hL hLk
  have hpos : ∀ᵐ q ∂halfPlaneMeasure, q.1 ∈ Ioi (0 : ℝ) := by
    change ∀ᵐ q ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ)), q.1 ∈ Ioi (0 : ℝ)
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun _ h => Eventually.of_forall fun _ => h)
  have hEq : (fun q : ℝ × ℝ =>
      halfPlaneDualEnergyDensity a b c (halfPlaneCutoffStreamFlux a b c g R q.2 q.1)) =ᵐ[halfPlaneMeasure] L := by
    filter_upwards [hpos] with q hq
    change _ = halfPlaneDualEnergyDensity a b c (Q q).swap
    rw [show Q q = (halfPlaneCutoffStreamFlux a b c g R q.2 q.1).swap from
      halfPlaneCutoffStreamChartCurrent_eq hc g.integrable hgS hgT R hq, Prod.swap_swap]
  rw [integral_congr_ae hEq]
  exact integral_mono hreal hLI fun q => halfPlaneRealDualDensity_re_le hc hd (Q q)


private theorem cartesianColumn_fst (q : Plane) : cartesianColumn q 0 = q.1 := by
  exact congrArg Prod.fst (chartProductCoordinates.apply_symm_apply q)

private theorem cartesianColumn_snd (q : Plane) : cartesianColumn q 1 = q.2 := by
  exact congrArg Prod.snd (chartProductCoordinates.apply_symm_apply q)

theorem cartesianColumn_zero : cartesianColumn ((0 : ℝ), 0) = 0 := by
  funext i
  fin_cases i
  · exact cartesianColumn_fst _
  · exact cartesianColumn_snd _

theorem continuous_cartesianColumn : Continuous cartesianColumn :=
  (PiLp.continuous_ofLp _ _).comp chartProductCoordinates.symm.continuous

theorem rectangleTrialCovector_continuous {φ : Plane → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous (rectangleTrialCovector φ) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  · exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem rectangleTrialCovector_hasCompactSupport {φ : Plane → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (rectangleTrialCovector φ) := by
  apply HasCompactSupport.intro hφ
  intro q hq
  simp [rectangleTrialCovector, fderiv_of_notMem_tsupport ℝ hq]

theorem posDef_mat₂_offdiag {A : Mat₂} (hA : A.PosDef) : A 0 1 = A 1 0 := by
  have h := congrArg (fun x : Mat₂ => x 1 0) hA.isHermitian
  simpa only [Matrix.conjTranspose_apply, star_trivial] using h

theorem posDef_mat₂_det_formula {A : Mat₂} (hA : A.PosDef) :
    A.det = A 1 1 * A 0 0 - (A 1 0) ^ 2 := by
  rw [Matrix.det_fin_two, posDef_mat₂_offdiag hA]
  ring

theorem rectangleTrialCovector_matrixCost {A : Mat₂} (hA : A.PosDef)
    (φ : Plane → ℝ) (q : Plane) :
    rectangleTrialCovector φ q ⬝ᵥ A *ᵥ rectangleTrialCovector φ q =
      halfPlaneRealPrimalDensity (A 1 1) (A 1 0) (A 0 0) (halfPlaneRealGradient φ q) := by
  simp only [dotProduct, mulVec, Fin.sum_univ_two, rectangleTrialCovector, halfPlaneRealPrimalDensity,
    halfPlaneRealGradient, posDef_mat₂_offdiag hA, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem cartesianColumn_inverseMatrixCost {A : Mat₂} (hA : A.PosDef) (q : Plane) :
    cartesianColumn q ⬝ᵥ A⁻¹ *ᵥ cartesianColumn q =
      halfPlaneRealDualDensity (A 1 1) (A 1 0) (A 0 0) q := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two, posDef_mat₂_det_formula hA]
  simp only [dotProduct, mulVec, Fin.sum_univ_two, cartesianColumn_fst, cartesianColumn_snd,
    Matrix.smul_apply, smul_eq_mul, posDef_mat₂_offdiag hA]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold halfPlaneRealDualDensity
  ring

/-- Both real frozen trial costs are below the model Fourier energy plus
an arbitrarily small error, with a single sufficiently large cutoff. -/
theorem exists_frozen_halfPlane_costs_lt {A : Mat₂} (hA : A.PosDef)
    (η : SchwartzMap ℝ ℂ) (R₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let g := angularSchwartzFourier η
    let E := Real.sqrt A.det * ∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ)
    ∃ R, max 0 R₀ < R ∧
      (∫ q, rectangleTrialCovector (halfPlaneRealPrimalTrial (A 1 1) (A 1 0) (A 0 0) g R) q ⬝ᵥ
        A *ᵥ rectangleTrialCovector (halfPlaneRealPrimalTrial (A 1 1) (A 1 0) (A 0 0) g R) q
        ∂halfPlaneMeasure) < E + δ ∧
      (∫ q, cartesianColumn (halfPlaneCutoffStreamRealCurrent (A 1 1) (A 1 0) (A 0 0) g R q) ⬝ᵥ
        A⁻¹ *ᵥ cartesianColumn (halfPlaneCutoffStreamRealCurrent (A 1 1) (A 1 0) (A 0 0) g R q)
        ∂halfPlaneMeasure) < E + δ := by
  intro g E
  have hc : 0 < A 0 0 := hA.diag_pos
  have hd : 0 < A 1 1 * A 0 0 - (A 1 0) ^ 2 := (posDef_mat₂_det_formula hA) ▸ hA.det_pos
  have hgS := schwartz_moment_tangent g
  have hgT := @schwartz_moment_inward (A 1 1) (A 1 0) (A 0 0) hc g
  have hP := halfPlaneCutoffExtension_energy_tendsto hc hd g.continuous.measurable g.integrable
    (g.memLp 2 _) hgS hgT (schwartz_angularEnergy_integrable g)
  have hD := halfPlaneCutoffStreamFlux_energy_tendsto hc hd g.continuous.measurable g.integrable
    (g.memLp 2 _) hgS hgT (schwartz_angularEnergy_integrable g)
  have hE : halfPlaneDetFactor (A 1 1) (A 1 0) (A 0 0) * (∫ ξ, |ξ| * ‖g ξ‖ ^ (2 : ℕ)) = E := by
    rw [halfPlaneDetFactor, ← posDef_mat₂_det_formula hA]
  obtain ⟨R, hR, hpr, hdu⟩ := ((eventually_gt_atTop (max 0 R₀)).and
    ((hP.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).and
      (hD.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))))).exists
  have hRpos : 0 < R := (le_max_left _ _).trans_lt hR
  refine ⟨R, hR, ?_, ?_⟩
  · simp_rw [rectangleTrialCovector_matrixCost hA, ← hE]
    exact (halfPlaneRealPrimalTrial_energy_le hc hd η hRpos).trans_lt hpr
  · simp_rw [cartesianColumn_inverseMatrixCost hA, ← hE]
    exact (halfPlaneCutoffStreamRealCurrent_cost_le hc hd η hRpos).trans_lt hdu

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_frozen_halfPlane_costs_lt
