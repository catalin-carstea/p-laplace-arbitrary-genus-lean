import WeightRecoveryQuadratic
import SurfaceEffectiveMetricFlux
import SurfaceReducedResponse

/-!
# Theorem 1.3 (`th:weight`), `p ≠ 2` with a known metric

Write `ĝ = σ^{2/(2-p)} g` for the effective metric (`SurfaceMetricInCharts.effectiveMetric`).

* `MetricPullbackInCharts c Φ h₁ h₂` : `Φ` preserves orientation and `Φ^* h₂ = h₁` in chart
  readings, `Jᵀ h₂(Φ x) J = h₁(x)` for the chart Jacobian `J` of `Φ`.
* `wr_unit_conformal_of_rescale_pullback` : a pullback of rescaled metrics
  `Φ^* (a₂ g₂) = a₁ g₁` makes `Φ` conformal from `g₁` to `g₂` (`ConformalPullbackEq` of the
  unit-weight densities `g⁻¹ dV_g`).
* `eq_id_and_weight_eq_of_effectiveMetricPullback` : **geometric part of Theorem 1.3 for
  `p ≠ 2`, unconditional.** A smooth boundary-fixing `Φ` with
  `Φ^* (σ₂^{2/(2-p)} g) = σ₁^{2/(2-p)} g` is the identity, and `σ₁ = σ₂`.
* `PDNEffectiveMetricRecoveryPremise` : the nonlinear inverse result (equal `p`-DN maps give
  a boundary-fixing isometry of the effective metrics). Owned elsewhere; stated here as a
  `Prop` only.
* `weight_eq_of_sameSurfacePDN_of_premise` : the conditional caller.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

/-- `Φ` preserves orientation and pulls the chart metric `h₂` back to `h₁`: in chart readings,
`Jᵀ h₂(Φ x) J = h₁(x)` at interior points, `J` the chart Jacobian of `Φ`. -/
def MetricPullbackInCharts (c : ι → RelativelyCompactSurfaceChart M) (Φ : M → M)
    (h₁ h₂ : SurfaceMetricInCharts c) : Prop :=
  ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
    0 < (surfaceMapJacobian c Φ i j x).det ∧
    (surfaceMapJacobian c Φ i j x)ᵀ * h₂.coeff j ((c j).coordinates (Φ x)) *
        surfaceMapJacobian c Φ i j x = h₁.coeff i ((c i).coordinates x)

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

omit [Fintype ι] in
/-- A pullback of rescaled metrics `Φ^* (a₂ g₂) = a₁ g₁` makes `Φ` conformal from `g₁` to
`g₂`. -/
theorem wr_unit_conformal_of_rescale_pullback (g₁ g₂ : SurfaceMetricInCharts c)
    (a₁ a₂ : M → ℝ) (ha₁ : Continuous a₁) (ha₂ : Continuous a₂) (ha₁pos : ∀ x, 0 < a₁ x)
    (ha₂pos : ∀ x, 0 < a₂ x) {Φ : M → M}
    (h : MetricPullbackInCharts c Φ (g₁.rescale a₁ ha₁ ha₁pos) (g₂.rescale a₂ ha₂ ha₂pos)) :
    SurfaceConductivityDensity.ConformalPullbackEq c Φ
      (SurfaceConductivityDensity.unitQuadratic hc horient g₁)
      (SurfaceConductivityDensity.unitQuadratic hc horient g₂) := by
  intro i j x hx hj hint
  obtain ⟨hJ, e⟩ := h i j x hx hj hint
  refine ⟨hJ, ?_⟩
  unfold SurfaceConductivityDensity.unitQuadratic
  rw [wr_ofQuadraticMetric_normalized hc horient g₂ _ continuous_const (fun _ => one_pos)
      (wr_coordinates_mem_closure hj),
    wr_ofQuadraticMetric_normalized hc horient g₁ _ continuous_const (fun _ => one_pos)
      (wr_coordinates_mem_closure hx)]
  set J := surfaceMapJacobian c Φ i j x
  set G₁ := g₁.coeff i ((c i).coordinates x)
  set G₂ := g₂.coeff j ((c j).coordinates (Φ x))
  set s₁ := a₁ ((c i).coordinates.symm ((c i).coordinates x))
  set s₂ := a₂ ((c j).coordinates.symm ((c j).coordinates (Φ x)))
  have e' : s₂ • (Jᵀ * G₂ * J) = s₁ • G₁ := by
    have : Jᵀ * (s₂ • G₂) * J = s₁ • G₁ := e
    rw [Matrix.mul_smul, Matrix.smul_mul] at this
    exact this
  have hs₂ : 0 < s₂ := ha₂pos _
  have e'' : Jᵀ * G₂ * J = (s₂⁻¹ * s₁) • G₁ := by
    rw [mul_smul, ← e', smul_smul, inv_mul_cancel₀ hs₂.ne', one_smul]
  exact wr_quad_push_of_conformal hJ (g₁.posDef i _ (wr_coordinates_mem_closure hx)).det_pos
    (mul_pos (inv_pos.2 hs₂) (ha₁pos _)) e''

omit [Fintype ι] in
/-- The effective-metric form of `wr_unit_conformal_of_rescale_pullback`. -/
theorem wr_unit_conformal_of_effectiveMetric_pullback (g₁ g₂ : SurfaceMetricInCharts c)
    (p : ℝ) (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x) {Φ : M → M}
    (h : MetricPullbackInCharts c Φ (g₁.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g₂.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    SurfaceConductivityDensity.ConformalPullbackEq c Φ
      (SurfaceConductivityDensity.unitQuadratic hc horient g₁)
      (SurfaceConductivityDensity.unitQuadratic hc horient g₂) :=
  wr_unit_conformal_of_rescale_pullback hc horient g₁ g₂ _ _ _ _ _ _ h

omit [Fintype ι] in
include hc in
/-- At the identity, a pullback of effective metrics of one metric identifies the weights
at interior points, for `p ≠ 2`. -/
theorem wr_weight_eq_of_effectiveMetric_pullback_id (g : SurfaceMetricInCharts c)
    {p : ℝ} (hp : p ≠ 2) (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (h : MetricPullbackInCharts c id (g.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric p σ₂ hσ₂ hσ₂pos))
    {i : ι} {x : M} (hx : x ∈ (c i).source) (hint : x ∈ (𝓡∂ 2).interior M) :
    σ₁ x = σ₂ x := by
  obtain ⟨-, e⟩ := h i i x hx hx hint
  rw [wr_surfaceMapJacobian_id hc ((c i).source_subset hx) hint, Matrix.transpose_one,
    Matrix.one_mul, Matrix.mul_one] at e
  set G := g.coeff i ((c i).coordinates x)
  have e' : σ₂ x ^ (2 / (2 - p)) • G = σ₁ x ^ (2 / (2 - p)) • G := by
    have : σ₂ ((c i).coordinates.symm ((c i).coordinates (id x))) ^ (2 / (2 - p)) •
        g.coeff i ((c i).coordinates (id x)) =
        σ₁ ((c i).coordinates.symm ((c i).coordinates x)) ^ (2 / (2 - p)) • G := e
    rwa [id, (c i).chart.extend_left_inv ((c i).source_subset hx)] at this
  have hG := (g.posDef i _ (wr_coordinates_mem_closure hx)).det_pos
  have hd := congrArg Matrix.det e'
  rw [Matrix.det_smul, Matrix.det_smul] at hd
  have hd' := mul_right_cancel₀ hG.ne' hd
  have hsq := (sq_eq_sq₀ (Real.rpow_pos_of_pos (hσ₂pos x) _).le
    (Real.rpow_pos_of_pos (hσ₁pos x) _).le).mp (by simpa only [Fintype.card_fin] using hd')
  exact ((Real.rpow_left_inj (hσ₂pos x).le (hσ₁pos x).le
    (div_ne_zero two_ne_zero (sub_ne_zero.mpr hp.symm))).mp hsq).symm

omit [Fintype ι] in
include hc horient in
/-- **Theorem 1.3, `p ≠ 2`, geometric part (unconditional).** On a compact connected bordered
surface with nonempty boundary, let `g` be a smooth chart metric, `p ≠ 2`, and `σ₁, σ₂`
continuous positive weights. A smooth boundary-fixing diffeomorphism `Φ` that preserves
orientation and satisfies `Φ^* (σ₂^{2/(2-p)} g) = σ₁^{2/(2-p)} g` is the identity, and
`σ₁ = σ₂`. -/
theorem eq_id_and_weight_eq_of_effectiveMetricPullback [CompactSpace M] [ConnectedSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : SurfaceMetricInCharts c) (hg : g.IsSmooth) {p : ℝ} (hp : p ≠ 2)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M) (hfix : ∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x)
    (h : MetricPullbackInCharts c Φ (g.effectiveMetric p σ₁ hσ₁ hσ₁pos)
      (g.effectiveMetric p σ₂ hσ₂ hσ₂pos)) :
    (Φ : M → M) = id ∧ σ₁ = σ₂ := by
  have hid : (Φ : M → M) = id :=
    conformalRigidity_eq_id hc horient hcover hbd _ (wr_unitQuadratic_isSmooth hc horient g hg)
      Φ hfix (wr_unit_conformal_of_effectiveMetric_pullback hc horient g g p σ₁ σ₂ hσ₁ hσ₂
        hσ₁pos hσ₂pos h)
  refine ⟨hid, wr_eq_of_eqOn_interior hσ₁ hσ₂ fun x hint => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  rw [hid] at h
  exact wr_weight_eq_of_effectiveMetric_pullback_id hc g hp σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos h
    ((c i).innerSource_subset_source hi) hint

section Conditional

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

/-- Equality of the nonlinear `p`-Dirichlet-to-Neumann maps of `(g₁, σ₁)` and `(g₂, σ₂)`: for
every subordinate partition, the derivatives of the reduced `p`-energies on boundary traces
agree (`Λ_p(f) = D E_p(f)`). -/
def SameSurfacePDN (g₁ : SurfaceMetricInCharts c) (σ₁ : M → ℝ)
    (g₂ : SurfaceMetricInCharts c) (σ₂ : M → ℝ) : Prop :=
  ∀ (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)),
    fderiv ℝ (surfaceReducedEnergy hp hpTop c hc horient g₁ σ₁ ρ hρ) =
      fderiv ℝ (surfaceReducedEnergy hp hpTop c hc horient g₂ σ₂ ρ hρ)

/-- **Open premise (nonlinear inverse problem, owned elsewhere).** For `p ≠ 2`, equal
`p`-DN maps of smooth data `(g₁, σ₁)`, `(g₂, σ₂)` give a smooth boundary-fixing,
orientation-preserving `Φ` with `Φ^* (σ₂^{2/(2-p)} g₂) = σ₁^{2/(2-p)} g₁`
(Theorem 1.3, first assertion). -/
def PDNEffectiveMetricRecoveryPremise [CompactSpace M] [ConnectedSpace M] : Prop :=
  p.toReal ≠ 2 →
  ∀ (g₁ g₂ : SurfaceMetricInCharts c), g₁.IsSmooth → g₂.IsSmooth →
  ∀ (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x),
    SameSurfacePDN hc horient hp hpTop g₁ σ₁ g₂ σ₂ →
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      MetricPullbackInCharts c Φ (g₁.effectiveMetric p.toReal σ₁ hσ₁.continuous hσ₁pos)
        (g₂.effectiveMetric p.toReal σ₂ hσ₂.continuous hσ₂pos)

/-- **Theorem 1.3, `p ≠ 2`, known metric (conditional caller).** From the nonlinear recovery
premise, equal `p`-DN maps of `(g, σ₁)` and `(g, σ₂)` give `σ₁ = σ₂`. -/
theorem weight_eq_of_sameSurfacePDN_of_premise [CompactSpace M] [ConnectedSpace M]
    (premise : PDNEffectiveMetricRecoveryPremise hc horient hp hpTop)
    (hp₂ : p.toReal ≠ 2)
    (hcover : (⋃ i, (c i).innerSource) = univ) (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (g : SurfaceMetricInCharts c) (hg : g.IsSmooth)
    (σ₁ σ₂ : M → ℝ) (hσ₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₁) (hσ₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ₂)
    (hσ₁pos : ∀ x, 0 < σ₁ x) (hσ₂pos : ∀ x, 0 < σ₂ x)
    (hDN : SameSurfacePDN hc horient hp hpTop g σ₁ g σ₂) :
    σ₁ = σ₂ := by
  obtain ⟨Φ, hfix, hpull⟩ := premise hp₂ g g hg hg σ₁ σ₂ hσ₁ hσ₂ hσ₁pos hσ₂pos hDN
  exact (eq_id_and_weight_eq_of_effectiveMetricPullback hc horient hcover hbd g hg hp₂ σ₁ σ₂
    hσ₁.continuous hσ₂.continuous hσ₁pos hσ₂pos Φ hfix hpull).2

end Conditional

end PLaplaceGenus

#print axioms PLaplaceGenus.wr_unit_conformal_of_rescale_pullback
#print axioms PLaplaceGenus.wr_weight_eq_of_effectiveMetric_pullback_id
#print axioms PLaplaceGenus.eq_id_and_weight_eq_of_effectiveMetricPullback
#print axioms PLaplaceGenus.weight_eq_of_sameSurfacePDN_of_premise
