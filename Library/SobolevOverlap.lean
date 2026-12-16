import DensityChange
import MetricSupport.FluxCoordinates
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import WeakGradientCoordinates

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal

namespace PLaplaceGenus

open Matrix

abbrev ChartPlane := EuclideanSpace ℝ (Fin 2)

/-- The quantitative hypotheses on an oriented transition map between two
open chart domains. The derivative and Jacobian bounds support the Sobolev
pullback on the full overlap. -/
structure OrientedChartOverlap (U V : Opens ChartPlane) where
  toFun : ChartPlane → ChartPlane
  image_eq : toFun '' (U : Set ChartPlane) = (V : Set ChartPlane)
  differentiableOn : DifferentiableOn ℝ toFun U
  injectiveOn : InjOn toFun U
  derivativeBound : ℝ
  jacobianLower : ℝ
  derivative_bound : ∀ x ∈ (U : Set ChartPlane), ‖fderiv ℝ toFun x‖ ≤ derivativeBound
  jacobianLower_pos : 0 < jacobianLower
  jacobian_bound : ∀ x ∈ (U : Set ChartPlane), jacobianLower ≤ (fderiv ℝ toFun x).det

namespace OrientedChartOverlap

variable {U V : Opens ChartPlane} (φ : OrientedChartOverlap U V)

theorem mapsTo : MapsTo φ.toFun U V := by
  intro x hx
  rw [← φ.image_eq]
  exact mem_image_of_mem _ hx

noncomputable def jacobianMatrix (x : ChartPlane) : Mat₂ :=
  euclideanJacobian (fderiv ℝ φ.toFun x)

theorem jacobianMatrix_det (x : ChartPlane) :
    (φ.jacobianMatrix x).det = (fderiv ℝ φ.toFun x).det := by
  simp [jacobianMatrix, euclideanJacobian]

private theorem abs_jacobian_bound (x : ChartPlane) (hx : x ∈ (U : Set ChartPlane)) :
    φ.jacobianLower ≤ |(fderiv ℝ φ.toFun x).det| :=
  (φ.jacobian_bound x hx).trans (le_abs_self _)

/-- Pull back a Sobolev function along the transition map. -/
noncomputable def pullback {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) :
    W1p volume V p →L[ℝ] W1p volume U p :=
  W1p.compL φ.toFun hp_top φ.differentiableOn φ.injectiveOn φ.mapsTo
    φ.derivative_bound φ.jacobianLower_pos φ.abs_jacobian_bound

/-- Pulling back across an overlap preserves almost-everywhere equality
of scalar representatives. -/
theorem ae_comp {f g : ChartPlane → ℝ}
    (h : f =ᵐ[volume.restrict (V : Set ChartPlane)] g) :
    f ∘ φ.toFun =ᵐ[volume.restrict (U : Set ChartPlane)] g ∘ φ.toFun :=
  ae_comp_of_map_absolutelyContinuous
    (φ.differentiableOn.continuousOn.aemeasurable U.isOpen.measurableSet)
    (Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen φ.differentiableOn
        φ.injectiveOn φ.mapsTo φ.jacobianLower_pos φ.abs_jacobian_bound)) h

/-- Pullback after restriction agrees almost everywhere with composing the
original value with the coordinate transition. -/
theorem value_pullback_restrictL_ae {D : Opens ChartPlane} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hVD : V ≤ D) (u : W1p volume D p) :
    ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      W1p.value (φ.pullback hp_top (W1p.restrictL hVD u)) x = W1p.value u (φ.toFun x) :=
  (W1p.value_compL_ae φ.toFun hp_top φ.differentiableOn φ.injectiveOn φ.mapsTo
    φ.derivative_bound φ.jacobianLower_pos φ.abs_jacobian_bound (W1p.restrictL hVD u)).trans
    (φ.ae_comp (W1p.value_restrictL_ae hVD u))

/-- The representative of the target gradient is obtained from the
pulled-back gradient by the inverse transpose of the transition matrix. -/
theorem gradient_coordinates {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : W1p volume V p) :
    ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      WithLp.ofLp (W1p.gradient u (φ.toFun x)) =
        (φ.jacobianMatrix x)⁻¹ᵀ *ᵥ WithLp.ofLp (W1p.gradient (φ.pullback hp_top u) x) := by
  filter_upwards [W1p.gradient_compL_ae φ.toFun hp_top φ.differentiableOn φ.injectiveOn φ.mapsTo
    φ.derivative_bound φ.jacobianLower_pos φ.abs_jacobian_bound u,
    ae_restrict_mem U.isOpen.measurableSet] with x hxgrad hx
  change W1p.gradient (φ.pullback hp_top u) x =
    (fderiv ℝ φ.toFun x).adjoint (W1p.gradient u (φ.toFun x)) at hxgrad
  rw [hxgrad]
  have hdet : (φ.jacobianMatrix x).det ≠ 0 := by
    rw [φ.jacobianMatrix_det]
    exact (φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)).ne'
  exact ofLp_eq_invTranspose_mulVec_adjoint _ _ hdet

private theorem integral_overlap (density density' : ChartPlane → ℝ)
    (hcov : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      density' (φ.toFun x) = (φ.jacobianMatrix x).det⁻¹ * density x) :
    (∫ y in (V : Set ChartPlane), density' y) = ∫ x in (U : Set ChartPlane), density x := by
  rw [← φ.image_eq]
  refine integral_image_eq_of_coordinate_density volume U.isOpen.measurableSet
    (D := fun x => fderiv ℝ φ.toFun x) ?_ φ.injectiveOn
    (fun x hx => φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)) density density' ?_
  · intro x hx
    exact ((φ.differentiableOn.differentiableAt (U.isOpen.mem_nhds hx)).hasFDerivAt).hasFDerivWithinAt
  · simpa only [φ.jacobianMatrix_det] using hcov

private theorem energy_density_overlap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (r : ℝ)
    (u : W1p volume V p) (G G' : ChartPlane → Mat₂) (σ σ' : ChartPlane → ℝ)
    (hG : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      G' (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ * G x * (φ.jacobianMatrix x)⁻¹)
    (hσ : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane), σ' (φ.toFun x) = σ x) :
    ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      σ' (φ.toFun x) * (energyDensity r (G' (φ.toFun x))
        (WithLp.ofLp (W1p.gradient u (φ.toFun x))) / r) =
      (φ.jacobianMatrix x).det⁻¹ * (σ x *
        (energyDensity r (G x) (WithLp.ofLp (W1p.gradient (φ.pullback hp_top u) x)) /
          r)) := by
  filter_upwards [hG, hσ, φ.gradient_coordinates hp_top u,
    ae_restrict_mem U.isOpen.measurableSet] with x hGx hσx hvx hx
  have hpos : 0 < (φ.jacobianMatrix x).det := by
    rw [φ.jacobianMatrix_det]
    exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)
  rw [hGx, hσx, hvx, energyDensity_change_coordinates r _ _ _ hpos]
  ring

set_option maxHeartbeats 650000 in
/-- The energy of a Sobolev function is independent of which oriented
chart represents it on the overlap. -/
theorem energy_overlap_at_exponent {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (r : ℝ)
    (u : W1p volume V p) (G G' : ChartPlane → Mat₂) (σ σ' : ChartPlane → ℝ)
    (hG : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      G' (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ * G x * (φ.jacobianMatrix x)⁻¹)
    (hσ : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane), σ' (φ.toFun x) = σ x) :
    (∫ y in (V : Set ChartPlane),
      σ' y * (energyDensity r (G' y) (WithLp.ofLp (W1p.gradient u y)) / r)) =
      ∫ x in (U : Set ChartPlane), σ x *
        (energyDensity r (G x) (WithLp.ofLp (W1p.gradient (φ.pullback hp_top u) x)) /
          r) := by
  apply φ.integral_overlap
  exact φ.energy_density_overlap hp_top r u G G' σ σ' hG hσ

set_option maxHeartbeats 650000 in
/-- Integrability of the weighted energy density is invariant across the
same Sobolev chart overlap. -/
theorem energy_overlap_integrableOn_iff_at_exponent {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) (r : ℝ)
    (u : W1p volume V p) (G G' : ChartPlane → Mat₂) (σ σ' : ChartPlane → ℝ)
    (hG : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      G' (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ * G x * (φ.jacobianMatrix x)⁻¹)
    (hσ : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane), σ' (φ.toFun x) = σ x) :
    IntegrableOn (fun y =>
      σ' y * (energyDensity r (G' y) (WithLp.ofLp (W1p.gradient u y)) / r))
      (V : Set ChartPlane) ↔
    IntegrableOn (fun x =>
      σ x * (energyDensity r (G x) (WithLp.ofLp (W1p.gradient (φ.pullback hp_top u) x)) /
        r)) (U : Set ChartPlane) := by
  let density' : ChartPlane → ℝ := fun y =>
    σ' y * (energyDensity r (G' y) (WithLp.ofLp (W1p.gradient u y)) / r)
  change IntegrableOn density' (V : Set ChartPlane) ↔ _
  have hset : IntegrableOn density' (V : Set ChartPlane) ↔
      IntegrableOn density' (φ.toFun '' (U : Set ChartPlane)) :=
    (congrArg (IntegrableOn density' · volume) φ.image_eq).symm.to_iff
  refine hset.trans ?_
  refine integrableOn_image_iff_of_coordinate_density volume U.isOpen.measurableSet
    (D := fun x => fderiv ℝ φ.toFun x) ?_ φ.injectiveOn
    (fun x hx => φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)) _ _ ?_
  · intro x hx
    exact ((φ.differentiableOn.differentiableAt (U.isOpen.mem_nhds hx)).hasFDerivAt).hasFDerivWithinAt
  · simpa only [φ.jacobianMatrix_det] using φ.energy_density_overlap hp_top r u G G' σ σ' hG hσ

theorem energy_overlap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : W1p volume V p) (G G' : ChartPlane → Mat₂) (σ σ' : ChartPlane → ℝ)
    (hG : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      G' (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ * G x * (φ.jacobianMatrix x)⁻¹)
    (hσ : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane), σ' (φ.toFun x) = σ x) :
    (∫ y in (V : Set ChartPlane),
      σ' y * (energyDensity p.toReal (G' y) (WithLp.ofLp (W1p.gradient u y)) / p.toReal)) =
      ∫ x in (U : Set ChartPlane), σ x *
        (energyDensity p.toReal (G x) (WithLp.ofLp (W1p.gradient (φ.pullback hp_top u) x)) /
          p.toReal) :=
  φ.energy_overlap_at_exponent hp_top p.toReal u G G' σ σ' hG hσ

theorem energy_overlap_integrableOn_iff {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (u : W1p volume V p) (G G' : ChartPlane → Mat₂) (σ σ' : ChartPlane → ℝ)
    (hG : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      G' (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ * G x * (φ.jacobianMatrix x)⁻¹)
    (hσ : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane), σ' (φ.toFun x) = σ x) :
    IntegrableOn (fun y =>
      σ' y * (energyDensity p.toReal (G' y) (WithLp.ofLp (W1p.gradient u y)) / p.toReal))
      (V : Set ChartPlane) ↔
    IntegrableOn (fun x =>
      σ x * (energyDensity p.toReal (G x) (WithLp.ofLp (W1p.gradient (φ.pullback hp_top u) x)) /
        p.toReal)) (U : Set ChartPlane) :=
  φ.energy_overlap_integrableOn_iff_at_exponent hp_top p.toReal u G G' σ σ' hG hσ

set_option maxHeartbeats 650000 in
/-- The weak flux pairing of two Sobolev functions is independent of the
oriented chart on their overlap. -/
theorem flux_overlap {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hp : 1 < p.toReal) (u w : W1p volume V p) (G G' : ChartPlane → Mat₂) (σ σ' : ChartPlane → ℝ)
    (hGpos : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane), (G x).PosDef)
    (hG : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane),
      G' (φ.toFun x) = (φ.jacobianMatrix x)⁻¹ᵀ * G x * (φ.jacobianMatrix x)⁻¹)
    (hσ : ∀ᵐ x ∂volume.restrict (U : Set ChartPlane), σ' (φ.toFun x) = σ x) :
    (∫ y in (V : Set ChartPlane), σ' y * fluxPair p.toReal (G' y)
      (WithLp.ofLp (W1p.gradient u y)) (WithLp.ofLp (W1p.gradient w y))) =
      ∫ x in (U : Set ChartPlane), σ x * fluxPair p.toReal (G x)
        (WithLp.ofLp (W1p.gradient (φ.pullback hp_top u) x))
        (WithLp.ofLp (W1p.gradient (φ.pullback hp_top w) x)) := by
  apply φ.integral_overlap
  filter_upwards [hGpos, hG, hσ, φ.gradient_coordinates hp_top u, φ.gradient_coordinates hp_top w,
    ae_restrict_mem U.isOpen.measurableSet] with x hGposx hGx hσx hvx hwx hx
  have hpos : 0 < (φ.jacobianMatrix x).det := by
    rw [φ.jacobianMatrix_det]
    exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)
  rw [hGx, hσx, hvx, hwx, fluxPair_change_coordinates hp hGposx hpos]
  ring

end OrientedChartOverlap

end PLaplaceGenus

#print axioms PLaplaceGenus.OrientedChartOverlap.energy_overlap
#print axioms PLaplaceGenus.OrientedChartOverlap.flux_overlap
