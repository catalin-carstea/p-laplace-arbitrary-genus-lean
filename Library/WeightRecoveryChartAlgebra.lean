import SurfacePulledBackDensity
import SurfaceQuadraticMetricReadout
import SmoothSurfaceMetricExistence

/-!
# Weight recovery: chart algebra

Pointwise algebra and chart Jacobian identities used by the weight recovery
results (`th:weight`) and by the common map of `th:mixedrecovery`.

* `wr_normalizedDensity_smul` : the conformal structure ignores positive scalars.
* `wr_normalizedDensity_quad` : `√det G • G⁻¹` already has determinant one.
* `wr_quad_push_of_conformal` : if `Jᵀ H J = λ G` with `λ > 0`, `det J > 0`,
  then `√det H • H⁻¹ = (det J)⁻¹ • J (√det G • G⁻¹) Jᵀ`.
* `wr_surfaceMapJacobian_id` : the chart Jacobian of the identity is `1`.
* `wr_surfaceMapJacobian_comp` : chain rule for chart Jacobians of a composition.
-/

open Set Filter Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

/-- The conformal structure of a positive multiple. -/
theorem wr_normalizedDensity_smul {A : Mat₂} (hA : 0 < A.det) {t : ℝ} (ht : 0 < t) :
    normalizedDensity (t • A) = normalizedDensity A := by
  unfold normalizedDensity
  rw [Matrix.det_smul, Fintype.card_fin, Real.sqrt_mul (pow_nonneg ht.le 2),
    Real.sqrt_sq ht.le, smul_smul]
  congr 1
  field_simp

/-- `√det G • G⁻¹` has determinant one. -/
theorem wr_quad_det {G : Mat₂} (hG : 0 < G.det) :
    (Real.sqrt G.det • G⁻¹).det = 1 := by
  rw [Matrix.det_smul, Fintype.card_fin, Real.sq_sqrt hG.le, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', mul_inv_cancel₀ hG.ne']

/-- `√det G • G⁻¹` is its own conformal structure. -/
theorem wr_normalizedDensity_quad {G : Mat₂} (hG : 0 < G.det) :
    normalizedDensity (Real.sqrt G.det • G⁻¹) = Real.sqrt G.det • G⁻¹ := by
  unfold normalizedDensity
  rw [wr_quad_det hG, Real.sqrt_one, inv_one, one_smul]

/-- A conformal congruence of metrics `Jᵀ H J = λ G` pushes the density `√det G • G⁻¹`
forward to `√det H • H⁻¹`. -/
theorem wr_quad_push_of_conformal {J G H : Mat₂} {l : ℝ} (hJ : 0 < J.det) (hG : 0 < G.det)
    (hl : 0 < l) (h : Jᵀ * H * J = l • G) :
    Real.sqrt H.det • H⁻¹ = J.det⁻¹ • (J * (Real.sqrt G.det • G⁻¹) * Jᵀ) := by
  have hJu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ.ne'
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.2 hG.ne'
  -- determinants
  have hdet : J.det * H.det * J.det = l ^ 2 * G.det := by
    have := congrArg Matrix.det h
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul,
      Fintype.card_fin] at this
  have hH : H.det = (l * Real.sqrt G.det / J.det) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hG.le, eq_div_iff (pow_ne_zero 2 hJ.ne'), ← hdet]
    ring
  have hsH : Real.sqrt H.det = l * Real.sqrt G.det / J.det := by
    rw [hH, Real.sqrt_sq (div_nonneg (mul_nonneg hl.le (Real.sqrt_nonneg _)) hJ.le)]
  have hsG : 0 < Real.sqrt G.det := Real.sqrt_pos.2 hG
  have hHpos : 0 < Real.sqrt H.det := by rw [hsH]; positivity
  -- `Jᵀ H = l G J⁻¹`
  have hJTH : Jᵀ * H = l • (G * J⁻¹) := by
    have h2 := congrArg (fun X => X * J⁻¹) h
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv J hJu, Matrix.mul_one,
      Matrix.smul_mul] at h2
    exact h2
  -- left inverse
  have hinv : ((Real.sqrt H.det)⁻¹ • (J.det⁻¹ • (J * (Real.sqrt G.det • G⁻¹) * Jᵀ))) * H = 1 := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hJTH]
    simp only [Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc J G⁻¹ G, Matrix.nonsing_inv_mul G hGu, Matrix.mul_one,
      Matrix.mul_nonsing_inv J hJu, hsH]
    rw [show (l * Real.sqrt G.det / J.det)⁻¹ * (J.det⁻¹ * (Real.sqrt G.det * l)) = 1 by
      field_simp]
    exact one_smul _ _
  have hHinv := Matrix.inv_eq_left_inv hinv
  rw [hHinv, smul_smul, mul_inv_cancel₀ hHpos.ne', one_smul]

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
    [IsManifold (𝓡∂ 2) ∞ M] {c : ι → RelativelyCompactSurfaceChart M}

set_option backward.isDefEq.respectTransparency false in
/-- The chart Jacobian of the identity at an interior point is the identity matrix. -/
theorem wr_surfaceMapJacobian_id (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {i : ι} {x : M} (hx : x ∈ (c i).chart.source) (hint : x ∈ (𝓡∂ 2).interior M) :
    surfaceMapJacobian c (id : M → M) i i x = 1 := by
  have hn : range (𝓡∂ 2) ∈ 𝓝 ((c i).coordinates x) := by
    apply mem_interior_iff_mem_nhds.1
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact (surfaceInteriorPoint_iff_pos (hc i) hx).1 hint
  have hev : (c i).coordinates ∘ (id : M → M) ∘ (c i).coordinates.symm =ᶠ[𝓝 ((c i).coordinates x)]
      id := by
    filter_upwards [(c i).chart.extend_target_eventuallyEqSet (I := 𝓡∂ 2) hx, hn] with y h1 h2
    have hy : y ∈ (c i).coordinates.target := h1.mpr h2
    exact (c i).coordinates.right_inv hy
  unfold surfaceMapJacobian
  rw [hev.fderiv_eq, fderiv_id]
  exact euclideanJacobian_id

set_option backward.isDefEq.respectTransparency false in
/-- **Chain rule** for chart Jacobians of a composition at an interior point. -/
theorem wr_surfaceMapJacobian_comp (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {Φ Ψ : M → M} (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ) (hΨ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Ψ)
    {i j k : ι} {x : M} (hx : x ∈ (c i).chart.source) (hj : Φ x ∈ (c j).chart.source)
    (hk : Ψ (Φ x) ∈ (c k).chart.source)
    (hint : x ∈ (𝓡∂ 2).interior M) (hΦint : Φ x ∈ (𝓡∂ 2).interior M) :
    surfaceMapJacobian c (Ψ ∘ Φ) i k x =
      surfaceMapJacobian c Ψ j k (Φ x) * surfaceMapJacobian c Φ i j x := by
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  let G := (c k).coordinates ∘ Ψ ∘ (c j).coordinates.symm
  let z := (c i).coordinates x
  have hFz : F z = (c j).coordinates (Φ x) := by
    simp only [F, z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hx]
  have hFd : DifferentiableAt ℝ F z :=
    chartReading_differentiableAt hΦ (hc i) (hc j) hx hj hint
  have hGd : DifferentiableAt ℝ G (F z) := by
    rw [hFz]; exact chartReading_differentiableAt hΨ (hc j) (hc k) hj hk hΦint
  have hev : (c k).coordinates ∘ (Ψ ∘ Φ) ∘ (c i).coordinates.symm =ᶠ[𝓝 z] G ∘ F := by
    have hcont : ContinuousAt (Φ ∘ (c i).coordinates.symm) z :=
      (hΦ.continuous.continuousAt).comp ((c i).chart.continuousAt_extend_symm hx)
    have hval : (Φ ∘ (c i).coordinates.symm) z = Φ x := by
      simp only [z, Function.comp_apply]
      rw [(c i).chart.extend_left_inv hx]
    have hnhds : (c j).chart.source ∈ 𝓝 ((Φ ∘ (c i).coordinates.symm) z) := by
      rw [hval]; exact (c j).chart.open_source.mem_nhds hj
    filter_upwards [hcont.preimage_mem_nhds hnhds] with w hw
    simp only [F, G, Function.comp_apply]
    rw [(c j).chart.extend_left_inv (I := 𝓡∂ 2) (show Φ ((c i).coordinates.symm w) ∈ _ from hw)]
  unfold surfaceMapJacobian
  rw [hev.fderiv_eq, fderiv_comp z hGd hFd, euclideanJacobian_comp, hFz]

end PLaplaceGenus

#print axioms PLaplaceGenus.wr_normalizedDensity_smul
#print axioms PLaplaceGenus.wr_normalizedDensity_quad
#print axioms PLaplaceGenus.wr_quad_push_of_conformal
#print axioms PLaplaceGenus.wr_surfaceMapJacobian_id
#print axioms PLaplaceGenus.wr_surfaceMapJacobian_comp
