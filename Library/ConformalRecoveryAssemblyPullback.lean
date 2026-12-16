import ConformalInteriorHolomorphic
import SurfacePulledCoeffRegular
import SurfaceInverseSplitDN

/-!
# Holomorphy gives the conformal pullback identity

Last step of Lemma 10 ("From traces to the boundary-fixing map") of `inverse-uniqueness.tex`:
"In positive isothermal charts `P = DJ` is complex linear inside, so `P Pᵀ = (det P) I` and
`det P > 0`."

* `HolomorphicGermPullback hA N₁ N₂ Φ` : at every interior point `x` with `Φ x` interior,
  composing with `Φ` takes functions holomorphic at `Φ x` for the conformal structure `N₂`
  (on `ConformalInterior hA N₂`) to functions holomorphic at `x` for `N₁`.
* `conj_eq_det_smul_of_intertwine` : for `2 × 2` matrices, `P A R = B R P` (with `R` the rotation
  by a right angle) gives `P A Pᵀ = (det P) • B`.
* `conformalPullbackEq_of_holomorphicGermPullback` : a smooth diffeomorphism `Φ` that maps interior
  points to interior points and pulls `N₂`-holomorphic germs back to `N₁`-holomorphic germs
  satisfies `ConformalPullbackEq c Φ C₁ C₂`.

Proof: at `Φ x` take an isothermal chart `D` of `N₂` in the surface chart `j`; its coordinate is
`N₂`-holomorphic, so its composition with `Φ` is `N₁`-holomorphic at `x`. In surface chart `i`
the real Jacobian of the composition is `Q P`, with `Q` normalizing `N₂` and `P` the chart
Jacobian of `Φ`. Holomorphy for `N₁` reads `Q P (N₁ R) = R Q P`; normalization reads
`Q (N₂ R) = R Q`; cancelling `Q` gives `P N₁ R = N₂ R P`, and the matrix identity gives the
density law. Positivity of `N₁`, `N₂` and invertibility of `P` give `det P > 0`.
-/

open Set Matrix TopologicalSpace Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

/-! ### Matrix algebra -/

set_option linter.unusedSimpArgs false in
/-- The identity behind "complex linear ⇒ conformal" for `2 × 2` matrices:
`P A Pᵀ - (det P) B = (P A R - B R P)(-adj P · R)`. -/
theorem conj_sub_det_smul_eq (P A B : Mat₂) :
    P * A * Pᵀ - P.det • B =
      (P * A * conformalRotation - B * conformalRotation * P) *
        (-(Matrix.adjugate P) * conformalRotation) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.det_fin_two,
      conformalRotation, Matrix.trace_fin_two] <;> ring

/-- `P A R = B R P` gives `P A Pᵀ = (det P) • B`. -/
theorem conj_eq_det_smul_of_intertwine {P A B : Mat₂}
    (h : P * A * conformalRotation = B * conformalRotation * P) :
    P * A * Pᵀ = P.det • B := by
  have e := conj_sub_det_smul_eq P A B
  rw [h, sub_self, Matrix.zero_mul] at e
  exact sub_eq_zero.mp e

/-- **Complex linear maps are conformal.** If `P` is invertible, `A`, `B` are positive definite
and `P A R = B R P`, then `det P > 0` and `B = (det P)⁻¹ • (P A Pᵀ)`. -/
theorem density_eq_of_intertwine {P A B : Mat₂} (hP : P.det ≠ 0) (hA : A.PosDef) (hB : B.PosDef)
    (h : P * A * conformalRotation = B * conformalRotation * P) :
    0 < P.det ∧ B = P.det⁻¹ • (P * A * Pᵀ) := by
  have e := conj_eq_det_smul_of_intertwine h
  have hrow : (fun k => P 0 k) ≠ 0 := by
    intro h0
    apply hP
    have h00 : P 0 0 = 0 := congrFun h0 0
    have h01 : P 0 1 = 0 := congrFun h0 1
    rw [Matrix.det_fin_two, h00, h01]
    ring
  have hpos : 0 < (P * A * Pᵀ) 0 0 := by
    have := hA.dotProduct_mulVec_pos hrow
    convert this using 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, dotProduct, Matrix.mulVec]
    ring
  have hB00 : 0 < B 0 0 := by
    have := hB.dotProduct_mulVec_pos (show (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 from by simp)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using this
  have hdet : 0 < P.det := by
    have e00 := congrFun (congrFun e 0) 0
    rw [Matrix.smul_apply, smul_eq_mul] at e00
    rw [e00] at hpos
    exact (pos_iff_pos_of_mul_pos hpos).2 hB00
  refine ⟨hdet, ?_⟩
  rw [e, smul_smul, inv_mul_cancel₀ hdet.ne', one_smul]

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- `Φ` pulls germs holomorphic for `N₂` back to germs holomorphic for `N₁`, at every interior
point mapped to an interior point. -/
def HolomorphicGermPullback (hA : OrientedSurfaceCover c) (N₁ N₂ : InteriorConformalDensity c)
    (Φ : M → M) : Prop :=
  ∀ (x : M) (hx : x ∈ (𝓡∂ 2).interior M) (hΦx : Φ x ∈ (𝓡∂ 2).interior M) (f : M → ℂ),
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N₂ => f y.val)
      (ConformalInterior.mk (Φ x) hΦx) →
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N₁ => f (Φ y.val))
      (ConformalInterior.mk x hx)

omit [T2Space M] in
/-- Interior chart points lie in the interior domain. -/
theorem asm_coordinates_mem_domain (hA : OrientedSurfaceCover c) {i : ι} {x : M}
    (hx : x ∈ (c i).source) (hint : x ∈ (𝓡∂ 2).interior M) :
    (c i).coordinates x ∈ (c i).domain := by
  rw [← SetLike.mem_coe, ← (c i).coordinates_image_source_interior (hA.mem_atlas i)]
  exact ⟨x, ⟨hx, hint⟩, rfl⟩

/-- An isothermal coordinate is holomorphic on the conformal interior. -/
theorem mdifferentiableAt_isothermalCoordinate {hA : OrientedSurfaceCover c}
    {N : InteriorConformalDensity c} (D : IsothermalChartData N) (x : ConformalInterior hA N)
    (hx : x.val ∈ D.chartSource) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)
      (fun y : ConformalInterior hA N => D.toOpenPartialHomeomorph (hA.mem_atlas D.idx) y.val) x := by
  set e := D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)
  refine ConformalInterior.mdifferentiableAt_of_isothermalChart (⇑e) x D hx ?_
  have hmem : e x.val ∈ e.target := e.map_source hx
  refine differentiableAt_id.congr_of_eventuallyEq ?_
  filter_upwards [e.open_target.mem_nhds hmem] with z hz
  exact e.right_inv hz

set_option backward.isDefEq.respectTransparency false in
/-- **Holomorphy ⇒ conformal pullback.** A smooth diffeomorphism mapping interior points to
interior points and pulling `N₂`-holomorphic germs back to `N₁`-holomorphic germs satisfies
`Φ^* N₂ = N₁` in the sense of `ConformalPullbackEq`. -/
theorem conformalPullbackEq_of_holomorphicGermPullback (hA : OrientedSurfaceCover c)
    {C₁ C₂ : SurfaceConductivityDensity c} (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hint : ∀ x ∈ (𝓡∂ 2).interior M, Φ x ∈ (𝓡∂ 2).interior M)
    (hhol : HolomorphicGermPullback hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)
      (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) Φ) :
    SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂ := by
  intro i j x hx hΦx hxint
  set N₁ := C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient
  set N₂ := C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient
  have hΦint := hint x hxint
  obtain ⟨D, rfl, hD⟩ := exists_isothermalChartData N₂ (hA.mem_atlas _) hΦx hΦint
  set e := D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)
  have hf₂ := mdifferentiableAt_isothermalCoordinate (hA := hA) D
    (ConformalInterior.mk (Φ x) hΦint) hD
  have hf₁ := hhol x hxint hΦint (⇑e) hf₂
  rw [ConformalInterior.mdifferentiableAt_iff_surfaceChart (fun z => e (Φ z))
    (ConformalInterior.mk x hxint) hx] at hf₁
  obtain ⟨-, hcomm⟩ := hf₁
  -- the chart reading of `Φ`
  have hxc : x ∈ (c i).chart.source := (c i).source_subset hx
  have hΦxc : Φ x ∈ (c D.idx).chart.source := (c D.idx).source_subset hΦx
  set Fr := (c D.idx).coordinates ∘ Φ ∘ (c i).coordinates.symm with hFr
  set z := (c i).coordinates x with hz
  have hFrz : Fr z = (c D.idx).coordinates (Φ x) := by
    simp only [Fr, z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hxc]
  have hFrd : DifferentiableAt ℝ Fr z :=
    chartReading_differentiableAt (Φ.contMDiff.of_le (by norm_num)) (hA.mem_atlas i)
      (hA.mem_atlas D.idx) hxc hΦxc hxint
  set w := chartComplexIso z with hw
  have hwz : chartComplexIso.symm w = z := by simp [w]
  set Q := complexRealJacobian (fderiv ℝ D.map (chartComplexIso ((c D.idx).coordinates (Φ x))))
    with hQ
  set P := surfaceMapJacobian c Φ i D.idx x with hP
  have hiso := D.isothermal_coord (y := (c D.idx).coordinates (Φ x)) hD.2
  -- the Jacobian of the composition
  have hmapd : DifferentiableAt ℝ D.map (chartComplexIso (Fr (chartComplexIso.symm w))) :=
    (D.contDiff_map.differentiable (by norm_num)) _
  have hJ : complexRealJacobian (fderiv ℝ
      (fun w : ℂ => e (Φ ((c i).coordinates.symm (chartComplexIso.symm w)))) w) = Q * P := by
    have hcomp : (fun w : ℂ => e (Φ ((c i).coordinates.symm (chartComplexIso.symm w)))) =
        D.map ∘ ((chartComplexIso.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ) ∘
          (Fr ∘ (chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane))) := by
      funext w; rfl
    have hFrd' : DifferentiableAt ℝ Fr
        ((chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane) w) := by
      simpa [hwz] using hFrd
    have h3 : HasFDerivAt (Fr ∘ (chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane))
        ((fderiv ℝ Fr z).comp (chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane))
        w := by
      have := hFrd'.hasFDerivAt.comp w
        (chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane).hasFDerivAt
      simpa [hwz] using this
    have h2 := (chartComplexIso.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ).hasFDerivAt.comp w h3
    have hval : ((chartComplexIso.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ) ∘
          (Fr ∘ (chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane))) w =
        chartComplexIso ((c D.idx).coordinates (Φ x)) := by
      simp [hwz, hFrz]
    have hmapd' : DifferentiableAt ℝ D.map
        (((chartComplexIso.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ) ∘
          (Fr ∘ (chartComplexIso.symm.toContinuousLinearEquiv : ℂ →L[ℝ] ChartPlane))) w) :=
      (D.contDiff_map.differentiable (by norm_num)) _
    have h1 := hmapd'.hasFDerivAt.comp w h2
    rw [hcomp, h1.fderiv, complexRealJacobian_comp, hval,
      complexRealJacobian_chartComplexIso_conj]
    rfl
  simp only [ConformalInterior.val_mk, ← hz, ← hw] at hcomm
  rw [hJ] at hcomm
  -- conformality of `Q` for `N₂`
  have hQrot := conformalRotation_conj hiso.1 hiso.2
  -- cancel `Q`
  have hQu : IsUnit Q.det := isUnit_iff_ne_zero.2 hiso.1.ne'
  have hinter : P * N₁.coeff i z * conformalRotation =
      N₂.coeff D.idx ((c D.idx).coordinates (Φ x)) * conformalRotation * P := by
    have h' : Q * (P * N₁.coeff i z * conformalRotation) =
        Q * (N₂.coeff D.idx ((c D.idx).coordinates (Φ x)) * conformalRotation * P) := by
      calc Q * (P * N₁.coeff i z * conformalRotation)
          = Q * P * (N₁.coeff i z * conformalRotation) := by simp only [Matrix.mul_assoc]
        _ = conformalRotation * (Q * P) := hcomm
        _ = conformalRotation * Q * P := by rw [Matrix.mul_assoc]
        _ = Q * (N₂.coeff D.idx ((c D.idx).coordinates (Φ x)) * conformalRotation) * P := by
          rw [hQrot]
        _ = Q * (N₂.coeff D.idx ((c D.idx).coordinates (Φ x)) * conformalRotation * P) := by
          simp only [Matrix.mul_assoc]
    have h'' := congrArg (fun X => Q⁻¹ * X) h'
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQu, Matrix.one_mul] using h''
  -- invertibility of `P`
  have hPdet : P.det ≠ 0 := by
    have := surfaceMapJacobianWithin_det_ne_zero (hA.mem_atlas) Φ (i := i) (j := D.idx) hxc hΦxc
    rwa [surfaceMapJacobianWithin_eq (hA.mem_atlas) Φ hxc hxint] at this
  have hN₁ : (N₁.coeff i z).PosDef := N₁.posDef i z (asm_coordinates_mem_domain hA hx hxint)
  have hN₂ : (N₂.coeff D.idx ((c D.idx).coordinates (Φ x))).PosDef :=
    N₂.posDef D.idx _ (asm_coordinates_mem_domain hA hΦx hΦint)
  exact density_eq_of_intertwine hPdet hN₁ hN₂ hinter

end PLaplaceGenus

#print axioms PLaplaceGenus.conj_eq_det_smul_of_intertwine
#print axioms PLaplaceGenus.density_eq_of_intertwine
#print axioms PLaplaceGenus.conformalPullbackEq_of_holomorphicGermPullback
