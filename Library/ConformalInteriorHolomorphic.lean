import ConformalInterior
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Holomorphic functions on the conformal interior

* `ConformalInterior.chartAt_isothermal` : the real Jacobian `P` of the chart
  at `x` (in the surface chart coordinates) satisfies
  `(det P)⁻¹ • (P N Pᵀ) = 1`.
* `ConformalInterior.mdifferentiableAt_iff_surfaceChart` : a function
  `F ∘ val` on the conformal interior is `MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ)`
  at `x` iff its reading `G` in any surface chart containing `x` (with the
  complex coordinate `chartComplexIso`) is real differentiable there and its
  Jacobian commutes with the conformal structure `N R`, where
  `R = conformalRotation` is the rotation by a right angle.
-/

open Set Metric Matrix TopologicalSpace Filter
open scoped Manifold ContDiff Topology

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PLaplaceGenus

/-- The matrix of multiplication by `i` in the basis `(1, i)`. -/
def conformalRotation : Mat₂ := !![0, -1; 1, 0]

/-- A real-linear map of `ℂ` is complex linear iff its matrix commutes with
the rotation by a right angle. -/
theorem complexLinear_iff_rotation (L : ℂ →L[ℝ] ℂ) :
    L Complex.I = Complex.I • L 1 ↔
      complexRealJacobian L * conformalRotation = conformalRotation * complexRealJacobian L := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at h1 h2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexRealJacobian, conformalRotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [complexRealJacobian, conformalRotation, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
    apply Complex.ext
    · simp only [smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im]
      linarith
    · simp only [smul_eq_mul, Complex.mul_im, Complex.I_re, Complex.I_im]
      linarith

/-- If `P` normalizes `N` (`(det P)⁻¹ • P N Pᵀ = 1`), then `P` conjugates the
conformal structure `N R` of `N` to the standard rotation. -/
theorem conformalRotation_conj {P N : Mat₂} (hP : 0 < P.det)
    (h : P.det⁻¹ • (P * N * Pᵀ) = 1) :
    P * (N * conformalRotation) = conformalRotation * P := by
  have hu : IsUnit Pᵀ.det := by rw [Matrix.det_transpose]; exact isUnit_iff_ne_zero.2 hP.ne'
  have e₁ : P * N * Pᵀ = P.det • (1 : Mat₂) := by
    rw [← h, smul_smul, mul_inv_cancel₀ hP.ne', one_smul]
  have e₂ : P * N = P.det • Pᵀ⁻¹ := by
    have := congrArg (· * Pᵀ⁻¹) e₁
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one,
      Matrix.smul_mul, Matrix.one_mul] at this
    exact this
  rw [← Matrix.mul_assoc, e₂, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.det_transpose,
    smul_smul, mul_inv_cancel₀ hP.ne', one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, conformalRotation, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Holomorphy after an isothermal coordinate change. If `e` is a `C¹`
homeomorphism with `C¹` inverse and `P = De(w)` normalizes `N`, then `G ∘ e⁻¹`
is complex differentiable at `e w` iff `G` is real differentiable at `w` with
Jacobian commuting with `N R`. -/
theorem differentiableAt_comp_isothermal_symm_iff {e : ℂ ≃ₜ ℂ} (he : ContDiff ℝ 1 e)
    (he' : ContDiff ℝ 1 e.symm) {G : ℂ → ℂ} {w : ℂ} {N : Mat₂}
    (hP : 0 < (complexRealJacobian (fderiv ℝ e w)).det)
    (hN : let P := complexRealJacobian (fderiv ℝ e w); P.det⁻¹ • (P * N * Pᵀ) = 1) :
    DifferentiableAt ℂ (G ∘ e.symm) (e w) ↔
      DifferentiableAt ℝ G w ∧
        complexRealJacobian (fderiv ℝ G w) * (N * conformalRotation) =
          conformalRotation * complexRealJacobian (fderiv ℝ G w) := by
  set P := complexRealJacobian (fderiv ℝ e w)
  have hediff : Differentiable ℝ e := he.differentiable (by norm_num)
  have hdiffR : DifferentiableAt ℝ (G ∘ e.symm) (e w) ↔ DifferentiableAt ℝ G w := by
    constructor
    · intro h
      have h' := h.comp w (hediff w)
      have hfun : (G ∘ e.symm) ∘ e = G := by
        funext y; simp
      rwa [hfun] at h'
    · intro h
      have h' : DifferentiableAt ℝ G (e.symm (e w)) := by rwa [e.symm_apply_apply]
      exact h'.comp (e w) ((he'.differentiable (by norm_num)) (e w))
  have hD₁ : LinearMap.det ((fderiv ℝ e w : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
    exact hP.ne'
  let L₁ : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD₁).toContinuousLinearEquiv
  have hL₁ : (L₁ : ℂ →L[ℝ] ℂ) = fderiv ℝ e w := rfl
  have hew : HasFDerivAt e (L₁ : ℂ →L[ℝ] ℂ) (e.symm (e w)) := by
    rw [e.symm_apply_apply, hL₁]; exact (hediff w).hasFDerivAt
  have hinv : HasFDerivAt e.symm (L₁.symm : ℂ →L[ℝ] ℂ) (e w) :=
    HasFDerivAt.of_local_left_inverse e.symm.continuous.continuousAt hew
      (Eventually.of_forall fun y => e.apply_symm_apply y)
  have hK : complexRealJacobian (L₁.symm : ℂ →L[ℝ] ℂ) = P⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [show P = complexRealJacobian (L₁ : ℂ →L[ℝ] ℂ) from rfl, ← complexRealJacobian_comp, L₁.coe_comp_coe_symm, complexRealJacobian_id]
  have hu : IsUnit P.det := isUnit_iff_ne_zero.2 hP.ne'
  have hconj := conformalRotation_conj hP hN
  -- the matrix condition for the composite
  have hmat (hG : DifferentiableAt ℝ G w) :
      (fderiv ℝ (G ∘ e.symm) (e w) Complex.I = Complex.I • fderiv ℝ (G ∘ e.symm) (e w) 1) ↔
        complexRealJacobian (fderiv ℝ G w) * (N * conformalRotation) =
          conformalRotation * complexRealJacobian (fderiv ℝ G w) := by
    have hG' : HasFDerivAt G (fderiv ℝ G w) (e.symm (e w)) := by
      rw [e.symm_apply_apply]; exact hG.hasFDerivAt
    rw [(hG'.comp (e w) hinv).fderiv, complexLinear_iff_rotation, complexRealJacobian_comp, hK]
    set Q := complexRealJacobian (fderiv ℝ G w)
    have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul _ hu
    have hPinv' : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
    have hNR : N * conformalRotation = P⁻¹ * conformalRotation * P := by
      rw [Matrix.mul_assoc, ← hconj, ← Matrix.mul_assoc, hPinv, Matrix.one_mul]
    rw [hNR]
    constructor
    · intro h
      calc Q * (P⁻¹ * conformalRotation * P) = (Q * P⁻¹ * conformalRotation) * P := by
            simp only [Matrix.mul_assoc]
        _ = conformalRotation * (Q * P⁻¹) * P := by rw [h]
        _ = conformalRotation * Q := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, hPinv, Matrix.mul_one]
    · intro h
      calc Q * P⁻¹ * conformalRotation = Q * (P⁻¹ * conformalRotation * P) * P⁻¹ := by
            simp only [Matrix.mul_assoc, hPinv', Matrix.mul_one]
        _ = conformalRotation * (Q * P⁻¹) := by rw [h, Matrix.mul_assoc]
  constructor
  · intro h
    have hR := h.restrictScalars ℝ
    have hG := hdiffR.1 hR
    refine ⟨hG, (hmat hG).1 ?_⟩
    obtain ⟨g', hg'⟩ := (differentiableAt_iff_restrictScalars ℝ hR).1 h
    rw [← hg']
    change g' Complex.I = Complex.I • g' 1
    rw [← g'.map_smul, smul_eq_mul, mul_one]
  · rintro ⟨hG, hcomm⟩
    have hR := hdiffR.2 hG
    rw [differentiableAt_iff_restrictScalars ℝ hR]
    exact ⟨(fderiv ℝ (G ∘ e.symm) (e w)).complexOfReal ((hmat hG).2 hcomm), rfl⟩

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

namespace ConformalInterior

variable {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}

/-- **Recognition of the chart.** The real Jacobian of the chart at `x`,
read from the surface chart `(chartData x).idx`, normalizes `N`. -/
theorem chartAt_isothermal (x : ConformalInterior hA N) :
    let D := chartData hA N x
    let P := complexRealJacobian (fderiv ℝ D.map (chartComplexIso ((c D.idx).coordinates x.val)))
    chartAt ℂ x x = D.map (chartComplexIso ((c D.idx).coordinates x.val)) ∧
      0 < P.det ∧ P.det⁻¹ • (P * N.coeff D.idx ((c D.idx).coordinates x.val) * Pᵀ) = 1 :=
  ⟨rfl, (chartData hA N x).isothermal_coord (mem_chartData_source hA N x).2⟩

/-- **Holomorphic functions on the conformal interior.** A function `F ∘ val`
is complex differentiable at `x` (as a map of complex manifolds) iff its
reading `G` in a surface chart `i` containing `x`, as a function of the
complex chart coordinate, is real differentiable at the image of `x` and its
real Jacobian commutes with the conformal structure `N R`. -/
theorem mdifferentiableAt_iff_surfaceChart (F : M → ℂ) (x : ConformalInterior hA N) {i : ι}
    (hi : x.val ∈ (c i).source) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => F y.val) x ↔
      let G := fun w : ℂ => F ((c i).coordinates.symm (chartComplexIso.symm w))
      let w := chartComplexIso ((c i).coordinates x.val)
      DifferentiableAt ℝ G w ∧
        complexRealJacobian (fderiv ℝ G w) * (N.coeff i ((c i).coordinates x.val) *
          conformalRotation) = conformalRotation * complexRealJacobian (fderiv ℝ G w) := by
  dsimp only
  set G : ℂ → ℂ := fun w => F ((c i).coordinates.symm (chartComplexIso.symm w)) with hGdef
  set w := chartComplexIso ((c i).coordinates x.val) with hw
  obtain ⟨D, hDi, hxD⟩ := exists_isothermalChartData N (hA.mem_atlas i) hi x.val_mem_interior
  subst hDi
  let Φ := isothermalChart hA N D ⟨x⟩
  have hΦ : Φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ) 1 (ConformalInterior hA N) :=
    IsManifold.subset_maximalAtlas ((mem_atlas_iff hA N Φ).2 ⟨D, ⟨x⟩, rfl⟩)
  have hxΦ : x ∈ Φ.source := by
    change x ∈ (isothermalChart hA N D ⟨x⟩).source
    rw [isothermalChart_source]; exact hxD
  have hiff := mdifferentiableWithinAt_iff_of_mem_maximalAtlas (s := univ)
    (f := fun y : ConformalInterior hA N => F y.val) hΦ
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, ℂ)) (n := 1) (F x.val)) hxΦ (mem_chart_source ℂ (F x.val))
  simp only [mdifferentiableWithinAt_univ, continuousWithinAt_univ, preimage_univ, univ_inter,
    chartAt_self_eq, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_coe,
    Function.id_comp, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ] at hiff
  rw [hiff]
  -- the chart expression agrees with `G ∘ e.symm` near `Φ x`
  have hΦx : Φ x = D.map w := rfl
  have heq : (fun y : ConformalInterior hA N => F y.val) ∘ Φ.symm =ᶠ[𝓝 (Φ x)] G ∘ D.map.symm := by
    filter_upwards [Φ.open_target.mem_nhds (Φ.map_source hxΦ)] with z hz
    have h := (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).subtypeRestr_symm_apply ⟨x⟩ hz
    simp only [Function.comp_apply] at h ⊢
    rw [show (Φ.symm z).val = Subtype.val ((isothermalChart hA N D ⟨x⟩).symm z) from rfl]
    rw [show Subtype.val ((isothermalChart hA N D ⟨x⟩).symm z) =
      (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).symm z from h]
    rfl
  have hiso := D.isothermal_coord (y := (c D.idx).coordinates x.val) hxD.2
  have key : DifferentiableAt ℂ ((fun y : ConformalInterior hA N => F y.val) ∘ Φ.symm) (Φ x) ↔
      DifferentiableAt ℝ G w ∧
        complexRealJacobian (fderiv ℝ G w) * (N.coeff D.idx ((c D.idx).coordinates x.val) *
          conformalRotation) = conformalRotation * complexRealJacobian (fderiv ℝ G w) := by
    rw [heq.differentiableAt_iff, hΦx]
    exact differentiableAt_comp_isothermal_symm_iff D.contDiff_map D.contDiff_symm hiso.1 hiso.2
  constructor
  · rintro ⟨-, h⟩
    exact key.1 h
  · intro h
    have hd := key.2 h
    refine ⟨?_, hd⟩
    have hc := hd.continuousAt.comp (Φ.continuousAt hxΦ)
    refine hc.congr ?_
    filter_upwards [Φ.open_source.mem_nhds hxΦ] with y hy
    simp [Φ.left_inv hy]

/-- **Holomorphic in an isothermal chart ⇒ holomorphic on the Riemann surface.**
For any isothermal chart `D`, if `F ∘ (chart of D)⁻¹` is complex differentiable
at the image of `x`, then `F ∘ val` is `MDifferentiableAt` at `x`. -/
theorem mdifferentiableAt_of_isothermalChart (F : M → ℂ) (x : ConformalInterior hA N)
    (D : IsothermalChartData N) (hx : x.val ∈ D.chartSource)
    (hF : DifferentiableAt ℂ (fun z => F ((D.toOpenPartialHomeomorph (hA.mem_atlas D.idx)).symm z))
      (D.toOpenPartialHomeomorph (hA.mem_atlas D.idx) x.val)) :
    MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun y : ConformalInterior hA N => F y.val) x := by
  rw [mdifferentiableAt_iff_surfaceChart F x hx.1.1]
  have hiso := D.isothermal_coord (y := (c D.idx).coordinates x.val) hx.2
  exact (differentiableAt_comp_isothermal_symm_iff D.contDiff_map D.contDiff_symm
    hiso.1 hiso.2).1 hF

end ConformalInterior

end PLaplaceGenus

#print axioms PLaplaceGenus.conformalRotation_conj
#print axioms PLaplaceGenus.differentiableAt_comp_isothermal_symm_iff
#print axioms PLaplaceGenus.ConformalInterior.chartAt_isothermal
#print axioms PLaplaceGenus.ConformalInterior.mdifferentiableAt_iff_surfaceChart
#print axioms PLaplaceGenus.ConformalInterior.mdifferentiableAt_of_isothermalChart
