import HolomorphicTraceLocalCGOPhase

/-!
# Lemma 9, surface 1: conformality of the face reading of the push-in

`SurfacePushIn.faceReading_conformal` : for the push-in `ψ`, `Q` extending the pushed density of
`N = C₁.toInteriorConformalDensity`, and a chart `j` of `Y = ConformalOpen hA Q` (isothermal for
`Q`), the one-sided derivative `L` of `R = chart j ∘ ψ ∘ coordinates⁻¹` at a face point satisfies

  `J(L) · normalizedDensity C₁ · J(L)ᵀ = det J(L) · 1`.

At interior points this is the isothermality of the chart for `Q = (Dψ)_* N` (`pushCoeff_eq`), by
`J(L) = P · Jψ` (`chartComplexJacobian_comp`) and `P (det Jψ⁻¹ Jψ N Jψᵀ) Pᵀ = det P · 1`
(`conformal_of_isothermal_push`); it passes to the face by continuity of the one-sided derivative
of `R` and of `normalizedDensity C₁` up to the face.

This discharges the field `hconf` of `FirstSurfacePushInPhase`:
`FirstSurfacePushInSetting` is `FirstSurfacePushInPhase` without it;
`FirstSurfacePushInSetting.toPhase`, `FirstSurfacePushInSettingPremise`,
`firstSurfacePushInPhasePremise_of_setting`, `conformalRecoveryPremiseDN_of_pushInSetting` are the
callers.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Metric Filter Function Matrix Complex Bornology TopologicalSpace
open scoped Manifold ContDiff Topology

universe u

namespace PLaplaceGenus

local notation "E" => ChartPlane

/-- The complex Jacobian of `D ∘ chartComplexIso ∘ B` is `complexRealJacobian D * euclideanJacobian B`. -/
theorem chartComplexJacobian_comp (D : ℂ →L[ℝ] ℂ) (B : E →L[ℝ] E) :
    chartComplexJacobian
        (D.comp ((chartComplexIso.toContinuousLinearEquiv : E →L[ℝ] ℂ).comp B)) =
      complexRealJacobian D * euclideanJacobian B := by
  have hiso : ∀ v : E, chartComplexIso v = (v 0 : ℂ) + (v 1 : ℂ) * I := by
    intro v
    apply Complex.ext <;> simp [chartComplexIso, Complex.orthonormalBasisOneI_repr_symm_apply]
  have hD : ∀ a b : ℝ, D ((a : ℂ) + (b : ℂ) * I) = a • D 1 + b • D I := by
    intro a b
    have : ((a : ℂ) + (b : ℂ) * I) = a • (1 : ℂ) + b • I := by
      simp [Complex.real_smul]
    rw [this, map_add, map_smul, map_smul]
  ext i l
  fin_cases i <;> fin_cases l <;>
    simp [chartComplexJacobian, complexRealJacobian, euclideanJacobian, LinearMap.toMatrix_apply,
      Matrix.mul_apply, Fin.sum_univ_two, hiso, hD] <;> ring

/-- Isothermality for a pushed density gives conformality of the composite. -/
theorem conformal_of_isothermal_push {P B A : Mat₂} (hP : 0 < P.det) (hB : B.det ≠ 0)
    (hiso : P.det⁻¹ • (P * (B.det⁻¹ • (B * A * Bᵀ)) * Pᵀ) = 1) :
    (P * B) * A * (P * B)ᵀ = (P * B).det • (1 : Mat₂) := by
  have h := congrArg (fun X : Mat₂ => (P.det * B.det) • X) hiso
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul] at h
  have e : P.det * B.det * (P.det⁻¹ * B.det⁻¹) = 1 := by
    field_simp
  rw [e, one_smul] at h
  rw [Matrix.transpose_mul, Matrix.det_mul, ← h]
  simp only [Matrix.mul_assoc]

/-- The complex Jacobian depends continuously on the derivative. -/
theorem continuous_chartComplexJacobian :
    Continuous (chartComplexJacobian : (E →L[ℝ] ℂ) → Mat₂) := by
  refine continuous_pi fun i => continuous_pi fun l => ?_
  have h : ∀ v : E, Continuous fun D : E →L[ℝ] ℂ => D v :=
    fun v => (ContinuousLinearMap.apply ℝ ℂ v).continuous
  fin_cases i <;> fin_cases l
  · exact Complex.continuous_re.comp (h _)
  · exact Complex.continuous_re.comp (h _)
  · exact Complex.continuous_im.comp (h _)
  · exact Complex.continuous_im.comp (h _)

namespace SurfacePushIn

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  (hor : SurfaceOrientationPreserving c ψ)
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

variable {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'}

include hψ hinj hbij in
/-- **Conformality of the face reading of the push-in.** -/
theorem faceReading_conformal (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c)
    (hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
      Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor
        (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)).coeff i q)
    (j : ι') (k : ι) {x : ℝ} (hx : x ∈ stripWindow (c k))
    (hj : toY hA hU ((c k).coordinates.symm (stripToFace (x, 0))) ∈ (F.chart j).source) :
    chartComplexJacobian (fderivWithin ℝ
        (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
        (range (𝓡∂ 2)) (stripToFace (x, 0))) *
      normalizedDensity (C₁.coeff k (stripToFace (x, 0))) *
      (chartComplexJacobian (fderivWithin ℝ
        (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
        (range (𝓡∂ 2)) (stripToFace (x, 0))))ᵀ =
    (chartComplexJacobian (fderivWithin ℝ
        (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
        (range (𝓡∂ 2)) (stripToFace (x, 0)))).det • (1 : Mat₂) := by
  classical
  obtain ⟨Dj, hne, hch⟩ := (ConformalOpen.mem_atlas_iff hA Q _).1 (F.chart_mem_atlas j)
  set idx := Dj.idx
  set q := stripToFace (x, 0) with hqdef
  have hq0 : q 0 = 0 := rfl
  set Fψ : E → E := fun y => (c idx).coordinates (ψ ((c k).coordinates.symm y)) with hFψ
  set G : E → ℂ := fun z => Dj.map (chartComplexIso z) with hG
  have hRfun : (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y))) = G ∘ Fψ := by
    funext y; rw [hch]; rfl
  have hsrc : ∀ p : M, toY hA hU p ∈ (F.chart j).source → ψ p ∈ Dj.chartSource :=
    fun p hp => by
      rw [hch, ConformalOpen.isothermalChart_source] at hp
      exact hp
  -- a neighbourhood of `q` of good points
  have hcont : ContinuousAt (fun y => toY hA hU (Q := Q) ((c k).coordinates.symm y)) q := by
    obtain ⟨b, hb, hbq⟩ := exists_source_of_mem_ball k (q := q) hx hq0.ge
    have hc := (c k).chart.continuousAt_extend_symm (I := 𝓡∂ 2) ((c k).source_subset hb)
    have hbq' : (c k).chart.extend (𝓡∂ 2) b = q := hbq
    rw [hbq'] at hc
    exact (continuous_toY hA hψ hU).continuousAt.comp hc
  have hgood : {y | toY hA hU ((c k).coordinates.symm y) ∈ (F.chart j).source} ∩
      ball (c k).center.val (c k).radius ∈ 𝓝 q :=
    inter_mem (hcont.preimage_mem_nhds ((F.chart j).open_source.mem_nhds hj))
      (isOpen_ball.mem_nhds hx)
  obtain ⟨R₀, hR₀, hR₀sub⟩ := Metric.mem_nhds_iff.1 hgood
  have hpt : ∀ y ∈ ball q R₀, 0 ≤ y 0 →
      (c k).coordinates.symm y ∈ (c k).source ∧
      (c k).coordinates ((c k).coordinates.symm y) = y ∧
      toY hA hU ((c k).coordinates.symm y) ∈ (F.chart j).source := by
    intro y hy hy0
    obtain ⟨hys, hyb⟩ := hR₀sub hy
    obtain ⟨b, hb, hby⟩ := exists_source_of_mem_ball k hyb hy0
    have hsb : (c k).coordinates.symm y = b := by
      rw [← hby]; exact (c k).chart.extend_left_inv ((c k).source_subset hb)
    exact ⟨hsb ▸ hb, by rw [hsb, hby], hys⟩
  have hrange : ∀ y : E, 0 ≤ y 0 → y ∈ range (𝓡∂ 2) := fun y hy => by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hy
  have hsm : ∀ y ∈ ball q R₀, 0 ≤ y 0 → ContDiffWithinAt ℝ ∞ Fψ (range (𝓡∂ 2)) y := by
    intro y hy hy0
    obtain ⟨hys, hyy, hyj⟩ := hpt y hy hy0
    have h := ((contMDiffAt_iff_chartReading (hA.mem_atlas k) (hA.mem_atlas idx)
      ((c k).source_subset hys) ((c idx).source_subset (hsrc _ hyj).1.1)).1 (hψ _)).2
    rwa [hyy] at h
  -- the derivative of `G`
  have hGc : ContDiff ℝ 1 G := Dj.contDiff_map.comp chartComplexIso.contDiff
  have hGd : ∀ w, fderiv ℝ G w =
      (fderiv ℝ Dj.map (chartComplexIso w)).comp
        (chartComplexIso.toContinuousLinearEquiv : E →L[ℝ] ℂ) := fun w =>
    ((Dj.contDiff_map.differentiable one_ne_zero _).hasFDerivAt.comp w
      chartComplexIso.toContinuousLinearEquiv.hasFDerivAt).fderiv
  -- the reading's derivative within the half plane
  set Jf : E → Mat₂ := fun y =>
    chartComplexJacobian ((fderiv ℝ G (Fψ y)).comp (fderivWithin ℝ Fψ (range (𝓡∂ 2)) y))
  set Nn : E → Mat₂ := fun y => normalizedDensity (C₁.coeff k y)
  have hqr : q ∈ range (𝓡∂ 2) := hrange q hq0.ge
  have hFq := hsm q (mem_ball_self hR₀) hq0.ge
  have hL : fderivWithin ℝ (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
      (range (𝓡∂ 2)) q = (fderiv ℝ G (Fψ q)).comp (fderivWithin ℝ Fψ (range (𝓡∂ 2)) q) := by
    rw [hRfun]
    exact (((hGc.differentiable one_ne_zero _).hasFDerivAt.comp_hasFDerivWithinAt q
      (hFq.differentiableWithinAt (by simp)).hasFDerivWithinAt)).fderivWithin
      ((𝓡∂ 2).uniqueDiffOn q hqr)
  rw [hL]
  show Jf q * Nn q * (Jf q)ᵀ = (Jf q).det • (1 : Mat₂)
  -- the interior points
  set T : Set E := ball q R₀ ∩ {y | 0 < y 0}
  have hT0 : ∀ y ∈ T, Jf y * Nn y * (Jf y)ᵀ - (Jf y).det • (1 : Mat₂) = 0 := by
    intro y hy
    rw [sub_eq_zero]
    obtain ⟨hys, hyy, hyj⟩ := hpt y hy.1 hy.2.le
    set p := (c k).coordinates.symm y
    have hyd : y ∈ ((c k).domain : Set E) := ⟨(hR₀sub hy.1).2, hy.2⟩
    rw [← (c k).coordinates_image_source_interior (hA.mem_atlas k)] at hyd
    obtain ⟨p', ⟨hp's, hp'int⟩, hp'y⟩ := hyd
    have hpp' : p = p' := by
      show (c k).coordinates.symm y = p'
      rw [← hp'y]; exact (c k).chart.extend_left_inv ((c k).source_subset hp's)
    have hpint : p ∈ (𝓡∂ 2).interior M := hpp' ▸ hp'int
    have hψs := hsrc p hyj
    -- the isothermal chart at `Fψ y`
    set z := chartComplexIso (Fψ y)
    have hz : z ∈ ball Dj.center Dj.radius := hψs.2
    obtain ⟨hPpos, hPiso⟩ := Dj.isothermal z hz
    have hzs : chartComplexIso.symm z = Fψ y := chartComplexIso.symm_apply_apply _
    rw [hzs] at hPiso
    -- the pushed density
    have hdom : Fψ y ∈ (c idx).openDomain (ψ '' (𝓡∂ 2).interior M) :=
      ⟨ψ p, ⟨hψs.1.1, p, hpint, rfl⟩, rfl⟩
    have hxq : ψ p = (c idx).coordinates.symm (Fψ y) :=
      ((c idx).chart.extend_left_inv ((c idx).source_subset hψs.1.1)).symm
    rw [hQ idx (Fψ y) hdom, pushDensity_coeff,
      pushCoeff_eq hA.mem_atlas (hψ.of_le (by simp)) hinj _ hxq hys hpint hψs.1.1] at hPiso
    have hint' : range (𝓡∂ 2) ∈ 𝓝 y := by
      apply mem_interior_iff_mem_nhds.1
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hy.2
    have hFw : fderivWithin ℝ Fψ (range (𝓡∂ 2)) y = fderiv ℝ Fψ y :=
      fderivWithin_of_mem_nhds hint'
    have hJ : surfaceMapJacobian c ψ k idx p = euclideanJacobian (fderiv ℝ Fψ y) := by
      rw [surfaceMapJacobian, hyy]
      rfl
    have hNy : (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient).coeff k
        ((c k).coordinates p) = Nn y := by
      rw [hyy]; rfl
    rw [hJ, hNy, densityPush] at hPiso
    have hJf : Jf y = complexRealJacobian (fderiv ℝ Dj.map z) *
        euclideanJacobian (fderiv ℝ Fψ y) := by
      simp only [Jf, hGd, hFw, ContinuousLinearMap.comp_assoc]
      exact chartComplexJacobian_comp _ _
    -- invertibility of the push-in derivative
    have hB := isInvertible_fderivWithin_chartReading hψ (hA.mem_atlas k) (hA.mem_atlas idx)
      ((c k).source_subset hys) ((c idx).source_subset hψs.1.1) (hbij _)
    rw [hyy] at hB
    have hBdet : (euclideanJacobian (fderiv ℝ Fψ y)).det ≠ 0 := by
      have h := det_ne_zero_of_isInvertible (hFw ▸ hB)
      rwa [ContinuousLinearMap.det, ← LinearMap.det_toMatrix
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis] at h
    rw [hJf]
    exact conformal_of_isothermal_push hPpos hBdet hPiso
  -- continuity up to the face
  have hTr : T ⊆ range (𝓡∂ 2) := fun y hy => hrange y hy.2.le
  have hTcl : T ⊆ (c k).coordinateClosure := fun y hy =>
    (c k).domain_subset_coordinateClosure (hA.mem_atlas k) ⟨(hR₀sub hy.1).2, hy.2⟩
  have hcB : ContinuousWithinAt (fderivWithin ℝ Fψ (range (𝓡∂ 2))) (range (𝓡∂ 2)) q :=
    (hFq.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp) hqr).continuousWithinAt
  have hcA : ContinuousWithinAt (fun y => fderiv ℝ G (Fψ y)) (range (𝓡∂ 2)) q :=
    (hGc.continuous_fderiv one_ne_zero).continuousAt.comp_continuousWithinAt
      hFq.continuousWithinAt
  have hcJ : ContinuousWithinAt Jf (range (𝓡∂ 2)) q :=
    continuous_chartComplexJacobian.continuousAt.comp_continuousWithinAt (hcA.clm_comp hcB)
  have hcN : ContinuousWithinAt Nn (c k).coordinateClosure q := by
    refine continuousWithinAt_pi.2 fun a => continuousWithinAt_pi.2 fun b => ?_
    exact (h₁.normalized_contDiffOn k a b).continuousOn.continuousWithinAt
      (face_mem_coordinateClosure k hx)
  clear_value Jf Nn
  have hΨ : Continuous fun AN : Mat₂ × Mat₂ =>
      AN.1 * AN.2 * AN.1ᵀ - AN.1.det • (1 : Mat₂) :=
    ((continuous_fst.matrix_mul continuous_snd).matrix_mul continuous_fst.matrix_transpose).sub
      (continuous_fst.matrix_det.smul continuous_const)
  have h1 := (hcJ.mono hTr).prodMk (hcN.mono hTcl)
  have h2 := hΨ.continuousAt (x := (Jf q, Nn q))
  have hcT : ContinuousWithinAt ((fun AN : Mat₂ × Mat₂ => AN.1 * AN.2 * AN.1ᵀ -
      AN.1.det • (1 : Mat₂)) ∘ fun y => (Jf y, Nn y)) T q :=
    ContinuousAt.comp_continuousWithinAt (g := fun AN : Mat₂ × Mat₂ => AN.1 * AN.2 * AN.1ᵀ -
      AN.1.det • (1 : Mat₂)) (f := fun y => (Jf y, Nn y)) h2 h1
  -- `q` is a limit of interior points
  have hqT : q ∈ closure T := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    set t := min ε R₀ / 2
    have ht : 0 < t := by positivity
    have htε : t < ε := by
      have := min_le_left ε R₀; simp only [t]; linarith
    have htR : t < R₀ := by
      have := min_le_right ε R₀; simp only [t]; linarith
    have hn : ‖t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = t := by
      rw [norm_smul, EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one,
        Real.norm_of_nonneg ht.le]
    refine ⟨q + t • EuclideanSpace.single 0 1, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, dist_self_add_left, hn]; exact htR
    · show 0 < (q + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0
      simp [hq0, ht]
    · rw [dist_self_add_right, hn]; exact htε
  have hmem := hcT.mem_closure_image hqT
  have himg : ((fun AN : Mat₂ × Mat₂ => AN.1 * AN.2 * AN.1ᵀ - AN.1.det • (1 : Mat₂)) ∘
      fun y => (Jf y, Nn y)) '' T ⊆ {0} := by
    rintro _ ⟨y, hy, rfl⟩; exact hT0 y hy
  have h0 := closure_mono himg hmem
  rw [closure_singleton, mem_singleton_iff] at h0
  simp only [Function.comp_apply] at h0
  exact sub_eq_zero.1 h0

end SurfacePushIn

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M} [Fintype ι]

open SurfacePushIn HolChartFamily HolChartFamily.ParametrixData in
/-- **Residual input of surface 1 of Lemma 9 near the face parameter `x₀` of `c k`: the Lemma 6
setting on the push-in surface and a holomorphic phase on it with boundary values `g + i f` along
the face near `x₀`.** -/
structure FirstSurfacePushInSetting (hA : OrientedSurfaceCover c)
    (C₁ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (k : ι) (f g : M → ℝ) (x₀ : ℝ) where
  ψ : M → M
  hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ
  hinj : Injective ψ
  hint : ∀ x, ψ x ∈ (𝓡∂ 2).interior M
  hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)
  hor : SurfaceOrientationPreserving c ψ
  U : Opens M
  hU : range ψ ⊆ (U : Set M)
  Q : OpenConformalDensity c U
  hQ : ∀ i, ∀ q ∈ (c i).openDomain (ψ '' (𝓡∂ 2).interior M),
    Q.coeff i q = (pushDensity hA hψ hinj hint hbij hor
      (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient)).coeff i q
  ι' : Type
  [instFintype : Fintype ι']
  F : HolChartFamily (ConformalOpen hA Q) ι'
  X : Set (ConformalOpen hA Q)
  hX : IsCompact X
  hF : F.covers X
  hψX : ∀ x, toY hA hU x ∈ interior X
  D : F.ParametrixData X
  D' : F.ParametrixData X
  RS : D.FiniteRankCorrection
  RT : D'.FiniteRankCorrectionDel
  /-- The phase. -/
  Φ : ConformalOpen hA Q → ℂ
  hΦ : F.IsOscillatingPhase X Φ
  Ns : SurfaceConductivityDensity c
  hNs : Ns.IsSmooth c
  hNN : ∀ k, ∀ q ∈ (c k).domain,
    (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient).coeff k q = Ns.coeff k q
  s : M → ℝ
  hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s
  hspos : ∀ x, 0 < s x
  hC : C₁.IsScalarMultiple Ns s
  S : ConformalOpen hA Q → ℝ
  hS : ∀ j, ContDiffOn ℝ ∞ (fun w => S ((F.chart j).symm w)) (F.chart j).target
  hSpos : ∀ y, 0 < S y
  hSs : ∀ x, S (toY hA hU x) = s x
  /-- The chart of `Y` at the face point. -/
  j : ι'
  hj : toY hA hU ((c k).coordinates.symm (stripToFace (x₀, 0))) ∈ F.coreSet j
  hx₀w : x₀ ∈ stripWindow (c k)
  O : Set ℝ
  hO : IsOpen O
  hx₀ : x₀ ∈ O
  /-- The boundary values of the phase. -/
  hΦb : ∀ x ∈ O, Φ (toY hA hU ((c k).coordinates.symm (stripToFace (x, 0)))) =
    (g ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ) +
      I * (f ((c k).coordinates.symm (stripToFace (x, 0))) : ℂ)
  hsγ : ∀ x ∈ O, s ((c k).coordinates.symm (stripToFace (x, 0))) =
    Real.sqrt (Real.sqrt (C₁.coeff k (stripToFace (x, 0))).det)

attribute [instance] FirstSurfacePushInSetting.instFintype

/-- For `C = s² Ns` with `det Ns = 1` and `s > 0`, `s = (det C)^{1/4}` on the chart closure; this
gives the field `hsγ` of the surface-1 inputs from a unimodular factorization. -/
theorem sqrt_sqrt_det_of_isScalarMultiple {C Ns : SurfaceConductivityDensity c} {s : M → ℝ}
    (hC : C.IsScalarMultiple Ns s) (hspos : ∀ x, 0 < s x) {k : ι} {q : E}
    (hq : q ∈ (c k).coordinateClosure) (hdet : (Ns.coeff k q).det = 1) :
    s ((c k).coordinates.symm q) = Real.sqrt (Real.sqrt (C.coeff k q).det) := by
  have hs := hspos ((c k).coordinates.symm q)
  rw [hC k q hq, Matrix.det_smul, hdet, mul_one, Fintype.card_fin, ← pow_mul,
    show s ((c k).coordinates.symm q) ^ (2 * 2) = (s ((c k).coordinates.symm q) ^ 2) ^ 2 by ring,
    Real.sqrt_sq (by positivity), Real.sqrt_sq hs.le]

omit [Fintype ι] in
/-- **`FirstSurfacePushInPhase` from the setting**: the face reading is conformal
(`faceReading_conformal`). -/
theorem FirstSurfacePushInSetting.toPhase {hA : OrientedSurfaceCover c}
    {C₁ : SurfaceConductivityDensity c} {h₁ : C₁.IsSmooth c} {k : ι} {f g : M → ℝ} {x₀ : ℝ}
    (P : FirstSurfacePushInSetting hA C₁ h₁ k f g x₀) :
    Nonempty (FirstSurfacePushInPhase hA C₁ h₁ k f g x₀) := by
  obtain ⟨O', hO', hx₀', hO'w, _Φ₁, -, -, -, -, hread⟩ :=
    SurfacePushIn.exists_faceReading hA P.hψ P.hinj P.hbij P.hU P.j k P.hx₀w
      (P.F.coreSet_subset_source P.j P.hj)
  exact ⟨{
    ψ := P.ψ, hψ := P.hψ, hinj := P.hinj, hint := P.hint, hbij := P.hbij, hor := P.hor
    U := P.U, hU := P.hU, Q := P.Q, hQ := P.hQ, ι' := P.ι', F := P.F, X := P.X, hX := P.hX
    hF := P.hF, hψX := P.hψX, D := P.D, D' := P.D', RS := P.RS, RT := P.RT, Φ := P.Φ
    hΦ := P.hΦ, Ns := P.Ns, hNs := P.hNs, hNN := P.hNN, s := P.s, hs := P.hs
    hspos := P.hspos, hC := P.hC, S := P.S, hS := P.hS, hSpos := P.hSpos, hSs := P.hSs
    j := P.j, hj := P.hj, hx₀w := P.hx₀w
    O := P.O ∩ O'
    hO := P.hO.inter hO'
    hx₀ := ⟨P.hx₀, hx₀'⟩
    hconf := fun x hx => SurfacePushIn.faceReading_conformal hA P.hψ P.hinj P.hint P.hbij P.hor
      P.hU C₁ h₁ P.hQ P.j k (hO'w hx.2)
      ((hread x hx.2).self_of_nhdsWithin (face_mem_coordinateClosure k (hO'w hx.2))).1
    hΦb := fun x hx => P.hΦb x hx.1
    hsγ := fun x hx => P.hsγ x hx.1 }⟩

/-- **Residual hypothesis (surface 1 of Lemma 9, push-in setting form).** In every configuration
of (C), at every face point of every chart, the Lemma 6 setting on the push-in surface with a
holomorphic phase whose boundary values along the face are `g + i f`
(`FirstSurfacePushInSetting`), for the claim for `F` (`(f, g) = (l, h)`) and for the claim for
`-iF` (`(f, g) = (-h, l)`). -/
def FirstSurfacePushInSettingPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c), C₂.IsSmooth c →
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ (R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
        (u : R₁.F.germAlgebra R₁.img) (h l : M → ℝ),
        ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ h → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ l →
        IsChartHarmonic c C₂ h → IsChartHarmonic c C₂ l →
        (∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
            (u : R₁.img → ℂ) (R₁.homeo b)) →
        ∀ k, ∀ x ∈ stripWindow (c k),
          Nonempty (FirstSurfacePushInSetting hA C₁ h₁ k l h x) ∧
          Nonempty (FirstSurfacePushInSetting hA C₁ h₁ k (fun z => -h z) l x)

/-- The phase form of the surface-1 premise from the setting form. -/
theorem firstSurfacePushInPhasePremise_of_setting [CompactSpace M] [ConnectedSpace M]
    (hP : FirstSurfacePushInSettingPremise c) : FirstSurfacePushInPhasePremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  obtain ⟨⟨P⟩, ⟨P'⟩⟩ := hP hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr k x hx
  exact ⟨P.toPhase, P'.toPhase⟩

/-- **B5a caller from the push-in setting of surface 1** (Lemma 6 setting and a phase with the
boundary values of the claim), the surface-2 strip data with the weighted bound of Lemma 7, and a
root chart on the boundary. -/
theorem conformalRecoveryPremiseDN_of_pushInSetting [CompactSpace M] [ConnectedSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (root : ι) (hroot : (c root).center.val 0 = 0) (h1 : FirstSurfacePushInSettingPremise c)
    (h2 : SecondSurfaceStripPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_pushInPhase hc horient root hroot
    (firstSurfacePushInPhasePremise_of_setting h1) h2

end PLaplaceGenus

#print axioms PLaplaceGenus.chartComplexJacobian_comp
#print axioms PLaplaceGenus.conformal_of_isothermal_push
#print axioms PLaplaceGenus.SurfacePushIn.faceReading_conformal
#print axioms PLaplaceGenus.sqrt_sqrt_det_of_isScalarMultiple
#print axioms PLaplaceGenus.FirstSurfacePushInSetting.toPhase
#print axioms PLaplaceGenus.firstSurfacePushInPhasePremise_of_setting
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_pushInSetting
