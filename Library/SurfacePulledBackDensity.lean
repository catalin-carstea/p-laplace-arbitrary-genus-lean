import SurfaceCorePremiseSplit
import SurfaceSmoothUpgradeGlobal

/-!
# The pulled-back density premise

`PulledBackDensityPremise c` asks every smooth diffeomorphism `Φ` to pull a smooth
density back to a smooth density in the sense of `PullbackEq`. Since `PullbackEq`
includes `0 < det J` for the chart Jacobian `J` of `Φ`, the premise fails for an
orientation-reversing `Φ`.

* `not_pulledBackDensityPremise_halfSpace` : on the model half-plane with one trimmed
  chart, the reflection `(x₀, x₁) ↦ (x₀, -x₁)` refutes the premise.
* `OrientedPulledBackDensityPremise` : the premise with the orientation hypothesis on
  `Φ` and the atlas, orientation and covering hypotheses on the chart family.
* `henkinSantacesariaCorePremise_of_split_oriented` : the split composition with the
  corrected premise. The conformal recovery premise supplies the orientation hypothesis.
* `pulledCoeff` : the pulled-back coefficients `(det J) • J⁻¹ C J⁻ᵀ`, read through a chosen
  chart containing `Φ x` with the one-sided chart Jacobian `J`.
* `densityPull_chart_independent` : at interior points the value does not depend on the
  chart (chain rule `surfaceMapJacobian_chain` and the compatibility law of `C`).
* `orientedPulledBackDensityPremise_of_regular` : the corrected premise follows from
  `PulledCoeffRegular`, positivity and smoothness of `pulledCoeff` on the closed chart
  cores. The compatibility law and the pullback identity are proved.
-/

open Set Matrix TopologicalSpace TauCeti
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace PLaplaceGenus

section Counterexample

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => EuclideanHalfSpace 2

/-- The reflection `(x₀, x₁) ↦ (x₀, -x₁)` of the plane. -/
def planeReflection : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E -
    (2 : ℝ) • (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

theorem planeReflection_apply_zero (x : E) : planeReflection x 0 = x 0 := by
  simp [planeReflection]

theorem planeReflection_apply_one (x : E) : planeReflection x 1 = -x 1 := by
  simp [planeReflection]; ring

theorem planeReflection_involutive (x : E) : planeReflection (planeReflection x) = x := by
  ext i
  fin_cases i
  · simp [planeReflection_apply_zero]
  · simp [planeReflection_apply_one]

/-- The reflection preserves the half-plane. -/
def halfSpaceReflection (x : H) : H :=
  ⟨planeReflection x.val, by rw [planeReflection_apply_zero]; exact x.property⟩

theorem halfSpaceReflection_involutive (x : H) : halfSpaceReflection (halfSpaceReflection x) = x :=
  Subtype.ext (planeReflection_involutive x.val)

theorem model_halfSpaceReflection_symm {y : E} (hy : y ∈ range (𝓡∂ 2)) :
    (𝓡∂ 2) (halfSpaceReflection ((𝓡∂ 2).symm y)) = planeReflection y := by
  rw [range_modelWithCornersEuclideanHalfSpace] at hy
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le hy]
  rfl

theorem contMDiff_halfSpaceReflection : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ halfSpaceReflection := by
  rw [contMDiff_iff]
  refine ⟨?_, fun x y => ?_⟩
  · exact (planeReflection.continuous.comp continuous_subtype_val).subtype_mk _
  · refine (planeReflection.contDiff.contDiffOn).congr fun z hz => ?_
    have hz' : z ∈ range (𝓡∂ 2) := by
      have := hz.1
      simpa [extChartAt, OpenPartialHomeomorph.extend] using this
    simp only [Function.comp_apply, extChartAt_self_apply]
    have hs : (extChartAt (𝓡∂ 2) x).symm z = (𝓡∂ 2).symm z := by
      simp [extChartAt, OpenPartialHomeomorph.extend]
    rw [hs]
    exact model_halfSpaceReflection_symm hz'

/-- The reflection as a smooth diffeomorphism of the half-plane. -/
def halfSpaceReflectionDiffeo : H ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ H where
  toFun := halfSpaceReflection
  invFun := halfSpaceReflection
  left_inv := halfSpaceReflection_involutive
  right_inv := halfSpaceReflection_involutive
  contMDiff_toFun := contMDiff_halfSpaceReflection
  contMDiff_invFun := contMDiff_halfSpaceReflection

/-- The point `(1, 0)` of the half-plane. -/
def halfSpaceUnit : H := ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp⟩

/-- The trimmed identity chart around `(1, 0)` with radius `1 / 2`. -/
def halfSpaceUnitChart : RelativelyCompactSurfaceChart H where
  chart := OpenPartialHomeomorph.refl H
  center := halfSpaceUnit
  radius := 1 / 2
  radius_pos := by norm_num
  closedBall_subset_target := by simp

/-- The one-chart family on the half-plane. -/
def halfSpaceUnitFamily : Unit → RelativelyCompactSurfaceChart H := fun _ => halfSpaceUnitChart

theorem halfSpaceUnitFamily_mem_atlas (i : Unit) :
    (halfSpaceUnitFamily i).chart ∈ atlas H H := by
  rw [chartedSpaceSelf_atlas]
  rfl

theorem halfSpaceUnitFamily_coordinates (i : Unit) :
    ⇑(halfSpaceUnitFamily i).coordinates = (𝓡∂ 2) := by
  ext1 x
  simp [halfSpaceUnitFamily, halfSpaceUnitChart, RelativelyCompactSurfaceChart.coordinates,
    OpenPartialHomeomorph.extend]

theorem halfSpaceUnitFamily_coordinates_symm (i : Unit) :
    ⇑(halfSpaceUnitFamily i).coordinates.symm = (𝓡∂ 2).symm := by
  ext1 x
  simp [halfSpaceUnitFamily, halfSpaceUnitChart, RelativelyCompactSurfaceChart.coordinates,
    OpenPartialHomeomorph.extend]

theorem isOpen_halfSpace_pos : IsOpen {y : E | 0 < y 0} :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)

theorem model_symm_eventuallyEq {q : E} (hq : 0 < q 0) :
    (fun y => (𝓡∂ 2) ((𝓡∂ 2).symm y)) =ᶠ[nhds q] id := by
  filter_upwards [isOpen_halfSpace_pos.mem_nhds hq] with y hy
  exact (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt hy)

theorem model_reflection_eventuallyEq {q : E} (hq : 0 < q 0) :
    (fun y => (𝓡∂ 2) (halfSpaceReflection ((𝓡∂ 2).symm y))) =ᶠ[nhds q] planeReflection := by
  filter_upwards [isOpen_halfSpace_pos.mem_nhds hq] with y hy
  exact model_halfSpaceReflection_symm
    (by rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt hy)

theorem euclideanJacobian_planeReflection_det :
    (euclideanJacobian planeReflection).det = -1 := by
  rw [Matrix.det_fin_two]
  simp [euclideanJacobian, LinearMap.toMatrix_apply, planeReflection]
  norm_num

theorem halfSpaceUnitFamily_coordinateChange (i j : Unit) :
    ⇑((halfSpaceUnitFamily i).coordinateChange (halfSpaceUnitFamily j)) =
      fun y => (𝓡∂ 2) ((𝓡∂ 2).symm y) := by
  ext1 y
  simp [halfSpaceUnitFamily, halfSpaceUnitChart, RelativelyCompactSurfaceChart.coordinateChange,
    ModelWithCorners.extendCoordChange, OpenPartialHomeomorph.extend]

/-- The constant identity density in the one-chart family. -/
def halfSpaceUnitDensity : SurfaceConductivityDensity halfSpaceUnitFamily where
  coeff _ _ := 1
  continuousOn _ := continuousOn_const
  posDef _ _ _ := Matrix.PosDef.one
  change_coordinates i j q hq := by
    have hq' : 0 < q 0 :=
      ((halfSpaceUnitFamily i).overlapInterior_subset_domain (halfSpaceUnitFamily j)
        (halfSpaceUnitFamily_mem_atlas i) hq).2
    have hd : fderiv ℝ ((halfSpaceUnitFamily i).coordinateChange (halfSpaceUnitFamily j)) q =
        ContinuousLinearMap.id ℝ E := by
      rw [halfSpaceUnitFamily_coordinateChange, (model_symm_eventuallyEq hq').fderiv_eq]
      exact fderiv_id
    simp only
    rw [hd, euclideanJacobian_id]
    simp

theorem halfSpaceUnitDensity_isSmooth : halfSpaceUnitDensity.IsSmooth halfSpaceUnitFamily :=
  fun _ _ _ => contDiffOn_const

theorem halfSpaceUnit_mem_source (i : Unit) : halfSpaceUnit ∈ (halfSpaceUnitFamily i).source :=
  ⟨halfSpaceUnit, by simp [halfSpaceUnitFamily, halfSpaceUnitChart], rfl⟩

theorem halfSpaceReflection_halfSpaceUnit : halfSpaceReflection halfSpaceUnit = halfSpaceUnit := by
  apply Subtype.ext
  ext k
  fin_cases k
  · simp [halfSpaceReflection, halfSpaceUnit, planeReflection_apply_zero]
  · simp [halfSpaceReflection, halfSpaceUnit, planeReflection_apply_one]

theorem halfSpaceUnit_mem_interior : halfSpaceUnit ∈ (𝓡∂ 2).interior H := by
  change (𝓡∂ 2).IsInteriorPoint halfSpaceUnit
  rw [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply,
    interior_range_modelWithCornersEuclideanHalfSpace]
  simp [halfSpaceUnit]

theorem surfaceMapJacobian_halfSpaceReflection_det (i j : Unit) :
    (surfaceMapJacobian halfSpaceUnitFamily halfSpaceReflectionDiffeo i j halfSpaceUnit).det = -1 := by
  have hq : 0 < ((halfSpaceUnitFamily i).coordinates halfSpaceUnit) 0 := by
    rw [halfSpaceUnitFamily_coordinates]
    simp [halfSpaceUnit]
  have hd : fderiv ℝ ((halfSpaceUnitFamily j).coordinates ∘ halfSpaceReflectionDiffeo ∘
      (halfSpaceUnitFamily i).coordinates.symm) ((halfSpaceUnitFamily i).coordinates halfSpaceUnit) =
      planeReflection := by
    have hf : ((halfSpaceUnitFamily j).coordinates ∘ halfSpaceReflectionDiffeo ∘
        (halfSpaceUnitFamily i).coordinates.symm) =
        fun y => (𝓡∂ 2) (halfSpaceReflection ((𝓡∂ 2).symm y)) := by
      rw [halfSpaceUnitFamily_coordinates, halfSpaceUnitFamily_coordinates_symm]
      rfl
    rw [hf, (model_reflection_eventuallyEq hq).fderiv_eq]
    exact planeReflection.fderiv
  rw [surfaceMapJacobian, hd, euclideanJacobian_planeReflection_det]

/-- **The premise fails as stated.** On the half-plane with the single trimmed chart
around `(1, 0)`, the constant identity density is smooth, but the reflection
`(x₀, x₁) ↦ (x₀, -x₁)` fixes `(1, 0)` with chart Jacobian of determinant `-1`, so no
density `C'` satisfies `PullbackEq` against it. -/
theorem not_pulledBackDensityPremise_halfSpace :
    ¬ PulledBackDensityPremise halfSpaceUnitFamily := by
  intro h
  obtain ⟨C', -, hpull⟩ := h halfSpaceReflectionDiffeo halfSpaceUnitDensity
    halfSpaceUnitDensity_isSmooth
  have hfix : halfSpaceReflectionDiffeo halfSpaceUnit ∈ (halfSpaceUnitFamily ()).source := by
    change halfSpaceReflection halfSpaceUnit ∈ _
    rw [halfSpaceReflection_halfSpaceUnit]
    exact halfSpaceUnit_mem_source ()
  have hpos := (hpull () () halfSpaceUnit (halfSpaceUnit_mem_source ()) hfix
    halfSpaceUnit_mem_interior).1
  rw [surfaceMapJacobian_halfSpaceReflection_det] at hpos
  norm_num at hpos

end Counterexample

section Oriented

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- `Φ` preserves orientation in the chart readings of `c`: the positivity half of
`PullbackEq` and `ConformalPullbackEq`. -/
def SurfaceOrientationPreserving (c : ι → RelativelyCompactSurfaceChart M) (Φ : M → M) : Prop :=
  ∀ i j (x : M), x ∈ (c i).source → Φ x ∈ (c j).source → x ∈ (𝓡∂ 2).interior M →
    0 < (surfaceMapJacobian c Φ i j x).det

/-- **Corrected bridge premise (geometric).** On a smooth oriented atlas whose inner
sources cover `M`, a smooth density pulls back along an orientation-preserving smooth
diffeomorphism to a smooth density. -/
def OrientedPulledBackDensityPremise (c : ι → RelativelyCompactSurfaceChart M) : Prop :=
  (∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) →
  (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det) →
  (⋃ i, (c i).innerSource) = univ →
  ∀ (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M), SurfaceOrientationPreserving c Φ →
  ∀ C : SurfaceConductivityDensity c, C.IsSmooth c →
    ∃ C' : SurfaceConductivityDensity c, C'.IsSmooth c ∧
      SurfaceConductivityDensity.PullbackEq c Φ C' C

variable {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The conformal pullback identity contains the orientation hypothesis. -/
theorem SurfaceConductivityDensity.ConformalPullbackEq.orientationPreserving {Φ : M → M}
    {C₁ C₂ : SurfaceConductivityDensity c}
    (h : SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂) :
    SurfaceOrientationPreserving c Φ :=
  fun i j x hx hΦx hint => (h i j x hx hΦx hint).1

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The corrected premise is weaker than the original one. -/
theorem orientedPulledBackDensityPremise_of_pulledBackDensityPremise
    (h : PulledBackDensityPremise c) : OrientedPulledBackDensityPremise c :=
  fun _ _ _ Φ _ C hC => h Φ C hC

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **Composition with the corrected premise.** Conformal recovery supplies the
orientation hypothesis, so the oriented bridge premise suffices. -/
theorem henkinSantacesariaCorePremise_of_split_oriented [CompactSpace M] [ConnectedSpace M]
    (ha : ConformalRecoveryPremise hc horient) (hb : FixedConformalFactorPremise hc horient)
    (hpb : OrientedPulledBackDensityPremise c)
    (hinv : BoundaryCurrentsPullbackInvariance hc horient) :
    HenkinSantacesariaCorePremise hc horient := by
  intro hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨Φ, hfix, hconf⟩ := ha hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨C₂', h₂', hpull'⟩ := hpb hc horient hinner Φ hconf.orientationPreserving C₂ h₂
  have hcur' := hinv hinner Φ hfix C₁ C₂ C₂' h₁ h₂ h₂' hpull' hcur
  exact ⟨Φ, hfix,
    pullbackEq_of_conformal_of_currents hc horient hb hinner hbd h₁ h₂' hconf hpull' hcur'⟩

/-- **Composition with the corrected premise, `C¹` form.** -/
theorem c1CorePremise_of_split_oriented [CompactSpace M] [ConnectedSpace M]
    (ha : ConformalRecoveryPremise hc horient) (hb : FixedConformalFactorPremise hc horient)
    (hpb : OrientedPulledBackDensityPremise c)
    (hinv : BoundaryCurrentsPullbackInvariance hc horient) :
    HenkinSantacesariaC1CorePremise hc horient := by
  intro hinner hbd C₁ C₂ h₁ h₂ hcur
  obtain ⟨Φ, hfix, hpull⟩ := henkinSantacesariaCorePremise_of_split_oriented hc horient ha hb
    hpb hinv hinner hbd C₁ C₂ h₁ h₂ hcur
  exact ⟨smoothDiffeomorphToC1 Φ, hfix, hpull⟩

end Oriented

section Construction

/-- The pullback of a density reading `A` along a chart Jacobian `J`:
`(det J) • J⁻¹ A J⁻ᵀ`, the inverse of `A ↦ (det J)⁻¹ • J A Jᵀ`. -/
def densityPull (J A : Mat₂) : Mat₂ := J.det • (J⁻¹ * A * J⁻¹ᵀ)

/-- Pushing the pullback forward recovers the reading. -/
theorem densityPull_push {J : Mat₂} (hJ : J.det ≠ 0) (A : Mat₂) :
    J.det⁻¹ • (J * densityPull J A * Jᵀ) = A := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  have huT : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  rw [densityPull, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ hJ, one_smul,
    Matrix.transpose_nonsing_inv]
  simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv J hu, Matrix.one_mul]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Jᵀ huT, Matrix.mul_one]

/-- The pullback is the unique solution of the density law. -/
theorem eq_densityPull_of_push {J A B : Mat₂} (hJ : J.det ≠ 0)
    (h : A = J.det⁻¹ • (J * B * Jᵀ)) : B = densityPull J A := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  have h' := density_change_symm (Matrix.nonsing_inv_mul J hu) h
  rw [h', densityPull, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_inv]

/-- The pullback of a positive definite reading along a positive Jacobian is
positive definite. -/
theorem densityPull_posDef {J A : Mat₂} (hJ : 0 < J.det) (hA : A.PosDef) :
    (densityPull J A).PosDef := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ.ne'
  have hK : IsUnit J⁻¹ := Matrix.isUnit_nonsing_inv_iff.2 ((Matrix.isUnit_iff_isUnit_det J).2 hu)
  have hP : (J⁻¹ * A * J⁻¹ᵀ).PosDef := by
    have := hA.conjTranspose_mul_mul_same (B := J⁻¹ᵀ) ?_
    · simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
    · rw [Matrix.mulVec_injective_iff_isUnit]
      exact (Matrix.isUnit_transpose J⁻¹).2 hK
  exact hP.smul hJ

/-- Pulling back along `T * J` a reading pushed by `T` is pulling back along `J`. -/
theorem densityPull_mul {T J A : Mat₂} (hT : T.det ≠ 0) (hJ : J.det ≠ 0) :
    densityPull (T * J) (T.det⁻¹ • (T * A * Tᵀ)) = densityPull J A := by
  symm
  apply eq_densityPull_of_push (by rw [Matrix.det_mul]; exact mul_ne_zero hT hJ)
  conv_lhs => rw [← densityPull_push hJ A]
  rw [Matrix.det_mul, mul_inv, Matrix.transpose_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- **Chain rule for chart readings.** At an interior point, the reading of `Φ` into
chart `k` is the reading into chart `j` followed by the transition from `j` to `k`. -/
theorem surfaceMapJacobian_chain (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {Φ : M → M} (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ) {i j k : ι} {x : M}
    (hx : x ∈ (c i).source) (hj : Φ x ∈ (c j).source) (hk : Φ x ∈ (c k).source)
    (hint : x ∈ (𝓡∂ 2).interior M) (hΦint : Φ x ∈ (𝓡∂ 2).interior M) :
    surfaceMapJacobian c Φ i k x =
      euclideanJacobian (fderiv ℝ ((c j).coordinateChange (c k)) ((c j).coordinates (Φ x))) *
        surfaceMapJacobian c Φ i j x := by
  have hxc : x ∈ (c i).chart.source := (c i).source_subset hx
  have hjc : Φ x ∈ (c j).chart.source := (c j).source_subset hj
  let F := (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm
  let z := (c i).coordinates x
  have hFz : F z = (c j).coordinates (Φ x) := by
    simp only [F, z, Function.comp_apply]
    rw [(c i).chart.extend_left_inv hxc]
  have hFd : DifferentiableAt ℝ F z :=
    chartReading_differentiableAt hΦ (hc i) (hc j) hxc hjc hint
  have hov : (c j).coordinates (Φ x) ∈ (c j).overlapInterior (c k) :=
    ⟨Φ x, ⟨⟨hj, hk⟩, hΦint⟩, rfl⟩
  have hpos := ((c j).overlapInterior_subset_domain (c k) (hc j) hov).2
  have hφ := coordinateChange_differentiableAt_of_interior (c j) (c k)
    (IsManifold.subset_maximalAtlas (hc j)) (IsManifold.subset_maximalAtlas (hc k))
    ((c j).overlapInterior_subset_changeSource (c k) hov)
    (by rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact hpos)
  have hφd : DifferentiableAt ℝ ((c j).coordinateChange (c k)) (F z) := by
    rw [hFz]; exact hφ.2.1
  have hev : (c k).coordinates ∘ Φ ∘ (c i).coordinates.symm =ᶠ[nhds z]
      (c j).coordinateChange (c k) ∘ F := by
    have hcont : ContinuousAt (Φ ∘ (c i).coordinates.symm) z :=
      (hΦ.continuous.continuousAt).comp ((c i).chart.continuousAt_extend_symm hxc)
    have hval : (Φ ∘ (c i).coordinates.symm) z = Φ x := by
      simp only [z, Function.comp_apply]
      rw [(c i).chart.extend_left_inv hxc]
    have hnhds : (c j).chart.source ∈ nhds ((Φ ∘ (c i).coordinates.symm) z) := by
      rw [hval]; exact (c j).chart.open_source.mem_nhds hjc
    filter_upwards [hcont.preimage_mem_nhds hnhds] with w hw
    simp only [F, Function.comp_apply]
    change _ = (c k).coordinates ((c j).coordinates.symm ((c j).coordinates _))
    rw [(c j).chart.extend_left_inv (I := 𝓡∂ 2) (show Φ ((c i).coordinates.symm w) ∈ _ from hw)]
  unfold surfaceMapJacobian
  rw [hev.fderiv_eq, fderiv_comp z hφd hFd, euclideanJacobian_comp, hFz]

set_option backward.isDefEq.respectTransparency false in
omit [T2Space M] in
/-- **Source chain rule for chart readings.** At an interior point, the reading of `Φ`
from chart `i` is the transition from `i` to `i'` followed by the reading from `i'`. -/
theorem surfaceMapJacobian_chain_source (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    {Φ : M → M} (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ) {i i' j : ι} {x : M}
    (hx : x ∈ (c i).source) (hx' : x ∈ (c i').source) (hj : Φ x ∈ (c j).source)
    (hint : x ∈ (𝓡∂ 2).interior M) :
    surfaceMapJacobian c Φ i j x = surfaceMapJacobian c Φ i' j x *
      euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c i')) ((c i).coordinates x)) := by
  have hxc : x ∈ (c i).chart.source := (c i).source_subset hx
  have hxc' : x ∈ (c i').chart.source := (c i').source_subset hx'
  have hjc : Φ x ∈ (c j).chart.source := (c j).source_subset hj
  let G := (c j).coordinates ∘ Φ ∘ (c i').coordinates.symm
  let z := (c i).coordinates x
  have hcz : (c i).coordinateChange (c i') z = (c i').coordinates x := by
    change (c i').coordinates ((c i).coordinates.symm ((c i).coordinates x)) = _
    rw [(c i).chart.extend_left_inv hxc]
  have hGd : DifferentiableAt ℝ G ((c i).coordinateChange (c i') z) := by
    rw [hcz]; exact chartReading_differentiableAt hΦ (hc i') (hc j) hxc' hjc hint
  have hov : z ∈ (c i).overlapInterior (c i') := ⟨x, ⟨⟨hx, hx'⟩, hint⟩, rfl⟩
  have hpos := ((c i).overlapInterior_subset_domain (c i') (hc i) hov).2
  have hφ := coordinateChange_differentiableAt_of_interior (c i) (c i')
    (IsManifold.subset_maximalAtlas (hc i)) (IsManifold.subset_maximalAtlas (hc i'))
    ((c i).overlapInterior_subset_changeSource (c i') hov)
    (by rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact hpos)
  have hev : (c j).coordinates ∘ Φ ∘ (c i).coordinates.symm =ᶠ[nhds z]
      G ∘ (c i).coordinateChange (c i') := by
    have hcont : ContinuousAt (c i).coordinates.symm z := (c i).chart.continuousAt_extend_symm hxc
    have hnhds : (c i').chart.source ∈ nhds ((c i).coordinates.symm z) := by
      have : (c i).coordinates.symm z = x := (c i).chart.extend_left_inv hxc
      rw [this]; exact (c i').chart.open_source.mem_nhds hxc'
    filter_upwards [hcont.preimage_mem_nhds hnhds] with w hw
    simp only [G, Function.comp_apply]
    change _ = (c j).coordinates (Φ ((c i').coordinates.symm
      ((c i').coordinates ((c i).coordinates.symm w))))
    rw [(c i').chart.extend_left_inv (I := 𝓡∂ 2) (show (c i).coordinates.symm w ∈ _ from hw)]
  unfold surfaceMapJacobian
  rw [hev.fderiv_eq, fderiv_comp z hGd hφ.2.1, euclideanJacobian_comp, hcz]

omit [T2Space M] in
/-- **Chart independence.** At an interior point, the pullback of `C` read through
chart `j` agrees with the pullback read through chart `k`. -/
theorem densityPull_chart_independent (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (C : SurfaceConductivityDensity c) {Φ : M → M} (hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ)
    (hor : SurfaceOrientationPreserving c Φ) {i j k : ι} {x : M}
    (hx : x ∈ (c i).source) (hj : Φ x ∈ (c j).source) (hk : Φ x ∈ (c k).source)
    (hint : x ∈ (𝓡∂ 2).interior M) (hΦint : Φ x ∈ (𝓡∂ 2).interior M) :
    densityPull (surfaceMapJacobian c Φ i k x) (C.coeff k ((c k).coordinates (Φ x))) =
      densityPull (surfaceMapJacobian c Φ i j x) (C.coeff j ((c j).coordinates (Φ x))) := by
  have hov : (c j).coordinates (Φ x) ∈ (c j).overlapInterior (c k) :=
    ⟨Φ x, ⟨⟨hj, hk⟩, hΦint⟩, rfl⟩
  have hch := C.change_coordinates j k _ hov
  have hjc : Φ x ∈ (c j).chart.source := (c j).source_subset hj
  have hcc : (c j).coordinateChange (c k) ((c j).coordinates (Φ x)) = (c k).coordinates (Φ x) := by
    change (c k).coordinates ((c j).coordinates.symm ((c j).coordinates (Φ x))) = _
    rw [(c j).chart.extend_left_inv hjc]
  rw [hcc] at hch
  rw [hch, surfaceMapJacobian_chain hc hΦ hx hj hk hint hΦint]
  have hJk := hor i k x hx hk hint
  have hJj := hor i j x hx hj hint
  rw [surfaceMapJacobian_chain hc hΦ hx hj hk hint hΦint, Matrix.det_mul] at hJk
  have hT : (euclideanJacobian (fderiv ℝ ((c j).coordinateChange (c k))
      ((c j).coordinates (Φ x)))).det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hJk
    exact lt_irrefl _ hJk
  exact densityPull_mul hT hJj.ne'

/-- Pulling back along a product is pulling back twice. -/
theorem densityPull_mul_right (J T A : Mat₂) :
    densityPull (J * T) A = densityPull T (densityPull J A) := by
  simp only [densityPull, Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.det_mul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  rw [mul_comm]

/-- The chart Jacobian of `Φ`, read within the closed half-plane. At interior points
it is `surfaceMapJacobian`; at boundary points it is the one-sided derivative. -/
def surfaceMapJacobianWithin (c : ι → RelativelyCompactSurfaceChart M) (Φ : M → M)
    (i j : ι) (x : M) : Mat₂ :=
  euclideanJacobian (fderivWithin ℝ ((c j).coordinates ∘ Φ ∘ (c i).coordinates.symm)
    (range (𝓡∂ 2)) ((c i).coordinates x))

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem surfaceMapJacobianWithin_eq [IsManifold (𝓡∂ 2) ∞ M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) (Φ : M → M) {i j : ι} {x : M}
    (hx : x ∈ (c i).chart.source) (hint : x ∈ (𝓡∂ 2).interior M) :
    surfaceMapJacobianWithin c Φ i j x = surfaceMapJacobian c Φ i j x := by
  have hn : range (𝓡∂ 2) ∈ nhds ((c i).coordinates x) := by
    apply mem_interior_iff_mem_nhds.1
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact (surfaceInteriorPoint_iff_pos (hc i) hx).1 hint
  rw [surfaceMapJacobianWithin, surfaceMapJacobian, fderivWithin_of_mem_nhds hn]

/-- A chart whose inner source contains `y`. -/
def pulledChart (hcover : (⋃ i, (c i).innerSource) = univ) (y : M) : ι :=
  Classical.choose (mem_iUnion.1 (show y ∈ ⋃ i, (c i).innerSource from hcover ▸ mem_univ y))

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem pulledChart_mem (hcover : (⋃ i, (c i).innerSource) = univ) (y : M) :
    y ∈ (c (pulledChart hcover y)).source :=
  (c _).innerSource_subset_source
    (Classical.choose_spec (mem_iUnion.1 (show y ∈ ⋃ i, (c i).innerSource from hcover ▸ mem_univ y)))

/-- **The pulled-back coefficients.** At `q = coords_i x`, read `C` in a chart `j`
containing `Φ x` and pull it back along the one-sided chart Jacobian of `Φ`. -/
def pulledCoeff (hcover : (⋃ i, (c i).innerSource) = univ) (Φ : M → M)
    (C : SurfaceConductivityDensity c) (i : ι) (q : ChartPlane) : Mat₂ :=
  densityPull (surfaceMapJacobianWithin c Φ i (pulledChart hcover (Φ ((c i).coordinates.symm q)))
      ((c i).coordinates.symm q))
    (C.coeff (pulledChart hcover (Φ ((c i).coordinates.symm q)))
      ((c (pulledChart hcover (Φ ((c i).coordinates.symm q)))).coordinates
        (Φ ((c i).coordinates.symm q))))

omit [T2Space M] in
/-- At interior points the pulled-back coefficients may be read through any chart
containing `Φ x`. -/
theorem pulledCoeff_interior (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hor : SurfaceOrientationPreserving c Φ) (C : SurfaceConductivityDensity c)
    {i k : ι} {x : M} (hx : x ∈ (c i).source) (hk : Φ x ∈ (c k).source)
    (hint : x ∈ (𝓡∂ 2).interior M) :
    pulledCoeff hcover Φ C i ((c i).coordinates x) =
      densityPull (surfaceMapJacobian c Φ i k x) (C.coeff k ((c k).coordinates (Φ x))) := by
  have hxc : x ∈ (c i).chart.source := (c i).source_subset hx
  have hΦint : Φ x ∈ (𝓡∂ 2).interior M := by
    have hI : Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M = (𝓡∂ 2).interior M :=
      Φ.preimage_interior (by decide : (∞ : ℕ∞ω) ≠ 0)
    change x ∈ Φ.toHomeomorph ⁻¹' (𝓡∂ 2).interior M
    rw [hI]; exact hint
  have hsx : (c i).coordinates.symm ((c i).coordinates x) = x := (c i).chart.extend_left_inv hxc
  unfold pulledCoeff
  rw [hsx, surfaceMapJacobianWithin_eq hc _ hxc hint]
  exact densityPull_chart_independent hc C (Φ.contMDiff.of_le (by exact_mod_cast le_top)) hor
    hx hk (pulledChart_mem hcover (Φ x)) hint hΦint

omit [T2Space M] in
/-- At interior points the pulled-back coefficients are positive definite. -/
theorem pulledCoeff_posDef_interior (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M)
    (hor : SurfaceOrientationPreserving c Φ) (C : SurfaceConductivityDensity c)
    {i : ι} {x : M} (hx : x ∈ (c i).source) (hint : x ∈ (𝓡∂ 2).interior M) :
    (pulledCoeff hcover Φ C i ((c i).coordinates x)).PosDef := by
  have hk := pulledChart_mem hcover (Φ x)
  rw [pulledCoeff_interior hc hcover Φ hor C hx hk hint]
  exact densityPull_posDef (hor i _ x hx hk hint)
    (C.posDef _ _ (mem_image_of_mem _ (subset_closure hk)))

/-- **Remaining analytic premise.** The pulled-back coefficients are positive
definite and smooth up to the closed chart cores. At interior points they are
given by `pulledCoeff_interior`; the content is the behaviour at boundary points and on
the closed cores, where `pulledCoeff` uses the one-sided Jacobian. -/
def PulledCoeffRegular (c : ι → RelativelyCompactSurfaceChart M) : Prop :=
  (∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) →
  (∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det) →
  ∀ (hcover : (⋃ i, (c i).innerSource) = univ) (Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M),
    SurfaceOrientationPreserving c Φ →
  ∀ C : SurfaceConductivityDensity c, C.IsSmooth c → ∀ i,
    (∀ q ∈ (c i).coordinateClosure, (pulledCoeff hcover Φ C i q).PosDef) ∧
    ∀ k l, ContDiffOn ℝ ∞ (fun q => pulledCoeff hcover Φ C i q k l) (c i).coordinateClosure

omit [T2Space M] in
/-- **Reduction of the corrected premise to regularity.** The chart compatibility law
and the pullback identity hold for `pulledCoeff` at interior points, so only the
regularity of the coefficients on the closed cores remains. -/
theorem orientedPulledBackDensityPremise_of_regular (hreg : PulledCoeffRegular c) :
    OrientedPulledBackDensityPremise c := by
  intro hc horient hcover Φ hor C hC
  have R := hreg hc horient hcover Φ hor C hC
  have hΦ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) 1 Φ := Φ.contMDiff.of_le (by exact_mod_cast le_top)
  refine ⟨{ coeff := pulledCoeff hcover Φ C
            continuousOn := fun i => continuousOn_pi.2 fun k =>
              continuousOn_pi.2 fun l => ((R i).2 k l).continuousOn
            posDef := fun i q hq => (R i).1 q hq
            change_coordinates := ?_ }, fun i => (R i).2, ?_⟩
  · intro i i' q hq
    obtain ⟨x, ⟨⟨hx, hx'⟩, hint⟩, rfl⟩ := hq
    intro J
    have hk := pulledChart_mem hcover (Φ x)
    have hxc : x ∈ (c i).chart.source := (c i).source_subset hx
    have hcc : (c i).coordinateChange (c i') ((c i).coordinates x) = (c i').coordinates x := by
      change (c i').coordinates ((c i).coordinates.symm ((c i).coordinates x)) = _
      rw [(c i).chart.extend_left_inv hxc]
    have hJk := hor i _ x hx hk hint
    rw [surfaceMapJacobian_chain_source hc hΦ hx hx' hk hint, Matrix.det_mul] at hJk
    have hT : J.det ≠ 0 := by
      intro h0
      change (euclideanJacobian (fderiv ℝ ((c i).coordinateChange (c i'))
        ((c i).coordinates x))).det = 0 at h0
      rw [h0, mul_zero] at hJk
      exact lt_irrefl _ hJk
    change pulledCoeff hcover Φ C i' _ = J.det⁻¹ • (J * pulledCoeff hcover Φ C i _ * Jᵀ)
    rw [hcc, pulledCoeff_interior hc hcover Φ hor C hx' hk hint,
      pulledCoeff_interior hc hcover Φ hor C hx hk hint,
      surfaceMapJacobian_chain_source hc hΦ hx hx' hk hint, densityPull_mul_right]
    exact (densityPull_push hT _).symm
  · intro i j x hx hj hint
    have hJ := hor i j x hx hj hint
    refine ⟨hJ, ?_⟩
    change _ = _ • (_ * pulledCoeff hcover Φ C i _ * _)
    rw [pulledCoeff_interior hc hcover Φ hor C hx hj hint, densityPull_push hJ.ne']

end Construction

end PLaplaceGenus

#print axioms PLaplaceGenus.not_pulledBackDensityPremise_halfSpace
#print axioms PLaplaceGenus.henkinSantacesariaCorePremise_of_split_oriented
#print axioms PLaplaceGenus.c1CorePremise_of_split_oriented
#print axioms PLaplaceGenus.orientedPulledBackDensityPremise_of_regular
