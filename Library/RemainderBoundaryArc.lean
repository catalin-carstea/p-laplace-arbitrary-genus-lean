import RemainderBoundaryFace
import RemainderSmallJacobian

/-!
# Lemma 12, boundary part: face arcs

* `chordArcOn_of_hasStrictDerivAt` : an injective curve `ℝ → ℂ` with nonvanishing continuous
  strict derivative on `[lo, hi]` is chord-arc and Lipschitz there.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology TopologicalSpace
open scoped Manifold Topology ENNReal NNReal ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

/-- **Chord-arc on compact intervals**: an injective curve with nonvanishing continuous strict
derivative on `[lo, hi]` is chord-arc and Lipschitz there. -/
theorem chordArcOn_of_hasStrictDerivAt {γ γ' : ℝ → ℂ} {lo hi : ℝ}
    (hinj : InjOn γ (Icc lo hi)) (hd : ∀ y ∈ Icc lo hi, HasStrictDerivAt γ (γ' y) y)
    (hd0 : ∀ y ∈ Icc lo hi, γ' y ≠ 0) (hdc : ContinuousOn γ' (Icc lo hi)) :
    ∃ κ Λ : ℝ, ChordArcOn γ (Icc lo hi) κ Λ := by
  set K := Icc lo hi
  have hK : IsCompact K := isCompact_Icc
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · exact ⟨1, 0, ⟨one_pos, fun s hs => by rw [hKe] at hs; exact absurd hs (notMem_empty s),
      fun s hs => by rw [hKe] at hs; exact absurd hs (notMem_empty s)⟩⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hKne hdc.norm
  obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hKne hdc.norm
  set m₀ := ‖γ' z₀‖ with hm₀
  set M₀ := ‖γ' z₁‖ with hM₀
  have hm₀0 : 0 < m₀ := norm_pos_iff.2 (hd0 z₀ hz₀)
  have hloc : ∀ z : K, ∃ r > 0, ∀ a ∈ ball (z : ℝ) r, ∀ b ∈ ball (z : ℝ) r,
      m₀ / 2 * ‖a - b‖ ≤ ‖γ a - γ b‖ ∧ ‖γ a - γ b‖ ≤ 3 * M₀ / 2 * ‖a - b‖ := by
    rintro ⟨z, hz⟩
    obtain ⟨s, hs, happrox⟩ := (hd z hz).hasStrictFDerivAt.approximates_deriv_on_nhds
      (c := ‖γ' z‖₊ / 2) (Or.inr (div_pos (nnNorm_pos.2 (hd0 z hz)) two_pos))
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 hs
    refine ⟨r, hr, fun a ha b hb => ?_⟩
    have h := happrox a (hrs ha) b (hrs hb)
    simp only [ContinuousLinearMap.toSpanSingleton_apply,
      NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat] at h
    have h1 : ‖γ' z‖ ≤ M₀ := hmax hz
    have h2 : m₀ ≤ ‖γ' z‖ := hmin hz
    have hlin : ‖(a - b) • γ' z‖ = ‖γ' z‖ * ‖a - b‖ := by rw [norm_smul, mul_comm]
    have hab0 := norm_nonneg (a - b)
    constructor
    · have := norm_sub_norm_le ((a - b) • γ' z) (γ a - γ b)
      have h3 : ‖(a - b) • γ' z - (γ a - γ b)‖ = ‖γ a - γ b - (a - b) • γ' z‖ :=
        norm_sub_rev _ _
      rw [hlin, h3] at this
      nlinarith
    · have h4 : ‖γ a - γ b‖ ≤ ‖(a - b) • γ' z‖ + ‖γ a - γ b - (a - b) • γ' z‖ := by
        calc ‖γ a - γ b‖ = ‖(a - b) • γ' z + (γ a - γ b - (a - b) • γ' z)‖ := by
              congr 1; abel
          _ ≤ _ := norm_add_le _ _
      rw [hlin] at h4
      nlinarith
  choose r hr hrb using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun z : K => ball (z : ℝ) (r z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr _)⟩)
  have hγc : ContinuousOn γ K := fun z hz =>
    (hd z hz).hasDerivAt.continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨Bγ, hBγ⟩ := hK.exists_bound_of_continuousOn hγc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ hz₀)
  have hBγ0 : 0 ≤ Bγ := (norm_nonneg _).trans (hBγ z₀ hz₀)
  set S : Set (ℝ × ℝ) := (K ×ˢ K) ∩ {p | δ ≤ ‖p.1 - p.2‖} with hS
  have hSc : IsCompact S := (hK.prod hK).inter_right
    (isClosed_le continuous_const (continuous_fst.sub continuous_snd).norm)
  obtain ⟨m₁, hm₁, hfar⟩ : ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ p ∈ S, m₁ ≤ ‖γ p.1 - γ p.2‖ := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exact ⟨1, one_pos, fun p hp => by rw [hSe] at hp; exact absurd hp (notMem_empty p)⟩
    have hcont : ContinuousOn (fun p : ℝ × ℝ => ‖γ p.1 - γ p.2‖) S :=
      ((hγc.comp continuousOn_fst fun p (hp : p ∈ S) => hp.1.1).sub
        (hγc.comp continuousOn_snd fun p (hp : p ∈ S) => hp.1.2)).norm
    obtain ⟨p₀, hp₀, hpmin⟩ := hSc.exists_isMinOn hSne hcont
    refine ⟨‖γ p₀.1 - γ p₀.2‖, ?_, fun p hp => hpmin hp⟩
    refine norm_pos_iff.2 (sub_ne_zero.2 fun h => ?_)
    have := hinj hp₀.1.1 hp₀.1.2 h
    have h2 : δ ≤ ‖p₀.1 - p₀.2‖ := hp₀.2
    rw [this, sub_self, norm_zero] at h2
    linarith
  have key : ∀ a ∈ K, ∀ b ∈ K,
      min (m₀ / 2) (m₁ / (2 * B + 1)) * ‖a - b‖ ≤ ‖γ a - γ b‖ ∧
        ‖γ a - γ b‖ ≤ max (3 * M₀ / 2) (2 * Bγ / δ) * ‖a - b‖ := by
    intro a ha b hb
    have hab0 := norm_nonneg (a - b)
    by_cases hnear : ‖a - b‖ < δ
    · obtain ⟨z, hz⟩ := hleb a ha
      have hb' : b ∈ ball (z : ℝ) (r z) :=
        hz (by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact hnear)
      have ha' : a ∈ ball (z : ℝ) (r z) := hz (mem_ball_self hδ)
      obtain ⟨h1, h2⟩ := hrb z a ha' b hb'
      constructor
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hab0).trans h1
      · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hab0)
    · have hfar' : δ ≤ ‖a - b‖ := not_lt.1 hnear
      have h1 := hfar (a, b) ⟨⟨ha, hb⟩, hfar'⟩
      have hdiam : ‖a - b‖ ≤ 2 * B := by
        calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le _ _
          _ ≤ B + B := add_le_add (hB a ha) (hB b hb)
          _ = 2 * B := by ring
      constructor
      · calc min (m₀ / 2) (m₁ / (2 * B + 1)) * ‖a - b‖ ≤ m₁ / (2 * B + 1) * ‖a - b‖ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hab0
          _ ≤ m₁ / (2 * B + 1) * (2 * B + 1) := by gcongr; linarith
          _ = m₁ := by field_simp
          _ ≤ ‖γ a - γ b‖ := h1
      · calc ‖γ a - γ b‖ ≤ ‖γ a‖ + ‖γ b‖ := norm_sub_le _ _
          _ ≤ Bγ + Bγ := add_le_add (hBγ a ha) (hBγ b hb)
          _ = 2 * Bγ / δ * δ := by field_simp; ring
          _ ≤ 2 * Bγ / δ * ‖a - b‖ := by gcongr
          _ ≤ max (3 * M₀ / 2) (2 * Bγ / δ) * ‖a - b‖ :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) hab0
  refine ⟨min (m₀ / 2) (m₁ / (2 * B + 1)), max (3 * M₀ / 2) (2 * Bγ / δ),
    ⟨lt_min (by positivity) (by positivity), fun s hs t ht => ?_, fun s hs t ht => ?_⟩⟩
  · have := (key s hs t ht).1
    rwa [Real.norm_eq_abs] at this
  · have := (key s hs t ht).2
    rwa [Real.norm_eq_abs] at this

/-! ### The flat faces in coordinates -/

/-- The point `(0, y)` of the flat face, in chart coordinates. -/
def facePt (y : ℝ) : ChartPlane := chartProductCoordinates.symm (0, y)

theorem facePt_zero (y : ℝ) : facePt y 0 = 0 := chartProductCoordinates_symm_apply_zero 0 y

/-- The point `(0, y)`, as a point of the model half space. -/
def faceHalf (y : ℝ) : EuclideanHalfSpace 2 := ⟨facePt y, (facePt_zero y).symm.le⟩

theorem continuous_facePt : Continuous facePt :=
  chartProductCoordinates.symm.continuous.comp (continuous_const.prodMk continuous_id)

theorem continuous_faceHalf : Continuous faceHalf :=
  continuous_facePt.subtype_mk _

theorem facePt_eq_smul (y : ℝ) : facePt y = y • facePt 1 := by
  unfold facePt
  rw [← map_smul, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one]

theorem hasDerivAt_facePt (y : ℝ) : HasDerivAt facePt (facePt 1) y := by
  have e : facePt = fun y : ℝ => y • facePt 1 := funext facePt_eq_smul
  rw [e]
  simpa using (hasDerivAt_id y).smul_const (facePt 1)

theorem facePt_one_ne_zero : facePt 1 ≠ 0 := by
  intro h
  have := congrArg (fun q => chartProductCoordinates q) h
  simp [facePt] at this

theorem facePt_injective : Injective facePt := by
  intro y y' h
  have := congrArg (fun q => (chartProductCoordinates q).2) h
  simpa [facePt] using this

theorem facePt_mem_range (y : ℝ) : facePt y ∈ range (𝓡∂ 2) := ⟨faceHalf y, rfl⟩

section Face

variable {M ι : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  {c : ι → RelativelyCompactSurfaceChart M}

/-- The open set of face parameters inside the chart target. -/
def faceOpen (c : ι → RelativelyCompactSurfaceChart M) (m : ι) : Set ℝ :=
  faceHalf ⁻¹' (c m).chart.target

/-- The compact set of face parameters in the closed chart ball. -/
def faceClosed (c : ι → RelativelyCompactSurfaceChart M) (m : ι) : Set ℝ :=
  facePt ⁻¹' closedBall (c m).center.val (c m).radius

theorem isOpen_faceOpen (m : ι) : IsOpen (faceOpen c m) :=
  (c m).chart.open_target.preimage continuous_faceHalf

theorem faceClosed_subset_faceOpen (m : ι) : faceClosed c m ⊆ faceOpen c m := fun _ hy =>
  (c m).closedBall_subset_target hy

theorem faceSet_subset_faceClosed (m : ι) : faceSet c m ⊆ faceClosed c m := fun _ hy =>
  ball_subset_closedBall hy

theorem isCompact_faceClosed (m : ι) : IsCompact (faceClosed c m) := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_closedBall.preimage continuous_facePt) ?_
  obtain ⟨C, hC⟩ := (isBounded_closedBall (x := (c m).center.val) (r := (c m).radius)).exists_norm_le
  refine isBounded_iff_forall_norm_le.2 ⟨‖(chartProductCoordinates : ChartPlane →L[ℝ] ℝ × ℝ)‖ * C,
    fun y hy => ?_⟩
  calc ‖y‖ = ‖((0 : ℝ), y)‖ := by simp
    _ = ‖(chartProductCoordinates : ChartPlane →L[ℝ] ℝ × ℝ) (facePt y)‖ := by
        simp [facePt]
    _ ≤ ‖(chartProductCoordinates : ChartPlane →L[ℝ] ℝ × ℝ)‖ * ‖facePt y‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by gcongr; exact hC _ hy

theorem faceMap_eq (m : ι) (y : ℝ) : faceMap c m y = (c m).chart.symm (faceHalf y) := by
  change (c m).chart.symm ((𝓡∂ 2).symm ((𝓡∂ 2) (faceHalf y))) = _
  rw [(𝓡∂ 2).left_inv]

theorem faceMap_mem_source {m : ι} {y : ℝ} (hy : y ∈ faceOpen c m) :
    faceMap c m y ∈ (c m).chart.source := by
  rw [faceMap_eq]; exact (c m).chart.map_target hy

theorem coordinates_faceMap {m : ι} {y : ℝ} (hy : y ∈ faceOpen c m) :
    (c m).coordinates (faceMap c m y) = facePt y := by
  rw [faceMap_eq]
  change (𝓡∂ 2) ((c m).chart ((c m).chart.symm (faceHalf y))) = _
  rw [(c m).chart.right_inv hy]
  rfl

theorem continuousOn_faceMap_faceOpen (m : ι) : ContinuousOn (faceMap c m) (faceOpen c m) := by
  have : faceMap c m = (c m).chart.symm ∘ faceHalf := funext (faceMap_eq m)
  rw [this]
  exact (c m).chart.continuousOn_symm.comp continuous_faceHalf.continuousOn fun _ hy => hy

theorem injOn_faceMap (m : ι) : InjOn (faceMap c m) (faceOpen c m) := by
  intro y hy y' hy' h
  have := congrArg (c m).coordinates h
  rw [coordinates_faceMap hy, coordinates_faceMap hy'] at this
  exact facePt_injective this

end Face

/-! ### Face arcs in the isothermal charts of `Y` -/

namespace SurfacePushIn

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}
  {hA : OrientedSurfaceCover c} {ψ : M → M}
  {U : Opens M} {hU : range ψ ⊆ (U : Set M)} {Q : OpenConformalDensity c U}
  {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'} {X : Set (ConformalOpen hA Q)}

/-- **A face arc around every face parameter** whose push-in lies in a core set of `F`. -/
theorem exists_faceArc (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
    (hψX : ∀ x, toY hA hU x ∈ interior X) {m : ι} {j : ι'} {y₀ : ℝ}
    (hy₀ : y₀ ∈ faceOpen c m) (hcore : toY hA hU (faceMap c m y₀) ∈ F.coreSet j) :
    ∃ δ > 0, ∃ A : F.FaceArc X c (toY hA hU),
      A.face = m ∧ A.lo = y₀ - δ ∧ A.hi = y₀ + δ := by
  have hψc : Continuous (toY hA hU (Q := Q)) := hψ.continuous.subtype_mk _
  set W : Set ℝ := faceOpen c m ∩ (fun y => toY hA hU (faceMap c m y)) ⁻¹' F.coreSet j with hW
  have hWo : IsOpen W := (hψc.comp_continuousOn (continuousOn_faceMap_faceOpen m)).isOpen_inter_preimage
    (isOpen_faceOpen m) (F.isOpen_coreSet j)
  have hy₀W : y₀ ∈ W := ⟨hy₀, hcore⟩
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo y₀ hy₀W
  set δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hIW : Icc (y₀ - δ) (y₀ + δ) ⊆ W := by
    rw [← Real.closedBall_eq_Icc]
    exact (closedBall_subset_ball (half_lt_self hε)).trans hεW
  -- the isothermal chart
  obtain ⟨D, hne, hch⟩ := (ConformalOpen.mem_atlas_iff hA Q _).1 (F.chart_mem_atlas j)
  set Fψ : ChartPlane → ChartPlane := (c D.idx).coordinates ∘ ψ ∘ (c m).coordinates.symm
    with hFψ
  set γ : ℝ → ℂ := fun y => F.chart j (toY hA hU (faceMap c m y)) with hγdef
  have hγeq : ∀ y, γ y = cplxCoord.symm (isoReading D (Fψ (facePt y))) := by
    intro y
    simp only [hγdef, hch, ConformalOpen.isothermalChart_apply, isoReading, val_toY, hFψ,
      Function.comp_apply, LinearIsometryEquiv.symm_apply_apply]
    rfl
  -- pointwise facts on `W`
  have hpt : ∀ y ∈ W, faceMap c m y ∈ (c m).chart.source ∧
      ψ (faceMap c m y) ∈ (c D.idx).chart.source := by
    intro y hy
    refine ⟨faceMap_mem_source hy.1, ?_⟩
    have hsrc := F.coreSet_subset_source j hy.2
    rw [hch, ConformalOpen.isothermalChart_source] at hsrc
    exact (c D.idx).source_subset hsrc.1.1
  have hF : ∀ y ∈ W, ContDiffWithinAt ℝ ∞ Fψ (range (𝓡∂ 2)) (facePt y) := by
    intro y hy
    obtain ⟨hx, hψx⟩ := hpt y hy
    have h := ((contMDiffAt_iff_chartReading (hA.mem_atlas m) (hA.mem_atlas D.idx) hx
      hψx).1 (hψ _)).2
    rwa [coordinates_faceMap hy.1] at h
  set γ' : ℝ → ℂ := fun y => cplxCoord.symm (fderiv ℝ (isoReading D) (Fψ (facePt y))
    (fderivWithin ℝ Fψ (range (𝓡∂ 2)) (facePt y) (facePt 1))) with hγ'def
  have hderiv : ∀ y ∈ W, HasDerivAt γ (γ' y) y := by
    intro y hy
    have hFd : HasFDerivWithinAt Fψ (fderivWithin ℝ Fψ (range (𝓡∂ 2)) (facePt y))
        (range (𝓡∂ 2)) (facePt y) :=
      ((hF y hy).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h1 := hFd.comp_hasDerivWithinAt y (hasDerivAt_facePt y).hasDerivWithinAt
      (s := univ) fun y' _ => facePt_mem_range y'
    have h1' : HasDerivAt (Fψ ∘ facePt) _ y := hasDerivWithinAt_univ.1 h1
    have h2 := ((((contDiff_isoReading D).differentiable one_ne_zero)
      (Fψ (facePt y))).hasFDerivAt).comp_hasDerivAt y h1'
    have h3 := ((cplxCoord.symm.toContinuousLinearEquiv :
      ChartPlane →L[ℝ] ℂ).hasFDerivAt).comp_hasDerivAt y h2
    have e : γ = (cplxCoord.symm.toContinuousLinearEquiv : ChartPlane →L[ℝ] ℂ) ∘
        (isoReading D ∘ (Fψ ∘ facePt)) := funext fun y => hγeq y
    rw [e]
    exact h3
  have hcont : ∀ y ∈ W, ContinuousAt γ' y := by
    intro y hy
    have hFy := hF y hy
    have hB : ContinuousAt (fun y => fderivWithin ℝ Fψ (range (𝓡∂ 2)) (facePt y)) y := by
      have hcw : ContinuousWithinAt (fderivWithin ℝ Fψ (range (𝓡∂ 2))) (range (𝓡∂ 2))
          (facePt y) := (hFy.fderivWithin_right (m := 0) (𝓡∂ 2).uniqueDiffOn (by simp)
            (facePt_mem_range y)).continuousWithinAt
      exact (continuousWithinAt_univ _ _).1 (hcw.comp continuous_facePt.continuousWithinAt
        fun y' _ => facePt_mem_range y')
    have hFc : ContinuousAt (fun y => Fψ (facePt y)) y :=
      (continuousWithinAt_univ _ _).1 (hFy.continuousWithinAt.comp continuous_facePt.continuousWithinAt
        fun y' _ => facePt_mem_range y')
    have hA' : ContinuousAt (fun y => fderiv ℝ (isoReading D) (Fψ (facePt y))) y :=
      ((contDiff_isoReading D).continuous_fderiv one_ne_zero).continuousAt.comp hFc
    exact cplxCoord.symm.continuous.continuousAt.comp (hA'.clm_apply (hB.clm_apply continuousAt_const))
  have hstrict : ∀ y ∈ W, HasStrictDerivAt γ (γ' y) y := fun y hy =>
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt
      (Filter.mem_of_superset (hWo.mem_nhds hy) fun y' hy' => hderiv y' hy') (hcont y hy)
  have hne0 : ∀ y ∈ W, γ' y ≠ 0 := by
    intro y hy
    obtain ⟨hx, hψx⟩ := hpt y hy
    have hinv := isInvertible_fderivWithin_chartReading hψ (hA.mem_atlas m)
      (hA.mem_atlas D.idx) hx hψx (hbij _)
    rw [coordinates_faceMap hy.1] at hinv
    obtain ⟨e₁, he₁⟩ := hinv
    obtain ⟨e₂, he₂⟩ := isInvertible_fderiv_isoReading D (Fψ (facePt y))
    intro h0
    have h1 : fderiv ℝ (isoReading D) (Fψ (facePt y))
        (fderivWithin ℝ Fψ (range (𝓡∂ 2)) (facePt y) (facePt 1)) = 0 :=
      cplxCoord.symm.injective (h0.trans (map_zero _).symm)
    rw [← he₂, ← he₁] at h1
    simp only [ContinuousLinearEquiv.coe_coe] at h1
    exact facePt_one_ne_zero (e₁.injective (e₂.injective (h1.trans (map_zero e₂).symm) |>.trans
      (map_zero e₁).symm))
  have hinjW : InjOn γ W := by
    intro y hy y' hy' h
    have h1 := (F.chart j).injOn (F.coreSet_subset_source j hy.2)
      (F.coreSet_subset_source j hy'.2) h
    have h2 : ψ (faceMap c m y) = ψ (faceMap c m y') := congrArg Subtype.val h1
    exact injOn_faceMap m hy.1 hy'.1 (hinj h2)
  obtain ⟨κc, Λc, hca⟩ := chordArcOn_of_hasStrictDerivAt (hinjW.mono hIW)
    (fun y hy => hstrict y (hIW hy)) (fun y hy => hne0 y (hIW hy))
    (fun y hy => (hcont y (hIW hy)).continuousWithinAt)
  refine ⟨δ, hδ, ⟨m, j, y₀ - δ, y₀ + δ, γ, κc, Λc, by linarith, hca,
    fun y hy => F.coreSet_subset_source j (hIW hy).2, fun y _ => rfl, fun y hy => ?_⟩,
    rfl, rfl, rfl⟩
  obtain ⟨w, hw, hwy⟩ := (hIW hy).2
  have hwy' : (F.chart j).symm w = toY hA hU (faceMap c m y) := hwy
  have hwt : w ∈ (F.chart j).target := F.core_subset_target j (interior_subset hw)
  have hγw : γ y = w := by
    simp only [hγdef]
    rw [← hwy', (F.chart j).right_inv hwt]
  rw [hγw]
  refine ⟨interior_subset hw, ?_⟩
  change (F.chart j).symm w ∈ X
  rw [hwy']
  exact interior_subset (hψX _)

/-- **Finitely many face arcs cover the flat faces.** -/
theorem exists_faceArcs [Fintype ι] (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) (hF : F.covers X)
    (hψX : ∀ x, toY hA hU x ∈ interior X) :
    ∃ (S : Finset (ι × ℝ)) (A : S → F.FaceArc X c (toY hA hU)),
      ∀ m, faceSet c m ⊆ ⋃ l : {l : S // (A l).face = m}, Icc (A l).lo (A l).hi := by
  classical
  have hloc : ∀ m, ∀ y ∈ faceClosed c m, ∃ δ > 0, ∃ A : F.FaceArc X c (toY hA hU),
      A.face = m ∧ A.lo = y - δ ∧ A.hi = y + δ := by
    intro m y hy
    have hyo := faceClosed_subset_faceOpen m hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hF (interior_subset (hψX (faceMap c m y))))
    exact exists_faceArc hψ hinj hbij hψX hyo hj
  choose δ hδ A hAface hAlo hAhi using hloc
  choose t ht using fun m => (isCompact_faceClosed (c := c) m).elim_nhds_subcover'
    (fun y hy => ball y (δ m y hy)) (fun y hy => ball_mem_nhds y (hδ m y hy))
  set S : Finset (ι × ℝ) :=
    (Finset.univ : Finset ι).biUnion fun m => (t m).image fun y => (m, y.val) with hS
  have hmem : ∀ l ∈ S, l.2 ∈ faceClosed c l.1 := by
    intro l hl
    obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.1 hl
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hm
    exact y.2
  refine ⟨S, fun l => A l.1.1 l.1.2 (hmem l.1 l.2), fun m y hy => ?_⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (ht m (faceSet_subset_faceClosed m hy))
  have hl : (m, x.val) ∈ S :=
    Finset.mem_biUnion.2 ⟨m, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hxt, rfl⟩⟩
  refine mem_iUnion.2 ⟨⟨⟨(m, x.val), hl⟩, hAface _ _ _⟩, ?_⟩
  simp only
  rw [hAlo, hAhi, ← Real.closedBall_eq_Icc]
  exact ball_subset_closedBall hyx

open HolChartFamily HolChartFamily.ParametrixData DegeneratePhase in
/-- **`hν` for the CGO remainders on `M`** (Lemma 12, boundary part of `eq:small`).

Data as in `exists_surfaceCGO_slice`: the Lemma 6 fixed points `r_k = K_k (a + r_k)` on the slice
space, with per-chart planar data of `q a` (`Dg > 7/3`) and `T` with smooth weights; the remainder
`ρ_k = ρY_k ∘ toY` on `M`, smooth for `|k|` large, whose `Y`-function reads as `sliceExt (r k)` on
the core slices.

The only further input `hScurve` is the curve bound of `S` along chord-arc chart curves inside a
core slice; it is exactly `FiniteRankCorrection.exists_lintegral_Sop_curve_le` (file
`RemainderBoundaryCurve`), which cannot be imported here because `CauchyOperatorCurveS1` and
`DegeneratePhaseSurfaceBridge` both declare `HolChartFamily.lpNormOn_one_le`. -/
theorem tendsto_rpow_mul_integral_faceMeasure_cgo [Fintype ι] [Fintype ι'] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x)) (hF : F.covers X)
    (hψX : ∀ x, toY hA hU x ∈ interior X) (hX : IsCompact X)
    {Φ : ConformalOpen hA Q → ℂ} (hΦ : F.IsOscillatingPhase X Φ) {D D' : F.ParametrixData X}
    (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel) (hR : RT.SmoothWeights)
    (q a : F.SliceSpace X) {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {Dg : ℝ}
    (hD : 7 / 3 < Dg) (data : ∀ i, F.ChartPlanarData X Φ (sliceExt (q * a)) Dg i)
    (N : SurfaceConductivityDensity c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁) (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρp : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    {ρ : ℂ → M → ℂ} {ρY : ℂ → ConformalOpen hA Q → ℂ}
    (hρ : ∀ k x, ρ k x = ρY k (toY hA hU x))
    (hρY : ∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
      ρY k ((F.chart i).symm z) = sliceExt (r k) i z)
    (hρs : ∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (ρ k))
    (hScurve : ∀ (j : ι') (γ : ℝ → ℂ) (lo hi κ Λ : ℝ), lo ≤ hi →
      ChordArcOn γ (Icc lo hi) κ Λ → (∀ t ∈ Icc lo hi, γ t ∈ F.coreSlice X j) →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : F.SliceSpace X,
        ∫⁻ s in Icc lo hi, ‖sliceExt (RS.Sop hX w) j (γ s)‖ₑ ≤
          C * F.lpNormOn X (3 / 2) (sliceExt w)) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp))
      (cobounded ℂ) (𝓝 0) := by
  obtain ⟨S, A, hcov⟩ := exists_faceArcs hψ hinj hbij hF hψX
  exact tendsto_rpow_mul_integral_faceMeasure_of_arcs_planar hX hΦ RS RT hR q a hr hD data
    (fun i => hA.mem_atlas i) N hs₁ hs₂ hs₁pos ρp hρ hρY
    (hρs.mono fun k hk => hk.continuous.measurable) A hcov
    fun l => hScurve (A l).j (A l).γ (A l).lo (A l).hi (A l).κc (A l).Λc (A l).le
      (A l).chordArc (A l).core

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.chordArcOn_of_hasStrictDerivAt
#print axioms PLaplaceGenus.SurfacePushIn.exists_faceArcs
#print axioms PLaplaceGenus.SurfacePushIn.tendsto_rpow_mul_integral_faceMeasure_cgo
