import HolomorphicTraceLocalCGOInput
import SurfacePushInExtendSeeley
import RemainderSmallJacobian

/-!
# Lemma 9, surface 1: the `C¹` face reading of the push-in in a chart of `Y`

For the push-in `ψ`, a chart `j` of a holomorphic chart family `F` of `Y = ConformalOpen hA Q`
and a face parameter `x₀` of the chart `c k` with `ψ` of the face point in the source of chart
`j`, the reading `R y = chart j (ψ (coordinates⁻¹ y))` is smooth up to the face; it is the
restriction of a globally `C¹` map `Φ₁` near the face points around `x₀`
(`SurfacePushIn.exists_faceReading`):

* `R = map ∘ chartComplexIso ∘ Fψ` with `Fψ = coordinates_idx ∘ ψ ∘ coordinates_k⁻¹` smooth on a
  closed half ball (`contMDiffAt_iff_chartReading`), extended across the face by Seeley's
  extension (`exists_contDiffOn_smoothChartExtension`) and cut off by a smooth bump;
* at the face points `fderiv Φ₁ = fderivWithin R` (within the closed half plane) and its complex
  Jacobian is nondegenerate (`isInvertible_fderivWithin_chartReading`,
  `isInvertible_fderiv_isoReading`);
* `x ↦ Φ₁ (face x)` is injective (charts and `ψ` are injective).

Conformality of `fderivWithin R` at the face points for `normalizedDensity C₁` is proved separately
(`SurfacePushIn.faceReading_conformal`, `HolomorphicTraceLocalCGOConformal`); with it,
`FirstSurfacePushInPhase.toInput` and `FirstSurfacePushInSetting.toPhase` supply
`FirstSurfacePushInInput`.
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

/-- A smooth cutoff times a function smooth on an open set containing its support. -/
theorem contDiff_smul_of_tsupport_subset {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {χ : E → ℝ} (hχ : ContDiff ℝ n χ) {g : E → F} {V : Set E}
    (hV : IsOpen V) (hg : ContDiffOn ℝ n g V) (hsupp : tsupport χ ⊆ V) :
    ContDiff ℝ n (fun y => χ y • g y) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ V
  · exact hχ.contDiffAt.smul (hg.contDiffAt (hV.mem_nhds hy))
  · have h0 : χ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hsupp h)
    refine (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with z hz
    simp [hz]

/-- The complex Jacobian of `L` is the matrix of `cplxCoord ∘ L`. -/
theorem det_chartComplexJacobian_eq (L : E →L[ℝ] ℂ) :
    (chartComplexJacobian L).det =
      LinearMap.det ((cplxCoord.toContinuousLinearEquiv.toContinuousLinearMap.comp L) :
        E →ₗ[ℝ] E) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  congr 1
  ext i l
  rw [LinearMap.toMatrix_apply]
  fin_cases i <;> fin_cases l <;>
    simp [chartComplexJacobian, cplxCoord, Complex.orthonormalBasisOneI_repr_apply]

/-- An invertible derivative has nondegenerate complex Jacobian. -/
theorem det_chartComplexJacobian_ne_zero {L : E →L[ℝ] ℂ}
    (hL : (cplxCoord.toContinuousLinearEquiv.toContinuousLinearMap.comp L).IsInvertible) :
    (chartComplexJacobian L).det ≠ 0 := by
  rw [det_chartComplexJacobian_eq]
  exact det_ne_zero_of_isInvertible hL

namespace SurfacePushIn

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M}

variable (hA : OrientedSurfaceCover c) {ψ : M → M}
  (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
  (hbij : ∀ x, Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x))
  {U : Opens M} (hU : range ψ ⊆ (U : Set M)) {Q : OpenConformalDensity c U}

variable {ι' : Type*} {F : HolChartFamily (ConformalOpen hA Q) ι'}

include hψ hinj hbij in
/-- **The `C¹` face reading of the push-in in a chart of `Y`.** -/
theorem exists_faceReading (j : ι') (k : ι) {x₀ : ℝ} (hx₀ : x₀ ∈ stripWindow (c k))
    (hj : toY hA hU ((c k).coordinates.symm (stripToFace (x₀, 0))) ∈ (F.chart j).source) :
    ∃ O : Set ℝ, IsOpen O ∧ x₀ ∈ O ∧ O ⊆ stripWindow (c k) ∧ ∃ Φ₁ : E → ℂ, ContDiff ℝ 1 Φ₁ ∧
      (∀ x ∈ O, fderiv ℝ Φ₁ (stripToFace (x, 0)) =
        fderivWithin ℝ (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
          (range (𝓡∂ 2)) (stripToFace (x, 0))) ∧
      (∀ x ∈ O, (chartComplexJacobian (fderiv ℝ Φ₁ (stripToFace (x, 0)))).det ≠ 0) ∧
      InjOn (fun x => Φ₁ (stripToFace (x, 0))) O ∧
      ∀ x ∈ O, ∀ᶠ y in 𝓝[(c k).coordinateClosure] stripToFace (x, 0),
        toY hA hU ((c k).coordinates.symm y) ∈ (F.chart j).source ∧
          Φ₁ y = F.chart j (toY hA hU ((c k).coordinates.symm y)) := by
  classical
  obtain ⟨Dj, hne, hch⟩ := (ConformalOpen.mem_atlas_iff hA Q _).1 (F.chart_mem_atlas j)
  set idx := Dj.idx
  set q₀ := stripToFace (x₀, 0) with hq₀def
  have hq₀0 : q₀ 0 = 0 := rfl
  -- the reading
  set Fψ : E → E := fun y => (c idx).coordinates (ψ ((c k).coordinates.symm y)) with hFψ
  set G : E → ℂ := fun z => Dj.map (chartComplexIso z) with hG
  have hR : ∀ y, F.chart j (toY hA hU ((c k).coordinates.symm y)) = G (Fψ y) := fun y => by
    rw [hch]; rfl
  have hsrc_iff : ∀ p : M, toY hA hU p ∈ (F.chart j).source → ψ p ∈ (c idx).chart.source :=
    fun p hp => by
      rw [hch, ConformalOpen.isothermalChart_source] at hp
      exact (c idx).source_subset hp.1.1
  -- a neighbourhood of `q₀` of good points
  have hcont : ContinuousAt (fun y => toY hA hU (Q := Q) ((c k).coordinates.symm y)) q₀ := by
    obtain ⟨b, hb, hbq⟩ := exists_source_of_mem_ball k (q := q₀) hx₀ hq₀0.ge
    have hc := (c k).chart.continuousAt_extend_symm (I := 𝓡∂ 2) ((c k).source_subset hb)
    have hbq' : (c k).chart.extend (𝓡∂ 2) b = q₀ := hbq
    rw [hbq'] at hc
    exact (continuous_toY hA hψ hU).continuousAt.comp hc
  have hgood : {y | toY hA hU ((c k).coordinates.symm y) ∈ (F.chart j).source} ∩
      ball (c k).center.val (c k).radius ∈ 𝓝 q₀ :=
    inter_mem (hcont.preimage_mem_nhds ((F.chart j).open_source.mem_nhds hj))
      (isOpen_ball.mem_nhds hx₀)
  obtain ⟨R₀, hR₀, hR₀sub⟩ := Metric.mem_nhds_iff.1 hgood
  set R := R₀ / 2
  have hRpos : 0 < R := half_pos hR₀
  have hRsub : closedBall q₀ R ⊆ ball q₀ R₀ := closedBall_subset_ball (half_lt_self hR₀)
  -- points of the closed half ball
  have hpt : ∀ y ∈ ball q₀ R₀, 0 ≤ y 0 →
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
  have hsm : ∀ y ∈ ball q₀ R₀, 0 ≤ y 0 → ContDiffWithinAt ℝ ∞ Fψ (range (𝓡∂ 2)) y := by
    intro y hy hy0
    obtain ⟨hys, hyy, hyj⟩ := hpt y hy hy0
    have h := ((contMDiffAt_iff_chartReading (hA.mem_atlas k) (hA.mem_atlas idx)
      ((c k).source_subset hys) (hsrc_iff _ hyj)).1 (hψ _)).2
    rwa [hyy] at h
  have hhalf : ∀ x : E, (x - q₀) 0 = x 0 := fun x => by simp [hq₀0]
  have hFsm : ContDiffOn ℝ ∞ Fψ (closedBall q₀ R ∩ {x | 0 ≤ (x - q₀) 0}) := by
    intro y hy
    have hy0 : 0 ≤ y 0 := by have := hy.2; simp only [mem_ofPred_eq, hhalf] at this; exact this
    exact (hsm y (hRsub hy.1) hy0).mono fun z hz => by
      have hz0 : 0 ≤ z 0 := by have := hz.2; simp only [mem_ofPred_eq, hhalf] at this; exact this
      exact hrange z hz0
  -- Seeley's extension and a cutoff
  obtain ⟨V, hV, hq₀V, hVR, g, hg, hgF⟩ := exists_contDiffOn_smoothChartExtension q₀ hRpos hFsm
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.isOpen_iff.1 hV q₀ hq₀V
  let χ : ContDiffBump q₀ := ⟨r₁ / 4, r₁ / 2, by linarith, by linarith⟩
  have hχsupp : tsupport (χ : E → ℝ) ⊆ V := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by simp only [χ]; linarith)).trans hr₁V
  set g' : E → E := fun y => (χ : E → ℝ) y • g y
  have hg' : ContDiff ℝ ∞ g' := contDiff_smul_of_tsupport_subset χ.contDiff hV hg hχsupp
  have hgg' : ∀ y ∈ ball q₀ (r₁ / 4), g' y = g y := fun y hy => by
    simp only [g', χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_smul]
  set Φ₁ : E → ℂ := fun y => G (g' y)
  have hGc : ContDiff ℝ 1 G := Dj.contDiff_map.comp chartComplexIso.contDiff
  have hΦ₁ : ContDiff ℝ 1 Φ₁ := hGc.comp (hg'.of_le (by simp))
  -- the face parameters
  set O : Set ℝ := {x | stripToFace (x, 0) ∈ ball q₀ (r₁ / 4)} ∩ stripWindow (c k)
  have hO : IsOpen O :=
    (isOpen_ball.preimage contDiff_stripToFace_face.continuous).inter (isOpen_stripWindow (c k))
  have hr4 : 0 < r₁ / 4 := by linarith
  have hx₀O : x₀ ∈ O := by
    refine ⟨?_, hx₀⟩
    show q₀ ∈ ball q₀ (r₁ / 4)
    exact mem_ball_self hr4
  have hball4 : ball q₀ (r₁ / 4) ⊆ V := (ball_subset_ball (by linarith)).trans hr₁V
  have hball4R : ball q₀ (r₁ / 4) ⊆ ball q₀ R₀ := fun y hy => hRsub (ball_subset_closedBall
    (hVR (hball4 hy)))
  -- `Φ₁ = R` on the closed half ball near `q₀`
  have hΦR : ∀ y ∈ ball q₀ (r₁ / 4), 0 ≤ y 0 → Φ₁ y = G (Fψ y) := fun y hy hy0 => by
    simp only [Φ₁, hgg' y hy]
    rw [hgF ⟨hball4 hy, by simp only [mem_ofPred_eq, hhalf]; exact hy0⟩]
  have hface0 : ∀ x : ℝ, 0 ≤ stripToFace (x, 0) 0 := fun x => le_rfl
  -- derivatives at the face points
  have hderiv : ∀ x ∈ O, fderiv ℝ Φ₁ (stripToFace (x, 0)) =
      fderiv ℝ G (Fψ (stripToFace (x, 0))) ∘L
        fderivWithin ℝ Fψ (range (𝓡∂ 2)) (stripToFace (x, 0)) ∧
      fderivWithin ℝ (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y)))
        (range (𝓡∂ 2)) (stripToFace (x, 0)) =
      fderiv ℝ G (Fψ (stripToFace (x, 0))) ∘L
        fderivWithin ℝ Fψ (range (𝓡∂ 2)) (stripToFace (x, 0)) := by
    intro x hx
    set q := stripToFace (x, 0)
    have hqr : q ∈ range (𝓡∂ 2) := hrange q (hface0 x)
    have hu : UniqueDiffWithinAt ℝ (range (𝓡∂ 2)) q := (𝓡∂ 2).uniqueDiffOn q hqr
    have hqV : q ∈ V := hball4 hx.1
    have hgd : DifferentiableAt ℝ g q :=
      ((hg.contDiffAt (hV.mem_nhds hqV)).differentiableAt (by simp))
    have hGd : ∀ z, DifferentiableAt ℝ G z := fun z => hGc.differentiable one_ne_zero z
    -- `g = Fψ` within the half plane near `q`
    have hgFq : g =ᶠ[𝓝[range (𝓡∂ 2)] q] Fψ := by
      filter_upwards [nhdsWithin_le_nhds (hV.mem_nhds hqV), self_mem_nhdsWithin] with y hyV hyr
      refine hgF ⟨hyV, ?_⟩
      simp only [mem_ofPred_eq, hhalf]
      rw [range_modelWithCornersEuclideanHalfSpace] at hyr
      exact hyr
    have hgq : g q = Fψ q := hgF ⟨hqV, by simp only [mem_ofPred_eq, hhalf]; exact hface0 x⟩
    have hFw : fderivWithin ℝ Fψ (range (𝓡∂ 2)) q = fderiv ℝ g q := by
      rw [← hgFq.fderivWithin_eq hgq, hgd.fderivWithin hu]
    have hΦ₁ev : Φ₁ =ᶠ[𝓝 q] fun y => G (g y) := by
      filter_upwards [isOpen_ball.mem_nhds hx.1] with y hy
      simp only [Φ₁, hgg' y hy]
    have h1 : fderiv ℝ Φ₁ q = fderiv ℝ G (Fψ q) ∘L fderivWithin ℝ Fψ (range (𝓡∂ 2)) q := by
      rw [hΦ₁ev.fderiv_eq, hFw, ← hgq]
      exact ((hGd (g q)).hasFDerivAt.comp q hgd.hasFDerivAt).fderiv
    refine ⟨h1, ?_⟩
    have hRev : (fun y => F.chart j (toY hA hU ((c k).coordinates.symm y))) =ᶠ[𝓝[range (𝓡∂ 2)] q]
        fun y => G (g y) := by
      filter_upwards [hgFq] with y hy
      rw [hR, hy]
    have hRq : F.chart j (toY hA hU ((c k).coordinates.symm q)) = G (g q) := by rw [hR, hgq]
    have hcomp : DifferentiableAt ℝ (fun y => G (g y)) q := (hGd (g q)).comp q hgd
    rw [hRev.fderivWithin_eq hRq, hcomp.fderivWithin hu, hFw, ← hgq]
    exact ((hGd (g q)).hasFDerivAt.comp q hgd.hasFDerivAt).fderiv
  refine ⟨O, hO, hx₀O, fun x hx => hx.2, Φ₁, hΦ₁, fun x hx => by
    rw [(hderiv x hx).1, (hderiv x hx).2], ?_, ?_, ?_⟩
  · -- nondegeneracy
    intro x hx
    set q := stripToFace (x, 0)
    obtain ⟨hqs, hqq, hqj⟩ := hpt q (hball4R hx.1) (hface0 x)
    rw [(hderiv x hx).1]
    apply det_chartComplexJacobian_ne_zero
    have hB := isInvertible_fderivWithin_chartReading hψ (hA.mem_atlas k) (hA.mem_atlas idx)
      ((c k).source_subset hqs) (hsrc_iff _ hqj) (hbij _)
    rw [hqq] at hB
    have hA' := isInvertible_fderiv_isoReading Dj (Fψ q)
    have hiso : fderiv ℝ (isoReading Dj) (Fψ q) =
        cplxCoord.toContinuousLinearEquiv.toContinuousLinearMap.comp (fderiv ℝ G (Fψ q)) := by
      have : isoReading Dj = cplxCoord ∘ G := rfl
      rw [this]
      exact cplxCoord.toContinuousLinearEquiv.comp_fderiv
    rw [hiso] at hA'
    rw [← ContinuousLinearMap.comp_assoc]
    exact hA'.comp hB
  · -- injectivity along the face
    intro x hx x' hx' hxx'
    simp only at hxx'
    obtain ⟨hqs, hqq, hqj⟩ := hpt _ (hball4R hx.1) (hface0 x)
    obtain ⟨hqs', hqq', hqj'⟩ := hpt _ (hball4R hx'.1) (hface0 x')
    rw [hΦR _ hx.1 (hface0 x), hΦR _ hx'.1 (hface0 x'), ← hR, ← hR] at hxx'
    have h1 := (F.chart j).injOn hqj hqj' hxx'
    have h2 : ψ ((c k).coordinates.symm (stripToFace (x, 0))) =
        ψ ((c k).coordinates.symm (stripToFace (x', 0))) := congrArg Subtype.val h1
    have h3 := congrArg (c k).coordinates (hinj h2)
    rw [hqq, hqq'] at h3
    have h4 := congrArg (fun p : E => p 1) h3
    simp only [stripToFace_one, neg_inj] at h4
    exact h4
  · -- the reading
    intro x hx
    have hcl : ∀ y ∈ (c k).coordinateClosure, 0 ≤ y 0 := fun y hy => by
      have h := (c k).chart.extend_target_subset_range (I := 𝓡∂ 2)
        (coordinateClosure_subset_target' (c k) hy)
      rw [range_modelWithCornersEuclideanHalfSpace] at h
      exact h
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hx.1), self_mem_nhdsWithin]
      with y hy hycl
    obtain ⟨-, -, hyj⟩ := hpt y (hball4R hy) (hcl y hycl)
    exact ⟨hyj, by rw [hΦR y hy (hcl y hycl), hR]⟩

end SurfacePushIn

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiff_smul_of_tsupport_subset
#print axioms PLaplaceGenus.det_chartComplexJacobian_ne_zero
#print axioms PLaplaceGenus.SurfacePushIn.exists_faceReading
