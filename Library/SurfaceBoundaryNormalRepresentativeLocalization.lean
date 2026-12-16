import SurfaceBoundarySmoothLiftLocalization
import ContDiffCutoffRelativeSupport

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus.RelativelyCompactSurfaceChart

private abbrev E := ChartPlane
private abbrev F := NormalPlane
local notation "Vol" => (volume : Measure E)
local notation "NVol" => (volume : Measure F)
local notation "ν" => (volume : Measure ℝ)
local notation "H" => normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 4500000 in
/-- The normal-coordinate localization of the actual chart potential
retains its interior C¹ representative, the smooth trace lift, and its
exact values on the plateau half-ball. -/
theorem exists_boundaryNormal_representative_localization
    {M : Type*} [TopologicalSpace M] (c : RelativelyCompactSurfaceChart M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : W1p Vol c.domain p) {v f : E → ℝ}
    (hv : ContDiffOn ℝ 1 v c.domain)
    (hvu : (W1p.value u : E → ℝ) =ᵐ[(Vol).restrict (c.domain : Set E)] v)
    (hf : ContDiff ℝ 2 f)
    (htrace : ∀ᵐ y ∂(ν).restrict c.innerBoundaryWindow,
      (c.chartFractionalTraceL hp hpTop u).1.1 y =
        f (chartToNormalPlane.symm (WithLp.toLp 2 (0, y)))) :
    let z := chartToNormalPlane c.center.val
    let D := ball z (c.radius / 4) ∩ (H : Set F)
    ∃ w lift : W1p NVol H p, ∃ vₙ g : F → ℝ,
      W1p.halfSpaceTrace hpTop 0 (w - lift) = 0 ∧
      ContDiffOn ℝ 1 vₙ H ∧ (W1p.value w : F → ℝ) =ᵐ[(NVol).restrict (H : Set F)] vₙ ∧
      ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      (W1p.value lift : F → ℝ) =ᵐ[(NVol).restrict (H : Set F)] g ∧
      EqOn vₙ (v ∘ chartToNormalPlane.symm) D ∧
      EqOn g (f ∘ chartToNormalPlane.symm) (ball z (c.radius / 4)) := by
  intro z D
  let i := chartToNormalPlane
  let χ : ContDiffBump z := ⟨c.radius / 4, 3 * c.radius / 8, div_pos c.radius_pos (by norm_num), by linarith [c.radius_pos]⟩
  have hχ : ContDiff ℝ ∞ (χ : F → ℝ) := χ.contDiff
  have hχsupp : tsupport (χ : F → ℝ) ⊆ ball z (c.radius / 2) := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by change 3 * c.radius / 8 < c.radius / 2; linarith [c.radius_pos])
  obtain ⟨B, hB, hχB, hgB⟩ := (hχ.of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).exists_abs_le_and_norm_gradient_le χ.hasCompactSupport
  let uₙ := c.normalLocalizationInnerL p u
  let w := W1p.contDiffSMul (χ : F → ℝ) hχ hB (fun x _ => hχB x) (fun x _ => hgB x) uₙ
  let vₙ := fun x : F => χ x * v (i.symm x)
  let g := fun x : F => χ x * f (i.symm x)
  let O : Opens F := ⟨i.symm ⁻¹' (c.domain : Set E), c.domain.isOpen.preimage i.symm.continuous⟩
  have hO (x : F) (hx : x ∈ H) (hxB : x ∈ closedBall z (c.radius / 2)) : x ∈ O := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, ← i.dist_map, i.apply_symm_apply]
      exact (mem_closedBall.mp hxB).trans_lt (half_lt_self c.radius_pos)
    · change 0 < (i.symm x) 0
      have h := chartToNormalPlane_fst (i.symm x)
      rw [show chartToNormalPlane (i.symm x) = x from i.apply_symm_apply x] at h
      rwa [← h]
  have hvc : ContDiffOn ℝ 1 (v ∘ i.symm) O :=
    hv.comp i.symm.toContinuousLinearMap.contDiff.contDiffOn (fun _ hx => hx)
  have hvₙ : ContDiffOn ℝ 1 vₙ H :=
    contDiffOn_smul_of_relative_support (hχ.of_le (by simp)) hvc
      (fun x hx => hO x hx.2 (ball_subset_closedBall (hχsupp hx.1)))
  have hP := i.symm.measurePreserving.restrict_preimage c.domain.isOpen.measurableSet
  have huEq := ae_imp_of_ae_restrict (hP.quasiMeasurePreserving.ae_eq_comp hvu)
  have hw : (W1p.value w : F → ℝ) =ᵐ[(NVol).restrict (H : Set F)] vₙ := by
    filter_upwards [W1p.value_contDiffSMul_ae hχ hB (fun x _ => hχB x) (fun x _ => hgB x) uₙ,
      c.value_normalLocalizationInnerL_ae u, huEq.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := NVol) (H).isOpen.measurableSet] with x hw hu hvx hx
    rw [hw, smul_eq_mul]
    by_cases hb : x ∈ closedBall z (c.radius / 2)
    · have he : W1p.value u (chartToNormalPlane.symm x) = v (i.symm x) := hvx (hO x hx hb)
      rw [hu hb, he]
    · have hzero : χ x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hb (ball_subset_closedBall (hχsupp h)))
      simp [vₙ, hzero]
  have hg : ContDiff ℝ 2 g := (hχ.of_le (by simp)).mul (hf.comp i.symm.toContinuousLinearMap.contDiff)
  have hgc : HasCompactSupport g := χ.hasCompactSupport.mul_right
  have hg₁ : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hgLp : MemLp g p ((NVol).restrict (H : Set F)) :=
    (hg.continuous.memLp_of_hasCompactSupport hgc).mono_measure Measure.restrict_le_self
  have hgGradC : Continuous (∇ g) :=
    (InnerProductSpace.toDual ℝ F).symm.continuous.comp (hg₁.continuous_fderiv one_ne_zero)
  have hgGradLp : MemLp (∇ g) p ((NVol).restrict (H : Set F)) :=
    (hgGradC.memLp_of_hasCompactSupport ((hgc.fderiv ℝ).comp_left (map_zero _))).mono_measure
      Measure.restrict_le_self
  obtain ⟨lift, hLift, _⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn hg₁.contDiffOn hgLp hgGradLp
  have hT : W1p.halfSpaceTrace hpTop 0 w = W1p.halfSpaceTrace hpTop 0 lift := by
    apply Lp.ext
    have htrace' := (ae_restrict_iff' c.isOpen_innerBoundaryWindow.measurableSet).mp htrace
    filter_upwards [W1p.halfSpaceTrace_contDiffSMul_ae hpTop 0 hχ hχB hgB uₙ,
      W1p.halfSpaceTrace_apply_ae_of_continuousOn hpTop 0 hg.continuous.continuousOn hLift,
      htrace'] with y hy hly hh
    rw [hy, hly]
    change χ (WithLp.toLp 2 (0, y)) * _ = χ (WithLp.toLp 2 (0, y)) * _
    by_cases hcχ : χ (WithLp.toLp 2 (0, y)) = 0
    · rw [hcχ, zero_mul, zero_mul]
    · have hyB := hχsupp (subset_tsupport _ hcχ)
      have hywin : y ∈ c.innerBoundaryWindow := by
        apply c.mem_innerBoundaryWindow_iff.2
        rw [← chartToNormalPlane.dist_map, chartToNormalPlane_boundary]
        exact hyB
      exact congrArg (χ (WithLp.toLp 2 (0, y)) * ·) (hh hywin)
  refine ⟨w, lift, vₙ, g, ?_, hvₙ, hw, hg, hgc, hLift, ?_, ?_⟩
  · rw [map_sub, hT, sub_self]
  · intro x hx
    exact show χ x * v (i.symm x) = v (i.symm x) by
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx.1), one_mul]
  · intro x hx
    exact show χ x * f (i.symm x) = f (i.symm x) by
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hx), one_mul]

end PLaplaceGenus.RelativelyCompactSurfaceChart

#print axioms PLaplaceGenus.RelativelyCompactSurfaceChart.exists_boundaryNormal_representative_localization
