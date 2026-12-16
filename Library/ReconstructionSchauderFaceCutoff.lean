import ReconstructionSchauderFaceSymm

/-!
# Reconstruction, G1 face premise: test functions vanishing on the face

A weak equation on the open half-ball patch extends to smooth test functions that vanish on the
face `{x₀ = 0}` (but need not vanish near it), by cutting off near the face.
-/

noncomputable section

open Set Filter MeasureTheory Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

open TauCeti

/-- The cutoff profile: `0` on `(-∞, 1]`, `1` on `[2, ∞)`. -/
def rs_cut_eta (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

theorem rs_cut_eta_contDiff : ContDiff ℝ ∞ rs_cut_eta :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem rs_cut_eta_of_le {t : ℝ} (ht : t ≤ 1) : rs_cut_eta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem rs_cut_eta_of_ge {t : ℝ} (ht : 2 ≤ t) : rs_cut_eta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rs_cut_abs_eta_le (t : ℝ) : |rs_cut_eta t| ≤ 1 := by
  unfold rs_cut_eta
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem rs_cut_deriv_eta_of_gt {t : ℝ} (ht : 2 < t) : deriv rs_cut_eta t = 0 := by
  have h : rs_cut_eta =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs => rs_cut_eta_of_ge (le_of_lt hs)
  rw [h.deriv_eq, deriv_const]

/-- A function vanishing on the face grows at most linearly away from it. -/
theorem rs_cut_abs_le_coord {φ : ChartPlane → ℝ} (hφ : ContDiff ℝ ∞ φ) {L : ℝ}
    (hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L) (hφ0 : ∀ x : ChartPlane, x 0 = 0 → φ x = 0)
    {x : ChartPlane} (hx : 0 ≤ x 0) : |φ x| ≤ L * x 0 := by
  set y : ChartPlane := x - x 0 • EuclideanSpace.single 0 1 with hy
  have hy0 : y 0 = 0 := by simp [hy]
  have hdiff : ∀ z ∈ (univ : Set ChartPlane), DifferentiableAt ℝ φ z :=
    fun z _ => (hφ.differentiable (by simp)).differentiableAt
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff (fun z _ => hL z) convex_univ
    (mem_univ y) (mem_univ x)
  have hxy : x - y = x 0 • EuclideanSpace.single 0 1 := by simp [hy]
  have hn : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by simp
  rw [hφ0 y hy0, sub_zero, hxy, norm_smul, hn, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx] at h
  exact h

/-- The derivative of the cut-off test function. -/
theorem rs_cut_hasFDerivAt {φ : ChartPlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (c : ℝ) (x : ChartPlane) :
    HasFDerivAt (fun y : ChartPlane => rs_cut_eta (c * y 0) * φ y)
      (rs_cut_eta (c * x 0) • fderiv ℝ φ x +
        φ x • (deriv rs_cut_eta (c * x 0) • (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)))) x := by
  have hℓ : HasFDerivAt (fun y : ChartPlane => c * y 0)
      (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.const_smul c)
  have hη : HasFDerivAt (fun y : ChartPlane => rs_cut_eta (c * y 0))
      (deriv rs_cut_eta (c * x 0) • (c • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) x :=
    ((rs_cut_eta_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt
      x hℓ
  exact hη.mul ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt)

theorem rs_weak_of_face_vanishing {q₀ : ChartPlane} {r : ℝ} {U : ChartPlane → ChartPlane}
    (hU : ContinuousOn U (rrClosedPatch q₀ r))
    (hweak : ∀ χ : ChartPlane → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ rrPatch q₀ r →
      ∫ x in rrPatch q₀ r, fderiv ℝ χ x (U x) = 0)
    {φ : ChartPlane → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ ball q₀ r)
    (hφ0 : ∀ x : ChartPlane, x 0 = 0 → φ x = 0) :
    ∫ x in rrPatch q₀ r, fderiv ℝ φ x (U x) = 0 := by
  classical
  set P := rrPatch q₀ r with hP
  have hPm : MeasurableSet P := (isOpen_rrPatch q₀ r).measurableSet
  have hPx : ∀ x ∈ P, 0 < x 0 := fun x hx => hx.2
  have hPK : P ⊆ rrClosedPatch q₀ r := rrPatch_subset_rrClosedPatch q₀ r
  -- uniform bounds
  have hdφ : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall q₀ r).of_isClosed_subset (isClosed_tsupport φ)
      (hφs.trans ball_subset_closedBall)
  obtain ⟨L₀, hL₀⟩ := hdφ.bounded_above_of_compact_support (hφc.fderiv (𝕜 := ℝ))
  set L := max L₀ 0 with hLdef
  have hL0 : 0 ≤ L := le_max_right _ _
  have hL : ∀ x, ‖fderiv ℝ φ x‖ ≤ L := fun x => (hL₀ x).trans (le_max_left _ _)
  have hcoord : Continuous fun q : ChartPlane => q 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hKc : IsCompact (rrClosedPatch q₀ r) :=
    (isCompact_closedBall q₀ r).inter_right (isClosed_le continuous_const hcoord)
  obtain ⟨M₀, hM₀⟩ := hKc.exists_bound_of_continuousOn hU
  set M := max M₀ 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  have hM : ∀ x ∈ P, ‖U x‖ ≤ M := fun x hx => (hM₀ x (hPK hx)).trans (le_max_left _ _)
  have hdη : Continuous (deriv rs_cut_eta) := rs_cut_eta_contDiff.continuous_deriv (by simp)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hdη.continuousOn
  set K := max K₀ 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKb : ∀ t ∈ Icc (0 : ℝ) 2, |deriv rs_cut_eta t| ≤ K := fun t ht => by
    rw [← Real.norm_eq_abs]; exact (hK₀ t ht).trans (le_max_left _ _)
  -- the cut-off sequence
  let c : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hc : ∀ n, 0 < c n := fun n => by positivity
  let ψ : ℕ → ChartPlane → ℝ := fun n y => rs_cut_eta (c n * y 0) * φ y
  have hψ : ∀ n, ContDiff ℝ ∞ (ψ n) := by
    intro n
    have hℓ : ContDiff ℝ ∞ (fun y : ChartPlane => c n * y 0) :=
      contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    exact (rs_cut_eta_contDiff.comp hℓ).mul hφ
  have hψs : ∀ n, tsupport (ψ n) ⊆ P := by
    intro n x hx
    have h1 : x ∈ tsupport φ := tsupport_mul_subset_right hx
    have h2 : x ∈ tsupport fun y : ChartPlane => rs_cut_eta (c n * y 0) :=
      tsupport_mul_subset_left hx
    have h3 : tsupport (fun y : ChartPlane => rs_cut_eta (c n * y 0)) ⊆
        {y : ChartPlane | 1 ≤ c n * y 0} := by
      refine closure_minimal (fun y hy => ?_)
        (isClosed_le continuous_const (continuous_const.mul hcoord))
      by_contra hlt
      exact hy (rs_cut_eta_of_le (not_le.1 hlt).le)
    have h4 : 1 ≤ c n * x 0 := h3 h2
    have hcn := hc n
    refine ⟨hφs h1, ?_⟩
    show 0 < x 0
    by_contra hneg
    have : c n * x 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcn.le (not_lt.1 hneg)
    linarith
  have hF : ∀ n x, fderiv ℝ (ψ n) x (U x) = rs_cut_eta (c n * x 0) * fderiv ℝ φ x (U x) +
      φ x * (deriv rs_cut_eta (c n * x 0) * (c n * U x 0)) := by
    intro n x
    have hd : HasFDerivAt (ψ n) _ x := rs_cut_hasFDerivAt hφ (c n) x
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rfl
  set C := L * M + 2 * L * K * M with hCdef
  have hbound : ∀ n, ∀ x ∈ P, ‖fderiv ℝ (ψ n) x (U x)‖ ≤ C := by
    intro n x hx
    have hx0 := hPx x hx
    rw [hF, Real.norm_eq_abs]
    have h1 : |rs_cut_eta (c n * x 0) * fderiv ℝ φ x (U x)| ≤ L * M := by
      rw [abs_mul]
      have : |fderiv ℝ φ x (U x)| ≤ L * M := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hL x) (hM x hx) (norm_nonneg _) hL0)
      calc _ ≤ 1 * (L * M) := mul_le_mul (rs_cut_abs_eta_le _) this (abs_nonneg _) zero_le_one
        _ = L * M := one_mul _
    have h2 : |φ x * (deriv rs_cut_eta (c n * x 0) * (c n * U x 0))| ≤ 2 * L * K * M := by
      by_cases h : c n * x 0 ≤ 2
      · have hφx := rs_cut_abs_le_coord hφ hL hφ0 hx0.le
        have hη' := hKb _ ⟨(mul_pos (hc n) hx0).le, h⟩
        have hUx : |U x 0| ≤ M := by
          have := PiLp.norm_apply_le (p := 2) (U x) 0
          rw [Real.norm_eq_abs] at this
          exact this.trans (hM x hx)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (hc n)]
        have hcn := (hc n).le
        calc |φ x| * (|deriv rs_cut_eta (c n * x 0)| * (c n * |U x 0|))
            ≤ (L * x 0) * (K * (c n * M)) := by gcongr
          _ = L * K * M * (c n * x 0) := by ring
          _ ≤ L * K * M * 2 := by gcongr
          _ = 2 * L * K * M := by ring
      · rw [rs_cut_deriv_eta_of_gt (not_le.1 h)]
        simp only [zero_mul, mul_zero, abs_zero]
        positivity
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hlim : ∀ x ∈ P, Tendsto (fun n => fderiv ℝ (ψ n) x (U x)) atTop
      (𝓝 (fderiv ℝ φ x (U x))) := by
    intro x hx
    have hx0 := hPx x hx
    have ht : Tendsto (fun n : ℕ => c n * x 0) atTop atTop :=
      Tendsto.atTop_mul_const hx0 (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 2] with n hn
    rw [hF, rs_cut_eta_of_ge hn.le, rs_cut_deriv_eta_of_gt hn]
    simp
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => fderiv ℝ (ψ n) x (U x))
      (volume.restrict P) := fun n =>
    (((hψ n).continuous_fderiv (by simp)).continuousOn.clm_apply
      (hU.mono hPK)).aestronglyMeasurable hPm
  have hfin : volume P ≠ ⊤ :=
    ((measure_mono fun x (hx : x ∈ P) => hx.1).trans_lt measure_ball_lt_top).ne
  have hint : Integrable (fun _ : ChartPlane => C) (volume.restrict P) := integrableOn_const hfin
  have hT := tendsto_integral_of_dominated_convergence (fun _ => C) hmeas hint
    (fun n => ae_restrict_of_forall_mem hPm (hbound n)) (ae_restrict_of_forall_mem hPm hlim)
  have hzero : ∀ n, ∫ x in P, fderiv ℝ (ψ n) x (U x) = 0 := fun n => hweak _ (hψ n) (hψs n)
  simp only [hzero] at hT
  exact tendsto_nhds_unique hT tendsto_const_nhds

end PLaplaceGenus

#print axioms PLaplaceGenus.rs_weak_of_face_vanishing
