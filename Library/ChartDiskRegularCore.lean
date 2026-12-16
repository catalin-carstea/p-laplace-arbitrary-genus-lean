import CompactChartDisk
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.PeriodTopology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E₂ X] {p : X} {V : Set X}

/-- Choose the disk with enough chart room for a smooth defining
function, and record that its chart is the preferred chart. -/
theorem exists_chartDisk_with_margin (hV : IsOpen V) (hp : p ∈ V) :
    ∃ D : ChartDisk p V, D.c = chartAt E₂ p ∧
      closedBall (D.c p) (2 * D.radius) ⊆ D.c.target := by
  let c := chartAt E₂ p
  have hcp : p ∈ c.source := mem_chart_source E₂ p
  have hW : IsOpen (c.target ∩ c.symm ⁻¹' V) := c.symm.isOpen_inter_preimage hV
  have hcp' : c p ∈ c.target ∩ c.symm ⁻¹' V := by
    refine ⟨c.map_source hcp, ?_⟩
    change c.symm (c p) ∈ V
    rwa [c.left_inv hcp]
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hcp')
  have hclosed : closedBall (c p) (r / 4) ⊆ c.target ∩ c.symm ⁻¹' V :=
    (closedBall_subset_ball (by linarith)).trans hsub
  let D : ChartDisk p V := ⟨c, hcp, r / 4, by positivity, hclosed.trans inter_subset_left,
    image_subset_iff.mpr (hclosed.trans inter_subset_right)⟩
  refine ⟨D, rfl, ?_⟩
  exact (closedBall_subset_ball (show 2 * (r / 4) < r by linarith)).trans
    (hsub.trans inter_subset_left)

namespace ChartDisk

variable [T2Space X] [IsManifold (𝓡 2) ∞ X]

set_option maxHeartbeats 1100000 in
/-- The compact complement of a chart disk is the nonnegative locus of
a global smooth function whose differential is nonzero at its zero
level. The exact defining function near the boundary is the squared
coordinate radius minus the squared disk radius. -/
theorem exists_regularCoreDefiningFunction (D : ChartDisk p V)
    (hc : D.c = chartAt E₂ p) (hwide : closedBall (D.c p) (2 * D.radius) ⊆ D.c.target) :
    ∃ F : X → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F ∧ D.core = {x | 0 ≤ F x} ∧
      (∀ x, F x = 0 ↔ x ∈ D.c.source ∧ dist (D.c x) (D.c p) = D.radius) ∧
      ∀ x, F x = 0 → mfderiv (𝓡 2) 𝓘(ℝ) F x ≠ 0 := by
  classical
  let β : ContDiffBump (D.c p) :=
    { rIn := 3 * D.radius / 2
      rOut := 2 * D.radius
      rIn_pos := by linarith [D.radius_pos]
      rIn_lt_rOut := by linarith [D.radius_pos] }
  let φ (y : E₂) : ℝ := ‖y - D.c p‖ ^ 2 - D.radius ^ 2
  let w (y : E₂) : ℝ := β y * φ y + (1 - β y)
  let F (x : X) : ℝ := if x ∈ D.c.source then w (D.c x) else 1
  have hnorm : ContDiff ℝ ∞ (fun y : E₂ ↦ ‖y‖ ^ 2) := contDiff_norm_sq ℝ
  have hφ : ContDiff ℝ ∞ φ := (hnorm.comp (contDiff_id.sub contDiff_const)).sub contDiff_const
  have hw : ContDiff ℝ ∞ w := (β.contDiff.mul hφ).add (contDiff_const.sub β.contDiff)
  have hchart : ContMDiffOn (𝓡 2) (𝓡 2) ∞ D.c D.c.source := by rw [hc]; exact contMDiffOn_chart
  let Q := D.c.symm '' closedBall (D.c p) β.rOut
  have hQ : IsClosed Q := ((isCompact_closedBall _ _).image_of_continuousOn
    (D.c.symm.continuousOn.mono hwide)).isClosed
  have hQs : Q ⊆ D.c.source := by
    rintro x ⟨y, hy, rfl⟩
    exact D.c.map_target (hwide hy)
  have hF1 (x : X) (hx : x ∉ Q) : F x = 1 := by
    by_cases hsrc : x ∈ D.c.source
    · have hβ : D.c x ∉ tsupport β := by
        rw [β.tsupport_eq]
        exact fun h ↦ hx ⟨D.c x, h, D.c.left_inv hsrc⟩
      simp only [F, ite_eq_left hsrc, w, image_eq_zero_of_notMem_tsupport hβ,
        zero_mul, sub_zero, zero_add]
    · simp only [F, ite_eq_right hsrc]
  have hF : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F := by
    intro x
    by_cases hx : x ∈ Q
    · have hin := hchart.contMDiffAt (D.c.open_source.mem_nhds (hQs hx))
      refine ((hw.contMDiff.contMDiffAt.comp x hin).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [D.c.open_source.mem_nhds (hQs hx)] with y hy
      simp only [F, ite_eq_left hy, Function.comp_apply]
    · refine ((contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hQ.isOpen_compl.mem_nhds hx] with y hy
      exact hF1 y hy
  have hβone {y : E₂} (hy : dist y (D.c p) ≤ D.radius) : β y = 1 :=
    β.one_of_mem_closedBall (mem_closedBall.mpr (hy.trans (by dsimp [β]; linarith [D.radius_pos])))
  have hdist (x : X) : φ (D.c x) = dist (D.c x) (D.c p) ^ 2 - D.radius ^ 2 := by
    rw [dist_eq_norm]
  have hreadof (x : X) (hs : x ∈ D.c.source) (h : dist (D.c x) (D.c p) ≤ D.radius) :
      F x = φ (D.c x) := by
    simp only [F, ite_eq_left hs, w, hβone h, one_mul, sub_self, add_zero]
  have hsign (x : X) : F x < 0 ↔ x ∈ D.disk := by
    constructor
    · intro hn
      by_cases hs : x ∈ D.c.source
      · rw [D.mem_disk_iff hs, mem_ball]
        by_contra! hdr
        have hb : 0 ≤ (β (D.c x) : ℝ) := β.nonneg
        have h₁ : 0 ≤ 1 - β (D.c x) := sub_nonneg.mpr β.le_one
        have hφ' : 0 ≤ φ (D.c x) := by
          rw [hdist]
          exact sub_nonneg.mpr ((sq_le_sq₀ D.radius_pos.le dist_nonneg).mpr hdr)
        have hnon : 0 ≤ F x := by
          rw [show F x = w (D.c x) by simp only [F, ite_eq_left hs]]
          exact add_nonneg (mul_nonneg hb hφ') h₁
        exact (not_lt_of_ge hnon) hn
      · rw [show F x = 1 by simp only [F, ite_eq_right hs]] at hn
        exact (not_lt_of_ge zero_le_one hn).elim
    · intro hx
      have hs := D.disk_subset_source hx
      have h := mem_ball.mp ((D.mem_disk_iff hs).mp hx)
      rw [hreadof x hs h.le, hdist]
      exact sub_neg.mpr ((sq_lt_sq₀ dist_nonneg D.radius_pos.le).mpr h)
  have hz (x : X) : F x = 0 ↔ x ∈ D.c.source ∧ dist (D.c x) (D.c p) = D.radius := by
    constructor
    · intro h
      have hs : x ∈ D.c.source := by
        by_contra hn
        simp only [F, ite_eq_right hn, one_ne_zero] at h
      refine ⟨hs, ?_⟩
      rcases lt_trichotomy (dist (D.c x) (D.c p)) D.radius with hl | he | hg
      · have hn := (hsign x).mpr ((D.mem_disk_iff hs).mpr hl)
        rw [h] at hn
        exact (lt_irrefl 0 hn).elim
      · exact he
      · have hφ' : 0 < φ (D.c x) := by
          rw [hdist]
          exact sub_pos.mpr ((sq_lt_sq₀ D.radius_pos.le dist_nonneg).mpr hg)
        have hb : 0 ≤ (β (D.c x) : ℝ) := β.nonneg
        have hf' : 0 < F x := by
          rw [show F x = w (D.c x) by simp only [F, ite_eq_left hs]]
          by_cases hβ' : 0 < β (D.c x)
          · exact add_pos_of_pos_of_nonneg (mul_pos hβ' hφ') (sub_nonneg.mpr β.le_one)
          · change 0 < β (D.c x) * φ (D.c x) + (1 - β (D.c x))
            rw [le_antisymm (le_of_not_gt hβ') hb, zero_mul, sub_zero, zero_add]
            exact zero_lt_one
        rw [h] at hf'
        exact (lt_irrefl 0 hf').elim
    · rintro ⟨hs, he⟩
      rw [hreadof x hs he.le, hdist, he, sub_self]
  refine ⟨F, hF, ?_, hz, ?_⟩
  · ext x
    exact (not_congr (hsign x)).symm.trans not_lt
  · intro x hx hfzero
    obtain ⟨hs, hxrad⟩ := (hz x).mp hx
    have hca := hchart.contMDiffAt (D.c.open_source.mem_nhds hs)
    have hnear : φ ∘ D.c =ᶠ[𝓝 x] F := by
      have hlt : dist (D.c x) (D.c p) < β.rIn := by
        rw [hxrad]
        dsimp [β]
        linarith [D.radius_pos]
      filter_upwards [D.c.open_source.mem_nhds hs,
        hca.continuousAt.eventually (isOpen_ball.mem_nhds hlt)] with y hy hy'
      simp only [F, ite_eq_left hy, w, β.one_of_mem_closedBall (ball_subset_closedBall hy'),
        one_mul, sub_self, add_zero, Function.comp_apply]
    have hd := hnear.mfderiv_eq (I := (𝓡 2)) (I' := 𝓘(ℝ))
    rw [hfzero, ContinuousLinearMap.comp_zero] at hd
    have hsurj : Surjective (mfderiv (𝓡 2) (𝓡 2) D.c x) := by
      rw [hc]
      exact (isInvertible_mfderiv_extChartAt (by rw [extChartAt_source, ← hc]; exact hs)).surjective
    obtain ⟨v, hv⟩ := hsurj (D.c x - D.c p)
    have hdel : mvfderiv (𝓡 2) (φ ∘ D.c) x v = 0 := by
      rw [show mvfderiv (𝓡 2) (φ ∘ D.c) x = _ from hd]
      rfl
    have hφd : fderiv ℝ φ (D.c x) =
        2 • (innerSL ℝ (D.c x - D.c p)).comp (ContinuousLinearMap.id ℝ E₂) :=
      (((hasFDerivAt_id (D.c x)).sub_const (D.c p)).norm_sq.sub_const (D.radius ^ 2)).fderiv
    rw [mvfderiv_comp_apply x (hφ.contMDiff.mdifferentiableAt (by simp))
      (hca.mdifferentiableAt (by simp)), hv, mvfderiv_eq_fderiv] at hdel
    change fderiv ℝ φ (D.c x) (D.c x - D.c p) = 0 at hdel
    rw [hφd] at hdel
    simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, real_inner_self_eq_norm_sq, ← dist_eq_norm, hxrad] at hdel
    linarith [pow_pos D.radius_pos 2]

end ChartDisk

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.ChartDisk.exists_regularCoreDefiningFunction
