import SurfaceBoundaryIsothermalChart

/-!
# Smooth positive definite extension of a matrix field across a flat boundary

* `exists_contDiffOn_smoothChartExtension` : a field smooth (`C^∞`) on
  `closedBall q R ∩ {x | 0 ≤ (x - q) 0}` agrees on the positive side with a field smooth on an
  open neighbourhood of `q` (Seeley extension, `exists_contDiffOn_smoothFlatExtension`).
* `exists_posDef_matrix_extension` : for a matrix field, positive definite on the closed side,
  the extension can be taken symmetric and positive definite on the neighbourhood.
-/

noncomputable section

open Set Metric Filter Function Matrix
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "E" => ChartPlane
local notation "X" => ℝ × ℝ

/-- `C^∞` extension across the flat face in Euclidean surface coordinates. -/
theorem exists_contDiffOn_smoothChartExtension
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (q : E) {R : ℝ} (hR : 0 < R) {f : E → F}
    (hf : ContDiffOn ℝ ∞ f (closedBall q R ∩ {x | 0 ≤ (x - q) 0})) :
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ U ⊆ ball q R ∧ ∃ g : E → F, ContDiffOn ℝ ∞ g U ∧
      EqOn g f (U ∩ {x | 0 ≤ (x - q) 0}) := by
  let e : E ≃L[ℝ] X := chartToNormalPlane.toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ)
  have he (x : E) : (e x).1 = x 0 := rfl
  let P (x : E) := e (x - q)
  let Q (y : X) := q + e.symm y
  have hPQ (y : X) : P (Q y) = y := by simp [P, Q]
  have hQP (x : E) : Q (P x) = x := by simp [P, Q]
  have hP₀ : P q = 0 := by simp [P]
  have hQ₀ : Q 0 = q := by simp [Q]
  have hP : ContDiff ℝ ∞ P := e.contDiff.comp (contDiff_id.sub contDiff_const)
  have hQ : ContDiff ℝ ∞ Q := contDiff_const.add e.symm.contDiff
  have hb : Q ⁻¹' ball q R ∈ 𝓝 (0 : X) := by
    apply (isOpen_ball.preimage hQ.continuous).mem_nhds
    change Q 0 ∈ ball q R
    rw [hQ₀]
    exact mem_ball_self hR
  obtain ⟨D, hD, hDQ⟩ := Metric.mem_nhds_iff.mp hb
  let R' := D / 2
  have hR' : 0 < R' := half_pos hD
  have hmap : MapsTo Q (Icc 0 R' ×ˢ Icc (-R') R')
      (closedBall q R ∩ {x | 0 ≤ (x - q) 0}) := by
    intro y hy
    have hy' : y ∈ ball (0 : X) D := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
      have hl : -(D / 2) ≤ y.2 := hy.2.1
      exact ⟨abs_lt.mpr ⟨by linarith [hy.1.1], hy.1.2.trans_lt (half_lt_self hD)⟩,
        abs_lt.mpr ⟨by linarith, hy.2.2.trans_lt (half_lt_self hD)⟩⟩
    have hn : (Q y - q) 0 = y.1 := by
      rw [← he, ← show P (Q y) = e (Q y - q) from rfl, hPQ]
    exact ⟨ball_subset_closedBall (hDQ hy'), by simpa only [mem_ofPred_eq, hn] using hy.1.1⟩
  obtain ⟨r, hr, _, v, hv, hvEq⟩ := exists_contDiffOn_smoothFlatExtension hR'
    (hf.comp hQ.contDiffOn hmap)
  let S := Ioo (-r) r ×ˢ Ioo (-r) r
  let U := ball q R ∩ P ⁻¹' S
  have hU : IsOpen U := isOpen_ball.inter ((isOpen_Ioo.prod isOpen_Ioo).preimage hP.continuous)
  have hq : q ∈ U := by
    refine ⟨mem_ball_self hR, ?_⟩
    change P q ∈ S
    rw [hP₀]
    exact ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
  refine ⟨U, hU, hq, inter_subset_left, v ∘ P,
    hv.comp hP.contDiffOn (fun _ hx => hx.2), ?_⟩
  intro x hx
  have hx₁ : P x ∈ S := hx.1.2
  have hx₀ : 0 ≤ (P x).1 := by
    change 0 ≤ (e (x - q)).1
    rw [he]
    exact hx.2
  have hvx := hvEq (show P x ∈ Icc 0 r ×ˢ Icc (-r) r from
    ⟨⟨hx₀, hx₁.1.2.le⟩, ⟨hx₁.2.1.le, hx₁.2.2.le⟩⟩)
  change v (P x) = f (Q (P x)) at hvx
  rw [hQP] at hvx
  exact hvx

/-- **Positive definite smooth extension of a matrix field across a flat boundary.** -/
theorem exists_posDef_matrix_extension (q : E) {R : ℝ} (hR : 0 < R) {A : E → Mat₂}
    (hA : ∀ a b, ContDiffOn ℝ ∞ (fun x => A x a b) (closedBall q R ∩ {x | 0 ≤ (x - q) 0}))
    (hpos : (A q).PosDef) :
    ∃ U : Set E, IsOpen U ∧ q ∈ U ∧ U ⊆ ball q R ∧ ∃ B : E → Mat₂,
      (∀ a b, ContDiffOn ℝ ∞ (fun x => B x a b) U) ∧
      (∀ x ∈ U, (B x).PosDef) ∧
      ∀ x ∈ U, 0 ≤ (x - q) 0 → (A x).IsHermitian → B x = A x := by
  let f (x : E) : Fin 2 → Fin 2 → ℝ := fun a b => A x a b
  have hf : ContDiffOn ℝ ∞ f (closedBall q R ∩ {x | 0 ≤ (x - q) 0}) :=
    contDiffOn_pi.2 fun a => contDiffOn_pi.2 (hA a)
  obtain ⟨U₁, hU₁, hq₁, hU₁R, g, hg, hEq⟩ := exists_contDiffOn_smoothChartExtension q hR hf
  let B (x : E) : Mat₂ := Matrix.of fun a b => (g x a b + g x b a) / 2
  have hB : ∀ a b, ContDiffOn ℝ ∞ (fun x => B x a b) U₁ := by
    intro a b
    have h1 : ContDiffOn ℝ ∞ (fun x => g x a b) U₁ :=
      contDiffOn_pi.1 (contDiffOn_pi.1 hg a) b
    have h2 : ContDiffOn ℝ ∞ (fun x => g x b a) U₁ :=
      contDiffOn_pi.1 (contDiffOn_pi.1 hg b) a
    exact (h1.add h2).div_const 2
  have hBA : ∀ x ∈ U₁, 0 ≤ (x - q) 0 → (A x).IsHermitian → B x = A x := by
    intro x hx hx0 hH
    have hgx : g x = f x := hEq ⟨hx, hx0⟩
    ext a b
    have hs : A x b a = A x a b := by
      have := congrArg (fun M : Mat₂ => M a b) hH
      simpa only [Matrix.conjTranspose_apply, star_trivial] using this
    simp only [B, Matrix.of_apply, hgx, f, hs]
    ring
  have hq0 : 0 ≤ (q - q) 0 := by simp
  have hBq : B q = A q := hBA q hq₁ hq0 hpos.isHermitian
  have hcont : ∀ a b, ContinuousOn (fun x => B x a b) U₁ := fun a b => (hB a b).continuousOn
  have hdetc : ContinuousOn (fun x => (B x).det) U₁ := by
    simp only [Matrix.det_fin_two]
    exact ((hcont 0 0).mul (hcont 1 1)).sub ((hcont 0 1).mul (hcont 1 0))
  let U := U₁ ∩ ((fun x => B x 0 0) ⁻¹' Ioi 0 ∩ (fun x => (B x).det) ⁻¹' Ioi 0)
  have hUo : IsOpen U := by
    have h1 := (hcont 0 0).isOpen_inter_preimage hU₁ (isOpen_Ioi (a := (0:ℝ)))
    have h2 := hdetc.isOpen_inter_preimage hU₁ (isOpen_Ioi (a := (0:ℝ)))
    have : U = (U₁ ∩ (fun x => B x 0 0) ⁻¹' Ioi 0) ∩ (U₁ ∩ (fun x => (B x).det) ⁻¹' Ioi 0) := by
      ext x; simp only [U, mem_inter_iff]; tauto
    rw [this]; exact h1.inter h2
  have hpd := hpos
  rw [← hBq] at hpd
  refine ⟨U, hUo, ⟨hq₁, ?_, ?_⟩, fun x hx => hU₁R hx.1, B, fun a b => (hB a b).mono inter_subset_left, ?_,
    fun x hx => hBA x hx.1⟩
  · show 0 < B q 0 0
    have := hpd.diag_pos (i := 0)
    simpa using this
  · exact hpd.det_pos
  · intro x hx
    refine posDef_of_mat₂ ?_ hx.2.1 hx.2.2
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, B, Matrix.of_apply]
    ring

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_contDiffOn_smoothChartExtension
#print axioms PLaplaceGenus.exists_posDef_matrix_extension
