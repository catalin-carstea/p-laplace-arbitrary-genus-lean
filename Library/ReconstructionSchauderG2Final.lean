import ReconstructionSchauderG2Glue5

/-!
# Reconstruction, premise G2: proof

`reconstructionFlatNondivergenceTangentialPremise_holds` proves the tangential premise by
localisation: with `δ` small, the centre `x₀ = q₀ - min(q₀₀, δ) e₀` lies on the true face (if
`q₀` is near it) or on an auxiliary face at height `q₀₀ - δ`; the cutoff `η` is a smooth bump at
`q₀` of radii `δ/4 < δ/2`; `U = η (u - ψ)` vanishes on the (true or auxiliary) face, its Hessian
vanishes off `ball x₀ (2δ)`, and it solves the localised equation (`rb_localized_equation`) with
symmetrised, uniformly elliptic coefficients. `rb_tangential_core_shift` gives `∂₁∂ᵢU ∈ C^{1,γ}`
near `x₀`, hence `∂ᵢv₁ ∈ C^{1,γ}` on `rrClosedPatch q₀ (δ/8)`, where `η = 1`.

`reconstructionFlatNondivergenceSchauderPremise_holds` then follows by
`reconstructionFlatNondivergenceSchauderPremise_of_tangential`.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology ContDiff

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rb_centre_apply (q₀ : E) (m : ℝ) :
    (q₀ - m • (EuclideanSpace.single 0 1 : E)) 0 = q₀ 0 - m := by
  simp

theorem rb_centre_dist (q₀ : E) {m : ℝ} (hm : 0 ≤ m) :
    dist (q₀ - m • (EuclideanSpace.single 0 1 : E)) q₀ = m := by
  rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, PiLp.norm_single, norm_one,
    mul_one, Real.norm_eq_abs, abs_of_nonneg hm]

set_option maxHeartbeats 1000000 in
/-- **The tangential premise** (ours; standard, cf. Gilbarg–Trudinger Lemma 6.18). -/
theorem reconstructionFlatNondivergenceTangentialPremise_holds :
    ReconstructionFlatNondivergenceTangentialPremise := by
  intro γ hγ hγ1 q₀ R hq₀ hR a f u ψ v ha hpos hf hψ hu hdu hv hface heq
  have hSu := rb_uniqueDiffOn_rrClosedPatch hq₀ hR
  have hSc := rb_convex_rrClosedPatch q₀ R
  have hSk := rb_isCompact_rrClosedPatch q₀ R
  have hD := rb_rrClosedPatch_diam (q₀ := q₀) (R := R)
  have hq₀K : q₀ ∈ rrClosedPatch q₀ R := ⟨mem_closedBall_self hR.le, hq₀⟩
  -- symmetrised coefficients and their constants
  have haS := rb_RBHolderC_rbSym hSu ha
  obtain ⟨Ka, Ka1, Ma1, hKa⟩ := rb_entries_constants hSc hD hγ1.le haS
  have hAc : ContinuousOn (fun x => rbSym (a x)) (rrClosedPatch q₀ R) := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    exact ((haS i j).contDiffOn hSu hγ).continuousOn
  obtain ⟨lam, Lam, hlam, hLam, hell⟩ := rb_exists_ellipticity hSk ⟨q₀, hq₀K⟩ hAc
    (fun x hx ξ hξ => by rw [rbSym_quadratic]; exact hpos x hx ξ hξ)
  obtain ⟨r₀, hr₀, hcore⟩ := rb_tangential_core_shift hγ hγ1 hlam hLam Ka
  -- radii
  have hsl : 0 < √lam := Real.sqrt_pos.2 hlam
  have hsL : 0 < √Lam := Real.sqrt_pos.2 hLam
  obtain ⟨rc, hrc⟩ : ∃ rc, rc = min r₀ (R / (4 * √Lam + √lam)) := ⟨_, rfl⟩
  have hrc0 : 0 < rc := by rw [hrc]; exact lt_min hr₀ (by positivity)
  have hrcr₀ : rc ≤ r₀ := hrc ▸ min_le_left _ _
  have hrcR : (4 * √Lam + √lam) * rc ≤ R := by
    have h := hrc ▸ min_le_right r₀ (R / (4 * √Lam + √lam))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = √lam * rc / 8 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hbudget : 4 * √Lam * rc + 2 * δ ≤ R := by
    rw [hδ]
    nlinarith
  have hLrc : 0 < √Lam * rc := mul_pos hsL hrc0
  obtain ⟨m, hm⟩ : ∃ m, m = min (q₀ 0) δ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ le_min hq₀ hδ0.le
  have hmδ : m ≤ δ := hm ▸ min_le_right _ _
  have hmq : m ≤ q₀ 0 := hm ▸ min_le_left _ _
  have hmcases : m = q₀ 0 ∨ m = δ := by
    rcases le_total (q₀ 0) δ with h | h
    · left; rw [hm, min_eq_left h]
    · right; rw [hm, min_eq_right h]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : E, x₀ = q₀ - m • (EuclideanSpace.single 0 1 : E) := ⟨_, rfl⟩
  have hx₀0 : x₀ 0 = q₀ 0 - m := by rw [hx₀]; exact rb_centre_apply q₀ m
  have hx₀q : dist x₀ q₀ = m := by rw [hx₀]; exact rb_centre_dist q₀ hm0
  have hx₀K : x₀ ∈ rrClosedPatch q₀ R := by
    refine ⟨mem_closedBall.2 (by rw [hx₀q]; linarith [hLrc]), ?_⟩
    change 0 ≤ x₀ 0
    rw [hx₀0]
    linarith
  -- the cutoff
  let η : ContDiffBump q₀ := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hηs : ContDiff ℝ ∞ (η : E → ℝ) := η.contDiff
  obtain ⟨dU, D2U, G, DG, K0, M0, M1, KG, MG, hU, hdU, hK0, hM0, hM1, hG, hKG, hMG, hEq, hsupp,
    hone⟩ := rb_localized_equation hγ hγ1 hq₀ hR ha hf hψ hu hdu hv heq hηs
  -- geometry of the core
  have hBK : ball x₀ (√Lam * (4 * rc)) ∩ {x : E | x₀ 0 ≤ x 0} ⊆ rrClosedPatch q₀ R := by
    intro x hx
    refine ⟨mem_closedBall.2 ?_, ?_⟩
    · have h1 := mem_ball.1 hx.1
      have := dist_triangle x x₀ q₀
      linarith
    · change 0 ≤ x 0
      have : x₀ 0 ≤ x 0 := hx.2
      linarith
  have hshift : ∀ x ∈ ball x₀ (√Lam * (4 * rc)) ∩ {x : E | x₀ 0 ≤ x 0}, ∀ t ∈ Icc 0 δ,
      x + t • e 1 ∈ rrClosedPatch q₀ R := by
    intro x hx t ht
    refine ⟨mem_closedBall.2 ?_, ?_⟩
    · have h1 := mem_ball.1 hx.1
      have h2 := dist_triangle (x + t • e 1) x q₀
      have h3 := dist_triangle x x₀ q₀
      rw [rb_dist_shift, abs_of_nonneg ht.1] at h2
      linarith [ht.2]
    · change 0 ≤ (x + t • e 1) 0
      rw [rb_shift_coord]
      have : x₀ 0 ≤ x 0 := hx.2
      linarith
  have hcol := hcore rc hrc0 hrcr₀ x₀ (rrClosedPatch q₀ R) δ hδ0 hshift (fun x => rbSym (a x))
    (fun x i j => fderivWithin ℝ (fun y => rbSym (a y) i j) (rrClosedPatch q₀ R) x) Ka1 Ma1
    (fun y => η y * (u y - ψ y)) dU D2U K0 M0 M1 G DG KG MG (2 * δ)
    (rbSym_isHermitian _) (fun y => (hell x₀ hx₀K y).1) (fun y => (hell x₀ hx₀K y).2)
    (fun i j => ((hKa i j).1).mono hBK) (fun x hx i j => (hKa i j).2.1 x hx)
    (fun i j => (hKa i j).2.2.1) (fun x hx i j => (hKa i j).2.2.2 x hx) hU hdU hK0 hM0 hM1
    (by
      intro x hxK hx0
      rcases hmcases with h | h
      · have hx00 : x 0 = 0 := by rw [hx0, hx₀0, h, sub_self]
        rw [hface x hxK hx00, sub_self, mul_zero]
      · have hxq : δ / 2 ≤ dist x q₀ := by
          have := rb_coord_dist x q₀ 0
          rw [hx0, hx₀0, h, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0] at this
          linarith
        have : (η : E → ℝ) x = 0 := by
          rw [← Function.notMem_support, η.support_eq]
          exact fun hb => (not_lt.2 hxq) (mem_ball.1 hb)
        rw [this, zero_mul])
    (by positivity) (by rw [hδ]; linarith)
    (by
      intro x hxK hρ
      apply hsupp x hxK
      rw [η.tsupport_eq]
      intro hb
      have h1 := mem_closedBall.1 hb
      have h2 := dist_triangle x q₀ x₀
      rw [dist_comm q₀ x₀, hx₀q] at h2
      change δ / 2 ≥ dist x q₀ at h1
      linarith)
    hG hKG hMG hEq
  -- the final patch
  refine ⟨δ / 8, by positivity, by linarith [hLrc], ?_⟩
  have hδR : δ / 8 ≤ R := by linarith [hLrc]
  have hPS : rrClosedPatch q₀ (δ / 8) ⊆ closedBall x₀ (√lam * rc) ∩ {x : E | x₀ 0 ≤ x 0} := by
    intro x hx
    have hxq := mem_closedBall.1 hx.1
    refine ⟨mem_closedBall.2 ?_, ?_⟩
    · have := dist_triangle x q₀ x₀
      rw [dist_comm q₀ x₀, hx₀q] at this
      have : δ * 8 = √lam * rc := by rw [hδ]; ring
      linarith
    · change x₀ 0 ≤ x 0
      rw [hx₀0]
      have hx0 : 0 ≤ x 0 := hx.2
      rcases hmcases with h | h
      · rw [h, sub_self]; exact hx0
      · have := rb_coord_dist x q₀ 0
        rw [abs_le] at this
        rw [h]
        linarith [this.1]
  have hPK : rrClosedPatch q₀ (δ / 8) ⊆ rrClosedPatch q₀ R := fun x hx =>
    ⟨closedBall_subset_closedBall hδR hx.1, hx.2⟩
  have hSuP := rb_uniqueDiffOn_rrClosedPatch hq₀ (show 0 < δ / 8 by positivity)
  have hψ2 : ContDiffOn ℝ ∞ (fderivWithin ℝ (fderivWithin ℝ ψ (rrClosedPatch q₀ R))
      (rrClosedPatch q₀ R)) (rrClosedPatch q₀ R) :=
    (hψ.fderivWithin hSu (m := ∞) (by simp)).fderivWithin hSu (by simp)
  have hψC : RBHolderC γ (rrClosedPatch q₀ (δ / 8)) 1 (E →L[ℝ] E →L[ℝ] ℝ)
      (fderivWithin ℝ (fderivWithin ℝ ψ (rrClosedPatch q₀ R)) (rrClosedPatch q₀ R)) :=
    rb_RBHolderC_of_contDiffOn hSuP (rb_convex_rrClosedPatch q₀ (δ / 8))
      (rb_isCompact_rrClosedPatch q₀ (δ / 8)) rb_rrClosedPatch_diam hγ1.le 1 (hψ2.mono hPK)
  refine rb_RBHolderC_two_of_columns hq₀ (by positivity) hδR hv hγ1.le fun i => ?_
  have h1 := (hcol i).subset hPS hSuP
  have h2 := RBHolderC.clm hSuP
    ((ContinuousLinearMap.apply ℝ ℝ (e i)).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) (e 1)))
    hψC
  refine (h1.add hSuP h2).congr fun x hx => ?_
  have hη1 : ∀ᶠ y in 𝓝 x, (η : E → ℝ) y = 1 := by
    have hb : ball q₀ (δ / 4) ∈ 𝓝 x := isOpen_ball.mem_nhds
      (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hx.1) (by linarith)))
    filter_upwards [hb] with y hy
    exact η.one_of_mem_closedBall (ball_subset_closedBall hy)
  have := hone x (hPK hx) hη1 i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [this]
  ring

/-- **Premise G2 holds.** -/
theorem reconstructionFlatNondivergenceSchauderPremise_holds :
    ReconstructionFlatNondivergenceSchauderPremise :=
  reconstructionFlatNondivergenceSchauderPremise_of_tangential
    reconstructionFlatNondivergenceTangentialPremise_holds

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_centre_apply
#print axioms PLaplaceGenus.rb_centre_dist
#print axioms PLaplaceGenus.reconstructionFlatNondivergenceTangentialPremise_holds
#print axioms PLaplaceGenus.reconstructionFlatNondivergenceSchauderPremise_holds
