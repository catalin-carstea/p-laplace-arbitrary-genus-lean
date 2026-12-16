import GNSpineGraph

/-!
# Spines, IV: the two sides of a regular curve in the plane

Near a point `p = c t₀` where the curve `c` is strictly differentiable with nonzero velocity,
and where a set `L` coincides with an injective piece of `c`, the complement of `L` has exactly
two local sides: the map `Φ (t, s) = c t + s • w` (with `w` the velocity turned by a right angle)
is a local homeomorphism at `(t₀, 0)` by the inverse function theorem, carrying a small square
onto an open neighbourhood `U` of `p`, the axis `s = 0` onto `L ∩ U`, and the two half-squares
onto connected sets `Ap, Am ⊆ Lᶜ` accumulating at `p` and covering `U \ L`
(`exists_two_sides_planar`).

This is the local input for `GNSpineFaces`: an interior point of an edge lies on the closure of
a face, and the faces on the two sides of an edge are adjacent across it.
-/

noncomputable section
open Set Function Topology Metric Filter
open scoped Manifold ContDiff

local notation "EM" => EuclideanSpace ℝ (Fin 2)

namespace PLaplaceGenus.GNIntegrate

/-- The vector `v` turned by a right angle. -/
def perpVec (v : EM) : EM := EuclideanSpace.single 0 (-(v 1)) + EuclideanSpace.single 1 (v 0)

theorem perpVec_apply_zero (v : EM) : perpVec v 0 = -(v 1) := by simp [perpVec]

theorem perpVec_apply_one (v : EM) : perpVec v 1 = v 0 := by simp [perpVec]

/-- The linear map `(a, b) ↦ a • v + b • perpVec v`. -/
def frameMap (v : EM) : (ℝ × ℝ) →L[ℝ] EM :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (perpVec v)

theorem frameMap_apply (v : EM) (q : ℝ × ℝ) : frameMap v q = q.1 • v + q.2 • perpVec v := by
  simp [frameMap]

theorem frameMap_injective {v : EM} (hv : v ≠ 0) : Injective (frameMap v) := by
  have hn : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h
    apply hv
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  refine (injective_iff_map_eq_zero (frameMap v)).mpr ?_
  rintro ⟨a, b⟩ h
  have h0 := congrArg (fun x : EM => x 0) h
  have h1 := congrArg (fun x : EM => x 1) h
  simp only [frameMap_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, perpVec_apply_zero, perpVec_apply_one, PiLp.zero_apply] at h0 h1
  have ha : a * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h0 + v 1 * h1
  have hb : b * (v 0 ^ 2 + v 1 ^ 2) = 0 := by linear_combination v 0 * h1 - v 1 * h0
  simp only [Prod.mk_eq_zero]
  exact ⟨(mul_eq_zero.mp ha).resolve_right hn, (mul_eq_zero.mp hb).resolve_right hn⟩

/-- The frame as a continuous linear equivalence. -/
def frameEquiv {v : EM} (hv : v ≠ 0) : (ℝ × ℝ) ≃L[ℝ] EM :=
  ((frameMap v : (ℝ × ℝ) →ₗ[ℝ] EM).linearEquivOfInjective (frameMap_injective hv)
    (by simp)).toContinuousLinearEquiv

theorem coe_frameEquiv {v : EM} (hv : v ≠ 0) :
    ((frameEquiv hv : (ℝ × ℝ) ≃L[ℝ] EM) : (ℝ × ℝ) →L[ℝ] EM) = frameMap v := by
  ext q <;> rfl

/-- **The two sides of a regular curve.** Let `c` be strictly differentiable at `t₀` with
nonzero velocity, continuous and injective on `[t₀ - δ, t₀ + δ]` with values in `L` there, and
suppose that near `p = c t₀` (inside `N`) the set `L` consists of points of this piece. Then
there are connected sets `Ap, Am ⊆ N \ L` with `p` in both closures, and an open neighbourhood
`U ⊆ N` of `p` with `U \ L ⊆ Ap ∪ Am`. -/
theorem exists_two_sides_planar {c : ℝ → EM} {t₀ δ : ℝ} {v : EM} (hc : HasStrictDerivAt c v t₀)
    (hv : v ≠ 0) (hδ : 0 < δ) (hcont : ContinuousOn c (Icc (t₀ - δ) (t₀ + δ)))
    (hinj : InjOn c (Icc (t₀ - δ) (t₀ + δ))) {L N : Set EM} (hN : N ∈ 𝓝 (c t₀))
    (hcL : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), c t ∈ L)
    (hLN : L ∩ N ⊆ c '' Icc (t₀ - δ) (t₀ + δ)) :
    ∃ Ap Am U : Set EM, IsPreconnected Ap ∧ IsPreconnected Am ∧
      Ap ⊆ N \ L ∧ Am ⊆ N \ L ∧ c t₀ ∈ closure Ap ∧ c t₀ ∈ closure Am ∧
      IsOpen U ∧ c t₀ ∈ U ∧ U ⊆ N ∧ U \ L ⊆ Ap ∪ Am := by
  -- the local frame map and its inverse-function-theorem chart
  let Φ : ℝ × ℝ → EM := fun q => c q.1 + q.2 • perpVec v
  have hΦ : HasStrictFDerivAt Φ ((frameEquiv hv : (ℝ × ℝ) ≃L[ℝ] EM) : (ℝ × ℝ) →L[ℝ] EM)
      (t₀, 0) := by
    rw [coe_frameEquiv]
    have h1 : HasStrictFDerivAt (fun q : ℝ × ℝ => c q.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) (t₀, 0) := by
      have := hc.hasStrictFDerivAt.comp (t₀, 0) (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := (t₀, (0:ℝ))))
      convert this using 1
      ext q <;> simp
    have h2 : HasStrictFDerivAt (fun q : ℝ × ℝ => q.2 • perpVec v)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (perpVec v)) (t₀, 0) := by
      have := (hasStrictFDerivAt_snd (𝕜 := ℝ) (p := (t₀, (0:ℝ)))).smul_const (perpVec v)
      convert this using 1
    exact h1.add h2
  let h := hΦ.toOpenPartialHomeomorph Φ
  have hh : (h : ℝ × ℝ → EM) = Φ := hΦ.toOpenPartialHomeomorph_coe
  have hsrc : ((t₀, 0) : ℝ × ℝ) ∈ h.source := hΦ.mem_toOpenPartialHomeomorph_source
  have hΦ0 : Φ (t₀, 0) = c t₀ := by simp [Φ]
  have hΦt (t : ℝ) : Φ (t, 0) = c t := by simp [Φ]
  -- a square inside the source
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.mp h.open_source _ hsrc
  let r₁ := min r δ
  have hr₁ : 0 < r₁ := lt_min hr hδ
  -- the far part of the piece stays away from `p`
  let C : Set EM := c '' (Icc (t₀ - δ) (t₀ - r₁ / 2) ∪ Icc (t₀ + r₁ / 2) (t₀ + δ))
  have hCsub : Icc (t₀ - δ) (t₀ - r₁ / 2) ∪ Icc (t₀ + r₁ / 2) (t₀ + δ) ⊆ Icc (t₀ - δ) (t₀ + δ) := by
    have : r₁ ≤ δ := min_le_right _ _
    rintro t (ht | ht) <;> constructor <;> linarith [ht.1, ht.2]
  have hCc : IsClosed C :=
    ((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hcont.mono hCsub)).isClosed
  have hpC : c t₀ ∉ C := by
    rintro ⟨t, ht, hct⟩
    have ht₀ : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
    have := hinj (hCsub ht) ht₀ hct
    subst this
    rcases ht with ht | ht <;> linarith [ht.1, ht.2]
  obtain ⟨ρ₁, hρ₁, hρ₁C⟩ := Metric.isOpen_iff.mp hCc.isOpen_compl _ hpC
  obtain ⟨ρ₂, hρ₂, hρ₂N⟩ := Metric.mem_nhds_iff.mp hN
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  -- points of `L` near `p` lie on the near part of the piece
  have hnear : ∀ y ∈ ball (c t₀) ρ, y ∈ L → ∃ t, |t - t₀| < r₁ / 2 ∧ c t = y := by
    intro y hy hyL
    obtain ⟨t, ht, rfl⟩ := hLN ⟨hyL, hρ₂N (ball_subset_ball (min_le_right _ _) hy)⟩
    refine ⟨t, ?_, rfl⟩
    by_contra hfar
    apply hρ₁C (ball_subset_ball (min_le_left _ _) hy)
    refine ⟨t, ?_, rfl⟩
    rcases le_or_gt t t₀ with hle | hlt
    · left
      refine ⟨ht.1, ?_⟩
      rw [abs_of_nonpos (by linarith)] at hfar
      linarith
    · right
      refine ⟨?_, ht.2⟩
      rw [abs_of_pos (by linarith)] at hfar
      linarith
  -- continuity of `Φ` at the centre
  have hΦc : ContinuousAt Φ (t₀, 0) := by
    rw [← hh]; exact h.continuousAt hsrc
  obtain ⟨r₂, hr₂, hr₂Φ⟩ := Metric.continuousAt_iff.mp hΦc ρ hρ
  let r₃ := min r₂ r₁
  have hr₃ : 0 < r₃ := lt_min hr₂ hr₁
  have hr₃r : r₃ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hr₃δ : r₃ ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  let B : Set (ℝ × ℝ) := ball (t₀, 0) r₃
  have hBsrc : B ⊆ h.source := (ball_subset_ball hr₃r).trans hrs
  have hBρ : ∀ q ∈ B, Φ q ∈ ball (c t₀) ρ := by
    intro q hq
    have := hr₂Φ (lt_of_lt_of_le hq (min_le_left _ _))
    rwa [hΦ0] at this
  have hBt : ∀ q ∈ B, |q.1 - t₀| < r₃ := by
    intro q hq
    have := (Prod.dist_eq (x := q) (y := (t₀, 0)) ▸ hq : max (dist q.1 t₀) (dist q.2 0) < r₃)
    exact lt_of_le_of_lt (le_max_left _ _) (by simpa [Real.dist_eq] using this)
  have hΦon : ContinuousOn Φ B := by rw [← hh]; exact h.continuousOn.mono hBsrc
  -- the axis goes to `L`, the rest avoids `L`
  have hoff : ∀ q ∈ B, q.2 ≠ 0 → Φ q ∉ L := by
    intro q hq hq2 hL
    obtain ⟨t, ht, hct⟩ := hnear _ (hBρ q hq) hL
    have htB : ((t, 0) : ℝ × ℝ) ∈ h.source := by
      apply hrs
      rw [mem_ball, Prod.dist_eq]
      simp only [dist_self, Real.dist_eq]
      rw [max_eq_left (abs_nonneg _)]
      exact lt_of_lt_of_le ht (by linarith [min_le_left r δ, hr₁])
    have := h.injOn htB (hBsrc hq) (by rw [hh, hΦt]; exact hct)
    exact hq2 (congrArg Prod.snd this).symm
  have hBN : ∀ q ∈ B, Φ q ∈ N := fun q hq =>
    hρ₂N (ball_subset_ball (min_le_right _ _) (hBρ q hq))
  -- the two half-squares
  let Bp : Set (ℝ × ℝ) := B ∩ {q | 0 < q.2}
  let Bm : Set (ℝ × ℝ) := B ∩ {q | q.2 < 0}
  have hcvx_p : Convex ℝ Bp :=
    (convex_ball _ _).inter (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  have hcvx_m : Convex ℝ Bm :=
    (convex_ball _ _).inter (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  have hclos : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ((t₀, 0) : ℝ × ℝ) ∈ closure (B ∩ {q | 0 < σ * q.2}) := by
    intro σ hσ
    rw [Metric.mem_closure_iff]
    intro ε hε
    let s := min ε r₃ / 2
    have hs : 0 < s := by positivity
    have hsε : s < ε := by
      have := min_le_left ε r₃; simp only [s]; linarith
    have hsr : s < r₃ := by
      have := min_le_right ε r₃; simp only [s]; linarith
    refine ⟨(t₀, σ * s), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball, Prod.dist_eq]
      rcases hσ with rfl | rfl <;> simp [abs_of_pos hs, hsr, hr₃]
    · rcases hσ with rfl | rfl <;> simp [hs]
    · rw [Prod.dist_eq]
      rcases hσ with rfl | rfl <;> simp [Real.dist_eq, abs_of_pos hs, hsε, hε]
  have hBp : Bp = B ∩ {q | 0 < (1 : ℝ) * q.2} := by simp [Bp]
  have hBm : Bm = B ∩ {q | 0 < (-1 : ℝ) * q.2} := by
    ext q
    simp only [Bm, mem_inter_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      change (0 : ℝ) < -1 * q.2
      change q.2 < 0 at h2
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      change (0 : ℝ) < -1 * q.2 at h2
      change q.2 < 0
      linarith
  refine ⟨Φ '' Bp, Φ '' Bm, h '' B, hcvx_p.isPreconnected.image _ (hΦon.mono inter_subset_left),
    hcvx_m.isPreconnected.image _ (hΦon.mono inter_subset_left), ?_, ?_, ?_, ?_,
    h.isOpen_image_of_subset_source isOpen_ball hBsrc, ⟨(t₀, 0), mem_ball_self hr₃, by
      rw [hh, hΦ0]⟩, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hBN q hq.1, hoff q hq.1 (ne_of_gt hq.2)⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨hBN q hq.1, hoff q hq.1 (ne_of_lt hq.2)⟩
  · rw [← hΦ0]
    exact mem_closure_image hΦc (hBp ▸ hclos 1 (Or.inl rfl))
  · rw [← hΦ0]
    exact mem_closure_image hΦc (hBm ▸ hclos (-1) (Or.inr rfl))
  · rintro _ ⟨q, hq, rfl⟩
    rw [hh]
    exact hBN q hq
  · rintro _ ⟨⟨q, hq, rfl⟩, hnot⟩
    rw [hh] at hnot ⊢
    rcases lt_trichotomy q.2 0 with hneg | hzero | hpos
    · exact Or.inr ⟨q, ⟨hq, hneg⟩, rfl⟩
    · exfalso
      apply hnot
      have hq' : q = (q.1, 0) := Prod.ext rfl hzero
      rw [hq', hΦt]
      apply hcL
      have := hBt q hq
      rw [abs_lt] at this
      constructor <;> linarith
    · exact Or.inl ⟨q, ⟨hq, hpos⟩, rfl⟩

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.perpVec_apply_zero
#print axioms PLaplaceGenus.GNIntegrate.frameMap_injective
#print axioms PLaplaceGenus.GNIntegrate.coe_frameEquiv
#print axioms PLaplaceGenus.GNIntegrate.exists_two_sides_planar
