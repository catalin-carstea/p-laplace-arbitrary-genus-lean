import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# A deformation of a real inner product space onto a star

For a finite set `s` and a centre `c₀` such that the segments `[c₀, c]`, `c ∈ s`, pairwise meet
only at `c₀`, let `L = ⋃ c ∈ s, [c₀, c]`. With the unit directions `u c` of `c - c₀` and a small
`η > 0`, the map

  `ρ y = c₀ + ∑ c, min ‖c - c₀‖ (max 0 ((⟪y - c₀, u c⟫ - (1 - η) ‖y - c₀‖) / η)) • u c`

is a retraction onto `L` (at most one coefficient is nonzero), and the straight-line homotopy
`H (t, y) = y + t • (ρ y - y)` fixes `L` pointwise, ends in `L`, and does not enter `L` before time
`1` from a point outside `L` (`exists_star_deformation`).
-/

noncomputable section
open Set Function Filter Topology unitInterval RealInnerProductSpace
open scoped Classical

namespace PLaplaceGenus.GNIntegrate.StarHomotopy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit direction of `c - c₀`. -/
def dir (c₀ c : E) : E := ‖c - c₀‖⁻¹ • (c - c₀)

theorem norm_dir {c₀ c : E} (h : c ≠ c₀) : ‖dir c₀ c‖ = 1 := by
  rw [dir, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h))]

theorem inner_dir_self {c₀ c : E} (h : c ≠ c₀) : ⟪dir c₀ c, dir c₀ c⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_dir h]
  norm_num

theorem sub_eq_smul_dir {c₀ c : E} (h : c ≠ c₀) : c - c₀ = ‖c - c₀‖ • dir c₀ c := by
  rw [dir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (sub_ne_zero.2 h)), one_smul]

theorem mem_segment_iff_dir {c₀ c p : E} (h : c ≠ c₀) :
    p ∈ segment ℝ c₀ c ↔ ∃ b, 0 ≤ b ∧ b ≤ ‖c - c₀‖ ∧ p = c₀ + b • dir c₀ c := by
  have hR : 0 < ‖c - c₀‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  have hcu := sub_eq_smul_dir h
  generalize ‖c - c₀‖ = R at hR hcu ⊢
  generalize dir c₀ c = u at hcu ⊢
  rw [segment_eq_image', hcu]
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    refine ⟨θ * R, by positivity, by nlinarith, ?_⟩
    show c₀ + θ • R • u = _
    rw [smul_smul]
  · rintro ⟨b, hb0, hbR, rfl⟩
    refine ⟨b / R, ⟨by positivity, (div_le_one hR).2 hbR⟩, ?_⟩
    simp only [smul_smul, div_mul_cancel₀ b hR.ne']

/-- The coefficient of the direction of `c` in the retraction. -/
def coef (c₀ : E) (η : ℝ) (c v : E) : ℝ :=
  min ‖c - c₀‖ (max 0 ((⟪v, dir c₀ c⟫ - (1 - η) * ‖v‖) / η))

/-- The retraction onto the star. -/
def starRetract (s : Finset E) (c₀ : E) (η : ℝ) (y : E) : E :=
  c₀ + ∑ c ∈ s.filter (· ≠ c₀), coef c₀ η c (y - c₀) • dir c₀ c

/-- The straight-line homotopy to the retraction. -/
def starDeform (s : Finset E) (c₀ : E) (η : ℝ) : C(I × E, E) where
  toFun q := q.2 + (q.1 : ℝ) • (starRetract s c₀ η q.2 - q.2)
  continuous_toFun := by
    unfold starRetract coef
    fun_prop

section Coef

variable {c₀ : E} {η : ℝ}

theorem coef_nonneg (c v : E) : 0 ≤ coef c₀ η c v := le_min (norm_nonneg _) (le_max_left _ _)

theorem coef_le (c v : E) : coef c₀ η c v ≤ ‖c - c₀‖ := min_le_left _ _

theorem coef_pos {c v : E} (hη : 0 < η) (h : 0 < coef c₀ η c v) :
    (1 - η) * ‖v‖ < ⟪v, dir c₀ c⟫ := by
  have h1 := h.trans_le (min_le_right _ _)
  rcases le_or_gt ((⟪v, dir c₀ c⟫ - (1 - η) * ‖v‖) / η) 0 with h2 | h2
  · rw [max_eq_left h2] at h1
    exact absurd h1 (lt_irrefl 0)
  · have := (div_pos_iff_of_pos_right hη).1 h2
    linarith

theorem coef_ray {c : E} (hc : c ≠ c₀) (hη : 0 < η) {r : ℝ} (hr : 0 ≤ r) :
    coef c₀ η c (r • dir c₀ c) = min ‖c - c₀‖ r := by
  have h1 : ⟪r • dir c₀ c, dir c₀ c⟫ = r := by
    rw [real_inner_smul_left, inner_dir_self hc, mul_one]
  have h2 : ‖r • dir c₀ c‖ = r := by
    rw [norm_smul, norm_dir hc, mul_one, Real.norm_of_nonneg hr]
  rw [coef, h1, h2]
  congr 1
  have : (r - (1 - η) * r) / η = r := by field_simp; ring
  rw [this, max_eq_right hr]

theorem coef_ray_other {c c' : E} (hη : 0 < η) (hsep : ⟪dir c₀ c, dir c₀ c'⟫ ≤ 1 - 4 * η)
    {r : ℝ} (hr : 0 ≤ r) (hc : c ≠ c₀) : coef c₀ η c' (r • dir c₀ c) = 0 := by
  have h1 : ⟪r • dir c₀ c, dir c₀ c'⟫ = r * ⟪dir c₀ c, dir c₀ c'⟫ := real_inner_smul_left _ _ _
  have h2 : ‖r • dir c₀ c‖ = r := by
    rw [norm_smul, norm_dir hc, mul_one, Real.norm_of_nonneg hr]
  have h3 : (⟪r • dir c₀ c, dir c₀ c'⟫ - (1 - η) * ‖r • dir c₀ c‖) / η ≤ 0 := by
    rw [h1, h2]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hη.le
    nlinarith
  rw [coef, max_eq_left h3, min_eq_right (norm_nonneg _)]

/-- Two directions with positive coefficients at the same point are equal. -/
theorem coef_unique {c c' v : E} (hc : c ≠ c₀) (hc' : c' ≠ c₀) (hη : 0 < η)
    (hsep : c ≠ c' → ⟪dir c₀ c, dir c₀ c'⟫ ≤ 1 - 4 * η)
    (h : 0 < coef c₀ η c v) (h' : 0 < coef c₀ η c' v) : c = c' := by
  by_contra hne
  have hs := hsep hne
  have p1 := coef_pos hη h
  have p2 := coef_pos hη h'
  set u := dir c₀ c
  set u' := dir c₀ c'
  set n := ‖v‖
  have hu : ‖u‖ = 1 := norm_dir hc
  have hu' : ‖u'‖ = 1 := norm_dir hc'
  have hn : 0 < n := by
    rcases (norm_nonneg v).eq_or_lt with h0 | h0
    · have hv : v = 0 := norm_eq_zero.1 h0.symm
      rw [hv, inner_zero_left] at p1
      have hn0 : n = 0 := h0.symm
      rw [hn0] at p1
      linarith
    · exact h0
  have hA : ‖n • u - v‖ ^ 2 = 2 * n ^ 2 - 2 * n * ⟪v, u⟫ := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm, hu,
      Real.norm_of_nonneg hn.le]
    ring
  have hB : ‖n • u' - v‖ ^ 2 = 2 * n ^ 2 - 2 * n * ⟪v, u'⟫ := by
    rw [norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm, hu',
      Real.norm_of_nonneg hn.le]
    ring
  have hAB : ‖(n • u - v) - (n • u' - v)‖ ^ 2 = n ^ 2 * (2 - 2 * ⟪u, u'⟫) := by
    rw [sub_sub_sub_cancel_right, ← smul_sub, norm_smul, mul_pow, norm_sub_sq_real, hu, hu',
      Real.norm_of_nonneg hn.le]
    ring
  have hpar := parallelogram_law_with_norm ℝ (n • u - v) (n • u' - v)
  have hsq := sq_nonneg ‖(n • u - v) + (n • u' - v)‖
  have q1 : n * ((1 - η) * n) < n * ⟪v, u⟫ := mul_lt_mul_of_pos_left p1 hn
  have q2 : n * ((1 - η) * n) < n * ⟪v, u'⟫ := mul_lt_mul_of_pos_left p2 hn
  have q3 : n ^ 2 * (8 * η) ≤ n ^ 2 * (2 - 2 * ⟪u, u'⟫) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith

end Coef

section Star

variable {s : Finset E} {c₀ : E} {η : ℝ}

/-- At most one coefficient is positive. -/
theorem sum_cases (hη : 0 < η)
    (hsep : ∀ c ∈ s.filter (· ≠ c₀), ∀ c' ∈ s.filter (· ≠ c₀), c ≠ c' →
      ⟪dir c₀ c, dir c₀ c'⟫ ≤ 1 - 4 * η) (v : E) :
    (∀ c ∈ s.filter (· ≠ c₀), coef c₀ η c v = 0) ∨ ∃ j ∈ s.filter (· ≠ c₀),
      0 < coef c₀ η j v ∧
      ∑ c ∈ s.filter (· ≠ c₀), coef c₀ η c v • dir c₀ c = coef c₀ η j v • dir c₀ j := by
  by_cases h : ∃ j ∈ s.filter (· ≠ c₀), 0 < coef c₀ η j v
  · obtain ⟨j, hj, hjpos⟩ := h
    refine Or.inr ⟨j, hj, hjpos, Finset.sum_eq_single j (fun c hc hcj => ?_) (fun h => absurd hj h)⟩
    have hc0 : coef c₀ η c v = 0 := le_antisymm (not_lt.1 fun hpos => hcj
      (coef_unique (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hj).2 hη (hsep c hc j hj)
        hpos hjpos)) (coef_nonneg _ _)
    rw [hc0, zero_smul]
  · simp only [not_exists, not_and, not_lt] at h
    exact Or.inl fun c hc => le_antisymm (h c hc) (coef_nonneg _ _)

/-- Points of a segment of the star. -/
theorem seg_cases {c p : E} (hc : c ∈ s) (hp : p ∈ segment ℝ c₀ c) :
    p = c₀ ∨ ∃ b, 0 < b ∧ b ≤ ‖c - c₀‖ ∧ c ∈ s.filter (· ≠ c₀) ∧ p = c₀ + b • dir c₀ c := by
  by_cases hcc : c = c₀
  · subst hcc
    rw [segment_same] at hp
    exact Or.inl hp
  · obtain ⟨b, hb0, hbR, rfl⟩ := (mem_segment_iff_dir hcc).1 hp
    rcases hb0.eq_or_lt with h0 | h0
    · left
      rw [← h0, zero_smul, add_zero]
    · exact Or.inr ⟨b, h0, hbR, Finset.mem_filter.2 ⟨hc, hcc⟩, rfl⟩

theorem mem_star_of_dir {c : E} (hc : c ∈ s.filter (· ≠ c₀)) {b : ℝ} (hb0 : 0 ≤ b)
    (hbR : b ≤ ‖c - c₀‖) : c₀ + b • dir c₀ c ∈ ⋃ c ∈ s, segment ℝ c₀ c :=
  mem_iUnion₂.2 ⟨c, (Finset.mem_filter.1 hc).1,
    (mem_segment_iff_dir (Finset.mem_filter.1 hc).2).2 ⟨b, hb0, hbR, rfl⟩⟩

theorem center_mem_star (hs : s.Nonempty) : c₀ ∈ ⋃ c ∈ s, segment ℝ c₀ c := by
  obtain ⟨c, hc⟩ := hs
  exact mem_iUnion₂.2 ⟨c, hc, left_mem_segment ℝ c₀ c⟩

theorem starRetract_mem (hη : 0 < η)
    (hsep : ∀ c ∈ s.filter (· ≠ c₀), ∀ c' ∈ s.filter (· ≠ c₀), c ≠ c' →
      ⟪dir c₀ c, dir c₀ c'⟫ ≤ 1 - 4 * η) (hs : s.Nonempty) (y : E) :
    starRetract s c₀ η y ∈ ⋃ c ∈ s, segment ℝ c₀ c := by
  rcases sum_cases hη hsep (y - c₀) with h | ⟨j, hj, -, hsum⟩
  · rw [starRetract, Finset.sum_eq_zero fun c hc => by rw [h c hc, zero_smul], add_zero]
    exact center_mem_star hs
  · rw [starRetract, hsum]
    exact mem_star_of_dir hj (coef_nonneg _ _) (coef_le _ _)

theorem starRetract_of_mem (hη : 0 < η)
    (hsep : ∀ c ∈ s.filter (· ≠ c₀), ∀ c' ∈ s.filter (· ≠ c₀), c ≠ c' →
      ⟪dir c₀ c, dir c₀ c'⟫ ≤ 1 - 4 * η) {y : E} (hy : y ∈ ⋃ c ∈ s, segment ℝ c₀ c) :
    starRetract s c₀ η y = y := by
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  rcases seg_cases hc hyc with hy0 | ⟨b, hb0, hbR, hcs, rfl⟩
  · rw [hy0, starRetract, sub_self, Finset.sum_eq_zero fun c hc => ?_, add_zero]
    have : coef c₀ η c 0 = 0 := by simp [coef]
    rw [this, zero_smul]
  · rw [starRetract, add_sub_cancel_left, Finset.sum_eq_single c (fun c' hc' hc'c => ?_)
      (fun h => absurd hcs h), coef_ray (Finset.mem_filter.1 hcs).2 hη hb0.le,
      min_eq_right hbR]
    rw [coef_ray_other hη (hsep c hcs c' hc' (Ne.symm hc'c)) hb0.le (Finset.mem_filter.1 hcs).2,
      zero_smul]

theorem starDeform_apply (t : I) (y : E) :
    starDeform s c₀ η (t, y) = y + (t : ℝ) • (starRetract s c₀ η y - y) := rfl

/-- **The deformation does not enter the star before time `1`.** -/
theorem mem_star_of_starDeform_mem (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hsep : ∀ c ∈ s.filter (· ≠ c₀), ∀ c' ∈ s.filter (· ≠ c₀), c ≠ c' →
      ⟪dir c₀ c, dir c₀ c'⟫ ≤ 1 - 4 * η) {t : I} (ht : t < 1) {y : E}
    (hH : starDeform s c₀ η (t, y) ∈ ⋃ c ∈ s, segment ℝ c₀ c) :
    y ∈ ⋃ c ∈ s, segment ℝ c₀ c := by
  have ht1 : (t : ℝ) < 1 := ht
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have hs : s.Nonempty := by
    obtain ⟨c, hc, -⟩ := mem_iUnion₂.1 hH
    exact ⟨c, hc⟩
  set v := y - c₀ with hv
  have hyv : y = c₀ + v := by rw [hv, add_sub_cancel]
  have hP : starDeform s c₀ η (t, y) = c₀ + ((1 - (t : ℝ)) • v +
      (t : ℝ) • ∑ c ∈ s.filter (· ≠ c₀), coef c₀ η c v • dir c₀ c) := by
    rw [starDeform_apply, starRetract, hyv, add_sub_cancel_left]
    simp only [smul_sub, sub_smul, one_smul, smul_add]
    abel
  obtain ⟨c, hc, hHc⟩ := mem_iUnion₂.1 hH
  rcases sum_cases hη hsep v with h0 | ⟨j, hj, hjpos, hsum⟩
  · rw [Finset.sum_eq_zero fun c hc => by rw [h0 c hc, zero_smul], smul_zero, add_zero] at hP
    rw [hP] at hHc
    rcases seg_cases hc hHc with he | ⟨b, hb0, hbR, hcs, he⟩
    · have : (1 - (t : ℝ)) • v = 0 := by simpa using he
      rcases smul_eq_zero.1 this with h | h
      · exact absurd h (by linarith)
      · rw [hyv, h, add_zero]
        exact center_mem_star hs
    · exfalso
      have hv' : v = (b / (1 - t)) • dir c₀ c := by
        have h2 : (1 - (t : ℝ)) • v = b • dir c₀ c := add_left_cancel he
        rw [div_eq_inv_mul, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ (by linarith),
          one_smul]
      have := h0 c hcs
      rw [hv', coef_ray (Finset.mem_filter.1 hcs).2 hη (by
        have : 0 < 1 - (t : ℝ) := by linarith
        positivity)] at this
      have hR : 0 < ‖c - c₀‖ := norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_filter.1 hcs).2)
      have hbt : 0 < b / (1 - t) := div_pos hb0 (by linarith)
      exact absurd this (lt_min hR hbt).ne'
  · rw [hsum, smul_smul] at hP
    set a := coef c₀ η j v with ha
    set u := dir c₀ j with hu
    have hjc : j ≠ c₀ := (Finset.mem_filter.1 hj).2
    have hun : ‖u‖ = 1 := norm_dir hjc
    have huu : ⟪u, u⟫ = 1 := inner_dir_self hjc
    have hvu := coef_pos hη hjpos
    set P := (1 - (t : ℝ)) • v + ((t : ℝ) * a) • u with hPdef
    have hPu : ⟪P, u⟫ = (1 - t) * ⟪v, u⟫ + t * a := by
      rw [hPdef, inner_add_left, real_inner_smul_left, real_inner_smul_left, huu, mul_one]
    have hPn : ‖P‖ ≤ (1 - t) * ‖v‖ + t * a := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, hun, mul_one, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (mul_nonneg ht0 (coef_nonneg _ _))]
    have hPgt : (1 - η) * ‖P‖ < ⟪P, u⟫ := by
      rw [hPu]
      have h1 : (1 - η) * ‖P‖ ≤ (1 - η) * ((1 - t) * ‖v‖ + t * a) :=
        mul_le_mul_of_nonneg_left hPn (by linarith)
      have h2 : (1 - t) * ((1 - η) * ‖v‖) < (1 - t) * ⟪v, u⟫ :=
        mul_lt_mul_of_pos_left hvu (by linarith)
      have h3 : 0 ≤ t * a := mul_nonneg ht0 (coef_nonneg _ _)
      nlinarith
    rw [hP] at hHc
    rcases seg_cases hc hHc with he | ⟨b, hb0, hbR, hcs, he⟩
    · exfalso
      have : P = 0 := by simpa using he
      rw [this, norm_zero, inner_zero_left] at hPgt
      linarith
    · have hPb : P = b • dir c₀ c := add_left_cancel he
      have hcc : c ≠ c₀ := (Finset.mem_filter.1 hcs).2
      have hcj : c = j := by
        by_contra hne
        have hs' := hsep c hcs j hj hne
        rw [hPb, norm_smul, norm_dir hcc, mul_one, Real.norm_of_nonneg hb0.le,
          real_inner_smul_left] at hPgt
        have : 1 - η < ⟪dir c₀ c, dir c₀ j⟫ := by
          by_contra hle
          have hle := not_lt.1 hle
          nlinarith
        linarith
      subst hcj
      -- `v` is a positive multiple of `u`
      have h2 : (1 - (t : ℝ)) • v = (b - t * a) • u := by
        rw [sub_smul (b) ((t : ℝ) * a) u]
        refine eq_sub_of_add_eq ?_
        exact hPdef.symm.trans hPb
      set lam := (b - t * a) / (1 - t) with hlam
      have hv' : v = lam • u := by
        rw [hlam, div_eq_inv_mul, ← smul_smul, ← h2, smul_smul, inv_mul_cancel₀ (by linarith),
          one_smul]
      have hlam0 : 0 < lam := by
        rw [hv', real_inner_smul_left, huu, mul_one, norm_smul, hun, mul_one,
          Real.norm_eq_abs] at hvu
        have := abs_nonneg lam
        nlinarith [le_abs_self lam]
      have ha' : a = min ‖c - c₀‖ lam := by
        rw [ha, hv', coef_ray hcc hη hlam0.le]
      rcases le_or_gt lam ‖c - c₀‖ with hle | hgt
      · rw [hyv, hv']
        exact mem_star_of_dir hcs hlam0.le hle
      · exfalso
        rw [min_eq_left hgt.le] at ha'
        have hb : b = (1 - t) * lam + t * a := by
          rw [hlam]
          field_simp
          ring
        rw [ha'] at hb
        nlinarith

/-- **A deformation of the space onto the star.** -/
theorem exists_star_deformation (s : Finset E) (c₀ : E) (hs : s.Nonempty)
    (hdisj : ∀ c ∈ s, ∀ c' ∈ s, ∀ w ∈ segment ℝ c₀ c, w ∈ segment ℝ c₀ c' → w = c₀ ∨ c = c') :
    ∃ H : C(I × E, E), (∀ y, H (0, y) = y) ∧
      (∀ t, ∀ y ∈ ⋃ c ∈ s, segment ℝ c₀ c, H (t, y) = y) ∧
      (∀ y, H (1, y) ∈ ⋃ c ∈ s, segment ℝ c₀ c) ∧
      ∀ t : I, t < 1 → ∀ y ∉ ⋃ c ∈ s, segment ℝ c₀ c, H (t, y) ∉ ⋃ c ∈ s, segment ℝ c₀ c := by
  -- distinct directions
  have hlt : ∀ c ∈ s.filter (· ≠ c₀), ∀ c' ∈ s.filter (· ≠ c₀), c ≠ c' →
      ⟪dir c₀ c, dir c₀ c'⟫ < 1 := by
    intro c hc c' hc' hne
    have hc0 := (Finset.mem_filter.1 hc).2
    have hc0' := (Finset.mem_filter.1 hc').2
    by_contra hge
    have hge := not_lt.1 hge
    have heq : dir c₀ c = dir c₀ c' := by
      have h1 : ‖dir c₀ c - dir c₀ c'‖ ^ 2 = 2 - 2 * ⟪dir c₀ c, dir c₀ c'⟫ := by
        rw [norm_sub_sq_real, norm_dir hc0, norm_dir hc0']
        ring
      have h2 : ⟪dir c₀ c, dir c₀ c'⟫ ≤ 1 := by
        have := real_inner_le_norm (dir c₀ c) (dir c₀ c')
        rwa [norm_dir hc0, norm_dir hc0', one_mul] at this
      have h3 : ‖dir c₀ c - dir c₀ c'‖ ^ 2 = 0 := by rw [h1]; linarith
      exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
    set m := min ‖c - c₀‖ ‖c' - c₀‖
    have hm : 0 < m := lt_min (norm_pos_iff.2 (sub_ne_zero.2 hc0)) (norm_pos_iff.2 (sub_ne_zero.2 hc0'))
    have hw : c₀ + m • dir c₀ c ∈ segment ℝ c₀ c :=
      (mem_segment_iff_dir hc0).2 ⟨m, hm.le, min_le_left _ _, rfl⟩
    have hw' : c₀ + m • dir c₀ c ∈ segment ℝ c₀ c' :=
      (mem_segment_iff_dir hc0').2 ⟨m, hm.le, min_le_right _ _, by rw [heq]⟩
    rcases hdisj c (Finset.mem_filter.1 hc).1 c' (Finset.mem_filter.1 hc').1 _ hw hw' with h | h
    · have : m • dir c₀ c = 0 := by simpa using h
      rcases smul_eq_zero.1 this with h | h
      · exact hm.ne' h
      · have := norm_dir hc0
        rw [h, norm_zero] at this
        exact zero_ne_one this
    · exact hne h
  -- a small `η`
  have hev : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ 1 / 4 ∧ ∀ c ∈ s.filter (· ≠ c₀),
      ∀ c' ∈ s.filter (· ≠ c₀), c ≠ c' → ⟪dir c₀ c, dir c₀ c'⟫ ≤ 1 - 4 * η := by
    refine (eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 4))).and ?_
    refine (Filter.eventually_all_finset _).2 fun c hc => (Filter.eventually_all_finset _).2
      fun c' hc' => ?_
    by_cases hne : c = c'
    · exact Filter.Eventually.of_forall fun _ h => absurd hne h
    · have ht : Tendsto (fun η : ℝ => 1 - 4 * η) (𝓝[>] 0) (𝓝 (1 - 4 * 0)) :=
        ((continuous_const.sub (continuous_const.mul continuous_id)).tendsto 0).mono_left
          nhdsWithin_le_nhds
      rw [mul_zero, sub_zero] at ht
      exact (ht.eventually_const_lt (hlt c hc c' hc' hne)).mono fun _ h _ => h.le
  obtain ⟨η, ⟨hη4, hsep⟩, hη⟩ := (hev.and self_mem_nhdsWithin).exists
  have hη : (0 : ℝ) < η := hη
  refine ⟨starDeform s c₀ η, fun y => ?_, fun t y hy => ?_, fun y => ?_, fun t ht y hy hH => ?_⟩
  · simp [starDeform_apply]
  · rw [starDeform_apply, starRetract_of_mem hη hsep hy, sub_self, smul_zero, add_zero]
  · rw [starDeform_apply]
    simpa using starRetract_mem hη hsep hs y
  · exact hy (mem_star_of_starDeform_mem hη hη4 hsep ht hH)

end Star

end PLaplaceGenus.GNIntegrate.StarHomotopy

#print axioms PLaplaceGenus.GNIntegrate.StarHomotopy.coef_unique
#print axioms PLaplaceGenus.GNIntegrate.StarHomotopy.mem_star_of_starDeform_mem
#print axioms PLaplaceGenus.GNIntegrate.StarHomotopy.exists_star_deformation
