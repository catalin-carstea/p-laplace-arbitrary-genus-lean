import ReconstructionSchauderG2Induction

/-!
# Reconstruction, premise G2: generic tools for the tangential difference quotients

* `rb_holder_absorb`: absorption — if every Hölder constant `K` of `f` on `S` improves to
  `c + θ K` with `θ < 1`, and some Hölder constant exists, then `c / (1 - θ)` is one;
* `rb_holder_extend_zero`: a function vanishing outside a small ball, Hölder on the part of a
  convex set inside a larger closed ball, is Hölder on the whole convex set, with the same constant;
* `rb_dq_holder`, `rb_dq_bound`, `rb_dq_tendsto`: tangential difference quotients
  `h⁻¹ (g(x + h e₁) - g x)` of a function with Hölder (resp. bounded) derivative are Hölder
  (resp. bounded) uniformly in `h`, and converge to `Dg(x) e₁`.
-/

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- **Absorption of the Hölder constant.** -/
theorem rb_holder_absorb {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {γ : ℝ≥0} {f : X → Y} {S : Set X} {c θ : ℝ} (hc : 0 ≤ c) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {K0 : ℝ≥0} (h0 : HolderOnWith K0 γ f S)
    (hstep : ∀ K : ℝ≥0, HolderOnWith K γ f S → HolderOnWith (c + θ * K).toNNReal γ f S) :
    HolderOnWith (c / (1 - θ)).toNNReal γ f S := by
  have h1θ : 0 < 1 - θ := by linarith
  have hn : ∀ n : ℕ, HolderOnWith (c / (1 - θ) + θ ^ n * K0).toNNReal γ f S := by
    intro n
    induction n with
    | zero =>
      refine HolderOnWith.of_dist_le fun x hx y hy => (h0.dist_le hx hy).trans ?_
      gcongr
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
      have : 0 ≤ c / (1 - θ) := by positivity
      simp only [pow_zero, one_mul]
      linarith
    | succ n ih =>
      have h := hstep _ ih
      have heq : c + θ * ((c / (1 - θ) + θ ^ n * K0).toNNReal : ℝ) =
          c / (1 - θ) + θ ^ (n + 1) * K0 := by
        rw [Real.coe_toNNReal _ (by positivity)]
        field_simp
        ring
      rw [heq] at h
      exact h
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  have ht : Tendsto (fun n : ℕ => (c / (1 - θ) + θ ^ n * K0) * dist x y ^ (γ : ℝ)) atTop
      (𝓝 ((c / (1 - θ) + 0 * K0) * dist x y ^ (γ : ℝ))) :=
    ((tendsto_const_nhds.add ((tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul
      tendsto_const_nhds)).mul tendsto_const_nhds)
  rw [zero_mul, add_zero] at ht
  rw [Real.coe_toNNReal _ (by positivity)]
  refine ge_of_tendsto' ht fun n => (hn n |>.dist_le hx hy).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]

/-- **Hölder bounds pass from a ball to a convex set for functions vanishing off a smaller
ball.** -/
theorem rb_holder_extend_zero {Y : Type*} [NormedAddCommGroup Y] {γ : ℝ≥0}
    {T S : Set ChartPlane} (hT : Convex ℝ T) {x₀ : ChartPlane} {ρ s : ℝ} (hρs : ρ ≤ s)
    (hS : T ∩ closedBall x₀ s ⊆ S) {f : ChartPlane → Y}
    (hz : ∀ x ∈ T, ρ ≤ dist x x₀ → f x = 0) {K : ℝ≥0} (hf : HolderOnWith K γ f S) :
    HolderOnWith K γ f T := by
  -- the key case: `x` inside the small ball
  have key : ∀ x ∈ T, ∀ y ∈ T, dist x x₀ < ρ →
      dist (f x) (f y) ≤ K * dist x y ^ (γ : ℝ) := by
    intro x hx y hy hxρ
    have hxS : x ∈ S := hS ⟨hx, mem_closedBall.2 (by linarith)⟩
    by_cases hys : dist y x₀ ≤ s
    · exact hf.dist_le hxS (hS ⟨hy, mem_closedBall.2 hys⟩)
    replace hys : s < dist y x₀ := lt_of_not_ge hys
    have hfy : f y = 0 := hz y hy (by linarith)
    set φ : ℝ → ℝ := fun t => dist (x + t • (y - x)) x₀
    have hφc : ContinuousOn φ (Icc 0 1) :=
      (((continuous_const.add (continuous_id.smul continuous_const)).dist
        continuous_const)).continuousOn
    have hφ0 : φ 0 = dist x x₀ := by simp [φ]
    have hφ1 : φ 1 = dist y x₀ := by simp [φ]
    obtain ⟨t, ht, hts⟩ := intermediate_value_Icc zero_le_one hφc
      (show s ∈ Icc (φ 0) (φ 1) from ⟨by rw [hφ0]; linarith, by rw [hφ1]; linarith⟩)
    set z := x + t • (y - x)
    have hzT : z ∈ T := by
      have : z = (1 - t) • x + t • y := by simp only [z, smul_sub, sub_smul, one_smul]; abel
      rw [this]
      exact hT hx hy (by linarith [ht.2]) ht.1 (by ring)
    have hzs : dist z x₀ = s := hts
    have hzS : z ∈ S := hS ⟨hzT, mem_closedBall.2 hzs.le⟩
    have hfz : f z = 0 := hz z hzT (by linarith)
    have hxz : dist x z ≤ dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      have : x - z = -(t • (y - x)) := by simp only [z]; abel
      rw [this, norm_neg, norm_smul, Real.norm_of_nonneg ht.1, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    calc dist (f x) (f y) = dist (f x) (f z) := by rw [hfy, hfz]
      _ ≤ K * dist x z ^ (γ : ℝ) := hf.dist_le hxS hzS
      _ ≤ K * dist x y ^ (γ : ℝ) := by gcongr
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  by_cases hxρ : dist x x₀ < ρ
  · exact key x hx y hy hxρ
  by_cases hyρ : dist y x₀ < ρ
  · rw [dist_comm (f x), dist_comm x]
    exact key y hy x hx hyρ
  replace hxρ : ρ ≤ dist x x₀ := le_of_not_gt hxρ
  replace hyρ : ρ ≤ dist y x₀ := le_of_not_gt hyρ
  rw [hz x hx hxρ, hz y hy hyρ, dist_self]
  positivity

/-- The derivative of `t ↦ g (x + t e₁)` on `[0, h]`. -/
theorem rb_line_hasDerivWithinAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : Set ChartPlane} {g : ChartPlane → X} {Dg : ChartPlane → ChartPlane →L[ℝ] X}
    (hg : ∀ z ∈ Q, HasFDerivWithinAt g (Dg z) Q z) {x : ChartPlane} {h : ℝ}
    (hx : ∀ t ∈ Icc 0 h, x + t • e 1 ∈ Q) :
    ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => g (x + t • e 1)) (Dg (x + t • e 1) (e 1))
      (Icc 0 h) t := by
  intro t ht
  have hℓ : HasDerivWithinAt (fun t : ℝ => x + t • e 1) (e 1) (Icc 0 h) t := by
    have := ((hasDerivAt_id t).smul_const (e 1)).const_add x
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  exact (hg _ (hx t ht)).comp_hasDerivWithinAt t hℓ (fun t' ht' => hx t' ht')

/-- **Difference quotients of a function with Hölder derivative are Hölder.** -/
theorem rb_dq_holder {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {γ : ℝ≥0}
    {Q : Set ChartPlane} {g : ChartPlane → X} {Dg : ChartPlane → ChartPlane →L[ℝ] X} {K : ℝ≥0}
    (hg : ∀ z ∈ Q, HasFDerivWithinAt g (Dg z) Q z) (hDg : HolderOnWith K γ Dg Q)
    {h : ℝ} (hh : 0 < h) {x y : ChartPlane} (hx : ∀ t ∈ Icc 0 h, x + t • e 1 ∈ Q)
    (hy : ∀ t ∈ Icc 0 h, y + t • e 1 ∈ Q) :
    dist (h⁻¹ • (g (x + h • e 1) - g x)) (h⁻¹ • (g (y + h • e 1) - g y)) ≤
      K * dist x y ^ (γ : ℝ) := by
  have hφ : ∀ t ∈ Icc 0 h, HasDerivWithinAt (fun t => g (x + t • e 1) - g (y + t • e 1))
      (Dg (x + t • e 1) (e 1) - Dg (y + t • e 1) (e 1)) (Icc 0 h) t := fun t ht =>
    (rb_line_hasDerivWithinAt hg hx t ht).sub (rb_line_hasDerivWithinAt hg hy t ht)
  have hb : ∀ t ∈ Ico 0 h, ‖Dg (x + t • e 1) (e 1) - Dg (y + t • e 1) (e 1)‖ ≤
      K * dist x y ^ (γ : ℝ) := by
    intro t ht
    have ht' : t ∈ Icc 0 h := Ico_subset_Icc_self ht
    rw [← sub_apply]
    refine ((Dg (x + t • e 1) - Dg (y + t • e 1)).le_opNorm (e 1)).trans ?_
    rw [rb_norm_basis, mul_one, ← dist_eq_norm]
    refine (hDg.dist_le (hx t ht') (hy t ht')).trans_eq ?_
    rw [dist_add_right]
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hφ hb h ⟨hh.le, le_rfl⟩
  simp only [zero_smul, add_zero, sub_zero] at hmv
  rw [dist_eq_norm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  have : g (x + h • e 1) - g x - (g (y + h • e 1) - g y) =
      g (x + h • e 1) - g (y + h • e 1) - (g x - g y) := by abel
  rw [this]
  calc h⁻¹ * ‖g (x + h • e 1) - g (y + h • e 1) - (g x - g y)‖
      ≤ h⁻¹ * (K * dist x y ^ (γ : ℝ) * h) := by gcongr
    _ = K * dist x y ^ (γ : ℝ) := by field_simp

/-- **Difference quotients of a function with bounded derivative are bounded.** -/
theorem rb_dq_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : Set ChartPlane} {g : ChartPlane → X} {Dg : ChartPlane → ChartPlane →L[ℝ] X} {M : ℝ}
    (hg : ∀ z ∈ Q, HasFDerivWithinAt g (Dg z) Q z) (hM : ∀ z ∈ Q, ‖Dg z‖ ≤ M)
    {h : ℝ} (hh : 0 < h) {x : ChartPlane} (hx : ∀ t ∈ Icc 0 h, x + t • e 1 ∈ Q) :
    ‖h⁻¹ • (g (x + h • e 1) - g x)‖ ≤ M := by
  have hb : ∀ t ∈ Ico 0 h, ‖Dg (x + t • e 1) (e 1)‖ ≤ M := by
    intro t ht
    refine ((Dg (x + t • e 1)).le_opNorm (e 1)).trans ?_
    rw [rb_norm_basis, mul_one]
    exact hM _ (hx t (Ico_subset_Icc_self ht))
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (rb_line_hasDerivWithinAt hg hx) hb h
    ⟨hh.le, le_rfl⟩
  simp only [zero_smul, add_zero, sub_zero] at hmv
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
  calc h⁻¹ * ‖g (x + h • e 1) - g x‖ ≤ h⁻¹ * (M * h) := by gcongr
    _ = M := by field_simp

/-- **Difference quotients converge to the tangential derivative.** -/
theorem rb_dq_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : Set ChartPlane} {g : ChartPlane → X} {L : ChartPlane →L[ℝ] X} {x : ChartPlane}
    (hg : HasFDerivWithinAt g L Q x) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (hx : ∀ t ∈ Icc 0 h₀, x + t • e 1 ∈ Q) :
    Tendsto (fun n : ℕ => (h₀ / (n + 1))⁻¹ • (g (x + (h₀ / (n + 1)) • e 1) - g x)) atTop
      (𝓝 (L (e 1))) := by
  have hℓ : HasDerivWithinAt (fun t : ℝ => x + t • e 1) (e 1) (Icc 0 h₀) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (e 1)).const_add x
    rw [one_smul] at this
    exact this.hasDerivWithinAt
  have hd : HasDerivWithinAt (fun t => g (x + t • e 1)) (L (e 1)) (Icc 0 h₀) 0 :=
    hg.comp_hasDerivWithinAt_of_eq (0 : ℝ) hℓ (fun t ht => hx t ht) (by simp)
  have hs := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hseq : Tendsto (fun n : ℕ => h₀ / (n + 1)) atTop (𝓝[Icc 0 h₀ \ {0}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul h₀
      rw [mul_zero] at this
      exact this.congr fun n => by ring
    · have hn : (0 : ℝ) < n + 1 := by positivity
      refine ⟨⟨by positivity, div_le_self hh₀.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])⟩,
        ?_⟩
      simp only [mem_singleton_iff]
      exact (div_pos hh₀ hn).ne'
  refine (hs.comp hseq).congr fun n => ?_
  simp [slope_def_module]

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_holder_absorb
#print axioms PLaplaceGenus.rb_holder_extend_zero
#print axioms PLaplaceGenus.rb_dq_holder
#print axioms PLaplaceGenus.rb_dq_bound
#print axioms PLaplaceGenus.rb_dq_tendsto
