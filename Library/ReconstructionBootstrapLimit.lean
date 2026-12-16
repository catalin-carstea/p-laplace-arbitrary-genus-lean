import ReconstructionBootstrapNormal

/-!
# Reconstruction, task 2: the limit `h → 0` of the difference quotients

`rb_gradient_limit` (ours): let `w_n` be functions on the open patch whose gradients `g_n` are
bounded by `A` and `β`-Hölder with constant `A` on the closed patch, uniformly in `n`, and let
`w_n → w` pointwise on the open patch, with `w` continuous on the closed patch. Then `w` is
`C^{1,β}` up to the face. This is the manuscript's "Passing to the limit gives the second
derivatives involving the direction `e`", applied to the difference quotients `v_h` of `u`.

1. A uniform Taylor bound `|w_n y - w_n x - g_n(x)(y - x)| ≤ c A |y - x|^{1+β}`.
2. At an interior point every subsequence of `g_n(x)` has a further subsequence converging to
   some `G`; the Taylor bound passes to the limit and makes `G` the gradient of `w` at `x`, so the
   whole sequence converges to the gradient.
3. At a face point the sequence `g_n(x)` is Cauchy by equicontinuity and convergence at nearby
   interior points.
4. The pointwise limit is bounded by `A` and `β`-Hölder; it is the gradient of `w` on the open
   patch and extends it continuously to the face.
-/

noncomputable section

open Set Filter Metric
open scoped NNReal ContDiff Topology

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- The uniform first-order Taylor bound for a function with Hölder gradient. -/
theorem rb_taylor {O : Set ChartPlane} (hOc : Convex ℝ O) {f : ChartPlane → ℝ}
    {g : ChartPlane → Covector} {A β : ℝ≥0}
    (hf : ∀ z ∈ O, HasFDerivAt f (rbLin (g z)) z) (hg : HolderOnWith A β g O)
    {x y : ChartPlane} (hx : x ∈ O) (hy : y ∈ O) :
    ‖f y - f x - rbLin (g x) (y - x)‖ ≤ ‖rbLin‖ * A * ‖y - x‖ ^ (β : ℝ) * ‖y - x‖ := by
  have hseg : segment ℝ x y ⊆ O := hOc.segment_subset hx hy
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f' := fun z => rbLin (g z))
    (fun z hz => (hf z (hseg hz)).hasFDerivWithinAt) (fun z hz => ?_) (convex_segment x y)
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have hzx : dist z x ≤ ‖y - x‖ := by
    have := segment_subset_closedBall_left x y hz
    rw [mem_closedBall, dist_comm x y, dist_eq_norm] at this
    exact this
  rw [← map_sub]
  calc ‖rbLin (g z - g x)‖ ≤ ‖rbLin‖ * ‖g z - g x‖ := rbLin.le_opNorm _
    _ ≤ ‖rbLin‖ * (A * dist z x ^ (β : ℝ)) := by
        gcongr
        rw [← dist_eq_norm]
        exact hg.dist_le (hseg hz) hx
    _ ≤ ‖rbLin‖ * (A * ‖y - x‖ ^ (β : ℝ)) := by
        gcongr
    _ = ‖rbLin‖ * A * ‖y - x‖ ^ (β : ℝ) := by ring

/-- A first-order Taylor bound with a positive Hölder exponent gives the derivative. -/
theorem rb_hasFDerivAt_of_taylor {f : ChartPlane → ℝ} {L : ChartPlane →L[ℝ] ℝ}
    {x : ChartPlane} {C β : ℝ} (hβ : 0 < β)
    (h : ∀ᶠ y in 𝓝 x, ‖f y - f x - L (y - x)‖ ≤ C * ‖y - x‖ ^ β * ‖y - x‖) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  have ht : Tendsto (fun y : ChartPlane => C * ‖y - x‖ ^ β) (𝓝 x) (𝓝 (C * ‖x - x‖ ^ β)) :=
    ((continuous_id.sub continuous_const).norm.rpow_const fun _ => Or.inr hβ.le).const_mul C
      |>.tendsto x
  rw [sub_self, norm_zero, Real.zero_rpow hβ.ne', mul_zero] at ht
  filter_upwards [h, ht.eventually (gt_mem_nhds hc)] with y hy hy'
  exact hy.trans (by gcongr)

theorem rb_chartDifferential_eq_of_hasFDerivAt {f : ChartPlane → ℝ} {G : Covector}
    {x : ChartPlane} (h : HasFDerivAt f (rbLin G) x) : chartDifferential f x = G := by
  funext i
  simp only [chartDifferential, h.fderiv, rbLin_apply_basis]

/-- **The limit `h → 0`.** -/
theorem rb_gradient_limit {q₀ : ChartPlane} {r : ℝ} (hq₀ : 0 ≤ q₀ 0) (hr : 0 < r)
    {β : ℝ≥0} (hβ : 0 < β) {w : ChartPlane → ℝ} (hwc : ContinuousOn w (rrClosedPatch q₀ r))
    {wn : ℕ → ChartPlane → ℝ} {gn : ℕ → ChartPlane → Covector} {A : ℝ≥0}
    (hgn : ∀ n, ∀ q ∈ rrPatch q₀ r, HasFDerivAt (wn n) (rbLin (gn n q)) q)
    (hbd : ∀ n, ∀ q ∈ rrClosedPatch q₀ r, ‖gn n q‖ ≤ A)
    (hhol : ∀ n, HolderOnWith A β (gn n) (rrClosedPatch q₀ r))
    (hlim : ∀ q ∈ rrPatch q₀ r, Tendsto (fun n => wn n q) atTop (𝓝 (w q))) :
    RBHolderC β (rrClosedPatch q₀ r) 1 ℝ w := by
  set S := rrClosedPatch q₀ r
  set O := rrPatch q₀ r
  have hOS : O ⊆ S := rrPatch_subset_rrClosedPatch q₀ r
  have hOo : IsOpen O := isOpen_rrPatch q₀ r
  have hOc : Convex ℝ O := rb_convex_rrPatch q₀ r
  set c := ‖rbLin‖ * (A : ℝ)
  have htay : ∀ n, ∀ x ∈ O, ∀ y ∈ O,
      ‖wn n y - wn n x - rbLin (gn n x) (y - x)‖ ≤ c * ‖y - x‖ ^ (β : ℝ) * ‖y - x‖ :=
    fun n x hx y hy => rb_taylor hOc (hgn n) ((hhol n).mono hOS) hx hy
  -- Step 2: interior points
  have hint : ∀ x ∈ O, DifferentiableAt ℝ w x ∧
      Tendsto (fun n => gn n x) atTop (𝓝 (chartDifferential w x)) := by
    intro x hx
    have hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ G : Covector, ∃ ms : ℕ → ℕ,
        Tendsto (fun n => gn (ns (ms n)) x) atTop (𝓝 G) ∧ HasFDerivAt w (rbLin G) x := by
      intro ns hns
      obtain ⟨G, -, φ, hφ, hG⟩ := tendsto_subseq_of_bounded (isBounded_closedBall (x := (0 : Covector))
        (r := (A : ℝ))) (x := fun n => gn (ns n) x)
        (fun n => mem_closedBall_zero_iff.2 (hbd _ x (hOS hx)))
      refine ⟨G, φ, hG, rb_hasFDerivAt_of_taylor (C := c) hβ ?_⟩
      filter_upwards [hOo.mem_nhds hx] with y hy
      have hnφ : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
      have hT : Tendsto (fun n => ‖wn (ns (φ n)) y - wn (ns (φ n)) x -
          rbLin (gn (ns (φ n)) x) (y - x)‖) atTop
          (𝓝 ‖w y - w x - rbLin G (y - x)‖) :=
        ((((hlim y hy).comp hnφ).sub ((hlim x hx).comp hnφ)).sub
          ((((rbLin.continuous.clm_apply continuous_const :
            Continuous fun ξ : Covector => rbLin ξ (y - x)).tendsto G).comp hG))).norm
      exact le_of_tendsto' hT fun n => htay _ x hx y hy
    obtain ⟨G, ms, -, hG⟩ := hsub id tendsto_id
    have hGd : chartDifferential w x = G := rb_chartDifferential_eq_of_hasFDerivAt hG
    refine ⟨hG.differentiableAt, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
    obtain ⟨G', ms', hG'n, hG'⟩ := hsub ns hns
    have : chartDifferential w x = G' := rb_chartDifferential_eq_of_hasFDerivAt hG'
    exact ⟨ms', this ▸ hG'n⟩
  -- Step 3: all points of the closed patch
  have hclo : S ⊆ closure O := rb_rrClosedPatch_subset_closure hq₀ hr
  have hconv : ∀ x ∈ S, ∃ G : Covector, Tendsto (fun n => gn n x) atTop (𝓝 G) := by
    intro x hx
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    -- a nearby interior point
    have hpow : Tendsto (fun d : ℝ => 2 * (A : ℝ) * d ^ (β : ℝ)) (𝓝[≥] 0)
        (𝓝 (2 * (A : ℝ) * (0 : ℝ) ^ (β : ℝ))) :=
      ((continuousWithinAt_id.rpow_const (Or.inr β.coe_nonneg)).const_mul _).tendsto
    rw [Real.zero_rpow (by exact_mod_cast hβ.ne'), mul_zero] at hpow
    obtain ⟨δ, hδ, hδε⟩ := Metric.mem_nhdsWithin_iff.1 (hpow.eventually (gt_mem_nhds
      (half_pos hε)))
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hclo hx) (δ / 2) (half_pos hδ)
    have hd : 2 * (A : ℝ) * dist x y ^ (β : ℝ) < ε / 2 :=
      hδε ⟨mem_ball.2 (by rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]; linarith),
        dist_nonneg⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 (hint y hy).2.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := (hhol n).dist_le hx (hOS hy)
    have h2 := (hhol N).dist_le hx (hOS hy)
    have h3 := hN n hn
    calc dist (gn n x) (gn N x) ≤ dist (gn n x) (gn n y) + dist (gn n y) (gn N y) +
          dist (gn N x) (gn N y) := by
          have := dist_triangle4 (gn n x) (gn n y) (gn N y) (gn N x)
          rw [dist_comm (gn N y) (gn N x)] at this
          exact this
      _ < ε := by nlinarith
  choose! G hG using hconv
  have hGd : ∀ x ∈ O, G x = chartDifferential w x := fun x hx =>
    tendsto_nhds_unique (hG x (hOS hx)) (hint x hx).2
  -- Step 4: bounds on the limit
  have hGb : ∀ x ∈ S, ‖G x‖ ≤ A := fun x hx =>
    le_of_tendsto' (hG x hx).norm fun n => hbd n x hx
  have hGh : HolderOnWith A β G S := HolderOnWith.of_dist_le fun x hx y hy =>
    le_of_tendsto' ((hG x hx).dist (hG y hy)) fun n => (hhol n).dist_le hx hy
  have hGc : ContinuousOn (fun q => rbLin (G q)) S :=
    rbLin.continuous.comp_continuousOn (hGh.continuousOn hβ)
  have hwD : ∀ q ∈ O, HasFDerivAt w (rbLin (G q)) q := fun q hq => by
    rw [hGd q hq, ← rb_fderiv_eq_rbLin]
    exact (hint q hq).1.hasFDerivAt
  have hwithin := rb_hasFDerivWithinAt_closedPatch hq₀ hr hwc hwD hGc
  have hSu := rb_uniqueDiffOn_rrClosedPatch hq₀ hr
  obtain ⟨Mw, hMw⟩ := (rb_isCompact_rrClosedPatch q₀ r).exists_bound_of_continuousOn hwc
  refine ⟨⟨Mw, hMw⟩, fun q hq => (hwithin q hq).differentiableWithinAt, ?_⟩
  refine RBHolderC.congr (fun q hq => ((hwithin q hq).fderivWithin (hSu q hq)).symm)
    (RBHolderC.clm hSu rbLin ⟨⟨A, hGb⟩, A, hGh⟩)

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_taylor
#print axioms PLaplaceGenus.rb_hasFDerivAt_of_taylor
#print axioms PLaplaceGenus.rb_gradient_limit
