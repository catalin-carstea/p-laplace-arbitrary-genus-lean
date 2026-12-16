import ScalarRecoveryMeasureCaller

/-!
# Lemma 13 on the surface: `SurfaceCGOAt` at a good point from named inputs

Assembly of `SurfaceCGOAt C₁ C₂ s₁ s₂ (bulkMeasure g ρ) (faceMeasure N s₁ s₂ ρ)
(potentialWeight g N s₁ s₂) (faceWeight N s₁ s₂ ρ) p` (the hypothesis of
`fixedConformalFactorPremiseDN_of_surfaceCGOPhaseGoodPoints`) from

* the output of the CGO pair construction (`SurfacePushIn.exists_surfaceCGO_pair`): the real
  solution fields, the product formula with phase `F` and amplitude `a`, smoothness of the
  remainders and their uniform smallness;
* the remainder smallness `eq:small` of Lemma 12 for the explicit measures, as four named limits
  (interior and boundary, for both remainders);
* the local fiber data at `p` (`SurfaceFiberDisks`): coordinate disks around the zeros of `F`,
  with `F = w^D` and the change of variables against `μ`;
* the Lemma 4 choices of the amplitude (`|a p| = 1`, `a = 0` at the other fiber points) and the
  separation `F ≠ 0` on `∂M` (`eq:sep`).

The fields `W, b` (measurability, bounds), `sep_boundary`, `sep_off`, `continuousOn_weight`, the
measurability and uniform bound of the remainders, and the threshold `R` are derived here.

* `exists_pos_le_norm_of_isClosed` : a continuous function nonvanishing on a closed subset of a
  compact space is bounded below there.
* `SurfaceFiberDisks` : the local fiber data at a good point.
* `SurfaceFiberDisks.exists_sep_off` : `|F| ≥ m > 0` off the disks.
* `tendsto_rpow_mul_of_le_div_sq` : the form `‖r_k‖ / δ² → 0`, `δ = |k|^{-1/D}`, of Lemma 12
  (`tendsto_lpNormOn_remainder_div_sq_of_planar`) gives the `small` form `|k|^{2/D} ‖r_k‖ → 0`
  for any `L¹` norm dominated by it.
* `nonempty_surfaceCGOAt` : **the assembly.**
-/

open Set Matrix TopologicalSpace TauCeti Filter Metric MeasureTheory Bornology Function
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

/-- A continuous function nonvanishing on a closed subset of a compact space is bounded below
there by a positive constant. -/
theorem exists_pos_le_norm_of_isClosed {X E : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] {S : Set X} (hS : IsClosed S) {F : X → E} (hF : Continuous F)
    (h0 : ∀ z ∈ S, F z ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, m ≤ ‖F z‖ := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · exact ⟨1, one_pos, fun z hz => by simp [hS0] at hz⟩
  obtain ⟨z₀, hz₀, hmin⟩ := hS.isCompact.exists_isMinOn hne (continuous_norm.comp hF).continuousOn
  exact ⟨‖F z₀‖, norm_pos_iff.2 (h0 z₀ hz₀), fun z hz => hmin hz⟩

/-- **Lemma 12 output to the `small` form.** If `I k ≤ C · L k` for large `|k|` and
`L k / (|k|^{-1/D})² → 0`, then `|k|^{2/D} I k → 0`. -/
theorem tendsto_rpow_mul_of_le_div_sq {D C : ℝ} {I L : ℂ → ℝ}
    (hI : ∀ k, 0 ≤ I k) (hle : ∀ᶠ k in cobounded ℂ, I k ≤ C * L k)
    (hL : Tendsto (fun k : ℂ => L k / (‖k‖ ^ (-1 / D)) ^ 2) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / D) * I k) (cobounded ℂ) (𝓝 0) := by
  have h := hL.const_mul C
  rw [mul_zero] at h
  have hne : ∀ᶠ k : ℂ in cobounded ℂ, k ≠ 0 :=
    (tendsto_norm_cobounded_atTop.eventually_gt_atTop 0).mono fun k hk => norm_pos_iff.1 hk
  refine squeeze_zero' (Eventually.of_forall fun k => mul_nonneg (by positivity) (hI k)) ?_ h
  filter_upwards [hle, hne] with k hk hk0
  have hpos : 0 < ‖k‖ := norm_pos_iff.2 hk0
  have e : (‖k‖ ^ (-1 / D)) ^ 2 = (‖k‖ ^ (2 / D))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, ← Real.rpow_neg hpos.le]
    congr 1
    push_cast
    ring
  rw [e, div_inv_eq_mul]
  calc ‖k‖ ^ (2 / D) * I k ≤ ‖k‖ ^ (2 / D) * (C * L k) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
    _ = C * (L k * ‖k‖ ^ (2 / D)) := by ring

/-- Reparametrization `k ↦ -k` of a limit along `cobounded ℂ` (the second CGO family is used
at `-k`). -/
theorem tendsto_comp_neg_cobounded {f : ℂ → ℝ} {l : Filter ℝ}
    (h : Tendsto f (cobounded ℂ) l) : Tendsto (fun k => f (-k)) (cobounded ℂ) l :=
  h.comp tendsto_neg_cobounded

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

theorem isClosed_surfaceBoundary : IsClosed ((𝓡∂ 2).boundary M) := by
  rw [← (𝓡∂ 2).compl_interior]
  exact ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).isClosed_compl

/-- **Local fiber data at a good point `p`** for the phase `F` and the area measure `μ`
(Lemma 13, "on each disk about `x` in the fiber use `z = f - c₀` as coordinate"):
finitely many disjoint measurable sets `U i`, each a neighbourhood of the fiber point `φ i 0`,
containing all zeros of `F`; disk maps `φ i` on `closedBall 0 (r i)`, continuous with values in
`M°`, with `F ∘ φ i = w^D` on the open disk; area densities `J i` continuous on the closed disk
with the change of variables `∫_{U i} h dμ = ∫_{|w| < r i} J i w h (φ i w) dw`; and
`φ i₀ 0 = p` with `J i₀ 0 > 0`. -/
structure SurfaceFiberDisks [MeasurableSpace M] (μ : Measure M) (F : M → ℂ) (D : ℕ) (p : M) where
  n : ℕ
  U : Fin n → Set M
  measurableSet_U : ∀ i, MeasurableSet (U i)
  disjoint_U : Pairwise (Disjoint on U)
  r : Fin n → ℝ
  r_pos : ∀ i, 0 < r i
  φ : Fin n → ℂ → M
  J : Fin n → ℂ → ℝ
  U_mem_nhds : ∀ i, U i ∈ 𝓝 (φ i 0)
  zero_fiber : ∀ z, F z = 0 → ∃ i, z = φ i 0
  chart_integral : ∀ i (h : M → ℂ),
    ∫ z in U i, h z ∂μ = ∫ w in ball (0 : ℂ) (r i), J i w • h (φ i w)
  F_comp : ∀ i, ∀ w ∈ ball (0 : ℂ) (r i), F (φ i w) = w ^ D
  continuousOn_J : ∀ i, ContinuousOn (J i) (closedBall 0 (r i))
  continuousOn_φ : ∀ i, ContinuousOn (φ i) (closedBall 0 (r i))
  mapsTo_φ : ∀ i, MapsTo (φ i) (closedBall 0 (r i)) ((𝓡∂ 2).interior M)
  i₀ : Fin n
  φ_i₀ : φ i₀ 0 = p
  J_pos : 0 < J i₀ 0

/-- `|F| ≥ m > 0` off the fiber disks. -/
theorem SurfaceFiberDisks.exists_sep_off [CompactSpace M] [MeasurableSpace M] {μ : Measure M}
    {F : M → ℂ} {D : ℕ} {p : M} (Fd : SurfaceFiberDisks μ F D p) (hF : Continuous F) :
    ∃ m : ℝ, 0 < m ∧ ∀ z, z ∉ ⋃ i, Fd.U i → m ≤ ‖F z‖ := by
  have hS : IsClosed (⋃ i, interior (Fd.U i))ᶜ :=
    (isOpen_iUnion fun i => isOpen_interior).isClosed_compl
  obtain ⟨m, hm, hmS⟩ := exists_pos_le_norm_of_isClosed hS hF (by
    intro z hz hFz
    obtain ⟨i, rfl⟩ := Fd.zero_fiber z hFz
    exact hz (mem_iUnion.2 ⟨i, mem_interior_iff_mem_nhds.2 (Fd.U_mem_nhds i)⟩))
  refine ⟨m, hm, fun z hz => hmS z fun hz' => hz ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hz'
  exact mem_iUnion.2 ⟨i, interior_subset hi⟩

include hc horient in
/-- **`SurfaceCGOAt` at a good point from named inputs.**

Inputs, besides the standing data of the fixed-factor decomposition and the reference metric:
* phase `F` and amplitude `a`, continuous on `M`, with `F ≠ 0` on `∂M` (`eq:sep`), `|a p| = 1`
  and `a = 0` at the other fiber points (Lemma 4);
* the CGO pair output (`SurfacePushIn.exists_surfaceCGO_pair`): `R, v₁, w₁, v₂, w₂, r₁, r₂` with
  smoothness, the divergence equations, the product formula, eventual smoothness of `r₁ k, r₂ k`
  and their uniform smallness;
* `eq:small` (Lemma 12) for both remainders in `L¹(μ)` and `L¹(ν)` (`hμ₁ hμ₂ hν₁ hν₂`);
* the local fiber data `Fd`. -/
theorem nonempty_surfaceCGOAt [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (g : SurfaceMetricInCharts c) (N : SurfaceConductivityDensity c) (hN : N.IsSmooth c)
    {s₁ s₂ : M → ℝ} (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ s₂) (hs₁pos : ∀ x, 0 < s₁ x) (hs₂pos : ∀ x, 0 < s₂ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) {C₁ C₂ : SurfaceConductivityDensity c}
    {F a : M → ℂ} (hF : Continuous F) (ha : Continuous a)
    (hFbd : ∀ z ∈ (𝓡∂ 2).boundary M, F z ≠ 0)
    {D : ℕ} (hD : 2 ≤ D) {p : M}
    -- the CGO pair output
    {R : ℝ} {v₁ w₁ v₂ w₂ : ℂ → M → ℝ} {r₁ r₂ : ℂ → M → ℂ}
    (sv₁ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₁ k))
    (sw₁ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₁ k))
    (sv₂ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (v₂ k))
    (sw₂ : ∀ k, R ≤ ‖k‖ → ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (w₂ k))
    (dv₁ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (v₁ k) (c i) x) q = 0)
    (dw₁ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₁.coeff i x *ᵥ surfaceChartCovector (w₁ k) (c i) x) q = 0)
    (dv₂ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (v₂ k) (c i) x) q = 0)
    (dw₂ : ∀ k, R ≤ ‖k‖ → ∀ i, ∀ q ∈ (c i).domain,
      chartDivergence (fun x => C₂.coeff i x *ᵥ surfaceChartCovector (w₂ k) (c i) x) q = 0)
    (hprod : ∀ k z,
      (((s₁ z * v₁ k z : ℝ) : ℂ) + Complex.I * ((s₁ z * w₁ k z : ℝ) : ℂ)) *
        (((s₂ z * v₂ k z : ℝ) : ℂ) + Complex.I * ((s₂ z * w₂ k z : ℝ) : ℂ)) =
        gaussPhase F k z * ((a z + r₁ k z) * (starRingEnd ℂ) (a z + r₂ k z)))
    (hrsm : ∀ᶠ k in cobounded ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (r₁ k) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (r₂ k))
    (hsup : ∀ ε > 0, ∀ᶠ k in cobounded ℂ, ∀ z, ‖r₁ k z‖ ≤ ε ∧ ‖r₂ k z‖ ≤ ε)
    -- `eq:small` (Lemma 12), interior and boundary
    (hμ₁ : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ∫ z, ‖r₁ k z‖ ∂(bulkMeasure g ρ))
      (cobounded ℂ) (𝓝 0))
    (hμ₂ : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ∫ z, ‖r₂ k z‖ ∂(bulkMeasure g ρ))
      (cobounded ℂ) (𝓝 0))
    (hν₁ : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ∫ z, ‖r₁ k z‖ ∂(faceMeasure N s₁ s₂ ρ))
      (cobounded ℂ) (𝓝 0))
    (hν₂ : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) * ∫ z, ‖r₂ k z‖ ∂(faceMeasure N s₁ s₂ ρ))
      (cobounded ℂ) (𝓝 0))
    -- local fiber data and the Lemma 4 amplitude choices
    (Fd : SurfaceFiberDisks (bulkMeasure g ρ) F D p) (ha_p : ‖a p‖ = 1)
    (ha_fib : ∀ i, i ≠ Fd.i₀ → a (Fd.φ i 0) = 0) :
    Nonempty (SurfaceCGOAt C₁ C₂ s₁ s₂ (bulkMeasure g ρ) (faceMeasure N s₁ s₂ ρ)
      (potentialWeight g N s₁ s₂) (faceWeight N s₁ s₂ ρ) p) := by
  classical
  -- the threshold
  have hev := (hrsm.and (hsup 1 one_pos)).and
    (tendsto_norm_cobounded_atTop.eventually_ge_atTop R)
  rw [← comap_norm_atTop, eventually_comap, eventually_atTop] at hev
  obtain ⟨R', hR'⟩ := hev
  have hR : ∀ k : ℂ, R' ≤ ‖k‖ → ((ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (r₁ k) ∧
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (r₂ k)) ∧ ∀ z, ‖r₁ k z‖ ≤ 1 ∧ ‖r₂ k z‖ ≤ 1) ∧ R ≤ ‖k‖ :=
    fun k hk => hR' ‖k‖ hk k rfl
  -- truncated remainders
  set r₁' : ℂ → M → ℂ := fun k => if R' ≤ ‖k‖ then r₁ k else 0 with hr₁'
  set r₂' : ℂ → M → ℂ := fun k => if R' ≤ ‖k‖ then r₂ k else 0 with hr₂'
  have e₁ : ∀ k, R' ≤ ‖k‖ → r₁' k = r₁ k := fun k hk => by simp [hr₁', hk]
  have e₂ : ∀ k, R' ≤ ‖k‖ → r₂' k = r₂ k := fun k hk => by simp [hr₂', hk]
  have hR'ev : ∀ᶠ k : ℂ in cobounded ℂ, R' ≤ ‖k‖ :=
    tendsto_norm_cobounded_atTop.eventually_ge_atTop R'
  have mr₁ : ∀ k, Measurable (r₁' k) := by
    intro k
    by_cases hk : R' ≤ ‖k‖
    · rw [e₁ k hk]; exact (hR k hk).1.1.1.continuous.measurable
    · simp only [hr₁', hk, ite_false]; exact measurable_const
  have mr₂ : ∀ k, Measurable (r₂' k) := by
    intro k
    by_cases hk : R' ≤ ‖k‖
    · rw [e₂ k hk]; exact (hR k hk).1.1.2.continuous.measurable
    · simp only [hr₂', hk, ite_false]; exact measurable_const
  have br₁ : ∀ k, R' ≤ ‖k‖ → ∀ z, ‖r₁' k z‖ ≤ 1 := fun k hk z => by
    rw [e₁ k hk]; exact ((hR k hk).1.2 z).1
  have br₂ : ∀ k, R' ≤ ‖k‖ → ∀ z, ‖r₂' k z‖ ≤ 1 := fun k hk z => by
    rw [e₂ k hk]; exact ((hR k hk).1.2 z).2
  have hsmall : Tendsto (fun k : ℂ => ‖k‖ ^ ((2 : ℝ) / D) *
      ((∫ z, ‖r₁' k z‖ ∂(bulkMeasure g ρ)) + (∫ z, ‖r₂' k z‖ ∂(bulkMeasure g ρ)) +
        (∫ z, ‖r₁' k z‖ ∂(faceMeasure N s₁ s₂ ρ)) + ∫ z, ‖r₂' k z‖ ∂(faceMeasure N s₁ s₂ ρ)))
      (cobounded ℂ) (𝓝 0) := by
    have h := ((hμ₁.add hμ₂).add hν₁).add hν₂
    simp only [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hR'ev] with k hk
    rw [e₁ k hk, e₂ k hk]
    ring
  -- weights
  obtain ⟨CW, hCW0, hCW⟩ := exists_norm_potentialWeight_le hc horient g N hN hs₁ hs₂ hs₁pos hs₂pos
  have hWm := measurable_potentialWeight hc horient hcover g N hN hs₁ hs₂ hs₁pos hs₂pos
  have hWc := continuousOn_potentialWeight hc horient hcover g N hN hs₁ hs₂ hs₁pos hs₂pos
  obtain ⟨A₀, hA₀⟩ := isCompact_univ.exists_bound_of_continuousOn ha.continuousOn
  -- separation
  obtain ⟨mb, hmb, hmbS⟩ := exists_pos_le_norm_of_isClosed isClosed_surfaceBoundary hF hFbd
  obtain ⟨m, hm, hmoff⟩ := Fd.exists_sep_off hF
  exact ⟨{
    D := D
    two_le_D := hD
    F := F
    Fb := F
    a := a
    ab := a
    measurable_F := hF.measurable
    measurable_Fb := hF.measurable
    measurable_a := ha.measurable
    measurable_ab := ha.measurable
    measurable_W := hWm
    measurable_b := measurable_faceWeight N s₁ s₂ ρ
    A := max A₀ 0
    CW := CW
    Cb := 1
    A_nonneg := le_max_right _ _
    CW_nonneg := hCW0
    Cb_nonneg := zero_le_one
    norm_a_le := fun z => (hA₀ z (mem_univ z)).trans (le_max_left _ _)
    norm_ab_le := fun z => (hA₀ z (mem_univ z)).trans (le_max_left _ _)
    norm_W_le := hCW
    norm_b_le := norm_faceWeight_le_one N s₁ s₂ ρ
    mb := mb
    mb_pos := hmb
    sep_boundary := by
      filter_upwards [ae_faceMeasure_boundary hc N s₁ s₂ ρ] with z hz
      exact hmbS z hz
    R := R'
    B := 1
    r₁ := r₁'
    r₂ := r₂'
    rb₁ := r₁'
    rb₂ := r₂'
    measurable_r₁ := mr₁
    measurable_r₂ := mr₂
    measurable_rb₁ := mr₁
    measurable_rb₂ := mr₂
    norm_r₁_le := br₁
    norm_r₂_le := br₂
    norm_rb₁_le := br₁
    norm_rb₂_le := br₂
    small := hsmall
    n := Fd.n
    U := Fd.U
    measurableSet_U := Fd.measurableSet_U
    disjoint_U := Fd.disjoint_U
    m := m
    m_pos := hm
    sep_off := hmoff
    r := Fd.r
    r_pos := Fd.r_pos
    φ := Fd.φ
    J := Fd.J
    chart_integral := Fd.chart_integral
    F_comp := Fd.F_comp
    continuousOn_J := Fd.continuousOn_J
    continuousOn_weight := fun i => by
      have h1 : ContinuousOn (fun w => a (Fd.φ i w)) (closedBall 0 (Fd.r i)) :=
        ha.comp_continuousOn (Fd.continuousOn_φ i)
      have h2 : ContinuousOn (fun w => potentialWeight g N s₁ s₂ (Fd.φ i w))
          (closedBall 0 (Fd.r i)) := hWc.comp (Fd.continuousOn_φ i) (Fd.mapsTo_φ i)
      have h3 : ContinuousOn (fun w => ((‖a (Fd.φ i w)‖ : ℝ) : ℂ) ^ 2) (closedBall 0 (Fd.r i)) :=
        (Complex.continuous_ofReal.comp_continuousOn h1.norm).pow 2
      exact h3.mul h2
    i₀ := Fd.i₀
    φ_i₀ := Fd.φ_i₀
    norm_a_p := ha_p
    a_fiber := ha_fib
    J_pos := Fd.J_pos
    v₁ := v₁
    w₁ := w₁
    v₂ := v₂
    w₂ := w₂
    smooth_v₁ := fun k hk => sv₁ k (hR k hk).2
    smooth_w₁ := fun k hk => sw₁ k (hR k hk).2
    smooth_v₂ := fun k hk => sv₂ k (hR k hk).2
    smooth_w₂ := fun k hk => sw₂ k (hR k hk).2
    div_v₁ := fun k hk => dv₁ k (hR k hk).2
    div_w₁ := fun k hk => dw₁ k (hR k hk).2
    div_v₂ := fun k hk => dv₂ k (hR k hk).2
    div_w₂ := fun k hk => dw₂ k (hR k hk).2
    product := fun k hk z => by
      show _ = gaussPhase F k z * ((a z + r₁' k z) * (starRingEnd ℂ) (a z + r₂' k z))
      rw [e₁ k hk, e₂ k hk]; exact hprod k z
    product_boundary := fun k hk z => by
      show _ = gaussPhase F k z * ((a z + r₁' k z) * (starRingEnd ℂ) (a z + r₂' k z))
      rw [e₁ k hk, e₂ k hk]; exact hprod k z }⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_pos_le_norm_of_isClosed
#print axioms PLaplaceGenus.tendsto_rpow_mul_of_le_div_sq
#print axioms PLaplaceGenus.tendsto_comp_neg_cobounded
#print axioms PLaplaceGenus.SurfaceFiberDisks.exists_sep_off
#print axioms PLaplaceGenus.nonempty_surfaceCGOAt
