import RemainderSmallNu
import CauchyOperatorCurvePatch

/-!
# Lemma 12, boundary part: `hν` from boundary arcs and the curve operator of `S`

Slice-space level (one chart curve `γ : [lo, hi] → coreSlice X j`):

* `curveL1 j γ lo hi u = ∫_{lo}^{hi} |u_j (γ s)| ds` for slice data `u`;
* `ParametrixData.FiniteRankCorrection.eventually_uniform_curveL1_Sop_mulPhase_neg` : **the curve
  norm bridge** — given the curve bound `curveL1 (S w) ≤ C ‖w‖_{3/2}`,
  `curveL1 (S (E_k⁻¹ u)) → 0` uniformly on every set with finite `L^{3/2}`-nets;
* `ParametrixData.exists_curveL1_expKernel_le` : **(hB) along the curve**:
  `curveL1 (K_k v) ≤ C' ‖v‖_{L¹}` uniformly in `k` (paper: `‖K_k r_k‖_{L¹(∂)} ≤ c ‖T(E_k Q r_k)‖_{3/2}
  ≤ c' ‖r_k‖₁`);
* `ParametrixData.tendsto_curveL1_expKernel_div_sq` : **(hA) along the curve**:
  `curveL1 (K_k a) / δ² → 0` from the finite nets of `{δ⁻² T(E_k (q a))}` (statement (precompact)).

Surface level:

* `FaceArc` : a compact arc of a flat face `y ↦ faceMap c m y`, `y ∈ [lo, hi]`, read through
  `τ : M → Y` in one chart `j` of `Y` as a chord-arc curve inside the core slice of `j`;
* `tendsto_rpow_mul_integral_faceMeasure_of_arcs` : **`hν`** for the CGO remainders
  `ρ_k = ρY_k ∘ τ` reading as the Lemma 6 fixed points `r_k` on the core slices, given a finite
  family of face arcs covering the faces and the curve bound for `S` on each arc;
* `tendsto_rpow_mul_integral_faceMeasure_of_arcs_planar` : the same with the statement
  (precompact) supplied by the chartwise planar data (`Dg > 7/3`).

The splitting `r_k = K_k a + K_k r_k` (paper: `ρ_k = A_k + B_k`) is carried out on the slice
space by linearity of `K_k`; no separate measurable splitting on `M` is needed.
-/

open Set Filter Function MeasureTheory Complex Metric Bornology
open scoped Manifold Topology ENNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} [Fintype ι]
  {F : HolChartFamily Y ι} {X : Set Y}

open DegeneratePhase

/-! ### The `L¹` norm along a chart curve -/

variable (F X) in
/-- The `L¹` norm along the chart curve `γ : [lo, hi] → ℂ` of chart `j`, of slice data. -/
def curveL1 (j : ι) (γ : ℝ → ℂ) (lo hi : ℝ) (u : F.SliceSpace X) : ℝ≥0∞ :=
  ∫⁻ s in Icc lo hi, ‖sliceExt u j (γ s)‖ₑ

theorem curveL1_le_norm (j : ι) (γ : ℝ → ℂ) (lo hi : ℝ) (u : F.SliceSpace X) :
    F.curveL1 X j γ lo hi u ≤ ENNReal.ofReal ‖u‖ * volume (Icc lo hi) := by
  unfold curveL1
  rw [← setLIntegral_const]
  refine lintegral_mono fun s => ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_sliceExt_le u j (γ s))

theorem curveL1_add_le [T2Space Y] (hX : IsCompact X) {j : ι} {γ : ℝ → ℂ} {lo hi : ℝ}
    (hγ : ContinuousOn γ (Icc lo hi)) (u v : F.SliceSpace X) :
    F.curveL1 X j γ lo hi (u + v) ≤ F.curveL1 X j γ lo hi u + F.curveL1 X j γ lo hi v := by
  unfold curveL1
  have hm : AEMeasurable (fun s => ‖sliceExt u j (γ s)‖ₑ) (volume.restrict (Icc lo hi)) :=
    ((measurable_sliceExt hX u j).comp_aemeasurable
      (hγ.aemeasurable measurableSet_Icc)).eNorm
  rw [← lintegral_add_left' hm]
  refine lintegral_mono fun s => ?_
  rw [sliceExt_add]
  exact eNorm_add_le _ _

theorem curveL1_smul (j : ι) (γ : ℝ → ℂ) (lo hi : ℝ) (c : ℂ) (u : F.SliceSpace X) :
    F.curveL1 X j γ lo hi (c • u) = ‖c‖ₑ * F.curveL1 X j γ lo hi u := by
  unfold curveL1
  rw [← lintegral_const_mul' _ _ eNorm_ne_top]
  refine lintegral_congr fun s => ?_
  rw [sliceExt_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, eNorm_mul]

theorem toReal_curveL1_smul (j : ι) (γ : ℝ → ℂ) (lo hi : ℝ) (c : ℂ) (u : F.SliceSpace X) :
    (F.curveL1 X j γ lo hi (c • u)).toReal = ‖c‖ * (F.curveL1 X j γ lo hi u).toReal := by
  rw [curveL1_smul, ENNReal.toReal_mul, toReal_eNorm]

theorem curveL1_ne_top (j : ι) (γ : ℝ → ℂ) (lo hi : ℝ) (u : F.SliceSpace X) :
    F.curveL1 X j γ lo hi u ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) (curveL1_le_norm j γ lo hi u)

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) Y] {D D' : F.ParametrixData X}
  {Φ : Y → ℂ}

namespace FiniteRankCorrection

variable (R : D.FiniteRankCorrection)

/-- Pointwise: `curveL1 (S (E_k⁻¹ g)) → 0` for every fixed `g` (from the sup-norm statement). -/
theorem eventually_curveL1_Sop_mulPhase_neg (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (j : ι) (γ : ℝ → ℂ) (lo hi : ℝ) (g : F.SliceSpace X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cobounded ℂ,
      F.curveL1 X j γ lo hi (R.Sop hX (F.mulPhase hX Φ (-k) g)) ≤ ENNReal.ofReal ε := by
  set V := volume (Icc lo hi)
  have hV : V ≠ ⊤ := by simp [V, Real.volume_Icc]
  have ht := (R.tendsto_Sop_mulPhase_neg hX hΦ g).norm
  rw [norm_zero] at ht
  have hpos : 0 < ε / (V.toReal + 1) := by positivity
  filter_upwards [ht.eventually (gt_mem_nhds hpos)] with k hk
  refine (curveL1_le_norm j γ lo hi _).trans ?_
  calc ENNReal.ofReal ‖R.Sop hX (F.mulPhase hX Φ (-k) g)‖ * V
      ≤ ENNReal.ofReal (ε / (V.toReal + 1)) * ENNReal.ofReal V.toReal := by
        rw [ENNReal.ofReal_toReal hV]
        gcongr
    _ = ENNReal.ofReal (ε / (V.toReal + 1) * V.toReal) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal ε := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [ENNReal.toReal_nonneg (a := V)]

/-- **The curve norm bridge (Lemma 5 along a boundary arc, uniform version).** Given the curve
bound `curveL1 (S w) ≤ C ‖w‖_{3/2}` (`exists_lintegral_Sop_curve_le`), `curveL1 (S (E_k⁻¹ u)) → 0`
uniformly for `u` in any set of the slice space with finite `L^{3/2}`-nets. -/
theorem eventually_uniform_curveL1_Sop_mulPhase_neg (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) {j : ι} {γ : ℝ → ℂ} {lo hi : ℝ}
    (hγ : ContinuousOn γ (Icc lo hi)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hS : ∀ w : F.SliceSpace X,
      F.curveL1 X j γ lo hi (R.Sop hX w) ≤ C * F.lpNormOn X (3 / 2) (sliceExt w))
    {P : F.SliceSpace X → Prop} {U : Set (F.SliceSpace X)}
    (hU : FinNets (fun u => F.lpNormOn X (3 / 2) (sliceExt u)) P U) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in cobounded ℂ, ∀ u ∈ U,
      F.curveL1 X j γ lo hi (R.Sop hX (F.mulPhase hX Φ (-k) u)) ≤ ENNReal.ofReal ε :=
  eventually_uniform_of_nets (l := cobounded ℂ)
    (fun k => ((R.Sop hX).comp (F.mulPhase hX Φ (-k))).toLinearMap.toAddMonoidHom)
    (nin := fun u => F.lpNormOn X (3 / 2) (sliceExt u)) (nout := F.curveL1 X j γ lo hi)
    (fun a b => curveL1_add_le hX hγ a b) hC (fun k x => by
      change F.curveL1 X j γ lo hi (R.Sop hX (F.mulPhase hX Φ (-k) x)) ≤ _
      refine (hS _).trans ?_
      gcongr
      exact lpNormOn_sliceExt_mulPhase_le hX hΦ.continuousOn _ _ _)
    (fun g _ hε' => R.eventually_curveL1_Sop_mulPhase_neg hX hΦ j γ lo hi g hε') hU hε

end FiniteRankCorrection

/-- **(hB) along a curve**: `curveL1 (K_k v) ≤ C' ‖v‖_{L¹}` for all `k` (paper:
`‖K_k r_k‖_{L¹(∂)} ≤ c ‖T(E_k Q r_k)‖_{3/2} ≤ c' ‖r_k‖₁`). -/
theorem exists_curveL1_expKernel_le (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel) (q : F.SliceSpace X)
    {j : ι} {γ : ℝ → ℂ} {lo hi : ℝ} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hS : ∀ w : F.SliceSpace X,
      F.curveL1 X j γ lo hi (RS.Sop hX w) ≤ C * F.lpNormOn X (3 / 2) (sliceExt w)) :
    ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ (k : ℂ) (v : F.SliceSpace X),
      F.curveL1 X j γ lo hi (expKernel hX Φ RS RT q k v) ≤ C' * F.lpNormOn X 1 (sliceExt v) := by
  obtain ⟨CT, hCT, hT⟩ := RT.exists_lpNormOn_Sop_le hX
  refine ⟨C * CT * ENNReal.ofReal ‖q‖, by simp [hC, hCT, ENNReal.mul_eq_top], fun k v => ?_⟩
  rw [expKernel_apply]
  calc F.curveL1 X j γ lo hi
        (RS.Sop hX (F.mulPhase hX Φ (-k) (RT.Sop hX (F.mulPhase hX Φ k (q * v)))))
      ≤ C * F.lpNormOn X (3 / 2)
          (sliceExt (F.mulPhase hX Φ (-k) (RT.Sop hX (F.mulPhase hX Φ k (q * v))))) := hS _
    _ ≤ C * F.lpNormOn X (3 / 2) (sliceExt (RT.Sop hX (F.mulPhase hX Φ k (q * v)))) := by
        gcongr
        exact lpNormOn_sliceExt_mulPhase_le hX hΦ.continuousOn _ _ _
    _ ≤ C * (CT * F.lpNormOn X 1 (sliceExt (F.mulPhase hX Φ k (q * v)))) := by
        gcongr
        exact hT _
    _ ≤ C * (CT * F.lpNormOn X 1 (sliceExt (q * v))) := by
        gcongr
        exact lpNormOn_sliceExt_mulPhase_le hX hΦ.continuousOn _ _ _
    _ ≤ C * (CT * (ENNReal.ofReal ‖q‖ * F.lpNormOn X 1 (sliceExt v))) := by
        gcongr
        exact lpNormOn_sliceExt_mul_le hX q v 1
    _ = C * CT * ENNReal.ofReal ‖q‖ * F.lpNormOn X 1 (sliceExt v) := by ring

/-- **(hA) along a curve**: `curveL1 (K_k a) / δ² → 0`, `δ = |k|^{-1/D}`, given the statement
(precompact) — finite `L^{3/2}`-nets of `{δ⁻² T(E_k (q a)) : |k| ≥ t₀}` — and the curve bound of
`S`. -/
theorem tendsto_curveL1_expKernel_div_sq (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (RS : D.FiniteRankCorrection) (RT : D'.FiniteRankCorrectionDel) (q a : F.SliceSpace X)
    {Dg t₀ : ℝ}
    (hU : FinNets (fun u => F.lpNormOn X (3 / 2) (sliceExt u)) (fun _ => True)
      ((fun k : ℂ => normalization Dg k • RT.Sop hX (F.mulPhase hX Φ k (q * a))) ''
        {k : ℂ | t₀ ≤ ‖k‖}))
    {j : ι} {γ : ℝ → ℂ} {lo hi : ℝ} (hγ : ContinuousOn γ (Icc lo hi)) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hS : ∀ w : F.SliceSpace X,
      F.curveL1 X j γ lo hi (RS.Sop hX w) ≤ C * F.lpNormOn X (3 / 2) (sliceExt w)) :
    Tendsto (fun k : ℂ =>
      (F.curveL1 X j γ lo hi (expKernel hX Φ RS RT q k a)).toReal / (‖k‖ ^ (-1 / Dg)) ^ 2)
      (cobounded ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfar : ∀ᶠ k : ℂ in cobounded ℂ, max t₀ 1 ≤ ‖k‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [RS.eventually_uniform_curveL1_Sop_mulPhase_neg hX hΦ hγ hC hS hU
    (ε := ε / 2) (by positivity), hfar] with k hunif hk
  have hk0 : 0 < ‖k‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hk)
  set δ : ℝ := ‖k‖ ^ (-1 / Dg)
  have hδ : 0 < δ := Real.rpow_pos_of_pos hk0 _
  have hδ2 : 0 < δ ^ 2 := by positivity
  set u := normalization Dg k • RT.Sop hX (F.mulPhase hX Φ k (q * a))
  have hu : u ∈ (fun k : ℂ => normalization Dg k • RT.Sop hX (F.mulPhase hX Φ k (q * a))) ''
      {k : ℂ | t₀ ≤ ‖k‖} := ⟨k, (le_max_left _ _).trans hk, rfl⟩
  have hnorm : ((δ ^ 2 : ℝ) : ℂ) * normalization Dg k = 1 := by
    simp only [normalization]
    rw [← Complex.ofReal_mul, Real.rpow_neg hδ.le, Real.rpow_two, mul_inv_cancel₀ hδ2.ne',
      Complex.ofReal_one]
  have hKa : expKernel hX Φ RS RT q k a =
      ((δ ^ 2 : ℝ) : ℂ) • RS.Sop hX (F.mulPhase hX Φ (-k) u) := by
    rw [← map_smul, ← map_smul, smul_smul, hnorm, one_smul]
    rfl
  have hle : (F.curveL1 X j γ lo hi (expKernel hX Φ RS RT q k a)).toReal ≤ δ ^ 2 * (ε / 2) := by
    rw [hKa, toReal_curveL1_smul, Complex.norm_real, Real.norm_of_nonneg hδ2.le]
    refine mul_le_mul_of_nonneg_left ?_ hδ2.le
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hunif u hu)
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have h0 : 0 ≤ (F.curveL1 X j γ lo hi (expKernel hX Φ RS RT q k a)).toReal :=
    ENNReal.toReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hδ2]
  nlinarith

end ParametrixData

/-! ### Face arcs and `hν` -/

section Surface

variable {M κ : Type*} [TopologicalSpace M] [T2Space M] [Fintype κ]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    {c : κ → RelativelyCompactSurfaceChart M}

variable (F X) in
/-- **A face arc**: the part `y ∈ [lo, hi]` of the flat face `y ↦ faceMap c face y` of the
surface chart `face`, read through `τ : M → Y` in the chart `j` of `Y`, is the chord-arc curve
`γ`, which lies in the core slice of `j`. -/
structure FaceArc (c : κ → RelativelyCompactSurfaceChart M) (τ : M → Y) where
  face : κ
  j : ι
  lo : ℝ
  hi : ℝ
  γ : ℝ → ℂ
  κc : ℝ
  Λc : ℝ
  le : lo ≤ hi
  chordArc : ChordArcOn γ (Icc lo hi) κc Λc
  source : ∀ y ∈ Icc lo hi, τ (faceMap c face y) ∈ (F.chart j).source
  eq : ∀ y ∈ Icc lo hi, γ y = F.chart j (τ (faceMap c face y))
  core : ∀ y ∈ Icc lo hi, γ y ∈ F.coreSlice X j

/-- Along a face arc, a function on `Y` reading as `sliceExt w` on the core slices reads as
`sliceExt w` along the curve. -/
theorem FaceArc.reading {τ : M → Y} (A : F.FaceArc X c τ) {G : Y → ℂ} {w : F.SliceSpace X}
    (hG : ∀ i, ∀ z ∈ F.coreSlice X i, G ((F.chart i).symm z) = sliceExt w i z) {y : ℝ}
    (hy : y ∈ Icc A.lo A.hi) : G (τ (faceMap c A.face y)) = sliceExt w A.j (A.γ y) := by
  have hz := A.core y hy
  have h := hG A.j _ hz
  rw [A.eq y hy, (F.chart A.j).left_inv (A.source y hy)] at h
  rw [h, A.eq y hy]

/-- **The face `L¹` norm is dominated by the arcs** covering the faces. -/
theorem faceL1_le_sum_arcs {τ : M → Y} {Λa : Type*} [Fintype Λa] (A : Λa → F.FaceArc X c τ)
    (hcov : ∀ m, faceSet c m ⊆ ⋃ l : {l // (A l).face = m}, Icc (A l).lo (A l).hi)
    (h : M → ℂ) :
    faceL1 c h ≤ ∑ l, ∫⁻ y in Icc (A l).lo (A l).hi, ‖h (faceMap c (A l).face y)‖ₑ := by
  classical
  unfold faceL1
  calc ∑ m, ∫⁻ y in faceSet c m, ‖h (faceMap c m y)‖ₑ
      ≤ ∑ m, ∑ l : {l // (A l).face = m},
          ∫⁻ y in Icc (A l).lo (A l).hi, ‖h (faceMap c m y)‖ₑ := by
        refine Finset.sum_le_sum fun m _ => ?_
        refine (lintegral_mono_set (hcov m)).trans ?_
        refine (lintegral_iUnion_le _ _).trans (le_of_eq ?_)
        exact tsum_fintype _
    _ = ∑ m, ∑ l : {l // (A l).face = m},
          ∫⁻ y in Icc (A l).lo (A l).hi, ‖h (faceMap c (A l).face y)‖ₑ := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
        rw [l.2]
    _ = ∑ l, ∫⁻ y in Icc (A l).lo (A l).hi, ‖h (faceMap c (A l).face y)‖ₑ :=
        Fintype.sum_fiberwise (fun l => (A l).face)
          (fun l => ∫⁻ y in Icc (A l).lo (A l).hi, ‖h (faceMap c (A l).face y)‖ₑ)

end Surface

namespace ParametrixData

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) Y] {D D' : F.ParametrixData X}
  {Φ : Y → ℂ}

variable {M κ : Type*} [TopologicalSpace M] [T2Space M] [Fintype κ]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ((⊤ : ℕ∞) : WithTop ℕ∞) M]
    {c : κ → RelativelyCompactSurfaceChart M} [MeasurableSpace M] [BorelSpace M]

open DegeneratePhase in
/-- **`hν` for the CGO remainders from face arcs** (Lemma 12, boundary part of `eq:small`).

Data: the Lemma 6 fixed points `r_k = K_k (a + r_k)`; the statement (precompact) as finite
`L^{3/2}`-nets of `{δ⁻² T(E_k (q a)) : |k| ≥ t₀}`; a remainder `ρ_k = ρY_k ∘ τ` on `M` whose
`Y`-function reads as `sliceExt (r k)` on the core slices; finitely many face arcs covering the
flat faces, and on each arc the curve bound `∫_arc |(S w)_j ∘ γ| ≤ C ‖w‖_{3/2}` of `S`
(`FiniteRankCorrection.exists_lintegral_Sop_curve_le`, file `RemainderBoundaryCurve`).

Conclusion: `|k|^{2/D} ∫ |ρ_k| dν → 0`. In the proof `r_k = K_k a + K_k r_k` (the split
`ρ_k = A_k + B_k`), (hB) is `exists_curveL1_expKernel_le` plus the interior conclusion and (hA) is
`tendsto_curveL1_expKernel_div_sq`. -/
theorem tendsto_rpow_mul_integral_faceMeasure_of_arcs (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (q a : F.SliceSpace X) {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {Dg t₀ : ℝ}
    (hU : FinNets (fun u => F.lpNormOn X (3 / 2) (sliceExt u)) (fun _ => True)
      ((fun k : ℂ => normalization Dg k • RT.Sop hX (F.mulPhase hX Φ k (q * a))) ''
        {k : ℂ | t₀ ≤ ‖k‖}))
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) [CompactSpace M]
    (N : SurfaceConductivityDensity c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρp : SmoothPartitionOfUnity κ (𝓡∂ 2) M univ)
    {τ : M → Y} {ρ : ℂ → M → ℂ} {ρY : ℂ → Y → ℂ} (hρ : ∀ k x, ρ k x = ρY k (τ x))
    (hρY : ∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
      ρY k ((F.chart i).symm z) = sliceExt (r k) i z)
    (hρm : ∀ᶠ k in cobounded ℂ, Measurable (ρ k))
    {Λa : Type*} [Fintype Λa] (A : Λa → F.FaceArc X c τ)
    (hcov : ∀ m, faceSet c m ⊆ ⋃ l : {l // (A l).face = m}, Icc (A l).lo (A l).hi)
    (hS : ∀ l, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : F.SliceSpace X,
      F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (RS.Sop hX w) ≤
        C * F.lpNormOn X (3 / 2) (sliceExt w)) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp))
      (cobounded ℂ) (𝓝 0) := by
  choose C hC hSl using hS
  choose C' hC' hB using fun l => exists_curveL1_expKernel_le hX hΦ RS RT q (hC l) (hSl l)
  have hAl := fun l => tendsto_curveL1_expKernel_div_sq hX hΦ RS RT q a hU
    (A l).chordArc.continuousOn (hC l) (hSl l)
  have hint := tendsto_lpNormOn_remainder_div_sq hX hΦ RS RT q a hr hU
  obtain ⟨Cν, hCν, hcmp⟩ := exists_lintegral_faceMeasure_le hc N hs₁ hs₂ hs₁pos ρp
  set cv : Λa → ℂ → ℝ := fun l k =>
    (F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (expKernel hX Φ RS RT q k a)).toReal
  set n1 : ℂ → ℝ := fun k => (F.lpNormOn X 1 (sliceExt (r k))).toReal
  set L : ℂ → ℝ := fun k => ∑ l, (cv l k + (C' l).toReal * n1 k)
  have hL : Tendsto (fun k : ℂ => L k / (‖k‖ ^ (-1 / Dg)) ^ 2) (cobounded ℂ) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset Λa)
      fun l _ => (hAl l).add (hint.const_mul (C' l).toReal)
    simp only [mul_zero, add_zero, Finset.sum_const_zero] at h
    refine h.congr fun k => ?_
    simp only [L, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  refine tendsto_rpow_mul_of_le_div_sq (C := Cν.toReal) (L := L)
    (fun k => integral_nonneg fun x => norm_nonneg _) ?_ hL
  filter_upwards [hρm, hρY, hr] with k hkm hkY hkr
  have h1 : ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp) ≤
      (∫⁻ x, ‖ρ k x‖ₑ ∂(faceMeasure N s₁ s₂ ρp)).toReal := by
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_lintegral_norm _).trans (le_of_eq ?_)
    congr 1
    refine lintegral_congr fun x => ?_
    rw [norm_norm, ofReal_norm]
  have hread : ∀ l, ∫⁻ y in Icc (A l).lo (A l).hi, ‖ρ k (faceMap c (A l).face y)‖ₑ =
      F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (r k) := by
    intro l
    refine setLIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    rw [hρ, (A l).reading hkY hy]
  have hsplit : ∀ l, F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (r k) ≤
      F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (expKernel hX Φ RS RT q k a) +
        C' l * F.lpNormOn X 1 (sliceExt (r k)) := by
    intro l
    calc F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (r k)
        = F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi
            (expKernel hX Φ RS RT q k a + expKernel hX Φ RS RT q k (r k)) := by
          rw [← map_add, ← hkr]
      _ ≤ _ := curveL1_add_le hX (A l).chordArc.continuousOn _ _
      _ ≤ _ := by gcongr; exact hB l k (r k)
  have hfin : ∀ l, F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (expKernel hX Φ RS RT q k a) +
      C' l * F.lpNormOn X 1 (sliceExt (r k)) ≠ ⊤ := fun l =>
    ENNReal.add_ne_top.2 ⟨curveL1_ne_top _ _ _ _ _,
      ENNReal.mul_ne_top (hC' l) (lpNormOn_sliceExt_ne_top hX 1 _)⟩
  have h2 : ∫⁻ x, ‖ρ k x‖ₑ ∂(faceMeasure N s₁ s₂ ρp) ≤
      Cν * ∑ l, (F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (expKernel hX Φ RS RT q k a) +
        C' l * F.lpNormOn X 1 (sliceExt (r k))) := by
    refine (hcmp _ hkm.eNorm).trans ?_
    gcongr
    calc ∑ j, ∫⁻ y in faceSet c j, ‖ρ k (faceMap c j y)‖ₑ = faceL1 c (fun x => ρ k x) := rfl
      _ ≤ ∑ l, ∫⁻ y in Icc (A l).lo (A l).hi, ‖ρ k (faceMap c (A l).face y)‖ₑ :=
          faceL1_le_sum_arcs A hcov _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [hread]
          exact hsplit l
  have hsum : (∑ l, (F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi
      (expKernel hX Φ RS RT q k a) + C' l * F.lpNormOn X 1 (sliceExt (r k)))).toReal = L k := by
    rw [ENNReal.toReal_sum fun l _ => hfin l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.toReal_add (curveL1_ne_top _ _ _ _ _)
      (ENNReal.mul_ne_top (hC' l) (lpNormOn_sliceExt_ne_top hX 1 _)), ENNReal.toReal_mul]
  have h3 := h1.trans (ENNReal.toReal_mono (ENNReal.mul_ne_top hCν
    (ENNReal.sum_ne_top.2 fun l _ => hfin l)) h2)
  rwa [ENNReal.toReal_mul, hsum] at h3

open DegeneratePhase in
/-- **The statement (precompact)** in slice-space form, from the chartwise planar data. -/
theorem finNets_of_planar (hX : IsCompact X) (hΦ : F.IsOscillatingPhase X Φ)
    (RT : D'.FiniteRankCorrectionDel) (hR : RT.SmoothWeights) (q a : F.SliceSpace X) {Dg : ℝ}
    (hD : 7 / 3 < Dg) (data : ∀ i, F.ChartPlanarData X Φ (sliceExt (q * a)) Dg i) :
    FinNets (fun u => F.lpNormOn X (3 / 2) (sliceExt u)) (fun _ => True)
      ((fun k : ℂ => normalization Dg k • RT.Sop hX (F.mulPhase hX Φ k (q * a))) ''
        {k : ℂ | 1 ≤ ‖k‖}) := by
  obtain ⟨c₀, K₁, K₂, -, hK₁, hK₂, hsplit⟩ := chartIBPSplit_of_planar hX hΦ hD data
  have hf : F.BddData X (sliceExt (q * a)) :=
    ⟨measurable_sliceExt hX _, fun i => ⟨‖q * a‖, fun z _ => norm_sliceExt_le _ i z⟩⟩
  have hfun := RT.finNets_of_chartIBPSplit hX hR hΦ hf (by linarith) hK₁ hK₂ one_pos hsplit
  refine finNets_comp_of_nets sliceExt sliceExt_sub (F.lpNormOn X (3 / 2))
    (fun a b => lpNormOn_add_le one_le_three_halves a b) (lpNormOn_neg _) fun ε hε => ?_
  obtain ⟨N, -, hN⟩ := hfun ε hε
  refine ⟨N, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨g, hg, hle⟩ := hN _ ⟨k, hk, rfl⟩
  refine ⟨g, hg, le_of_eq_of_le ?_ hle⟩
  refine lpNormOn_congr hX _ fun i z hz => ?_
  simp only [Pi.sub_apply, sliceExt_smul, Pi.smul_apply, RT.sliceExt_Sop_eq hX _ hz,
    sliceExt_mulPhase hX hΦ.continuousOn]

open DegeneratePhase in
/-- **`hν` from face arcs and the chartwise planar data** (`Dg > 7/3`, `T` with smooth
weights). -/
theorem tendsto_rpow_mul_integral_faceMeasure_of_arcs_planar (hX : IsCompact X)
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) (hR : RT.SmoothWeights) (q a : F.SliceSpace X)
    {r : ℂ → F.SliceSpace X}
    (hr : ∀ᶠ k in cobounded ℂ, r k = expKernel hX Φ RS RT q k (a + r k)) {Dg : ℝ}
    (hD : 7 / 3 < Dg) (data : ∀ i, F.ChartPlanarData X Φ (sliceExt (q * a)) Dg i)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) [CompactSpace M]
    (N : SurfaceConductivityDensity c) {s₁ s₂ : M → ℝ}
    (hs₁ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) s₁)
    (hs₂ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) s₂)
    (hs₁pos : ∀ x, 0 < s₁ x) (ρp : SmoothPartitionOfUnity κ (𝓡∂ 2) M univ)
    {τ : M → Y} {ρ : ℂ → M → ℂ} {ρY : ℂ → Y → ℂ} (hρ : ∀ k x, ρ k x = ρY k (τ x))
    (hρY : ∀ᶠ k in cobounded ℂ, ∀ i, ∀ z ∈ F.coreSlice X i,
      ρY k ((F.chart i).symm z) = sliceExt (r k) i z)
    (hρm : ∀ᶠ k in cobounded ℂ, Measurable (ρ k))
    {Λa : Type*} [Fintype Λa] (A : Λa → F.FaceArc X c τ)
    (hcov : ∀ m, faceSet c m ⊆ ⋃ l : {l // (A l).face = m}, Icc (A l).lo (A l).hi)
    (hS : ∀ l, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ w : F.SliceSpace X,
      F.curveL1 X (A l).j (A l).γ (A l).lo (A l).hi (RS.Sop hX w) ≤
        C * F.lpNormOn X (3 / 2) (sliceExt w)) :
    Tendsto (fun k : ℂ => ‖k‖ ^ (2 / Dg) * ∫ x, ‖ρ k x‖ ∂(faceMeasure N s₁ s₂ ρp))
      (cobounded ℂ) (𝓝 0) :=
  tendsto_rpow_mul_integral_faceMeasure_of_arcs hX hΦ RS RT q a hr
    (finNets_of_planar hX hΦ RT hR q a hD data) hc N hs₁ hs₂ hs₁pos ρp hρ hρY hρm A hcov hS

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.eventually_uniform_curveL1_Sop_mulPhase_neg
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exists_curveL1_expKernel_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_curveL1_expKernel_div_sq
#print axioms PLaplaceGenus.HolChartFamily.faceL1_le_sum_arcs
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_rpow_mul_integral_faceMeasure_of_arcs
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.finNets_of_planar
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.tendsto_rpow_mul_integral_faceMeasure_of_arcs_planar
