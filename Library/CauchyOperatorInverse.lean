import CauchyOperatorInverseApprox
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The right inverse `S` of `∂̄` (Lemma "Global inverses", `∂̄` case)

Let `D : F.ParametrixData X` and `R : D.FiniteRankCorrection` (which exists under the density
hypothesis `DbarDenseOn F X`, `exists_finiteRankCorrection`). With `H = K - ∂̄ B` (`R.H`):

* `HolChartFamily.SliceSpace F X = Π i, (coreSlice X i →ᵇ ℂ)`, a Banach space with the sup norm
  over the core slices; `sliceExt` (extension by zero) and `sliceRestr` (restriction of a family
  continuous on the core slices).
* `FiniteRankCorrection.Hop` : `H` as a continuous linear operator on `SliceSpace F X`, with
  `‖Hop‖ ≤ 1/2` (`norm_Hop_le`).
* `FiniteRankCorrection.resolvent = (I + Hop)⁻¹ = ∑' n, (-Hop) ^ n` (Neumann series,
  `Units.oneSub`).
* `FiniteRankCorrection.S f = (P - B) g` with `g = f - H (sliceExt ((I + Hop)⁻¹ f))`; on the core
  slices `g = (I + H)⁻¹ f`, so this is `S = (P - B)(I + H)⁻¹`.
* `FiniteRankCorrection.dzbar_S_apply` : **`∂̄ (S f) = f` over `interior X`**, for `(0,1)`-forms
  `f` continuous on the core slices and `C^1` over `interior X`.
* `HolChartFamily.exists_dbar_rightInverse` : the existence statement under `DbarDenseOn F X`.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate ENNReal BoundedContinuousFunction

noncomputable section

namespace PLaplaceGenus

theorem dzbar_sub_of_differentiableAt {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) : dzbar (f - g) z = dzbar f z - dzbar g z := by
  simp [dzbar, conjWirtingerDeriv_sub hf hg]

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  (F : HolChartFamily Y ι)

/-! ### The Banach space of continuous families on the core slices -/

/-- Families of bounded continuous functions on the core slices of `X`, with the sup norm. -/
abbrev SliceSpace (X : Set Y) : Type _ := (i : ι) → (↥(F.coreSlice X i) →ᵇ ℂ)

variable {F} {X : Set Y}

open Classical in
/-- Extension by zero of a family on the core slices to a coefficient family. -/
def sliceExt (u : F.SliceSpace X) : ι → ℂ → ℂ := fun i z =>
  if h : z ∈ F.coreSlice X i then u i ⟨z, h⟩ else 0

theorem sliceExt_of_mem (u : F.SliceSpace X) {i : ι} {z : ℂ} (h : z ∈ F.coreSlice X i) :
    sliceExt u i z = u i ⟨z, h⟩ := by
  simp [sliceExt, h]

theorem sliceExt_of_notMem (u : F.SliceSpace X) {i : ι} {z : ℂ} (h : z ∉ F.coreSlice X i) :
    sliceExt u i z = 0 := by
  simp [sliceExt, h]

theorem continuousOn_sliceExt (u : F.SliceSpace X) (i : ι) :
    ContinuousOn (sliceExt u i) (F.coreSlice X i) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (F.coreSlice X i).domRestrict (sliceExt u i) = u i :=
    funext fun z => sliceExt_of_mem u z.2
  rw [h]
  exact (u i).continuous

theorem sliceExt_add (u v : F.SliceSpace X) : sliceExt (u + v) = sliceExt u + sliceExt v := by
  funext i z
  by_cases h : z ∈ F.coreSlice X i
  · simp [sliceExt_of_mem _ h]
  · simp [sliceExt_of_notMem _ h]

theorem sliceExt_smul (c : ℂ) (u : F.SliceSpace X) : sliceExt (c • u) = c • sliceExt u := by
  funext i z
  by_cases h : z ∈ F.coreSlice X i
  · simp [sliceExt_of_mem _ h]
  · simp [sliceExt_of_notMem _ h]

variable [Fintype ι]

theorem norm_sliceExt_le (u : F.SliceSpace X) (i : ι) (z : ℂ) : ‖sliceExt u i z‖ ≤ ‖u‖ := by
  by_cases h : z ∈ F.coreSlice X i
  · rw [sliceExt_of_mem _ h]
    exact ((u i).norm_coe_le_norm _).trans (norm_le_pi_norm u i)
  · rw [sliceExt_of_notMem _ h, norm_zero]
    exact norm_nonneg _

theorem supNormOn_sliceExt_le (u : F.SliceSpace X) :
    F.supNormOn X (sliceExt u) ≤ ENNReal.ofReal ‖u‖ :=
  supNormOn_le_ofReal fun i z _ => norm_sliceExt_le u i z

variable [T2Space Y]

/-- Restriction of a family continuous on the (compact) core slices. -/
def sliceRestr (hX : IsCompact X) (g : ι → ℂ → ℂ)
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) : F.SliceSpace X := fun i =>
  haveI : CompactSpace (F.coreSlice X i) := isCompact_iff_compactSpace.1 (F.isCompact_coreSlice hX i)
  BoundedContinuousFunction.mkOfCompact ⟨(F.coreSlice X i).domRestrict (g i), (hg i).domRestrict⟩

omit [Fintype ι] in
@[simp]
theorem sliceRestr_apply (hX : IsCompact X) (g : ι → ℂ → ℂ)
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) (i : ι) (z : F.coreSlice X i) :
    sliceRestr hX g hg i z = g i z :=
  rfl

theorem norm_sliceRestr_le (hX : IsCompact X) {g : ι → ℂ → ℂ}
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, ‖g i z‖ ≤ C) : ‖sliceRestr hX g hg‖ ≤ C :=
  (pi_norm_le_iff_of_nonneg hC).2 fun i =>
    (BoundedContinuousFunction.norm_le hC).2 fun z => h i z z.2

open Classical in
/-- Restriction, with junk value `0` for data not continuous on the core slices. -/
def sliceRestr' (F : HolChartFamily Y ι) (hX : IsCompact X) (g : ι → ℂ → ℂ) : F.SliceSpace X :=
  if h : ∀ i, ContinuousOn (g i) (F.coreSlice X i) then sliceRestr hX g h else 0

theorem sliceRestr'_eq (hX : IsCompact X) {g : ι → ℂ → ℂ}
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) : sliceRestr' F hX g = sliceRestr hX g hg := by
  simp [sliceRestr', hg]

omit [Fintype ι] [T2Space Y] in
theorem kernelOp_congr [Fintype ι] {k : ι → ι → ℂ → ℂ → ℂ} {f f' : ι → ℂ → ℂ}
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, f i z = f' i z) :
    F.kernelOp X k f = F.kernelOp X k f' := by
  funext j z
  simp only [kernelOp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [indicator_congr fun ζ hζ => h i ζ hζ]

/-! ### The operator `H` on the slice space and the Neumann series -/

namespace ParametrixData

namespace FiniteRankCorrection

variable [IsManifold 𝓘(ℂ, ℂ) 1 Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {D : F.ParametrixData X}
  (R : D.FiniteRankCorrection)

theorem continuous_corrKernel_right (i j : ι) (z : ℂ) : Continuous (R.corrKernel i j z) :=
  (D.continuous_kernel_right i j z).sub (continuous_finsetSum _ fun t _ =>
    (continuous_ofReal.comp (R.continuous_φ i t)).mul continuous_const)

theorem kernelOp_corr_add (hX : IsCompact X) {f g : ι → ℂ → ℂ}
    (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) :
    F.kernelOp X R.corrKernel (f + g) = F.kernelOp X R.corrKernel f + F.kernelOp X R.corrKernel g :=
  kernelOp_add
    (fun i j z => integrable_mul_indicator hX (R.continuous_corrKernel_right i j z).continuousOn
      (hf i))
    (fun i j z => integrable_mul_indicator hX (R.continuous_corrKernel_right i j z).continuousOn
      (hg i))

theorem continuousOn_kernelOp_corr (hX : IsCompact X) {g : ι → ℂ → ℂ}
    (hg : ∀ i, ContinuousOn (g i) (F.coreSlice X i)) (j : ι) :
    ContinuousOn (F.kernelOp X R.corrKernel g j) (F.coreSlice X j) :=
  (continuousOn_kernelOp (F.chart j).open_target (fun i => R.continuousOn_corrKernel i j)
    (fun i => integrable_indicator_coreSlice hX (hg i))).mono (F.coreSlice_subset_target X j)

omit [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
/-- Pointwise bound `‖(H u) z‖ ≤ ‖u‖ / 2` on the core slices. -/
theorem norm_kernelOp_corr_sliceExt_le (u : F.SliceSpace X) {j : ι} {z : ℂ}
    (hz : z ∈ F.coreSlice X j) :
    ‖F.kernelOp X R.corrKernel (sliceExt u) j z‖ ≤ 1 / 2 * ‖u‖ := by
  have h1 : ‖F.kernelOp X R.corrKernel (sliceExt u) j z‖ₑ ≤ 1 / 2 * ENNReal.ofReal ‖u‖ :=
    (enorm_le_supNormOn _ hz).trans <|
      (supNormOn_kernelOp_le (fun i j z hz ζ hζ => R.bound i j z hz ζ hζ) _).trans <|
        (mul_le_mul' R.small (supNormOn_sliceExt_le u))
  have h2 : (1 / 2 : ℝ≥0∞) * ENNReal.ofReal ‖u‖ = ENNReal.ofReal (1 / 2 * ‖u‖) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_div_of_pos two_pos]
    simp
  rw [h2, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  exact h1

/-- `H` acting on the slice space, as a linear map. -/
def Hlin (hX : IsCompact X) : F.SliceSpace X →ₗ[ℂ] F.SliceSpace X where
  toFun u := sliceRestr hX (F.kernelOp X R.corrKernel (sliceExt u))
    (fun j => R.continuousOn_kernelOp_corr hX (fun i => continuousOn_sliceExt u i) j)
  map_add' u v := by
    funext i
    ext z
    simp [sliceExt_add,
      R.kernelOp_corr_add hX (continuousOn_sliceExt u) (continuousOn_sliceExt v)]
  map_smul' c u := by
    funext i
    ext z
    simp [sliceExt_smul, kernelOp_smul]

/-- **`H` as a continuous linear operator** on the slice space, of norm at most `1/2`. -/
def Hop (hX : IsCompact X) : F.SliceSpace X →L[ℂ] F.SliceSpace X :=
  (R.Hlin hX).mkContinuous (1 / 2) fun u =>
    norm_sliceRestr_le hX (fun j => R.continuousOn_kernelOp_corr hX (continuousOn_sliceExt u) j)
      (by positivity) fun _ _ hz => R.norm_kernelOp_corr_sliceExt_le u hz

theorem Hop_apply (hX : IsCompact X) (u : F.SliceSpace X) (i : ι) (z : F.coreSlice X i) :
    R.Hop hX u i z = F.kernelOp X R.corrKernel (sliceExt u) i z :=
  rfl

theorem norm_Hop_le (hX : IsCompact X) : ‖R.Hop hX‖ ≤ 1 / 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

theorem norm_neg_Hop_lt_one (hX : IsCompact X) : ‖-R.Hop hX‖ < 1 := by
  rw [norm_neg]
  exact (R.norm_Hop_le hX).trans_lt (by norm_num)

/-- **The Neumann series** `(I + H)⁻¹ = ∑' n, (-H) ^ n` on the slice space. -/
def resolvent (hX : IsCompact X) : F.SliceSpace X →L[ℂ] F.SliceSpace X :=
  ↑(Units.oneSub (-R.Hop hX) (R.norm_neg_Hop_lt_one hX))⁻¹

theorem resolvent_eq_tsum (hX : IsCompact X) :
    R.resolvent hX = ∑' n : ℕ, (-R.Hop hX) ^ n :=
  rfl

/-- `(I + H) (I + H)⁻¹ = I`. -/
theorem resolvent_spec (hX : IsCompact X) (w : F.SliceSpace X) :
    R.resolvent hX w + R.Hop hX (R.resolvent hX w) = w := by
  have h := congrArg (fun T : F.SliceSpace X →L[ℂ] F.SliceSpace X => T w)
    (Units.mul_inv (Units.oneSub (-R.Hop hX) (R.norm_neg_Hop_lt_one hX)))
  simpa [resolvent, sub_neg_eq_add] using h

/-- `(I + H)⁻¹ (I + H) = I`. -/
theorem resolvent_spec' (hX : IsCompact X) (w : F.SliceSpace X) :
    R.resolvent hX (w + R.Hop hX w) = w := by
  have h := congrArg (fun T : F.SliceSpace X →L[ℂ] F.SliceSpace X => T w)
    (Units.inv_mul (Units.oneSub (-R.Hop hX) (R.norm_neg_Hop_lt_one hX)))
  simpa [resolvent, sub_neg_eq_add] using h

/-! ### The right inverse -/

/-- The Neumann solution `(I + H)⁻¹ f` on the core slices, extended by zero. -/
def solve (hX : IsCompact X) (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  sliceExt (R.resolvent hX (sliceRestr' F hX f))

/-- The global representative `g = f - H ((I + H)⁻¹ f)` of `(I + H)⁻¹ f`: it agrees with
`(I + H)⁻¹ f` on the core slices (`G_eq_solve`) and is as regular as `f` over `interior X`. -/
def G (hX : IsCompact X) (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  f - R.H (R.solve hX f)

/-- **The right inverse** `S = (P - B)(I + H)⁻¹`. -/
def S (hX : IsCompact X) (f : ι → ℂ → ℂ) : ι → ℂ → ℂ :=
  D.P (R.G hX f) - ((R.B (R.G hX f) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ)

theorem S_mem (hX : IsCompact X) (f : ι → ℂ → ℂ) : R.S hX f ∈ F.formSpace 0 0 :=
  (F.formSpace 0 0).sub_mem (D.P_mem _) (F.smoothFormSpace_le 0 0 (R.B _).2)

theorem H_solve (hX : IsCompact X) (f : ι → ℂ → ℂ) :
    R.H (R.solve hX f) = F.kernelOp X R.corrKernel (R.solve hX f) :=
  R.H_eq_kernelOp hX (continuousOn_sliceExt _)

/-- On the core slices, `solve f + H (solve f) = f`. -/
theorem solve_add_H (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {i : ι} {z : ℂ}
    (hz : z ∈ F.coreSlice X i) : R.solve hX f i z + R.H (R.solve hX f) i z = f i z := by
  have h := congrArg (fun w : F.SliceSpace X => w i ⟨z, hz⟩)
    (R.resolvent_spec hX (sliceRestr' F hX f))
  rw [sliceRestr'_eq hX hcont] at h
  change R.resolvent hX (sliceRestr hX f hcont) i ⟨z, hz⟩ +
    R.Hop hX (R.resolvent hX (sliceRestr hX f hcont)) i ⟨z, hz⟩ = f i z at h
  rw [Hop_apply] at h
  rw [R.H_solve hX f, solve, sliceExt_of_mem _ hz, sliceRestr'_eq hX hcont]
  exact h

/-- `G f = solve f` on the core slices. -/
theorem G_eq_solve (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {i : ι} {z : ℂ}
    (hz : z ∈ F.coreSlice X i) : R.G hX f i z = R.solve hX f i z := by
  have h := R.solve_add_H hX hcont hz
  simp only [G, Pi.sub_apply]
  linear_combination -h

theorem continuousOn_G (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) (i : ι) :
    ContinuousOn (R.G hX f i) (F.coreSlice X i) :=
  (continuousOn_sliceExt _ i).congr fun _ hz => R.G_eq_solve hX hcont hz

/-- `H` only sees the core slices: `H (G f) = H (solve f)`. -/
theorem H_G (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) :
    R.H (R.G hX f) = R.H (R.solve hX f) := by
  rw [R.H_eq_kernelOp hX (R.continuousOn_G hX hcont), R.H_solve hX f]
  exact kernelOp_congr fun i z hz => R.G_eq_solve hX hcont hz

theorem G_mem (hX : IsCompact X) {f : ι → ℂ → ℂ} (hf : f ∈ F.formSpace 0 1) :
    R.G hX f ∈ F.formSpace 0 1 :=
  (F.formSpace 0 1).sub_mem hf ((F.formSpace 0 1).sub_mem (D.K_mem _)
    (F.smoothFormSpace_le 0 1 (F.dbar (R.B _)).2))

theorem contDiffOn_G (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hsmooth : ∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) (i : ι) :
    ContDiffOn ℝ 1 (R.G hX f i) (F.interiorSlice X i) :=
  (hsmooth i).sub (((D.contDiffOn_K hX (continuousOn_sliceExt _) i).mono inter_subset_left).sub
    ((((F.dbar (R.B (R.solve hX f))).2.2 i).of_le (by simp)).mono inter_subset_left))

/-- **`∂̄ S = I` over `interior X`**: for a `(0,1)`-form `f` continuous on the core slices and
`C^1` over `interior X`, `∂̄ (S f) = f` in chart `j` at every point over `interior X`. -/
theorem dzbar_S_apply (hX : IsCompact X) {f : ι → ℂ → ℂ} (hf : f ∈ F.formSpace 0 1)
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hsmooth : ∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) (hzX : (F.chart j).symm z ∈ interior X) :
    dzbar (R.S hX f j) z = f j z := by
  set g := R.G hX f with hgdef
  have hgm := R.G_mem hX hf
  have hgc := R.continuousOn_G hX hcont
  have hgs := R.contDiffOn_G hX hsmooth
  have hS : R.S hX f j = D.P g j - ((R.B g : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j := rfl
  rw [hS, dzbar_sub_of_differentiableAt (D.differentiableAt_P hX hgc hgs hz hzX)
    (F.differentiableAt_of_smooth (R.B g).2 hz), D.dzbar_P_apply hX hgm hgc hgs hz hzX,
    ← F.dbar_apply_of_mem (R.B g) hz]
  have hH : R.H g j z = D.K g j z - ((F.dbar (R.B g) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j z :=
    rfl
  have hHG := congrFun (congrFun (R.H_G hX hcont) j) z
  have hG : g j z = f j z - R.H (R.solve hX f) j z := rfl
  rw [← hgdef] at hHG
  linear_combination hG + hH.symm + hHG

end FiniteRankCorrection

end ParametrixData

/-- **Global right inverse of `∂̄`** (Lemma "Global inverses", `∂̄` case, right inverse identity),
under the density hypothesis: there is an operator `S` from coefficient families to coefficient
families of functions such that `∂̄ (S f) = f` over `interior X` for every `(0,1)`-form `f`
continuous on the core slices and `C^1` over `interior X`. It is `S = (P - B)(I + H)⁻¹` with
`H = K - ∂̄ B`, `B` of finite rank and `‖H‖ ≤ 1/2`. -/
theorem exists_dbar_rightInverse [IsManifold 𝓘(ℂ, ℂ) ∞ Y] (hX : IsCompact X)
    (D : F.ParametrixData X) (hdense : F.DbarDenseOn X) :
    ∃ S : (ι → ℂ → ℂ) → (ι → ℂ → ℂ), (∀ f, S f ∈ F.formSpace 0 0) ∧
      ∀ f ∈ F.formSpace 0 1, (∀ i, ContinuousOn (f i) (F.coreSlice X i)) →
        (∀ i, ContDiffOn ℝ 1 (f i) (F.interiorSlice X i)) →
          ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ interior X →
            dzbar (S f j) z = f j z := by
  obtain ⟨R⟩ := D.exists_finiteRankCorrection hX hdense
  exact ⟨R.S hX, R.S_mem hX, fun f hf hcont hsmooth j z hz hzX =>
    R.dzbar_S_apply hX hf hcont hsmooth hz hzX⟩

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.norm_Hop_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.resolvent_spec
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.dzbar_S_apply
#print axioms PLaplaceGenus.HolChartFamily.exists_dbar_rightInverse
