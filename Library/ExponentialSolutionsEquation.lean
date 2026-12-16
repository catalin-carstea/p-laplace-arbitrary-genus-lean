import ExponentialSolutionsFixed
import CauchyOperatorCompactSmooth
import CauchyOperatorCompactDelSmooth
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Lemma "Existence and differentiated leading term", part 2: the equation

Fix `k`, a fixed point `r = K_k (a + r)` on the slice space (part 1,
`exists_expKernel_fixedPoint`), with `q = sliceRestr' F hX Qc` and `a` replaced by its slice.
We build global coefficient families (chart readings on the full chart targets):

* `expTIn  = E_k Qc (a + r)`            (input of `T`, `r` extended by zero);
* `expTOut = T (expTIn)`                 (a `(0,1)`-form);
* `expDbarRem = E_k⁻¹ T (E_k Qc (a + r))` (a `(0,1)`-form);
* `expRem  = S (expDbarRem)`             (a function, the global representative of `r_k`);
* `expSol  = e^{kΦ} (a + expRem)`        (the solution `u_k`).

Results:

* `sliceRestr_expRem` : `expRem = r` on the core slices; `norm_expRem_le` : `‖expRem‖ ≤ ‖r‖`
  over all of `X` (in every chart, when the family covers `X`).
* `expTOut_eq` : `T` may be fed the global family `E_k Qc (a + expRem)` instead.
* **Regularity** `contDiffOn_expTOut` etc.: the regularity class `C^n` of `expRem` over
  `interior X` propagates to all the families. The regularity of `expRem` itself is a
  *hypothesis* (`hreg`) below: the available smoothing statement `contDiffOn_S` maps `C^n` data
  to `C^n` outputs without a gain, so it cannot start a bootstrap from continuous data.
* Under `hreg : C^1` over `interior X`, pointwise at every chart point over `interior X`:
  - `dz_expTOut`            : `∂ (T (E_k Qc (a + r))) = E_k Qc (a + r)`;
  - `dzbar_expRem`          : `∂̄ r = E_k⁻¹ T (E_k Qc (a + r))`;
  - `dz_phase_mul_dzbar_expRem` : `∂ (E_k ∂̄ r) = E_k Qc (a + r)`;
  - `dz_dzbar_expSol`       : `∂ ∂̄ u_k = Qc u_k`;
  - `dz_dzbar_const_mul_exp_mul_expRem` : `∂ ∂̄ (c e^{kΦ} r) = c e^{kΦ} Qc (a + r)`.
-/

open Set Filter Function Complex Metric Bornology TauCeti
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} {F : HolChartFamily Y ι}

/-! ### Smoothness of the phase -/

theorem IsOscillatingPhase.contDiffOn_phaseChart {X : Set Y} {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) (i : ι) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (F.phaseChart Φ i) (F.chart i).target :=
  ((hΦ.holo i).contDiffOn (F.chart i).open_target).restrict_scalars ℝ

theorem IsOscillatingPhase.contDiffOn_phaseFactor {X : Set Y} {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) (k : ℂ) (i : ι) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (F.phaseFactor Φ k i) (F.chart i).target := by
  have h1 : ContDiffOn ℝ n (fun z => k * F.phaseChart Φ i z) (F.chart i).target :=
    contDiffOn_const.mul (hΦ.contDiffOn_phaseChart i)
  have h2 : ContDiffOn ℝ n (fun z => conj (k * F.phaseChart Φ i z)) (F.chart i).target :=
    Complex.conjCLE.contDiff.comp_contDiffOn h1
  exact (h1.sub h2).cexp

theorem phaseFactor_mem (Φ : Y → ℂ) (k : ℂ) :
    (fun i z => F.phaseFactor Φ k i z) ∈ F.formSpace 0 0 :=
  F.ofFun_mem fun y => cexp (k * Φ y - conj (k * Φ y))

theorem phaseFactor_mul_neg (Φ : Y → ℂ) (k : ℂ) (i : ι) (z : ℂ) :
    F.phaseFactor Φ k i z * F.phaseFactor Φ (-k) i z = 1 := by
  rw [phaseFactor_neg]
  exact mul_inv_cancel₀ (by
    intro h
    have := F.norm_phaseFactor Φ k i z
    rw [h, norm_zero] at this
    exact zero_ne_one this)

/-- `e^{kΦ} E_k⁻¹ = conj (e^{kΦ})`. -/
theorem cexp_mul_phaseFactor_neg (Φ : Y → ℂ) (k : ℂ) (i : ι) (z : ℂ) :
    cexp (k * F.phaseChart Φ i z) * F.phaseFactor Φ (-k) i z =
      conj (cexp (k * F.phaseChart Φ i z)) := by
  rw [phaseFactor, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [neg_mul, map_neg]
  ring

/-- `conj (e^{kΦ}) E_k = e^{kΦ}`. -/
theorem conj_cexp_mul_phaseFactor (Φ : Y → ℂ) (k : ℂ) (i : ι) (z : ℂ) :
    conj (cexp (k * F.phaseChart Φ i z)) * F.phaseFactor Φ k i z =
      cexp (k * F.phaseChart Φ i z) := by
  rw [phaseFactor, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  ring

theorem contDiffOn_a_target {a : ι → ℂ → ℂ} (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target) (i : ι)
    {m : WithTop ℕ∞} : ContDiffOn ℝ m (a i) (F.chart i).target :=
  ((ha i).contDiffOn (F.chart i).open_target).restrict_scalars ℝ

namespace ParametrixData

variable [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {X : Set Y} {D D' : F.ParametrixData X}

/-- `T` (and likewise `S`) only sees the core slices. -/
theorem FiniteRankCorrectionDel.S_congr_of_eqOn_coreSlice (RT : D'.FiniteRankCorrectionDel)
    (hX : IsCompact X) {f f' : ι → ℂ → ℂ} (hf : ∀ i, ContinuousOn (f i) (F.coreSlice X i))
    (hf' : ∀ i, ContinuousOn (f' i) (F.coreSlice X i))
    (h : ∀ i, ∀ z ∈ F.coreSlice X i, f i z = f' i z) : RT.S hX f = RT.S hX f' := by
  rw [RT.S_eq_PB hX hf, RT.S_eq_PB hX hf']
  congr 2
  funext i
  ext z
  exact h i z z.2

/-! ### The global families -/

section Defs

variable (hX : IsCompact X) (Φ : Y → ℂ) (RS : D.FiniteRankCorrection)
  (RT : D'.FiniteRankCorrectionDel) (Qc a : ι → ℂ → ℂ) (k : ℂ) (r : F.SliceSpace X)

/-- The input `E_k Qc (a + r)` of `T` (with `r` extended by zero). -/
def expTIn : ι → ℂ → ℂ := fun i z => F.phaseFactor Φ k i z * (Qc i z * (a i z + sliceExt r i z))

/-- `T (E_k Qc (a + r))`. -/
def expTOut : ι → ℂ → ℂ := RT.S hX (expTIn Φ Qc a k r)

/-- `E_k⁻¹ T (E_k Qc (a + r))`. -/
def expDbarRem : ι → ℂ → ℂ := fun i z => F.phaseFactor Φ (-k) i z * expTOut hX Φ RT Qc a k r i z

/-- **The global representative of `r_k`**: `S (E_k⁻¹ T (E_k Qc (a + r)))`. -/
def expRem : ι → ℂ → ℂ := RS.S hX (expDbarRem hX Φ RT Qc a k r)

/-- `E_k Qc (a + expRem)`, the global version of the input of `T`. -/
def expTInRem : ι → ℂ → ℂ :=
  fun i z => F.phaseFactor Φ k i z * (Qc i z * (a i z + expRem hX Φ RS RT Qc a k r i z))

/-- **The solution** `u_k = e^{kΦ} (a + r_k)`, read in the charts. -/
def expSol : ι → ℂ → ℂ :=
  fun i z => cexp (k * F.phaseChart Φ i z) * (a i z + expRem hX Φ RS RT Qc a k r i z)

end Defs

variable {hX : IsCompact X} {Φ : Y → ℂ} {RS : D.FiniteRankCorrection}
  {RT : D'.FiniteRankCorrectionDel} {Qc a : ι → ℂ → ℂ} {k : ℂ} {r : F.SliceSpace X}

/-! ### Continuity -/

omit [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] in
theorem continuousOn_expTIn (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target) (i : ι) :
    ContinuousOn (expTIn Φ Qc a k r i) (F.coreSlice X i) :=
  ((continuousOn_phaseFactor (hΦ.holo i).continuousOn k).mono (F.coreSlice_subset_target X i)).mul
    (((hQc i).mono (F.coreSlice_subset_target X i)).mul
      (((hac i).mono (F.coreSlice_subset_target X i)).add (continuousOn_sliceExt r i)))

theorem continuousOn_expTOut (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target) (i : ι) :
    ContinuousOn (expTOut hX Φ RT Qc a k r i) (F.chart i).target :=
  RT.continuousOn_S hX (continuousOn_expTIn hΦ hQc hac) i

theorem continuousOn_expDbarRem (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target) (i : ι) :
    ContinuousOn (expDbarRem hX Φ RT Qc a k r i) (F.chart i).target :=
  (continuousOn_phaseFactor (hΦ.holo i).continuousOn (-k)).mul
    (continuousOn_expTOut hΦ hQc hac i)

theorem continuousOn_expRem (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target) (i : ι) :
    ContinuousOn (expRem hX Φ RS RT Qc a k r i) (F.chart i).target :=
  RS.continuousOn_S hX (fun j => (continuousOn_expDbarRem hΦ hQc hac j).mono
    (F.coreSlice_subset_target X j)) i

theorem continuousOn_expTInRem (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target) (i : ι) :
    ContinuousOn (expTInRem hX Φ RS RT Qc a k r i) (F.chart i).target :=
  (continuousOn_phaseFactor (hΦ.holo i).continuousOn k).mul
    ((hQc i).mul ((hac i).add (continuousOn_expRem hΦ hQc hac i)))

/-! ### The fixed point: `expRem = r` on the core slices -/

/-- **The global representative restricts to the fixed point.** -/
theorem sliceRestr_expRem (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target)
    (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r)) :
    sliceRestr hX (expRem hX Φ RS RT Qc a k r)
      (fun i => (continuousOn_expRem hΦ hQc hac i).mono (F.coreSlice_subset_target X i)) = r := by
  have hΦc : ∀ i, ContinuousOn (F.phaseChart Φ i) (F.coreSlice X i) := hΦ.continuousOn
  have hQcc : ∀ i, ContinuousOn (Qc i) (F.coreSlice X i) := fun i =>
    (hQc i).mono (F.coreSlice_subset_target X i)
  have hacc : ∀ i, ContinuousOn (a i) (F.coreSlice X i) := fun i =>
    (hac i).mono (F.coreSlice_subset_target X i)
  have hA : sliceRestr hX (expTIn Φ Qc a k r) (continuousOn_expTIn hΦ hQc hac) =
      F.mulPhase hX Φ k (sliceRestr' F hX Qc * (sliceRestr' F hX a + r)) := by
    funext i
    ext z
    rw [sliceRestr_apply, mulPhase_apply, phaseSlice_apply hX hΦc, sliceRestr'_eq hX hQcc,
      sliceRestr'_eq hX hacc]
    simp [expTIn, sliceExt_of_mem _ z.2]
  have hB : sliceRestr hX (expDbarRem hX Φ RT Qc a k r)
      (fun i => (continuousOn_expDbarRem hΦ hQc hac i).mono (F.coreSlice_subset_target X i)) =
      F.mulPhase hX Φ (-k) (sliceRestr hX (expTOut hX Φ RT Qc a k r)
        (fun i => (continuousOn_expTOut hΦ hQc hac i).mono (F.coreSlice_subset_target X i))) := by
    funext i
    ext z
    rw [sliceRestr_apply, mulPhase_apply, phaseSlice_apply hX hΦc, sliceRestr_apply]
    rfl
  rw [expKernel_apply] at hr
  calc sliceRestr hX (expRem hX Φ RS RT Qc a k r) _
      = RS.Sop hX (sliceRestr hX (expDbarRem hX Φ RT Qc a k r)
          (fun i => (continuousOn_expDbarRem hΦ hQc hac i).mono
            (F.coreSlice_subset_target X i))) := (RS.Sop_sliceRestr hX _).symm
    _ = RS.Sop hX (F.mulPhase hX Φ (-k) (sliceRestr hX (expTOut hX Φ RT Qc a k r)
          (fun i => (continuousOn_expTOut hΦ hQc hac i).mono
            (F.coreSlice_subset_target X i)))) := by rw [hB]
    _ = RS.Sop hX (F.mulPhase hX Φ (-k) (RT.Sop hX (sliceRestr hX (expTIn Φ Qc a k r)
          (continuousOn_expTIn hΦ hQc hac)))) := by
        rw [RT.Sop_sliceRestr hX (continuousOn_expTIn hΦ hQc hac)]
        rfl
    _ = r := by rw [hA]; exact hr.symm

theorem expRem_eq_of_mem (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target)
    (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r))
    {i : ι} {z : ℂ} (hz : z ∈ F.coreSlice X i) :
    expRem hX Φ RS RT Qc a k r i z = r i ⟨z, hz⟩ := by
  have h := congrArg (fun u : F.SliceSpace X => u i ⟨z, hz⟩)
    (sliceRestr_expRem hΦ hQc hac hr)
  simpa using h

/-- `T` may be fed the global family `E_k Qc (a + expRem)`. -/
theorem expTOut_eq (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target)
    (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r)) :
    expTOut hX Φ RT Qc a k r = RT.S hX (expTInRem hX Φ RS RT Qc a k r) :=
  RT.S_congr_of_eqOn_coreSlice hX (continuousOn_expTIn hΦ hQc hac)
    (fun i => (continuousOn_expTInRem hΦ hQc hac i).mono (F.coreSlice_subset_target X i))
    fun i z hz => by
      simp only [expTIn, expTInRem, sliceExt_of_mem _ hz, expRem_eq_of_mem hΦ hQc hac hr hz]

/-- **Sup bound over `X`.** When the family covers `X`, `‖expRem‖ ≤ ‖r‖` in every chart at every
point over `X` (not only on the core slices). -/
theorem norm_expRem_le (hF : F.covers X) (hΦ : F.IsOscillatingPhase X Φ)
    (hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target)
    (hac : ∀ i, ContinuousOn (a i) (F.chart i).target)
    (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r))
    {j : ι} {z : ℂ} (hz : z ∈ (F.chart j).target) (hzX : (F.chart j).symm z ∈ X) :
    ‖expRem hX Φ RS RT Qc a k r j z‖ ≤ ‖r‖ := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hF hzX)
  obtain ⟨w, hw, hwy⟩ := hi
  have hwt : w ∈ (F.chart i).target := F.core_subset_target i (interior_subset hw)
  have hzi : z ∈ F.overlap j i := by
    refine ⟨hz, ?_⟩
    rw [mem_preimage, ← hwy]
    exact (F.chart i).map_target hwt
  have htr : F.transition j i z = w := by
    simp only [transition]
    rw [← hwy]
    exact (F.chart i).right_inv hwt
  have hwc : w ∈ F.coreSlice X i := ⟨interior_subset hw, by
    rw [mem_preimage, hwy]; exact hzX⟩
  have hlaw := RS.S_mem hX (expDbarRem hX Φ RT Qc a k r) j i z hzi
  simp only [pow_zero, mul_one] at hlaw
  rw [show expRem hX Φ RS RT Qc a k r = RS.S hX (expDbarRem hX Φ RT Qc a k r) from rfl, hlaw,
    htr, ← show expRem hX Φ RS RT Qc a k r = RS.S hX (expDbarRem hX Φ RT Qc a k r) from rfl,
    expRem_eq_of_mem hΦ hQc hac hr hwc]
  exact ((r i).norm_coe_le_norm _).trans (norm_le_pi_norm r i)

/-! ### Regularity propagation -/

section Regularity

variable (hΦ : F.IsOscillatingPhase X Φ) (hQ : ∀ i, ContDiffOn ℝ ∞ (Qc i) (F.chart i).target)
  (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target)
  (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r))
  {n : ℕ∞} (hreg : ∀ i, ContDiffOn ℝ n (expRem hX Φ RS RT Qc a k r i) (F.interiorSlice X i))

include hΦ hQ ha hreg

theorem contDiffOn_expTInRem (i : ι) :
    ContDiffOn ℝ n (expTInRem hX Φ RS RT Qc a k r i) (F.interiorSlice X i) :=
  ((hΦ.contDiffOn_phaseFactor k i).mono inter_subset_left).mul
    ((((hQ i).of_le (by exact_mod_cast le_top)).mono inter_subset_left).mul
      (((contDiffOn_a_target ha i).mono inter_subset_left).add (hreg i)))

include hr in
theorem contDiffOn_expTOut (i : ι) :
    ContDiffOn ℝ n (expTOut hX Φ RT Qc a k r i) (F.interiorSlice X i) := by
  have hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target := fun i => (hQ i).continuousOn
  have hac : ∀ i, ContinuousOn (a i) (F.chart i).target := fun i => (ha i).continuousOn
  rw [expTOut_eq hΦ hQc hac hr]
  exact RT.contDiffOn_S_interiorSlice hX
    (fun j => (continuousOn_expTInRem hΦ hQc hac j).mono (F.coreSlice_subset_target X j))
    (fun j => contDiffOn_expTInRem hΦ hQ ha hreg j) i

include hr in
theorem contDiffOn_expDbarRem (i : ι) :
    ContDiffOn ℝ n (expDbarRem hX Φ RT Qc a k r i) (F.interiorSlice X i) :=
  ((hΦ.contDiffOn_phaseFactor (-k) i).mono inter_subset_left).mul
    (contDiffOn_expTOut hΦ hQ ha hr hreg i)

omit hQ in
theorem contDiffOn_expSol (i : ι) :
    ContDiffOn ℝ n (expSol hX Φ RS RT Qc a k r i) (F.interiorSlice X i) :=
  ((contDiffOn_const.mul (hΦ.contDiffOn_phaseChart i)).cexp.mono inter_subset_left).mul
    (((contDiffOn_a_target ha i).mono inter_subset_left).add (hreg i))

end Regularity

/-! ### The equations -/

section Equations

variable (hΦ : F.IsOscillatingPhase X Φ) (hQf : Qc ∈ F.formSpace 1 1)
  (hQ : ∀ i, ContDiffOn ℝ ∞ (Qc i) (F.chart i).target)
  (haf : a ∈ F.formSpace 0 0) (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target)
  (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r))
  (hreg : ∀ i, ContDiffOn ℝ 1 (expRem hX Φ RS RT Qc a k r i) (F.interiorSlice X i))

include hΦ hQf hQ haf ha hr hreg

omit hΦ hQ ha hr hreg in
theorem expTInRem_mem : expTInRem hX Φ RS RT Qc a k r ∈ F.formSpace 1 1 := by
  have h1 : (fun i z => Qc i z * (a i z + expRem hX Φ RS RT Qc a k r i z)) ∈
      F.formSpace 1 1 := by
    have := F.mul_mem_formSpace hQf ((F.formSpace 0 0).add_mem haf (RS.S_mem hX (expDbarRem hX Φ RT Qc a k r)))
    exact this
  have := F.mul_mem_formSpace (phaseFactor_mem Φ k) h1
  exact this

/-- **`∂ (T (E_k Qc (a + r))) = E_k Qc (a + r)`** over `interior X`. -/
theorem dz_expTOut {j : ι} {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hzX : (F.chart j).symm z ∈ interior X) :
    dz (expTOut hX Φ RT Qc a k r j) z = expTInRem hX Φ RS RT Qc a k r j z := by
  have hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target := fun i => (hQ i).continuousOn
  have hac : ∀ i, ContinuousOn (a i) (F.chart i).target := fun i => (ha i).continuousOn
  rw [expTOut_eq hΦ hQc hac hr]
  exact RT.dz_S_apply hX (expTInRem_mem hQf haf)
    (fun j => (continuousOn_expTInRem hΦ hQc hac j).mono (F.coreSlice_subset_target X j))
    (fun j => contDiffOn_expTInRem hΦ hQ ha hreg j) hz hzX

omit hΦ hQf hQ haf ha hr hreg in
theorem expDbarRem_mem : expDbarRem hX Φ RT Qc a k r ∈ F.formSpace 0 1 := by
  have := F.mul_mem_formSpace (phaseFactor_mem Φ (-k)) (RT.S_mem hX (expTIn Φ Qc a k r))
  exact this

omit hQf haf in
/-- **`∂̄ r_k = E_k⁻¹ T (E_k Qc (a + r_k))`** over `interior X`. -/
theorem dzbar_expRem {j : ι} {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hzX : (F.chart j).symm z ∈ interior X) :
    dzbar (expRem hX Φ RS RT Qc a k r j) z = expDbarRem hX Φ RT Qc a k r j z := by
  have hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target := fun i => (hQ i).continuousOn
  have hac : ∀ i, ContinuousOn (a i) (F.chart i).target := fun i => (ha i).continuousOn
  exact RS.dzbar_S_apply hX (expDbarRem_mem)
    (fun j => (continuousOn_expDbarRem hΦ hQc hac j).mono (F.coreSlice_subset_target X j))
    (fun j => contDiffOn_expDbarRem hΦ hQ ha hr hreg j) hz hzX

/-- **`∂ (E_k ∂̄ r_k) = E_k Qc (a + r_k)`** over `interior X`. -/
theorem dz_phase_mul_dzbar_expRem {j : ι} {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hzX : (F.chart j).symm z ∈ interior X) :
    dz (fun w => F.phaseFactor Φ k j w * dzbar (expRem hX Φ RS RT Qc a k r j) w) z =
      expTInRem hX Φ RS RT Qc a k r j z := by
  have hev : (fun w => F.phaseFactor Φ k j w * dzbar (expRem hX Φ RS RT Qc a k r j) w)
      =ᶠ[𝓝 z] expTOut hX Φ RT Qc a k r j := by
    filter_upwards [(F.isOpen_interiorSlice X j).mem_nhds ⟨hz, hzX⟩] with w hw
    rw [dzbar_expRem hΦ hQ ha hr hreg hw.1 hw.2, expDbarRem, ← mul_assoc,
      phaseFactor_mul_neg, one_mul]
  rw [dz_congr hev]
  exact dz_expTOut hΦ hQf hQ haf ha hr hreg hz hzX

/-- **`∂ ∂̄ (c e^{kΦ} r_k) = c e^{kΦ} Qc (a + r_k)`** over `interior X`, for every constant
`c`. -/
theorem dz_dzbar_const_mul_exp_mul_expRem (c : ℂ) {j : ι} {z : ℂ}
    (hz : z ∈ (F.chart j).target) (hzX : (F.chart j).symm z ∈ interior X) :
    dz (dzbar fun w => c * cexp (k * F.phaseChart Φ j w) * expRem hX Φ RS RT Qc a k r j w) z =
      c * cexp (k * F.phaseChart Φ j z) *
        (Qc j z * (a j z + expRem hX Φ RS RT Qc a k r j z)) := by
  set U := F.interiorSlice X j with hU
  have hUo : IsOpen U := F.isOpen_interiorSlice X j
  have hzU : z ∈ U := ⟨hz, hzX⟩
  have hhol : ∀ w ∈ U, DifferentiableAt ℂ (fun w => c * cexp (k * F.phaseChart Φ j w)) w :=
    fun w hw => (differentiableAt_const _).mul ((differentiableAt_const _).mul
      ((hΦ.holo j).differentiableAt ((F.chart j).open_target.mem_nhds hw.1))).cexp
  have hσ : ∀ w ∈ U, DifferentiableAt ℝ (expRem hX Φ RS RT Qc a k r j) w := fun w hw =>
    ((hreg j).differentiableOn one_ne_zero w hw).differentiableAt (hUo.mem_nhds hw)
  have hτ : ∀ w ∈ U, DifferentiableAt ℝ (expTOut hX Φ RT Qc a k r j) w := fun w hw =>
    ((contDiffOn_expTOut hΦ hQ ha hr hreg j).differentiableOn one_ne_zero w hw).differentiableAt
      (hUo.mem_nhds hw)
  have hev : (dzbar fun w => c * cexp (k * F.phaseChart Φ j w) *
      expRem hX Φ RS RT Qc a k r j w) =ᶠ[𝓝 z]
      fun w => conj (conj c * cexp (k * F.phaseChart Φ j w)) * expTOut hX Φ RT Qc a k r j w := by
    filter_upwards [hUo.mem_nhds hzU] with w hw
    have h0 : dzbar (fun w => c * cexp (k * F.phaseChart Φ j w)) w = 0 := by
      simp [dzbar, (hhol w hw).conjWirtingerDeriv_eq_zero]
    rw [dzbar_mul ((hhol w hw).restrictScalars ℝ) (hσ w hw), h0,
      dzbar_expRem hΦ hQ ha hr hreg hw.1 hw.2, expDbarRem, map_mul,
      Complex.conj_conj, zero_mul, add_zero, ← cexp_mul_phaseFactor_neg]
    ring
  have hg : DifferentiableAt ℂ (fun w => conj c * cexp (k * F.phaseChart Φ j w)) z :=
    (differentiableAt_const _).mul ((differentiableAt_const _).mul
      ((hΦ.holo j).differentiableAt ((F.chart j).open_target.mem_nhds hz))).cexp
  rw [dz_congr hev, dz_mul (hasFDerivAt_conj_comp hg).differentiableAt (hτ z hzU),
    dz_conj_comp hg, dz_expTOut hΦ hQf hQ haf ha hr hreg hz hzX, expTInRem, zero_mul, add_zero,
    map_mul, Complex.conj_conj]
  rw [show c * conj (cexp (k * F.phaseChart Φ j z)) *
      (F.phaseFactor Φ k j z * (Qc j z * (a j z + expRem hX Φ RS RT Qc a k r j z))) =
      c * (conj (cexp (k * F.phaseChart Φ j z)) * F.phaseFactor Φ k j z) *
      (Qc j z * (a j z + expRem hX Φ RS RT Qc a k r j z)) by ring,
    conj_cexp_mul_phaseFactor]

/-- **Lemma "Existence and differentiated leading term", the equation**: `∂ ∂̄ u_k = Qc u_k` over
`interior X`, in every chart. -/
theorem dz_dzbar_expSol {j : ι} {z : ℂ} (hz : z ∈ (F.chart j).target)
    (hzX : (F.chart j).symm z ∈ interior X) :
    dz (dzbar (expSol hX Φ RS RT Qc a k r j)) z = Qc j z * expSol hX Φ RS RT Qc a k r j z := by
  set U := F.interiorSlice X j with hU
  have hUo : IsOpen U := F.isOpen_interiorSlice X j
  have hev : dzbar (expSol hX Φ RS RT Qc a k r j) =ᶠ[𝓝 z]
      dzbar fun w => 1 * cexp (k * F.phaseChart Φ j w) * expRem hX Φ RS RT Qc a k r j w := by
    filter_upwards [hUo.mem_nhds ⟨hz, hzX⟩] with w hw
    have he : DifferentiableAt ℂ (fun w => cexp (k * F.phaseChart Φ j w)) w :=
      ((differentiableAt_const _).mul
        ((hΦ.holo j).differentiableAt ((F.chart j).open_target.mem_nhds hw.1))).cexp
    have hea : DifferentiableAt ℂ (fun w => cexp (k * F.phaseChart Φ j w) * a j w) w :=
      he.mul ((ha j).differentiableAt ((F.chart j).open_target.mem_nhds hw.1))
    have hσ : DifferentiableAt ℝ (expRem hX Φ RS RT Qc a k r j) w :=
      ((hreg j).differentiableOn one_ne_zero w hw).differentiableAt (hUo.mem_nhds hw)
    have hsplit : expSol hX Φ RS RT Qc a k r j =
        (fun w => cexp (k * F.phaseChart Φ j w) * a j w) +
          fun w => 1 * cexp (k * F.phaseChart Φ j w) * expRem hX Φ RS RT Qc a k r j w := by
      funext w
      simp only [expSol, Pi.add_apply]
      ring
    have he1 : DifferentiableAt ℝ (fun w => 1 * cexp (k * F.phaseChart Φ j w)) w :=
      ((differentiableAt_const (1 : ℂ)).mul he :
        DifferentiableAt ℂ (fun w => 1 * cexp (k * F.phaseChart Φ j w)) w).restrictScalars ℝ
    rw [hsplit, dzbar_add (g := fun w => 1 * cexp (k * F.phaseChart Φ j w) *
        expRem hX Φ RS RT Qc a k r j w) (hea.restrictScalars ℝ) (he1.mul hσ)]
    simp [dzbar, hea.conjWirtingerDeriv_eq_zero]
  rw [dz_congr hev, dz_dzbar_const_mul_exp_mul_expRem hΦ hQf hQ haf ha hr hreg 1 hz hzX, expSol]
  ring

end Equations

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.sliceRestr_expRem
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.norm_expRem_le
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.contDiffOn_expSol
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dz_expTOut
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dzbar_expRem
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dz_phase_mul_dzbar_expRem
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dz_dzbar_const_mul_exp_mul_expRem
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.dz_dzbar_expSol
