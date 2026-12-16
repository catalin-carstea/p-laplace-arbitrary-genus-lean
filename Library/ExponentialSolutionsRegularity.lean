import ExponentialSolutionsLemma
import ExponentialSolutionsRegularityGain

/-!
# Lemma "Existence and differentiated leading term": interior smoothness of the remainder

For a fixed point `r = K_k (a + r)` the global representative `σ = expRem … k r` of the remainder
is `C^∞` over `interior X` in every chart (`contDiffOn_expRem_infty`). This discharges the
regularity premise of `exponentialSolutions`; `exponentialSolutions_smooth` is the resulting
unconditional statement.

The bootstrap (paper: "with `C^m` data move `m` derivatives onto the cutoff data to gain one
further derivative") runs through the composite `σ = S (E_{-k} T (E_k Qc (a + σ)))`:

* if `σ` is `C^n` over `interior X`, the input `E_k Qc (a + σ)` of `T` is `C^n`, so the output
  of `T` is locally `∂̄ φ + ψ` with `φ, ψ ∈ C^(n+1)` (`FiniteRankCorrectionDel.dbarReg_S`: the
  conjugate Cauchy transform of `C^n` data is `∂̄` of a `C^(n+1)` Newtonian potential);
* multiplication by the smooth phase `E_{-k}` keeps this form, and `S` turns such data into
  `C^(n+1)` outputs (`FiniteRankCorrection.contDiffAt_S_of_dbarReg`: `L (∂̄ u) = u`).

The base case `n = 0` is the continuity of `σ`.
-/

open Set Filter Function Complex Metric Bornology TauCeti
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

namespace ParametrixData

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*} {F : HolChartFamily Y ι}
  [Fintype ι] [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] {X : Set Y} {D D' : F.ParametrixData X}
  {hX : IsCompact X} {Φ : Y → ℂ} {RS : D.FiniteRankCorrection}
  {RT : D'.FiniteRankCorrectionDel} {Qc a : ι → ℂ → ℂ} {k : ℂ} {r : F.SliceSpace X}

/-- **One step of the bootstrap**: `C^n` over `interior X` implies `C^(n+1)`. -/
theorem contDiffOn_expRem_succ (hΦ : F.IsOscillatingPhase X Φ)
    (hQ : ∀ i, ContDiffOn ℝ ∞ (Qc i) (F.chart i).target)
    (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target)
    (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r)) {n : ℕ}
    (hreg : ∀ i, ContDiffOn ℝ n (expRem hX Φ RS RT Qc a k r i) (F.interiorSlice X i)) (j : ι) :
    ContDiffOn ℝ (n + 1) (expRem hX Φ RS RT Qc a k r j) (F.interiorSlice X j) := by
  have hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target := fun i => (hQ i).continuousOn
  have hac : ∀ i, ContinuousOn (a i) (F.chart i).target := fun i => (ha i).continuousOn
  have hTin : ∀ i, ContDiffOn ℝ (n : ℕ∞) (expTInRem hX Φ RS RT Qc a k r i)
      (F.interiorSlice X i) :=
    contDiffOn_expTInRem hΦ hQ ha (n := (n : ℕ∞)) (by exact_mod_cast hreg)
  have hTout : ∀ i, ∀ w ∈ F.interiorSlice X i, DbarReg n (expTOut hX Φ RT Qc a k r i) w := by
    intro i w hw
    rw [expTOut_eq hΦ hQc hac hr]
    exact RT.dbarReg_S hX (fun j => (continuousOn_expTInRem hΦ hQc hac j).mono
      (F.coreSlice_subset_target X j)) (by exact_mod_cast hTin) hw
  have hDbar : ∀ i, ∀ w ∈ F.interiorSlice X i, DbarReg n (expDbarRem hX Φ RT Qc a k r i) w :=
    fun i w hw => (hTout i w hw).mul_left
      ((hΦ.contDiffOn_phaseFactor (-k) i).contDiffAt ((F.chart i).open_target.mem_nhds hw.1))
  intro z hz
  exact (RS.contDiffAt_S_of_dbarReg hX (fun j => (continuousOn_expDbarRem hΦ hQc hac j).mono
    (F.coreSlice_subset_target X j)) hDbar hz).contDiffWithinAt

/-- `C^n` over `interior X` for every `n : ℕ`. -/
theorem contDiffOn_expRem_nat (hΦ : F.IsOscillatingPhase X Φ)
    (hQ : ∀ i, ContDiffOn ℝ ∞ (Qc i) (F.chart i).target)
    (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target)
    (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r)) (n : ℕ) :
    ∀ i, ContDiffOn ℝ n (expRem hX Φ RS RT Qc a k r i) (F.interiorSlice X i) := by
  have hQc : ∀ i, ContinuousOn (Qc i) (F.chart i).target := fun i => (hQ i).continuousOn
  have hac : ∀ i, ContinuousOn (a i) (F.chart i).target := fun i => (ha i).continuousOn
  induction n with
  | zero =>
    intro i
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (continuousOn_expRem hΦ hQc hac i).mono inter_subset_left
  | succ n ih =>
    intro i
    exact_mod_cast contDiffOn_expRem_succ hΦ hQ ha hr ih i

/-- **Interior smoothness of the remainder**: for every fixed point `r = K_k (a + r)`, the global
representative `expRem … k r` is `C^∞` over `interior X` in every chart. -/
theorem contDiffOn_expRem_infty (hΦ : F.IsOscillatingPhase X Φ)
    (hQ : ∀ i, ContDiffOn ℝ ∞ (Qc i) (F.chart i).target)
    (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target)
    (hr : r = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r)) (i : ι) :
    ContDiffOn ℝ ∞ (expRem hX Φ RS RT Qc a k r i) (F.interiorSlice X i) :=
  contDiffOn_infty.2 fun n => contDiffOn_expRem_nat hΦ hQ ha hr n i

/-- **Lemma "Existence and differentiated leading term"**, chart-family form, unconditional.
For `|k|` large, with `r k` the fixed point of `K_k` and `σ_k = expRem … k (r k)`,
`u_k = expSol … k (r k) = e^{kΦ} (a + σ_k)`:

* `r k = K_k (a + r k)`, `‖r k‖ → 0`, and `‖σ_k‖ ≤ ‖r k‖` over `X` in every chart;
* `σ_k` is `C^∞` over `interior X` in every chart;
* `∂ ∂̄ u_k = Qc u_k` over `interior X`;
* `|k|⁻¹ ‖dσ_k‖ → 0` uniformly on compact sets of chart coordinates over `interior X`. -/
theorem exponentialSolutions_smooth (hX : IsCompact X) (hF : F.covers X) {Φ : Y → ℂ}
    (hΦ : F.IsOscillatingPhase X Φ) (RS : D.FiniteRankCorrection)
    (RT : D'.FiniteRankCorrectionDel) {Qc a : ι → ℂ → ℂ} (hQf : Qc ∈ F.formSpace 1 1)
    (hQ : ∀ i, ContDiffOn ℝ ∞ (Qc i) (F.chart i).target) (haf : a ∈ F.formSpace 0 0)
    (ha : ∀ i, DifferentiableOn ℂ (a i) (F.chart i).target) :
    ∃ r : ℂ → F.SliceSpace X,
      (∀ᶠ k in cobounded ℂ,
        r k = expKernel hX Φ RS RT (sliceRestr' F hX Qc) k (sliceRestr' F hX a + r k)) ∧
      Tendsto (fun k => ‖r k‖) (cobounded ℂ) (𝓝 0) ∧
      (∀ᶠ k in cobounded ℂ, ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ X →
        ‖expRem hX Φ RS RT Qc a k (r k) j z‖ ≤ ‖r k‖) ∧
      (∀ᶠ k in cobounded ℂ, ∀ i,
        ContDiffOn ℝ ∞ (expRem hX Φ RS RT Qc a k (r k) i) (F.interiorSlice X i)) ∧
      (∀ᶠ k in cobounded ℂ, ∀ j z, z ∈ (F.chart j).target → (F.chart j).symm z ∈ interior X →
          dz (dzbar (expSol hX Φ RS RT Qc a k (r k) j)) z =
            Qc j z * expSol hX Φ RS RT Qc a k (r k) j z) ∧
      (∀ j (K : Set ℂ), IsCompact K → K ⊆ F.interiorSlice X j → ∀ ε > 0,
          ∀ᶠ k in cobounded ℂ, ∀ z ∈ K,
            ‖fderiv ℝ (expRem hX Φ RS RT Qc a k (r k) j) z‖ ≤ ε * ‖k‖) := by
  obtain ⟨r, hr, hr0, hb, heq, hgrad⟩ :=
    exponentialSolutions hX hF hΦ RS RT hQf hQ haf ha
  have hsm : ∀ᶠ k in cobounded ℂ, ∀ i,
      ContDiffOn ℝ ∞ (expRem hX Φ RS RT Qc a k (r k) i) (F.interiorSlice X i) := by
    filter_upwards [hr] with k hk i
    exact contDiffOn_expRem_infty hΦ hQ ha hk i
  refine ⟨r, hr, hr0, hb, hsm, ?_, hgrad (hsm.mono fun k hk i => (hk i).of_le (by simp))⟩
  filter_upwards [heq, hsm] with k hk hks
  exact hk fun i => (hks i).of_le (by simp)

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.contDiffOn_expRem_succ
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.contDiffOn_expRem_infty
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.exponentialSolutions_smooth
