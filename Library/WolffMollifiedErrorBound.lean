import WolffMollifiedMixedFlux
import WolffShrinkingMollifier

noncomputable section

set_option maxHeartbeats 1800000

open MeasureTheory MeasureTheory.Measure TopologicalSpace TauCeti
open scoped ContDiff Convolution ENNReal NNReal

namespace PLaplaceGenus.Wolff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "e" => EuclideanSpace.basisFun ι ℝ

omit [DecidableEq ι] in
theorem memLp_scalarMollification_normed {μ : Measure E} [IsAddHaarMeasure μ]
    (φ : ContDiffBump (0 : E)) (u : Lp ℝ 2 μ) :
    MemLp (scalarMollification μ (φ.normed μ) u) 2 μ ∧
      eLpNorm (scalarMollification μ (φ.normed μ) u) 2 μ ≤ ‖u‖ₑ := by
  let m := normedBumpLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) φ μ u
  have hPt : (m : E → ℝ) =ᵐ[μ] scalarMollification μ (φ.normed μ) u :=
    normedBumpLp_ae_eq_scalarMollification φ u
  refine ⟨(Lp.memLp m).ae_eq hPt, ?_⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hflip : L.flip = L := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm _ _
  have h :=
    eLpNorm_normed_convolution_le (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) φ (Lp.memLp u)
  change eLpNorm ((u : E → ℝ) ⋆[L, μ] φ.normed μ) 2 μ ≤ ‖u‖ₑ
  rw [← hflip, convolution_flip, Lp.eNorm_def]
  exact h

omit [DecidableEq ι] in
private theorem eLpNorm_fluxOfComponents_le {μ : Measure E} {F : ι → E → ℝ}
    (hF : ∀ i, AEStronglyMeasurable (F i) μ) :
    eLpNorm (fluxOfComponents F) 2 μ ≤ ∑ i, eLpNorm (F i) 2 μ := by
  let L (i : ι) (x : E) := F i x • e i
  have hs := eLpNorm_sum_le (μ := μ) (f := L) (s := Finset.univ)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hN (i : ι) : eLpNorm (L i) 2 μ = eLpNorm (F i) 2 μ := by
    have he (x : E) : ‖L i x‖ₑ = ‖F i x‖ₑ := by
      simp [L, eNorm_smul, (e).eNorm_eq_one i]
    exact eLpNorm_congr_eNorm_ae ((hF i).smul aestronglyMeasurable_const) (hF i)
      (Filter.Eventually.of_forall he)
  have he : fluxOfComponents F = ∑ i, L i := by
    funext x
    simp only [fluxOfComponents, Finset.sum_apply, L]
  rw [he]
  exact hs.trans_eq (Finset.sum_congr rfl fun i _ => hN i)

omit [DecidableEq ι] in
private theorem memLp_fluxOfComponents {μ : Measure E} {F : ι → E → ℝ}
    (h : ∀ i, MemLp (F i) 2 μ) : MemLp (fluxOfComponents F) 2 μ := by
  exact (eLpNorm_fluxOfComponents_le (fun i => (h i).aestronglyMeasurable)).trans_lt
    (ENNReal.sum_lt_top.2 fun i _ => (h i).eLpNorm_lt_top)

omit [DecidableEq ι] in
/-- The matrix flux error on all Euclidean coordinates is uniformly
bounded in L² over the shrinking mollifier sequence. -/
theorem uniform_memLp_mollifiedMixedError_uniform {μ : Measure E} [IsAddHaarMeasure μ]
    {R : ℝ} (hR : 0 < R) (K B : ι → ι → ℝ≥0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {a : E → Matrix ι ι ℝ}
      (_ha : ∀ i j, ContDiff ℝ 1 (fun x => a x i j))
      (_hK : ∀ i j, LipschitzWith (K i j) (fun x => a x i j))
      (_hB : ∀ i j x, ‖scalarPartial (e j) (fun y => a y i j) x‖ ≤ (B i j : ℝ))
      (u : Lp ℝ 2 μ) (G : ι → Lp ℝ 2 μ) (n : ℕ),
      let κ := (ContDiffBump.shrinking hR n : ContDiffBump (0 : E)).normed μ
      let q := fluxOfComponents (mollifiedMixedError μ κ a u (fun i => G i))
      MemLp q 2 μ ∧ eLpNorm q 2 μ ≤ C * ‖u‖ₑ + ∑ i, ‖G i‖ₑ := by
  let ρ := (ContDiffBump.shrinking hR 0 : ContDiffBump (0 : E))
  have hρ : ContDiff ℝ 1 (ρ.normed μ) := ρ.contDiff_normed
  let c (i j : ι) : ℝ≥0∞ := K i j * (∫⁻ t, ‖t‖ₑ * ‖fderiv ℝ (ρ.normed μ) t (e j)‖ₑ ∂μ) +
    ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ *
      ENNReal.ofReal (∫ t, ρ.normed μ t ∂μ) * B i j
  have hc (i j : ι) : c i j < ⊤ := by
    dsimp only [c]
    rw [PLaplaceGenus.lintegral_enorm_mul_enorm_fderiv_apply hρ ρ.hasCompactSupport_normed]
    finiteness
  refine ⟨∑ i, ∑ j, c i j, ENNReal.sum_lt_top.2 fun i _ =>
    ENNReal.sum_lt_top.2 fun j _ => hc i j, ?_⟩
  intro a ha hK hB u G n
  let φ := (ContDiffBump.shrinking hR n : ContDiffBump (0 : E))
  let κ := φ.normed μ
  let d (i j : ι) (x : E) := mollifiedDistributionFlux μ κ (fun y => a y i j) u (e j) x -
    a x i j * scalarPartial (e j) (scalarMollification μ κ u) x
  have hD (i j : ι) : eLpNorm (d i j) 2 μ ≤ c i j * ‖u‖ₑ := by
    have hr : (0 : ℝ) < n + 1 := by positivity
    have h := eLpNorm_mollifiedDistributionFlux_error_le hr hρ ρ.hasCompactSupport_normed
      (ρ.nonneg_normed (μ := μ)) (ha i j) (Lp.memLp u) (e j) (hK i j) (hB i j)
    rw [show scaledMollifier ((n : ℝ) + 1) (ρ.normed μ) = κ from
      (normed_shrinking_eq_scaledMollifier hR n).symm, ← Lp.eNorm_def] at h
    exact h
  have hDM (i j : ι) : MemLp (d i j) 2 μ :=
    (hD i j).trans_lt (ENNReal.mul_lt_top (hc i j) (by finiteness))
  let M := mollifiedMixedError μ κ a u (fun i => G i)
  have hMem (i : ι) : MemLp (M i) 2 μ := by
    exact (memLp_finsetSum Finset.univ fun j _ => hDM i j).sub (memLp_scalarMollification_normed φ (G i)).1
  refine ⟨memLp_fluxOfComponents hMem, (eLpNorm_fluxOfComponents_le (fun i => (hMem i).aestronglyMeasurable)).trans ?_⟩
  have hOne (i : ι) : eLpNorm (M i) 2 μ ≤ (∑ j, c i j) * ‖u‖ₑ + ‖G i‖ₑ := by
    have ha := eLpNorm_sub_le (μ := μ) (f := fun x => ∑ j, d i j x)
      (g := scalarMollification μ κ (G i)) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hb := eLpNorm_sum_le (μ := μ) (f := d i) (s := Finset.univ)
      (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    rw [show M i = (fun x => ∑ j, d i j x) - scalarMollification μ κ (G i) by rfl]
    refine ha.trans (add_le_add ?_ (memLp_scalarMollification_normed φ (G i)).2)
    rw [Finset.sum_mul]
    rw [show (fun x => ∑ j, d i j x) = ∑ j, d i j by
      funext x
      simp only [Finset.sum_apply]]
    exact hb.trans (Finset.sum_le_sum fun j _ => hD i j)
  simpa only [Finset.sum_add_distrib, Finset.sum_mul] using (Finset.sum_le_sum fun i _ => hOne i)

omit [DecidableEq ι] in
theorem uniform_memLp_mollifiedMixedError {μ : Measure E} [IsAddHaarMeasure μ]
    {R : ℝ} (hR : 0 < R) {a : E → Matrix ι ι ℝ}
    (ha : ∀ i j, ContDiff ℝ 1 (fun x => a x i j))
    (K B : ι → ι → ℝ≥0) (hK : ∀ i j, LipschitzWith (K i j) (fun x => a x i j))
    (hB : ∀ i j x, ‖scalarPartial (e j) (fun y => a y i j) x‖ ≤ (B i j : ℝ)) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (u : Lp ℝ 2 μ) (G : ι → Lp ℝ 2 μ) (n : ℕ),
      let κ := (ContDiffBump.shrinking hR n : ContDiffBump (0 : E)).normed μ
      let q := fluxOfComponents (mollifiedMixedError μ κ a u (fun i => G i))
      MemLp q 2 μ ∧ eLpNorm q 2 μ ≤ C * ‖u‖ₑ + ∑ i, ‖G i‖ₑ := by
  obtain ⟨C, hC, hEst⟩ := uniform_memLp_mollifiedMixedError_uniform (μ := μ) hR K B
  exact ⟨C, hC, hEst ha hK hB⟩

#print axioms uniform_memLp_mollifiedMixedError_uniform
#print axioms uniform_memLp_mollifiedMixedError

end PLaplaceGenus.Wolff
