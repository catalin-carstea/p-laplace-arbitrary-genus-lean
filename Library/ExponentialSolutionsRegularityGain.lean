import CauchyTransformHolderGain
import CauchyOperatorCompactDelSmooth

/-!
# Derivative gain for the global inverses `S` and `T`

* `FiniteRankCorrectionDel.dbarReg_S` : for data continuous on the core slices and `C^n` over
  `interior X`, the output of `T` (right inverse of `∂`) is locally `∂̄ φ + ψ` with `φ, ψ` of class
  `C^(n+1)` (`DbarReg n`) at every chart point over `interior X`.
* `FiniteRankCorrection.contDiffAt_S_of_dbarReg` : for data continuous on the core slices and
  `DbarReg n` over `interior X`, the output of `S` (right inverse of `∂̄`) is `C^(n+1)` at every
  chart point over `interior X`.
-/

open Set Filter Function TauCeti Complex MeasureTheory
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace PLaplaceGenus

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {ι : Type*}
  {F : HolChartFamily Y ι}

namespace ParametrixData

variable {X : Set Y} {D : F.ParametrixData X}

variable [T2Space Y] [IsManifold 𝓘(ℂ, ℂ) ∞ Y] [Fintype ι]

omit [Fintype ι] in
/-- The data of the patched operators inherits `DbarReg` from the coefficient family. -/
theorem dbarReg_data {f : ι → ℂ → ℂ} {n : ℕ} {i : ι} {w : ℂ}
    (hw : w ∈ F.interiorSlice X i) (h : DbarReg n (f i) w) : DbarReg n (D.data f i) w :=
  (h.mul_left ((D.contDiff_loc i).contDiffAt)).congr (by
    filter_upwards [(F.isOpen_interiorSlice X i).mem_nhds hw] with x hx
    exact (D.data_eq_of_mem_interiorSlice f hx).symm)

namespace FiniteRankCorrection

variable (R : D.FiniteRankCorrection)

/-- **`S` gains one derivative on `∂̄`-data.** -/
theorem contDiffAt_S_of_dbarReg (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {n : ℕ}
    (hreg : ∀ i, ∀ w ∈ F.interiorSlice X i, DbarReg n (f i) w) {j : ι} {z : ℂ}
    (hz : z ∈ F.interiorSlice X j) : ContDiffAt ℝ (n + 1) (R.S hX f j) z := by
  have hH : ∀ i, ContDiffOn ℝ ∞ (R.H (R.solve hX f) i) (F.chart i).target := fun i =>
    (D.contDiffOn_K_of_le hX (continuousOn_sliceExt _) ⊤ i).sub
      ((F.dbar (R.B (R.solve hX f))).2.2 i)
  have hG : ∀ i, ∀ w ∈ F.interiorSlice X i, DbarReg n (R.G hX f i) w := fun i w hw => by
    have h2 : ContDiffAt ℝ (n + 1) (fun w => -R.H (R.solve hX f) i w) w :=
      (((hH i).contDiffAt ((F.chart i).open_target.mem_nhds hw.1)).neg).of_le
        (natCast_add_one_le_infty n)
    refine ((hreg i w hw).add (DbarReg.of_contDiffAt h2)).congr
      (Eventually.of_forall fun x => ?_)
    simp [G, sub_eq_add_neg]
  have hL : ∀ i, ∀ w ∈ F.interiorSlice X i,
      ContDiffAt ℝ (n + 1) (cauchyTransform (D.data (R.G hX f) i)) w := fun i w hw =>
    contDiffAt_cauchyTransform_of_dbarReg (D.integrable_data hX (R.continuousOn_G hX hcont i))
      (D.bdd_data hX (R.continuousOn_G hX hcont i)) (D.hasCompactSupport_data hX _ i)
      (dbarReg_data hw (hG i w hw))
  have hS : R.S hX f j = D.P (R.G hX f) j -
      ((R.B (R.G hX f) : F.smoothFormSpace 0 0) : ι → ℂ → ℂ) j := rfl
  rw [hS]
  refine ContDiffAt.sub ?_ ((((R.B (R.G hX f)).2.2 j).contDiffAt
    ((F.chart j).open_target.mem_nhds hz.1)).of_le (natCast_add_one_le_infty n))
  have hP : D.P (R.G hX f) j = fun z => ∑ i, F.push 0 0 i
      (fun w => D.χ i w * cauchyTransform (D.data (R.G hX f) i) w) j z :=
    funext fun z => D.P_apply _ j z
  rw [hP]
  refine ContDiffAt.sum fun i _ => ?_
  by_cases hzi : z ∈ F.overlap j i
  · exact F.contDiffAt_push_of_mem 0 0 hzi
      ((((D.contDiff_χ i).contDiffAt).of_le (natCast_add_one_le_infty n)).mul
        (hL i _ (F.transition_mem_interiorSlice hzi hz.2)))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (F.push_eventuallyEq_zero 0 0 (D.hasCompactSupport_χ i).mul_right
        ((tsupport_mul_subset_left).trans (D.tsupport_χ_subset_target i)) hz.1 hzi)

end FiniteRankCorrection

namespace FiniteRankCorrectionDel

variable (R : D.FiniteRankCorrectionDel)

/-- **`T` maps `C^n` data to `∂̄`-data of class `C^n`** (`DbarReg n`) over `interior X`. -/
theorem dbarReg_S (hX : IsCompact X) {f : ι → ℂ → ℂ}
    (hcont : ∀ i, ContinuousOn (f i) (F.coreSlice X i)) {n : ℕ}
    (hsmooth : ∀ i, ContDiffOn ℝ n (f i) (F.interiorSlice X i)) {j : ι} {z : ℂ}
    (hz : z ∈ F.interiorSlice X j) : DbarReg n (R.S hX f j) z := by
  have hH : ∀ i, ContDiffOn ℝ ∞ (R.H (R.solve hX f) i) (F.chart i).target := fun i =>
    (D.contDiffOn_J_of_le hX (continuousOn_sliceExt _) ⊤ i).sub
      ((F.del (R.B (R.solve hX f))).2.2 i)
  have hG : ∀ i, ContDiffOn ℝ n (R.G hX f i) (F.interiorSlice X i) := fun i =>
    (hsmooth i).sub (((hH i).of_le (natCast_le_infty n)).mono inter_subset_left)
  have hdata : ∀ i, ContDiffOn ℝ n (D.data (R.G hX f) i) (F.interiorSlice X i) := fun i =>
    ((((D.contDiff_loc i).of_le (natCast_le_infty n))).contDiffOn.mul (hG i)).congr
      fun _ hw => D.data_eq_of_mem_interiorSlice _ hw
  have hL : ∀ i, ∀ w ∈ F.interiorSlice X i,
      DbarReg n (fun w => D.χ i w * cauchyTransformConj (D.data (R.G hX f) i) w) w :=
    fun i w hw => (dbarReg_cauchyTransformConj
      (D.integrable_data hX (R.continuousOn_G hX hcont i))
      (D.bdd_data hX (R.continuousOn_G hX hcont i)) (D.hasCompactSupport_data hX _ i)
      (F.isOpen_interiorSlice X i) (hdata i) hw).mul_left (D.contDiff_χ i).contDiffAt
  have hS : R.S hX f j = D.Q (R.G hX f) j -
      ((R.B (R.G hX f) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j := rfl
  rw [hS]
  have hB : DbarReg n (fun w => -((R.B (R.G hX f) : F.smoothFormSpace 0 1) : ι → ℂ → ℂ) j w) z :=
    DbarReg.of_contDiffAt ((((R.B (R.G hX f)).2.2 j).contDiffAt
      ((F.chart j).open_target.mem_nhds hz.1)).neg.of_le (natCast_add_one_le_infty n))
  refine (DbarReg.add (g := D.Q (R.G hX f) j) ?_ hB).congr (Eventually.of_forall fun x => ?_)
  rotate_left
  · simp [sub_eq_add_neg]
  have hQ : D.Q (R.G hX f) j = fun z => ∑ i, F.push 0 1 i
      (fun w => D.χ i w * cauchyTransformConj (D.data (R.G hX f) i) w) j z :=
    funext fun z => D.Q_apply _ j z
  rw [hQ]
  refine DbarReg.sum _ fun i _ => ?_
  by_cases hzi : z ∈ F.overlap j i
  · have hτd : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (F.transition j i) w :=
      Filter.eventually_of_mem ((F.isOpen_overlap j i).mem_nhds hzi) fun w hw =>
        F.differentiableAt_transition hw
    refine (DbarReg.comp_holo (hL i _ (F.transition_mem_interiorSlice hzi hz.2)) hτd
      (F.contDiffAt_transition hzi) (F.contDiffAt_deriv_transition hzi)).congr ?_
    filter_upwards [F.push_eventuallyEq 0 1 _ hzi] with w hw
    rw [hw]
    simp
  · exact DbarReg.of_eventuallyEq_zero
      (F.push_eventuallyEq_zero 0 1 (D.hasCompactSupport_χ i).mul_right
        ((tsupport_mul_subset_left).trans (D.tsupport_χ_subset_target i)) hz.1 hzi)

end FiniteRankCorrectionDel

end ParametrixData

end HolChartFamily

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrection.contDiffAt_S_of_dbarReg
#print axioms PLaplaceGenus.HolChartFamily.ParametrixData.FiniteRankCorrectionDel.dbarReg_S
