import WolffLinearSobolevLift
import WolffSemiclassicalWkpNormBounds

noncomputable section

set_option maxHeartbeats 7800000
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency false

open Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {ι V F : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev ChartSobolevProduct (Ω : ι → Opens E) (k : ℕ) :=
  ∀ i, AffineSobolevSpace (Ω i) k

abbrev ChartValue (Ω : Opens E) := Lp ℝ 2 ((volume : Measure E).restrict Ω)

private def chartSobolevCompatibility (Ω : ι → Opens E) (k : ℕ)
    (J : ∀ i, V →L[ℝ] ChartValue (Ω i)) :
    V × ChartSobolevProduct Ω k →L[ℝ] (∀ i, ChartValue (Ω i)) :=
  ContinuousLinearMap.pi fun i =>
    (Wkp.valueL k).comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ V _)) -
      (J i).comp (ContinuousLinearMap.fst ℝ V _)

/-- The closed Sobolev graph over a fixed finite atlas. The chart values
must come from the same adapted-area L² section, which fixes their overlap
agreement and retains the original function. -/
def ChartSobolevGraph (Ω : ι → Opens E) (k : ℕ)
    (J : ∀ i, V →L[ℝ] ChartValue (Ω i)) :
    Submodule ℝ (V × ChartSobolevProduct Ω k) :=
  (chartSobolevCompatibility Ω k J).ker

omit [Fintype ι] in
theorem mem_chartSobolevGraph_iff {Ω : ι → Opens E} {k : ℕ}
    {J : ∀ i, V →L[ℝ] ChartValue (Ω i)} {z : V × ChartSobolevProduct Ω k} :
    z ∈ ChartSobolevGraph Ω k J ↔ ∀ i, Wkp.value k (z.2 i) = J i z.1 := by
  change chartSobolevCompatibility Ω k J z = 0 ↔ _
  constructor
  · intro h i
    have he := congrFun h i
    change Wkp.value k (z.2 i) - J i z.1 = 0 at he
    exact sub_eq_zero.mp he
  · intro h
    apply funext
    intro i
    change Wkp.value k (z.2 i) - J i z.1 = 0
    exact sub_eq_zero.mpr (h i)

omit [Fintype ι] in
theorem isClosed_chartSobolevGraph (Ω : ι → Opens E) (k : ℕ)
    (J : ∀ i, V →L[ℝ] ChartValue (Ω i)) :
    IsClosed (ChartSobolevGraph Ω k J : Set (V × ChartSobolevProduct Ω k)) :=
  (chartSobolevCompatibility Ω k J).isClosed_ker

instance chartSobolevGraph_completeSpace [CompleteSpace V] (Ω : ι → Opens E) (k : ℕ)
    (J : ∀ i, V →L[ℝ] ChartValue (Ω i)) : CompleteSpace (ChartSobolevGraph Ω k J) :=
  (isClosed_chartSobolevGraph Ω k J).completeSpace_coe

/-- Pointwise chart Sobolev lifts assemble to a real-linear map on the
compatible graph. An unscaled continuity bound is sufficient to retain
any separately supplied semiclassical bound. -/
theorem exists_chartSobolevGraph_lift_of_estimates
    (Ω : ι → Opens E) (k : ℕ) (J : ∀ i, V →L[ℝ] ChartValue (Ω i))
    (T : F →L[ℝ] V) (h : ℝ) (s : ι → F → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hLocal : ∀ (i : ι) (f : F), ∃ u : AffineSobolevSpace (Ω i) k,
      Wkp.value k u = J i (T f) ∧ ‖u‖ ≤ C * ‖f‖ ∧ semiclassicalWkpNormSq h k u ≤ s i f) :
    ∃ R : F →L[ℝ] ChartSobolevGraph Ω k J, ∀ f,
      (R f).val.1 = T f ∧
      (∀ i, semiclassicalWkpNormSq h k ((R f).val.2 i) ≤ s i f) ∧
      (∑ i, semiclassicalWkpNormSq h k ((R f).val.2 i)) ≤ ∑ i, s i f := by
  have hLift (i : ι) : ∃ L : F →L[ℝ] AffineSobolevSpace (Ω i) k,
      (Wkp.valueL k).comp L = (J i).comp T ∧
      ∀ f, semiclassicalWkpNormSq h k (L f) ≤ s i f := by
    have hInj : Function.Injective (Wkp.valueL (Omega := Ω i) (p := 2)
        (mu := (volume : Measure E)) k) := fun _ _ h => Wkp.ext k h
    obtain ⟨L, hL, _, hUniq⟩ := exists_boundedLinearLift_of_injective_read
      (Wkp.valueL k) hInj ((J i).comp T) hC
      (fun f => by
        obtain ⟨u, hV, hN, _⟩ := hLocal i f
        exact ⟨u, hV, hN⟩)
    refine ⟨L, hL, ?_⟩
    intro f
    obtain ⟨u, hV, _, hN⟩ := hLocal i f
    rw [hUniq f u hV]
    exact hN
  choose L hL hLN using hLift
  let P : F →L[ℝ] V × ChartSobolevProduct Ω k := T.prod (ContinuousLinearMap.pi L)
  have hP (f : F) : P f ∈ ChartSobolevGraph Ω k J := by
    apply mem_chartSobolevGraph_iff.mpr
    intro i
    exact congrArg (fun Q : F →L[ℝ] ChartValue (Ω i) => Q f) (hL i)
  exact ⟨P.codRestrict _ hP, fun f =>
    ⟨rfl, fun i => hLN i f, Finset.sum_le_sum fun i _ => hLN i f⟩⟩

/-- Upgrade a bounded linear L² solution map to the compatible
Sobolev graph from the uniform semiclassical bounds on chart readings. -/
theorem exists_chartSobolevGraph_lift
    (Ω : ι → Opens E) (k : ℕ) (J : ∀ i, V →L[ℝ] ChartValue (Ω i))
    (T : F →L[ℝ] V) {h C : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) (hC : 0 ≤ C)
    (hLocal : ∀ (i : ι) (f : F), ∃ u : AffineSobolevSpace (Ω i) k,
      Wkp.value k u = J i (T f) ∧ semiclassicalWkpNormSq h k u ≤ (C * ‖f‖) ^ 2) :
    ∃ R : F →L[ℝ] ChartSobolevGraph Ω k J, ∀ f,
      (R f).val.1 = T f ∧
      (∀ i, semiclassicalWkpNormSq h k ((R f).val.2 i) ≤ (C * ‖f‖) ^ 2) ∧
      (∑ i, semiclassicalWkpNormSq h k ((R f).val.2 i)) ≤ (Fintype.card ι : ℝ) * (C * ‖f‖) ^ 2 := by
  obtain ⟨R, hR⟩ := exists_chartSobolevGraph_lift_of_estimates Ω k J T h
    (fun _ f => (C * ‖f‖) ^ 2) (div_nonneg hC (pow_nonneg hh.le k)) (fun i f => by
      obtain ⟨u, hu, hN⟩ := hLocal i f
      exact ⟨u, hu, norm_le_of_semiclassicalWkpNormSq_le hh h₁ hC (norm_nonneg _) k u hN, hN⟩)
  exact ⟨R, fun f => ⟨(hR f).1, (hR f).2.1, (hR f).2.2.trans_eq (by simp)⟩⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.mem_chartSobolevGraph_iff
#print axioms PLaplaceGenus.Wolff.chartSobolevGraph_completeSpace
#print axioms PLaplaceGenus.Wolff.exists_chartSobolevGraph_lift

#print axioms PLaplaceGenus.Wolff.exists_chartSobolevGraph_lift_of_estimates
