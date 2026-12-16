import WolffAssembleDevelopingRemainderPair

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem chartGraph_sub_read
    {ι V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ω : ι → Opens E} {k : ℕ} {J : ∀ i, V →L[ℝ] ChartValue (Ω i)}
    (r s : ChartSobolevGraph Ω k J) (i : ι) :
    ((r - s).val.2 i) = r.val.2 i - s.val.2 i :=
  congrArg (fun u : V × ChartSobolevProduct Ω k => u.2 i) (Submodule.coe_sub (ChartSobolevGraph Ω k J) r s)

set_option linter.defProp false in
/-- Assemble the local exact read and normalized estimate into one
graph-valued rough remainder. The proof type shares the selected
graph across the weak read and the estimate. -/
def assemble_developingRemainderPair_of_chartSub
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
    {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω)
    (J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i))
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    (p : ℝ) {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (a : M → E) (c P G : (Fin 2 × Fin 2) → M → ℝ) (q : M → ℝ)
    (r s : ChartSobolevGraph Ω 4 J)
    (hLocal : ∀ i, ∃ w : ChartVector (Ω i) 3, ∃ z : AffineSobolevSpace (Ω i) 2,
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalWeightedFluxDifference h p (a ∘ A.read i)
          (fun k => c k ∘ A.read i) (fun k => P k ∘ A.read i) (fun k => G k ∘ A.read i)
          (r.val.2 i) (s.val.2 i) j) ∧
      (Wkp.value 2 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalAfterFlux h p (fun k => c k ∘ A.read i) (q ∘ A.read i) w ∧
      normalizedChartNorm h 2 z ≤ K *
        (normalizedChartNorm h 4 (r.val.2 i) + normalizedChartNorm h 4 (s.val.2 i)) *
        normalizedChartNorm h 4 (r.val.2 i - s.val.2 i)) :=
  assemble_developingRemainderPair A J hJ p hh hK a c P G q r s (fun i =>
    Exists.elim (hLocal i) (fun w hw => Exists.elim hw (fun z hz =>
      ⟨w, z, hz.1, hz.2.1, hz.2.2.trans_eq
        (congrArg (fun v : ChartH (Ω i) 4 =>
          K * (normalizedChartNorm h 4 (r.val.2 i) + normalizedChartNorm h 4 (s.val.2 i)) *
            normalizedChartNorm h 4 v) (chartGraph_sub_read r s i).symm)⟩)))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.assemble_developingRemainderPair_of_chartSub
