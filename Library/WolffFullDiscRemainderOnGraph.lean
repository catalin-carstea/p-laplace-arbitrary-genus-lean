import WolffFullDiscRemainderOnChart
import WolffAssembleRemainderPairChartSub

noncomputable section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Fin 2 × Fin 2

set_option linter.defProp false in
/-- The chosen exact rough pair on a full-disc correction atlas, together
with the graph norm bound at the common full-disc radius. -/
def fullDisc_developingRemainderPair
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M} {U : ι → Opens E}
    (B : DevelopingScalarAtlas μ U)
    (L : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (U i))
    (hL : ∀ f i, (L i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] (f : M → ℝ) ∘ B.read i)
    {p A H : ℝ} {N : ℕ} {δ K : ℝ} (hK : 0 ≤ K) (hEstimate : FullDiscSharedEstimate p A H N δ K)
    {h : ℝ} (hh : 0 < h) (β : ι → Type) [∀ i, Fintype (β i)]
    (a : M → E) (c P W : Mat → M → ℝ) (q : M → ℝ)
    (data : ∀ i, FullDiscRemainderChartData (U := U i) (h := h) H A N (β i) (a ∘ B.read i)
      (fun k => c k ∘ B.read i) (fun k => P k ∘ B.read i)
      (fun k => W k ∘ B.read i) (q ∘ B.read i))
    (r s : ChartSobolevGraph U 4 L)
    (hr : normalizedSurfaceGraphNorm (J := L) h r ≤ δ)
    (hs : normalizedSurfaceGraphNorm (J := L) h s ≤ δ) :=
  let hLocal (i : ι) := (data i).estimate_pair hh hEstimate (r.val.2 i) (s.val.2 i)
    ((chartNorm_le_normalizedSurfaceGraphNorm hh r i).trans hr)
    ((chartNorm_le_normalizedSurfaceGraphNorm hh s i).trans hs)
  assemble_developingRemainderPair_of_chartSub B L hL p hh hK a c P W q r s hLocal

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.fullDisc_developingRemainderPair
