import WolffFullDiscRemainderChartData
import WolffFullDiscSharedEstimate

noncomputable section

set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

open Function MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Mat" => Fin 2 × Fin 2

set_option linter.defProp false in
/-- Apply the shared full-disc estimate to the exact local coefficient
reads and the two chart values. -/
def FullDiscRemainderChartData.estimate_pair
    {U : Opens E} {h : ℝ} (hh : 0 < h) {β : Type} [Fintype β]
    {p A H : ℝ} {N : ℕ} {δ K : ℝ} (hEstimate : FullDiscSharedEstimate p A H N δ K)
    {a : E → E} {c P W : Mat → E → ℝ} {q : E → ℝ}
    (data : FullDiscRemainderChartData (U := U) (h := h) H A N β a c P W q)
    (r s : ChartH U 4)
    (hr : normalizedChartNorm h 4 r ≤ δ)
    (hs : normalizedChartNorm h 4 s ≤ δ) :=
  hEstimate (ι := β) (Ω := U) (h := h)
    hh data.cover data.shape data.overlap_le
    a data.background c P W data.frame data.transpose data.weight q data.normalize data.jets data.radial
    data.background_read data.frame_read data.transpose_read data.weight_read data.normalize_read r s hr hs

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.FullDiscRemainderChartData.estimate_pair
