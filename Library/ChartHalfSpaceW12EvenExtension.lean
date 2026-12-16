import SurfaceBoundarySmoothLiftLocalization
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Extension

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev F := NormalPlane
private abbrev H := normalHalfSpace (E := ℝ) 0
local notation "Vol" => (volume : Measure E)
local notation "NVol" => (volume : Measure F)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Even extension of a scalar Sobolev component in the original chart.
Its value agrees almost everywhere on the entire half-space. -/
theorem exists_chartHalfSpace_W12_extension (u : W1p Vol chartNormalHalfSpace 2) :
    ∃ U : W1p Vol (⊤ : Opens E) 2,
      (W1p.value U : E → ℝ) =ᵐ[(Vol).restrict (chartNormalHalfSpace : Set E)] W1p.value u := by
  let i := chartToNormalPlane
  let j := i.symm.toAffineIsometryEquiv
  have hH : (H : Set F) = j ⁻¹' (chartNormalHalfSpace : Set E) := by
    ext x
    change (0 < x.fst) ↔ (0 < (i.symm x) 0)
    have hx : (i.symm x) 0 = x.fst := congrArg WithLp.fst (i.apply_symm_apply x)
    rw [hx]
  let v := W1p.compAffineIsometryEquivL j hH u
  let w := W1p.extendByReflectionL 0 v
  let k := i.toAffineIsometryEquiv
  have htop : ((⊤ : Opens E) : Set E) = k ⁻¹' ((⊤ : Opens F) : Set F) := by simp
  let U := W1p.compAffineIsometryEquivL k htop w
  have hMP : MeasurePreserving i ((Vol).restrict (chartNormalHalfSpace : Set E)) ((NVol).restrict (H : Set F)) :=
    chartNormalHalfSpace_eq_preimage ▸ k.measurePreserving.restrict_preimage H.isOpen.measurableSet
  have hw := W1p.value_restrictL_ae (le_top : H ≤ ⊤) w
  rw [show W1p.restrictL (le_top : H ≤ ⊤) w = v from W1p.restrictL_extendByReflectionL 0 v] at hw
  refine ⟨U, ?_⟩
  filter_upwards [(W1p.value_compAffineIsometryEquivL_ae k htop w).filter_mono
    (ae_mono (Measure.restrict_mono_set Vol (show ((chartNormalHalfSpace : Opens E) : Set E) ⊆ (⊤ : Opens E) from le_top))),
    hMP.quasiMeasurePreserving.ae_eq_comp hw, hMP.quasiMeasurePreserving.ae_eq_comp (W1p.value_compAffineIsometryEquivL_ae j hH u)]
    with x hx hwx hvx
  change W1p.value U x = W1p.value w (i x) at hx
  change W1p.value v (i x) = W1p.value w (i x) at hwx
  change W1p.value v (i x) = W1p.value u (i.symm (i x)) at hvx
  rw [i.symm_apply_apply] at hvx
  exact hx.trans (hwx.symm.trans hvx)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_chartHalfSpace_W12_extension
