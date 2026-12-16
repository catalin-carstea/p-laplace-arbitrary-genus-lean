import HalfSpaceZeroTraceHigherExponent
import TauCeti.Analysis.Sobolev.Wkp.Extension

open Filter Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

private abbrev E := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2800000 in
/-- Extend a local H² representative of a compactly supported Dirichlet
residual to the half-space. Its actual zero trace survives the upgrade
from the lower exponent. -/
theorem exists_halfSpace_H2_of_compact_local_representative
    {a : ℝ} {U : Opens E} (hU : U ≤ normalHalfSpace (E := ℝ) a) {K : Set E}
    (hK : IsClosed K) (hKU : (normalHalfSpace (E := ℝ) a : Set E) ∩ K ⊆ U)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : W1p Vol (normalHalfSpace (E := ℝ) a) p)
    (hu : u ∈ w1p0Submodule Vol (normalHalfSpace (E := ℝ) a) p)
    (hu₀ : ∀ᵐ x ∂(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E), x ∉ K → W1p.value u x = 0)
    (v : Wkp Vol U 2 2)
    (hv : (Wkp.value 2 v : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] W1p.value u) :
    ∃ w : Wkp Vol (normalHalfSpace (E := ℝ) a) 2 2,
      Wkp.firstOrder 1 w ∈ w1p0Submodule Vol (normalHalfSpace (E := ℝ) a) 2 ∧
      (Wkp.value 2 w : E → ℝ) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)] W1p.value u := by
  let H : Opens E := normalHalfSpace (E := ℝ) a
  let ν := (Vol).restrict (H : Set E)
  have hv₀ : ∀ᵐ x ∂(Vol).restrict (U : Set E), x ∉ K → Wkp.value 2 v x = 0 := by
    filter_upwards [hv, ae_restrict_of_ae_restrict_of_subset hU hu₀] with x hx h0 hxK
    exact hx.trans (h0 hxK)
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed (V := H) hK hKU 2 v hv₀
  have hvR : ∀ᵐ x ∂ν, x ∈ (U : Set E) → Wkp.value 2 v x = W1p.value u x :=
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hv)
  have hwu : (Wkp.value 2 w : E → ℝ) =ᵐ[ν] W1p.value u := by
    filter_upwards [hw, hvR, hu₀, ae_restrict_mem (μ := Vol) H.isOpen.measurableSet]
      with x hx hr h0 hxH
    rw [hx]
    by_cases hxU : x ∈ (U : Set E)
    · rw [indicator_of_mem hxU, hr hxU]
    · rw [indicator_of_notMem hxU, h0 (fun hxK => hxU (hKU ⟨hxH, hxK⟩))]
  let z := Wkp.firstOrder 1 w
  have hzv : (W1p.value z : E → ℝ) =ᵐ[ν] W1p.value u := by
    rw [show W1p.value z = Wkp.value 2 w from Wkp.value_firstOrder 1 w]
    exact hwu
  have hD := ((W1p.hasWeakFDerivOn z).congr_ae hzv).ae_eq (W1p.hasWeakFDerivOn u)
  have hzg : (W1p.gradient z : E → E) =ᵐ[ν] W1p.gradient u := by
    filter_upwards [hD] with x hx
    exact innerSL_inj.mp hx
  obtain ⟨t, ht, htv, _⟩ := exists_halfSpace_higherExponent_zeroTrace (q := 2)
    ENNReal.ofNat_ne_top u hu (MemLp.ae_eq hzv (Lp.memLp (W1p.value z))) (MemLp.ae_eq hzg (Lp.memLp (W1p.gradient z)))
  have he : z = t := W1p.ext_value (Lp.ext (hzv.trans htv.symm))
  refine ⟨w, ?_, hwu⟩
  change z ∈ _
  rwa [he]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_H2_of_compact_local_representative
