import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Kernel
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set Function MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

local notation "F" => WithLp 2 (ℝ × E)
local notation "Vol" => (volume : Measure F)
local notation "H" => (normalHalfSpace (E := E) 0)

set_option maxHeartbeats 2000000 in
/-- Odd reflection of a zero-trace scalar Sobolev field, with explicit
reflected value and gradient. The zero-trace condition is needed for the
zero-extension term of the construction. -/
theorem exists_halfSpace_oddReflection {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (u : W1p Vol H p) (hu : W1p.halfSpaceTrace hp 0 u = 0) :
    ∃ w : W1p Vol (⊤ : Opens F) p,
      (W1p.value w : F → ℝ) =ᵐ[Vol]
        (fun x => (H : Set F).indicator (W1p.value u) x -
          (H : Set F).indicator (W1p.value u) (normalReflection E 0 x)) ∧
      (W1p.gradient w : F → F) =ᵐ[Vol]
        (fun x => (H : Set F).indicator (W1p.gradient u) x -
          normalLinearReflection E ((H : Set F).indicator (W1p.gradient u) (normalReflection E 0 x))) := by
  let u₀ : W1p0 Vol H p :=
    ⟨u, (W1p.mem_w1p0Submodule_iff_halfSpaceTrace_eq_zero hp 0 u).2 hu⟩
  let j : W1p Vol (⊤ : Opens F) p := W1p0.extendByZeroL le_top u₀
  let e := W1p.extendByReflectionL 0 u
  let S := SetLike.coe_subset_coe.mpr (le_top : H ≤ (⊤ : Opens F))
  have hjv : (W1p.value j : F → ℝ) =ᵐ[Vol] (H : Set F).indicator (W1p.value u) := by
    rw [show W1p.value j = _ from W1p0.value_extendByZeroL le_top u₀]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ (H).isOpen.measurableSet.nullMeasurableSet S (W1p.value u)
  have hjg : (W1p.gradient j : F → F) =ᵐ[Vol] (H : Set F).indicator (W1p.gradient u) := by
    rw [show W1p.gradient j = _ from W1p0.gradient_extendByZeroL le_top u₀]
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      coeFn_extendByZeroLpₗᵢ ℝ (H).isOpen.measurableSet.nullMeasurableSet S (W1p.gradient u)
  let w := (j + j) - e
  refine ⟨w, ?_, ?_⟩
  · rw [show W1p.value w = W1p.value j + W1p.value j - W1p.value e by
      simp only [w, ← W1p.valueL_apply, map_sub, map_add]]
    have hsub := Lp.coeFn_sub (W1p.value j + W1p.value j) (W1p.value e)
    have hadd := Lp.coeFn_add (W1p.value j) (W1p.value j)
    simp only [Opens.coe_top, Measure.restrict_univ] at hsub hadd
    filter_upwards [hsub, hadd, hjv, W1p.value_extendByReflectionL_ae 0 u] with x hx ha hj he
    rw [hx, Pi.sub_apply, ha, Pi.add_apply, hj, show W1p.value e x = _ from he]
    abel
  · rw [show W1p.gradient w = W1p.gradient j + W1p.gradient j - W1p.gradient e by
      simp only [w, map_sub, map_add]]
    have hsub := Lp.coeFn_sub (W1p.gradient j + W1p.gradient j) (W1p.gradient e)
    have hadd := Lp.coeFn_add (W1p.gradient j) (W1p.gradient j)
    simp only [Opens.coe_top, Measure.restrict_univ] at hsub hadd
    filter_upwards [hsub, hadd, hjg, W1p.gradient_extendByReflectionL_ae 0 u] with x hx ha hj he
    rw [hx, Pi.sub_apply, ha, Pi.add_apply, hj, show W1p.gradient e x = _ from he]
    abel

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_oddReflection
