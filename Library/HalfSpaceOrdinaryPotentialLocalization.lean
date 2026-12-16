import HalfSpaceH2SameCutoff
import TauCeti.Analysis.Sobolev.Wkp.Classical
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

open Filter Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 4900000 in
/-- Use the local H² readout of the ordinary potential to upgrade a
cutoff of the Dirichlet residual with its actual zero face trace. -/
theorem exists_halfSpace_localized_ordinary_potential
    {a : ℝ} {U : Opens E} (hU : U ≤ normalHalfSpace a) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (w lift : W1p Vol (normalHalfSpace a) p) (hzero : w - lift ∈ w1p0Submodule Vol (normalHalfSpace a) p)
    {v g : E → ℝ} (hv : ContDiffOn ℝ 1 v (normalHalfSpace (E := ℝ) a : Set E))
    (hvw : (W1p.value w : E → ℝ) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)] v)
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hgl : (W1p.value lift : E → ℝ) =ᵐ[(Vol).restrict (normalHalfSpace (E := ℝ) a : Set E)] g)
    (t : Wkp Vol U 2 2) (ht : (Wkp.value 2 t : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] W1p.value w)
    {K : Set E} (hK : IsCompact K) (hUK : (U : Set E) ⊆ K)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hSupp : (normalHalfSpace (E := ℝ) a : Set E) ∩ tsupport η ⊆ U) :
    let H := normalHalfSpace (E := ℝ) a
    let ν := (Vol).restrict (H : Set E)
    let v₂ := fun x => η x * (v x - g x) + g x
    ∃ d₂ lift₂ : W1p Vol H 2,
      d₂ ∈ w1p0Submodule Vol H 2 ∧ ContDiffOn ℝ 1 v₂ H ∧
      (W1p.value (d₂ + lift₂) : E → ℝ) =ᵐ[ν] v₂ ∧ (W1p.value lift₂ : E → ℝ) =ᵐ[ν] g := by
  intro H ν v₂
  obtain ⟨gW, hgW⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := Vol) (Omega := U) (p := 2) 2 isOpen_univ hg.contDiffOn hK hUK (subset_univ _)
  let z := t - gW
  have hSub : W1p.value (w - lift) = W1p.value w - W1p.value lift := map_sub W1p.valueL w lift
  have hz : (Wkp.value 2 z : E → ℝ) =ᵐ[(Vol).restrict (U : Set E)] W1p.value (w - lift) := by
    have h : Wkp.value 2 z = Wkp.value 2 t - Wkp.value 2 gW := map_sub (Wkp.valueL 2) t gW
    rw [h, hSub]
    filter_upwards [Lp.coeFn_sub (Wkp.value 2 t) (Wkp.value 2 gW), ht, hgW,
      ae_restrict_of_ae_restrict_of_subset hU (Lp.coeFn_sub (W1p.value w) (W1p.value lift)),
      ae_restrict_of_ae_restrict_of_subset hU hgl] with x hx ht' hg' hx' hg''
    rw [hx, hx']
    change Wkp.value 2 t x - Wkp.value 2 gW x = W1p.value w x - W1p.value lift x
    rw [ht', hg', hg'']
  obtain ⟨d, hd, hdV⟩ := exists_halfSpace_same_cutoff_H2 hU (w - lift) hzero z hz hη hηc hSupp
  obtain ⟨gTop, hgTop, _, _, _⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasCompactSupport (mu := Vol) (p := 2)
      (hg.of_le (by norm_num)) hgc
  let lift₂ := W1p.restrictL (le_top : H ≤ ⊤) gTop
  have hg₂ : (W1p.value lift₂ : E → ℝ) =ᵐ[ν] g :=
    (W1p.value_restrictL_ae (le_top : H ≤ ⊤) gTop).trans (ae_restrict_of_ae hgTop)
  let d₂ := Wkp.firstOrder 1 d
  have hv₂ : ContDiffOn ℝ 1 v₂ H :=
    ((hη.of_le (by simp)).contDiffOn.mul (hv.sub (hg.of_le (by norm_num)).contDiffOn)).add
      (hg.of_le (by norm_num)).contDiffOn
  refine ⟨d₂, lift₂, hd, hv₂, ?_, hg₂⟩
  have hSum : W1p.value (d₂ + lift₂) = W1p.value d₂ + W1p.value lift₂ := map_add W1p.valueL d₂ lift₂
  rw [← Wkp.value_firstOrder 1 d, hSub] at hdV
  rw [hSum]
  filter_upwards [Lp.coeFn_add (W1p.value d₂) (W1p.value lift₂), hg₂, hdV,
    Lp.coeFn_sub (W1p.value w) (W1p.value lift), hvw, hgl] with x hx h₂ h₃ h₄ h₅ h₆
  rw [hx]
  change W1p.value d₂ x + W1p.value lift₂ x = v₂ x
  change W1p.value d₂ x = _ at h₃
  rw [h₂, h₃, h₄]
  change η x * (W1p.value w x - W1p.value lift x) + g x = v₂ x
  rw [h₅, h₆]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_localized_ordinary_potential
