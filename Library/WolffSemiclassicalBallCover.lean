import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

set_option maxHeartbeats 5100000
set_option synthInstance.maxHeartbeats 185000
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter
open scoped NNReal ENNReal

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E]

private theorem packingNumber_ne_top_of_isCompact {K : Set E} (hK : IsCompact K)
    {r : ℝ≥0} (hr : 0 < r) : Metric.packingNumber r K ≠ ⊤ := by
  obtain ⟨S, _, hS, hCover⟩ :=
    Metric.exists_finite_isCover_of_totallyBounded (ε := r / 2) (by positivity) hK.totallyBounded
  have hd : 2 * (r / 2) = r := by
    apply NNReal.eq
    push_cast
    ring
  refine ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hS) ?_
  calc
    Metric.packingNumber r K ≤ Metric.externalCoveringNumber (r / 2) K := by
      simpa only [hd] using Metric.packingNumber_two_mul_le_externalCoveringNumber (r / 2) K
    _ ≤ S.encard := hCover.externalCoveringNumber_le_encard

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Classical in
/-- Finite uniformly bounded-multiplicity covers at every positive scale.
Centers are in the given compact set, balls of radius twice the scale
cover it, and balls enlarged by a fixed factor have a uniform overlap bound. -/
theorem exists_uniform_boundedMultiplicity_ballCover (R : ℝ) :
    ∃ N : ℕ, ∀ {K : Set E}, IsCompact K → ∀ r : ℝ, 0 < r →
      ∃ S : Finset E, (↑S : Set E) ⊆ K ∧
        K ⊆ ⋃ c ∈ S, ball c (2 * r) ∧
        ∀ x : E, (S.filter (fun c => x ∈ ball c (R * r))).card ≤ N := by
  let B := closedBall (0 : E) R
  have hB : Metric.packingNumber 1 B ≠ ⊤ :=
    packingNumber_ne_top_of_isCompact (isCompact_closedBall _ _) (by norm_num)
  refine ⟨(Metric.packingNumber 1 B).toNat, ?_⟩
  intro K hK r hr
  let q : ℝ≥0 := ⟨r, hr.le⟩
  have hq : Metric.packingNumber q K ≠ ⊤ :=
    packingNumber_ne_top_of_isCompact hK (show (0 : ℝ) < r from hr)
  let C := maximalSeparatedSet q K
  have hC : C.Finite := Set.encard_ne_top_iff.mp (encard_maximalSeparatedSet hq ▸ hq)
  let S := hC.toFinset
  have hSC : (↑S : Set E) = C := hC.coe_toFinset
  refine ⟨S, ?_, ?_, ?_⟩
  · rw [hSC]
    exact maximalSeparatedSet_subset
  · intro y hy
    obtain ⟨z, hz, hd⟩ := isCover_maximalSeparatedSet hq hy
    apply mem_iUnion₂.mpr
    refine ⟨z, ?_, mem_ball.mpr ?_⟩
    · change z ∈ (↑S : Set E)
      rw [hSC]
      exact hz
    · change edist y z ≤ (q : ℝ≥0∞) at hd
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hd
      have hd' := (ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ r from hr.le)).mp hd
      linarith
  · intro x
    let A := S.filter (fun c => x ∈ ball c (R * r))
    let f (c : E) := r⁻¹ • (c - x)
    have hfr (c d : E) : dist (f c) (f d) = (dist c d) / r := by
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr,
        sub_sub_sub_cancel_right, dist_eq_norm, div_eq_inv_mul]
    have hfi : Function.Injective f := by
      intro c d he
      have h := hfr c d
      rw [he, dist_self] at h
      exact dist_eq_zero.mp ((div_eq_zero_iff.mp h.symm).resolve_right hr.ne')
    have hAB : f '' (↑A : Set E) ⊆ B := by
      rintro _ ⟨c, hc, rfl⟩
      have hc' := (Finset.mem_filter.mp (show c ∈ A from hc)).2
      have hcDist : dist c x < R * r := by simpa only [mem_ball, dist_comm] using hc'
      have hfx : f x = 0 := by simp [f]
      apply mem_closedBall.mpr
      rw [← hfx, hfr]
      exact ((div_lt_iff₀ hr).mpr hcDist).le
    have hSep : Metric.IsSeparated 1 (f '' (↑A : Set E)) := by
      rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hcd
      have hcC : c ∈ C := by
        rw [← hSC]
        exact (Finset.mem_filter.mp (show c ∈ A from hc)).1
      have hdC : d ∈ C := by
        rw [← hSC]
        exact (Finset.mem_filter.mp (show d ∈ A from hd)).1
      have hcd' : c ≠ d := fun e => hcd (congrArg f e)
      have hD := isSeparated_maximalSeparatedSet hcC hdC hcd'
      change (q : ℝ≥0∞) < edist c d at hD
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hD
      have hDist : r < dist c d := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr.le).mp hD
      change (1 : ℝ≥0∞) < edist (f c) (f d)
      rw [edist_dist, hfr, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num) |>.mpr
        ((lt_div_iff₀ hr).mpr (by simpa using hDist))
    have hBound := hSep.encard_le_packingNumber hAB
    rw [hfi.encard_image, Set.encard_coe_eq_coe_finsetCard] at hBound
    exact ENat.toNat_le_toNat hBound hB

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_boundedMultiplicity_ballCover
