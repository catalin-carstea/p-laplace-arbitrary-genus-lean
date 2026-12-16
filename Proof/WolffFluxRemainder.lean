module

public import Proof.WolffNonlinearRemainder
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

open Set

namespace PLaplaceGenus.Wolff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial flux of the normalized Wolff operator. -/
noncomputable def radialPFlux (p : ℝ) (x : E) : E := ‖x‖ ^ (p - 2) • x

theorem contDiffOn_radialPFlux (p : ℝ) {n : ℕ∞} :
    ContDiffOn ℝ n (radialPFlux (E := E) p) ({0} : Set E)ᶜ := by
  intro x hx
  have hx₀ : x ≠ 0 := by simpa using hx
  have hpow : ContDiffAt ℝ n (fun y : E => ‖y‖ ^ (p - 2)) x :=
    (Real.contDiffAt_rpow_const_of_ne (norm_pos_iff.mpr hx₀).ne').comp x
      (contDiffAt_norm ℝ hx₀)
  exact (hpow.smul contDiffAt_id).contDiffWithinAt

/-- The correction segment remains in the manuscript's fixed annulus. -/
theorem radialPFlux_segment_annulus (a z w : E)
    (ha₁ : (1 / 2 : ℝ) ≤ ‖a‖) (ha₂ : ‖a‖ ≤ 2)
    (hz : ‖z‖ ≤ 1 / 4) (hw : ‖w‖ ≤ 1 / 4)
    {t s : ℝ} (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    (1 / 4 : ℝ) ≤ ‖a + s • (w + t • (z - w))‖ ∧
      ‖a + s • (w + t • (z - w))‖ ≤ 3 := by
  let d := s • (w + t • (z - w))
  have hd : ‖d‖ ≤ 1 / 4 := by
    rw [show d = s • (w + t • (z - w)) from rfl, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)).trans
      (by simpa only [one_mul] using (norm_segment_displacement_le z w ht).trans (max_le hz hw))
  change (1 / 4 : ℝ) ≤ ‖a + d‖ ∧ ‖a + d‖ ≤ 3
  have hlow := norm_sub_norm_le a (a + d)
  rw [show a - (a + d) = -d by abel, norm_neg] at hlow
  have hupp := norm_add_le a d
  constructor <;> linarith

/-- The flux remainder on the fixed annulus has a pointwise Lipschitz
constant proportional to the size of the perturbations. -/
theorem radialPFlux_nonlinearRemainder_lipschitz [CompleteSpace E] [ProperSpace E] (p : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ a z w : E, (1 / 2 : ℝ) ≤ ‖a‖ → ‖a‖ ≤ 2 →
      ‖z‖ ≤ 1 / 4 → ‖w‖ ≤ 1 / 4 →
      ‖nonlinearRemainder (radialPFlux p) a z - nonlinearRemainder (radialPFlux p) a w‖ ≤
        M * max ‖z‖ ‖w‖ * ‖z - w‖ := by
  let U : Set E := ({0} : Set E)ᶜ
  let K : Set E := {x | (1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3}
  have hU : IsOpen U := isClosed_singleton.isOpen_compl
  have hKU : K ⊆ U := by
    intro x hx
    change x ∉ ({0} : Set E)
    intro hx₀
    have heq : x = 0 := by simpa using hx₀
    have hlo : (1 / 4 : ℝ) ≤ ‖x‖ := hx.1
    norm_num [heq] at hlo
  have hK : IsCompact K := (isCompact_closedBall (0 : E) 3).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const))
    (fun x hx => by simpa only [Metric.mem_closedBall, dist_zero_right] using hx.2)
  have hJ : ContDiffOn ℝ 2 (radialPFlux (E := E) p) U := contDiffOn_radialPFlux p
  have hDD := (hJ.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen
    hU le_rfl
  obtain ⟨M, hM⟩ := hK.bddAbove_image ((hDD.mono hKU).norm)
  refine ⟨max M 0, le_max_right .., ?_⟩
  intro a z w ha₁ ha₂ hz hw
  have hpoints (t : ℝ) (ht : t ∈ Icc 0 1) (s : ℝ) (hs : s ∈ Icc 0 1) :
      a + s • (w + t • (z - w)) ∈ K := radialPFlux_segment_annulus a z w ha₁ ha₂ hz hw ht hs
  refine norm_nonlinearRemainder_sub_le _ hU hJ _ _ _ _ (le_max_right ..)
    (fun t ht s hs => hKU (hpoints t ht s hs)) ?_
  intro t ht s hs
  exact (hM (mem_image_of_mem _ (hpoints t ht s hs))).trans (le_max_left ..)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.radialPFlux_nonlinearRemainder_lipschitz

end
