import BoundaryNormalPairDistortionContinuity
import BoundaryShearReflectedOddDistortion

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
local notation "H" => normalHalfSpace (E := ℝ) 0
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
private theorem neTopTwo : (2 : ℝ≥0∞) ≠ ⊤ := by simp

set_option maxHeartbeats 3500000 in
/-- A natural normal component and zero-trace tangential component
with the signed distortion inequality admit continuous representatives
on a full ball through the face. The tangential representative has zero
pointwise face values there. -/
theorem exists_continuous_halfSpacePair_of_reflected_distortion
    {z : F} (hz : z.fst = 0) {r K C : ℝ} (hr : 0 < r) (hK : 0 < K) (hC : 0 ≤ C)
    (u v : W1p Vol H 2) (hv : W1p.halfSpaceTrace neTopTwo 0 v = 0)
    (hI : ∀ᵐ x ∂(Vol).restrict (ball z r ∩ (H : Set F)),
      boundaryNaturalDistortion K C (W1p.value u x) (W1p.value v x)
        (W1p.gradient u x) (W1p.gradient v x)) :
    ∃ S : F → F, Continuous S ∧
      (fun x => WithLp.toLp 2 (W1p.value u x, W1p.value v x)) =ᵐ[(Vol).restrict (ball z (r / 4) ∩ (H : Set F))] S ∧
      ∀ y : ℝ, WithLp.toLp 2 (0, y) ∈ ball z (r / 4) → (S (WithLp.toLp 2 (0, y))).snd = 0 := by
  obtain ⟨U, V, hU, hV, hOdd, hR⟩ := exists_boundary_distortion_reflection_odd hz u v hv hI
  let O : Opens F := ⟨ball z r, isOpen_ball⟩
  let Uo := W1p.restrictL (le_top : O ≤ ⊤) U
  let Vo := W1p.restrictL (le_top : O ≤ ⊤) V
  have hDo : ∀ᵐ x ∂(Vol).restrict (O : Set F),
      boundaryNaturalDistortion K C (W1p.value Uo x) (W1p.value Vo x)
        (W1p.gradient Uo x) (W1p.gradient Vo x) := by
    filter_upwards [hR, W1p.value_restrictL_ae (le_top : O ≤ ⊤) U,
      W1p.value_restrictL_ae (le_top : O ≤ ⊤) V, W1p.gradient_restrictL_ae (le_top : O ≤ ⊤) U,
      W1p.gradient_restrictL_ae (le_top : O ≤ ⊤) V] with x hx h₀ h₁ h₂ h₃
    rwa [h₀, h₁, h₂, h₃]
  have hr₄ : r / 2 / 2 = r / 4 := by ring
  obtain ⟨S, hS, hSEq⟩ := exists_continuous_boundaryNormalPair_of_distortion Uo Vo (half_pos hr) hK hC
    (closedBall_subset_ball (half_lt_self hr)) hDo
  rw [hr₄] at hSEq
  have h₀ : ball z (r / 4) ∩ (H : Set F) ⊆ O :=
    inter_subset_left.trans (ball_subset_ball (by linarith))
  have h₁ : ball z (r / 4) ∩ (H : Set F) ⊆ (H : Set F) := inter_subset_right
  have h₂ : ball z (r / 4) ∩ (H : Set F) ⊆ ball z (r / 4) := inter_subset_left
  have hSeq : (fun x => WithLp.toLp 2 (W1p.value u x, W1p.value v x)) =ᵐ[
      (Vol).restrict (ball z (r / 4) ∩ (H : Set F))] S := by
    filter_upwards [hSEq.filter_mono (ae_mono (Measure.restrict_mono_set _ h₂)),
      hU.filter_mono (ae_mono (Measure.restrict_mono_set _ h₁)),
      hV.filter_mono (ae_mono (Measure.restrict_mono_set _ h₁)),
      (W1p.value_restrictL_ae (le_top : O ≤ ⊤) U).filter_mono (ae_mono (Measure.restrict_mono_set _ h₀)),
      (W1p.value_restrictL_ae (le_top : O ≤ ⊤) V).filter_mono (ae_mono (Measure.restrict_mono_set _ h₀))]
      with x hx hu hv' huo hvo
    rwa [huo, hvo, hu, hv'] at hx
  let ρ := normalReflection ℝ 0
  let q := fun x => (S x).snd
  let B := ball z (r / 4)
  have hBO : B ⊆ (O : Set F) := ball_subset_ball (by linarith)
  have hRead : ∀ᵐ x ∂(Vol).restrict B, q x = W1p.value V x := by
    filter_upwards [hSEq, (W1p.value_restrictL_ae (le_top : O ≤ ⊤) V).filter_mono
      (ae_mono (Measure.restrict_mono_set _ hBO))] with x hx hVx
    exact (congrArg WithLp.snd hx).symm.trans hVx
  have hr₀ := ae_imp_of_ae_restrict hRead
  have hr₁ := (measurePreserving_normalReflection (E := ℝ) 0).quasiMeasurePreserving.ae hr₀
  have hqOdd : (fun x => q (ρ x)) =ᵐ[(Vol).restrict B] (fun x => -q x) := by
    change ∀ᵐ x ∂(Vol).restrict B, q (ρ x) = -q x
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [hr₀, hr₁, hOdd] with x h₀ h₁ hox hx
    rw [h₁ (mapsTo_normalReflection_ball hz (r / 4) hx), h₀ hx]
    exact hox
  have hq : Continuous q := (WithLp.sndL 2 ℝ ℝ ℝ).continuous.comp hS
  have hOddPt := Measure.eqOn_open_of_ae_eq hqOdd isOpen_ball
    (hq.comp ρ.continuous).continuousOn hq.neg.continuousOn
  refine ⟨S, hS, hSeq, fun y hy => ?_⟩
  have hEq := hOddPt hy
  have hρ : ρ (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (0, y) :=
    (normalReflection_eq_self_iff 0 _).2 rfl
  change q (ρ (WithLp.toLp 2 (0, y))) = -q (WithLp.toLp 2 (0, y)) at hEq
  rw [hρ] at hEq
  change q (WithLp.toLp 2 (0, y)) = 0
  linarith

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_continuous_halfSpacePair_of_reflected_distortion
