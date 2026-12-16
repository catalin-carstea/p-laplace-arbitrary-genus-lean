import HalfSpaceOddNaturalShear
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import Mathlib.Topology.Piecewise

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric
open scoped ENNReal ContDiff InnerProductSpace Gradient Topology

noncomputable section

namespace PLaplaceGenus

private abbrev F := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure F)
local notation "H" => normalHalfSpace (E := ℝ) 0

set_option maxHeartbeats 2800000 in
/-- A zero-trace Sobolev function with continuous gradient up to a flat
face and vanishing tangential gradient there has a C¹ odd extension.
The extension agrees with the original Sobolev value in the half-ball. -/
theorem exists_halfSpace_zeroTrace_contDiffOne_of_continuous_gradient
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤) (u : W1p Vol H p)
    (hu : W1p.halfSpaceTrace hp 0 u = 0) {z : F} (hz : z.fst = 0) {r : ℝ}
    {A : F → F} (hA : Continuous A)
    (hAE : (W1p.gradient u : F → F) =ᵐ[(Vol).restrict (ball z r ∩ (H : Set F))] A)
    (hface : ∀ x ∈ ball z r, x.fst = 0 → (A x).snd = 0) :
    ∃ f : F → ℝ, ContDiffOn ℝ 1 f (ball z r) ∧
      (W1p.value u : F → ℝ) =ᵐ[(Vol).restrict (ball z r ∩ (H : Set F))] f := by
  classical
  obtain ⟨w, hw, hwg⟩ := exists_halfSpace_oddReflection hp u hu
  let ρ := normalReflection ℝ 0
  let R := normalLinearReflection ℝ
  let O : Opens F := ⟨ball z r, isOpen_ball⟩
  let P := (H : Set F).piecewise A (fun x => -R (A (ρ x)))
  have hρ (x : F) : (ρ x).fst = -x.fst := by simp [ρ, normalReflection_apply]
  have hPos (x : F) (hx : x ∈ H) : ρ x ∉ H := by
    change 0 < x.fst at hx
    change ¬ 0 < (ρ x).fst
    rw [hρ]
    linarith
  have hNeg (x : F) (hx : x.fst < 0) : ρ x ∈ H := by
    change 0 < (ρ x).fst
    rw [hρ]
    linarith
  have hP : ContinuousOn P O := by
    have hP₀ : EqOn A (fun x => -R (A (ρ x))) ((O : Set F) ∩ frontier (H : Set F)) := by
      intro x hx
      have hClosed : IsClosed {x : F | 0 ≤ x.fst} := isClosed_le continuous_const (WithLp.fstL 2 ℝ ℝ ℝ).continuous
      have hSub : closure (H : Set F) ⊆ {x : F | 0 ≤ x.fst} :=
        closure_minimal (fun y hy => by
          change 0 ≤ y.fst
          exact (show 0 < y.fst from hy).le) hClosed
      have hx₀ : 0 ≤ x.fst := hSub hx.2.1
      have hx₁ : x.fst ≤ 0 := le_of_not_gt (by
        have h := hx.2.2
        rwa [(H).isOpen.interior_eq] at h)
      have hX : x.fst = 0 := le_antisymm hx₁ hx₀
      have hρX : ρ x = x := (normalReflection_eq_self_iff 0 x).2 hX
      change A x = -R (A (ρ x))
      rw [hρX]
      have hS := hface x hx.1 hX
      apply WithLp.ofLp_injective 2
      apply Prod.ext
      · simp [R, normalLinearReflection_apply]
      · simp [R, normalLinearReflection_apply, hS]
    have hNegC : Continuous (fun x => -R (A (ρ x))) :=
      (R.continuous.comp (hA.comp ρ.continuous)).neg
    have hset : (H : Set F).ite (O : Set F) O = O := by ext x; simp [Set.ite]
    simpa only [P, hset] using continuousOn_piecewise_ite hA.continuousOn hNegC.continuousOn rfl hP₀
  have hAePos := ae_imp_of_ae_restrict hAE
  have hAeNeg : ∀ᵐ x ∂Vol, ρ x ∈ ball z r ∩ (H : Set F) →
      W1p.gradient u (ρ x) = A (ρ x) :=
    (measurePreserving_normalReflection (E := ℝ) 0).quasiMeasurePreserving.ae hAePos
  have hNull : ∀ᵐ x ∂Vol, x.fst ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_setOf_fst_eq (E := ℝ) Vol 0)
  have hG : (W1p.gradient w : F → F) =ᵐ[(Vol).restrict (O : Set F)] P := by
    change ∀ᵐ x ∂(Vol).restrict (O : Set F), W1p.gradient w x = P x
    rw [ae_restrict_iff' O.isOpen.measurableSet]
    filter_upwards [hwg, hAePos, hAeNeg, hNull] with x hx hGp hGn hn hxO
    rcases lt_or_gt_of_ne hn with h | h
    · have hxH : x ∉ H := fun h' => h.not_gt h'
      have hrx := hNeg x h
      have hxr := mapsTo_normalReflection_ball hz r hxO
      dsimp only [P]
      rw [hx, piecewise_eq_of_notMem _ _ _ hxH, indicator_of_notMem hxH,
        indicator_of_mem hrx, zero_sub, hGn ⟨hxr, hrx⟩]
    · have hxH : x ∈ H := h
      have hρx := hPos x hxH
      dsimp only [P]
      rw [hx, piecewise_eq_of_mem _ _ _ hxH, indicator_of_mem hxH,
        indicator_of_notMem hρx, map_zero, sub_zero, hGp ⟨hxO, hxH⟩]
  have hDer : HasWeakFDerivOn Vol O (W1p.value w) (fun x => innerSL ℝ (P x)) :=
    ((W1p.hasWeakFDerivOn w).mono (le_top : O ≤ ⊤)).congr_ae_deriv
      (hG.mono fun x hx => congrArg (innerSL ℝ) hx)
  obtain ⟨f, hf, hfEq, _⟩ := hDer.exists_contDiffOn_one_ae_eq
    ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).continuous.comp_continuousOn hP)
  refine ⟨f, hf, ?_⟩
  let S := ball z r ∩ (H : Set F)
  have hSW : S ⊆ O := inter_subset_left
  filter_upwards [hw.filter_mono (ae_mono Measure.restrict_le_self),
    hfEq.filter_mono (ae_mono (Measure.restrict_mono_set _ hSW)),
    ae_restrict_mem (μ := Vol) (isOpen_ball.measurableSet.inter (H).isOpen.measurableSet)]
    with x hx hv hxS
  rwa [hx, indicator_of_mem hxS.2, indicator_of_notMem (hPos x hxS.2), sub_zero] at hv

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_halfSpace_zeroTrace_contDiffOne_of_continuous_gradient
