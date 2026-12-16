import RegularizedAmbientRecoveryCore
import RegularizedFactoredWeakBoundaryW2

open Filter MeasureTheory TopologicalSpace TauCeti Set
open scoped ENNReal Topology ContDiff Gradient

noncomputable section

namespace PLaplaceGenus

private abbrev E := ChartPlane
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ
private abbrev H := chartNormalHalfSpace
local notation "Vol" => (volume : Measure E)
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 5400000 in
/-- Each approximant has the actual H² jet up to the same flat face.
The two nested tangential cutoffs are fixed geometrically, independent
of both regularization parameters and all recovery lifts. -/
theorem AmbientRegularizedRecovery.exists_local_H2
    {D V U W T : Opens E} (hDH : D ≤ H) (hUD : U ≤ D) (hWU : W ≤ U) (hTD : T ≤ D)
    [IsFiniteMeasure ((Vol).restrict (D : Set E))] [IsFiniteMeasure ((Vol).restrict (W : Set E))]
    {p : ℝ} (hp₁ : 1 < p) (hp₂ : p ≤ 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (hpq : ENNReal.ofReal p ≤ 2)
    {u : W1p Vol D (ENNReal.ofReal p)}
    {g₂ : W1p Vol H 2} {A : E → E →L[ℝ] E}
    (rec : AmbientRegularizedRecovery D V H p u hDH hpq g₂ A)
    {g : E → ℝ} (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g)
    (hg₂ : (W1p.value g₂ : E → ℝ) =ᵐ[(Vol).restrict (H : Set E)] g)
    (hshift : ∀ t : ℝ, MapsTo (· + t • e 1) H H)
    (hback : ∀ (t : ℝ) x, x + t • e 1 ∈ H → x ∈ H)
    {M Λ : ℝ} (hM : 0 ≤ M) (hΛ : 0 ≤ Λ)
    (hA : Continuous A) (hMA : ∀ x, ‖A x‖ ≤ M) (hAvar : ∀ x y, ‖A y - A x‖ ≤ Λ * ‖y - x‖)
    {η ξ : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1) (hηU : ∀ x ∈ U, η x = 1)
    {B : ℝ} (hB : 0 ≤ B) (hgB : ∀ x, ‖∇ η x‖ ≤ B)
    (hηT : tsupport η ∩ (H : Set E) ⊆ T)
    (htT : ∀ᶠ t in 𝓝[>] (0 : ℝ), MapsTo (· + t • e 1) T D)
    (hξ : ContDiff ℝ ∞ ξ) (hξc : HasCompactSupport ξ)
    (hξU : tsupport ξ ∩ (H : Set E) ⊆ U) (hξW : EqOn ξ 1 W) :
    ∃ w : ℕ → Wkp Vol W 2 2, ∀ n,
      Wkp.firstOrder 1 (w n) = W1p.restrictL (hWU.trans (hUD.trans hDH))
        ((rec.correction n : W1p Vol H 2) + g₂) := by
  have hLiftDiff (n : ℕ) : ContDiff ℝ 2 (fun x => g x + rec.liftTests n x) :=
    hg.add ((rec.liftTests n).contDiff.of_le (by simp))
  have hLiftCompact (n : ℕ) : HasCompactSupport (fun x => g x + rec.liftTests n x) :=
    hgc.add (rec.liftTests n).hasCompactSupport
  have hLiftValue (n : ℕ) : (W1p.value (rec.liftH n) : E → ℝ) =ᵐ[(Vol).restrict (H : Set E)]
      (fun x => g x + rec.liftTests n x) :=
    (rec.approx_lift_value n).trans (hg₂.mono fun x hx => congrArg (· + rec.liftTests n x) hx)
  have hs₀ : -(1 / 2 : ℝ) ≤ p / 2 - 1 := by linarith
  have hs₁ : p / 2 - 1 ≤ 0 := by linarith
  choose w hw using fun n => exists_Wkp_two_of_regularized_factored_pFlux_smooth_lift
    hUD hDH hWU hTD hshift hback ((rec.correction n : W1p Vol H 2) + g₂) (rec.liftH n)
    (rec.approx_zeroTrace n) (hLiftDiff n) (hLiftCompact n) (hLiftValue n) (rec.epsilon_pos n)
    (rec.viscosity_pos n) hs₀ hs₁ hM hΛ hA hMA hAvar (fun h => rec.weak n h)
    hη hηc hη01 hηU hB hgB hηT htT hξ hξc hξU hξW
  exact ⟨w, hw⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.AmbientRegularizedRecovery.exists_local_H2
