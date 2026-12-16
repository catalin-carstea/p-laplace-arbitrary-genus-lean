import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

open Filter Function Set ContinuousLinearMap
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxSynthPendingDepth 6 in
/-- Differentiating the inverse identity twice controls the second jet of
an inverse family in terms of the forward jets and the inverse first jet. -/
theorem norm_iteratedFDeriv_two_inverseOperator_le
    {A B : Z → E →L[ℝ] E} {S : Set Z} (hS : IsOpen S) {x : Z} (hx : x ∈ S)
    (hA : ContDiffOn ℝ 2 A S) (hB : ContDiffOn ℝ 2 B S)
    (hAB : ∀ z ∈ S, A z * B z = 1) (hBA : B x * A x = 1) :
    ‖iteratedFDeriv ℝ 2 B x‖ ≤
      ‖B x‖ * (2 * ‖fderiv ℝ A x‖ * ‖fderiv ℝ B x‖ +
        ‖iteratedFDeriv ℝ 2 A x‖ * ‖B x‖) := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), ← norm_iteratedFDeriv_fderiv (n := 1),
    norm_iteratedFDeriv_one, norm_iteratedFDeriv_one]
  let dA := fderiv ℝ A
  let dB := fderiv ℝ B
  let eA : Z →L[ℝ] (Z →L[ℝ] (E →L[ℝ] E)) := fderiv ℝ dA x
  let eB : Z →L[ℝ] (Z →L[ℝ] (E →L[ℝ] E)) := fderiv ℝ dB x
  have hAd (z : Z) (hz : z ∈ S) : HasFDerivAt A (dA z) z :=
    ((hA.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hBd (z : Z) (hz : z ∈ S) : HasFDerivAt B (dB z) z :=
    ((hB.contDiffAt (hS.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
  have hA₁ : ContDiffAt ℝ 1 dA x :=
    (hA.contDiffAt (hS.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
  have hB₁ : ContDiffAt ℝ 1 dB x :=
    (hB.contDiffAt (hS.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
  have hAdd : HasFDerivAt dA eA x := (hA₁.differentiableAt one_ne_zero).hasFDerivAt
  have hBdd : HasFDerivAt dB eB x := (hB₁.differentiableAt one_ne_zero).hasFDerivAt
  have hfirst (v : Z) (z : Z) (hz : z ∈ S) :
      A z * dB z v + dA z v * B z = 0 := by
    have hv := (hAd z hz).mul' (hBd z hz)
    have he : (A * B) =ᶠ[𝓝 z] fun _ => (1 : E →L[ℝ] E) := by
      filter_upwards [hS.mem_nhds hz] with w hw
      exact hAB w hw
    have hh := hv.fderiv.symm.trans (he.fderiv_eq.trans (fderiv_const_apply _))
    exact congrArg (fun L : Z →L[ℝ] E →L[ℝ] E => L v) hh
  have hsecond (v w : Z) :
      A x * eB w v + dA x w * dB x v + (dA x v * dB x w + eA w v * B x) = 0 := by
    let ev : (Z →L[ℝ] E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
      ContinuousLinearMap.apply ℝ (E →L[ℝ] E) v
    have hEv (z : Z →L[ℝ] (E →L[ℝ] E)) : HasFDerivAt (⇑ev) ev z := ev.hasFDerivAt
    have heB : HasFDerivAt (fun z => dB z v) (ev.comp eB) x :=
      (hEv (dB x)).comp x hBdd
    have heA : HasFDerivAt (fun z => dA z v) (ev.comp eA) x :=
      (hEv (dA x)).comp x hAdd
    have ha := (hAd x hx).mul' heB
    have hb := heA.mul' (hBd x hx)
    have hh := ha.add hb
    have he : (fun z => A z * dB z v + dA z v * B z) =ᶠ[𝓝 x] fun _ => (0 : E →L[ℝ] E) := by
      filter_upwards [hS.mem_nhds hx] with z hz
      exact hfirst v z hz
    have hzero := hh.fderiv.symm.trans (he.fderiv_eq.trans (fderiv_const_apply _))
    exact congrArg (fun L : Z →L[ℝ] E →L[ℝ] E => L w) hzero
  change ‖eB‖ ≤ ‖B x‖ * (2 * ‖dA x‖ * ‖dB x‖ + ‖eA‖ * ‖B x‖)
  apply opNorm_le_bound _ (by positivity)
  intro w
  apply opNorm_le_bound _ (by positivity)
  intro v
  have hz : eB w v = -(B x * (dA x w * dB x v + (dA x v * dB x w + eA w v * B x))) := by
    have he : A x * eB w v = -(dA x w * dB x v + (dA x v * dB x w + eA w v * B x)) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hsecond v w)
    calc
      eB w v = B x * (A x * eB w v) := by rw [← mul_assoc, hBA, one_mul]
      _ = _ := by rw [he,mul_neg]
  rw [hz,norm_neg]
  calc
    _ ≤ ‖B x‖ * (‖dA x w‖ * ‖dB x v‖ + (‖dA x v‖ * ‖dB x w‖ + ‖eA w v‖ * ‖B x‖)) := by
      refine (norm_mul_le ..).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (norm_add_le ..).trans (add_le_add (norm_mul_le ..)
        ((norm_add_le ..).trans (add_le_add (norm_mul_le ..) (norm_mul_le ..))))
    _ ≤ ‖B x‖ * ((‖dA x‖*‖w‖) * (‖dB x‖*‖v‖) +
          ((‖dA x‖*‖v‖) * (‖dB x‖*‖w‖) + ((‖eA‖*‖w‖)*‖v‖) * ‖B x‖)) := by
      gcongr
      · exact (dA x).le_opNorm _
      · exact (dB x).le_opNorm _
      · exact (dA x).le_opNorm _
      · exact (dB x).le_opNorm _
      · exact ((eA w).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (eA.le_opNorm w) (norm_nonneg v))
    _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.norm_iteratedFDeriv_two_inverseOperator_le
