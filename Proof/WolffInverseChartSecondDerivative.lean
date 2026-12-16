import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

open Function Filter Set ContinuousLinearMap
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chart inverse has second derivative bounded by the forward
second derivative times the cube of the inverse first derivative. -/
theorem norm_iteratedFDeriv_two_inverseChart_le
    {f : E → F} {g : F → E} {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g V)
    (hgf : EqOn (g ∘ f) id U) (hfg : EqOn (f ∘ g) id V)
    (hmap : MapsTo g V U) {x : F} (hx : x ∈ V) :
    ‖iteratedFDeriv ℝ 2 g x‖ ≤ ‖iteratedFDeriv ℝ 2 f (g x)‖ * ‖fderiv ℝ g x‖^3 := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), ← norm_iteratedFDeriv_fderiv (n := 1),
    norm_iteratedFDeriv_one, norm_iteratedFDeriv_one]
  let A := fderiv ℝ f (g x)
  let B := fderiv ℝ g x
  let DA := fderiv ℝ (fderiv ℝ f) (g x)
  let DB := fderiv ℝ (fderiv ℝ g) x
  have hA (z : E) (hz : z ∈ U) : ContDiffAt ℝ 2 f z := hf.contDiffAt (hU.mem_nhds hz)
  have hB (z : F) (hz : z ∈ V) : ContDiffAt ℝ 2 g z := hg.contDiffAt (hV.mem_nhds hz)
  have hDA : HasFDerivAt (fderiv ℝ f) DA (g x) :=
    ((hA _ (hmap hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      |>.hasFDerivAt
  have hDB : HasFDerivAt (fderiv ℝ g) DB x :=
    ((hB _ hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
  have hfab (z : F) (hz : z ∈ V) : (fderiv ℝ f (g z)).comp (fderiv ℝ g z) = 1 := by
    rw [← fderiv_comp z ((hA _ (hmap hz)).differentiableAt (by norm_num))
      ((hB _ hz).differentiableAt (by norm_num)),
      (Filter.eventuallyEq_of_mem (hV.mem_nhds hz) hfg).fderiv_eq, fderiv_id]
    rfl
  have hba : B.comp A = 1 := by
    have hw : f (g x) = x := hfg hx
    have hloc := (Filter.eventuallyEq_of_mem (hU.mem_nhds (hmap hx)) hgf).fderiv_eq
      (𝕜 := ℝ)
    rw [fderiv_comp (g x) (hw.symm ▸ (hB _ hx).differentiableAt (by norm_num))
      ((hA _ (hmap hx)).differentiableAt (by norm_num)), fderiv_id, hw] at hloc
    exact hloc
  have hcomp := (hDA.comp x ((hB _ hx).differentiableAt (by norm_num)).hasFDerivAt).clm_comp hDB
  have heq :
      (fun z => (fderiv ℝ f (g z)).comp (fderiv ℝ g z)) =ᶠ[𝓝 x] (fun _ => (1 : F →L[ℝ] F)) := by
    filter_upwards [hV.mem_nhds hx] with z hz
    exact hfab z hz
  have hz := hcomp.fderiv.symm.trans (heq.fderiv_eq.trans (fderiv_const_apply _))
  change ‖DB‖ ≤ ‖DA‖ * ‖B‖^3
  apply opNorm_le_bound _ (by positivity)
  intro v
  have hv := congrArg (fun L : F →L[ℝ] F →L[ℝ] F => L v) hz
  change A.comp (DB v) + (DA (B v)).comp B = 0 at hv
  have hdec : DB v = -(B.comp ((DA (B v)).comp B)) := by
    have h := eq_neg_of_add_eq_zero_left hv
    calc
      DB v = B.comp (A.comp (DB v)) := by
        ext y
        exact (congrArg (fun L : E →L[ℝ] E => L (DB v y)) hba).symm
      _ = _ := by rw [h, comp_neg]
  calc
    ‖DB v‖ = ‖B.comp ((DA (B v)).comp B)‖ := by rw [hdec, norm_neg]
    _ ≤ ‖B‖ * (‖DA (B v)‖ * ‖B‖) :=
      (B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖B‖ * ((‖DA‖ * (‖B‖ * ‖v‖)) * ‖B‖) := by
      gcongr
      exact (DA.le_opNorm _).trans (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
    _ = _ := by ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.norm_iteratedFDeriv_two_inverseChart_le
