import NormalReflectionIntegralSquare
import WholeSpaceHessianEntriesTest
import TauCeti.Analysis.InnerProductSpace.Trace.Free

open Filter Function Set MeasureTheory TopologicalSpace TauCeti InnerProductSpace
open scoped ENNReal InnerProductSpace

noncomputable section

namespace PLaplaceGenus

private abbrev N := WithLp 2 (ℝ × ℝ)
private abbrev M := N →L[ℝ] N
local notation "Vol" => (volume : Measure N)
local notation "ν" => (Measure.restrict (volume : Measure N) ((⊤ : Opens N) : Set N))
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem lp_two_scalar_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [] with x
  change inner ℝ (u x) (u x) = u x ^ 2
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

set_option maxHeartbeats 2500000 in
/-- Linear scalar readouts diagonalized by normal reflection have exactly
twice the half-space energy after reflecting the zero-trace Hessian. -/
theorem norm_sq_oddHessian_readout {a s : ℝ} (hs : s ^ 2 = 1)
    (L : M →L[ℝ] ℝ)
    (hR : ∀ A : M, L ((normalLinearReflection ℝ : N →L[ℝ] N) ∘L A ∘L
      (normalLinearReflection ℝ : N →L[ℝ] N)) = s * L A)
    {D : Lp M 2 ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set N))}
    {W : Lp M 2 ν}
    (hW : (W : N → M) =ᵐ[Vol] fun x =>
      (normalHalfSpace (E := ℝ) a : Set N).indicator D x -
        (normalLinearReflection ℝ : N →L[ℝ] N) ∘L
          (normalHalfSpace (E := ℝ) a : Set N).indicator D (normalReflection ℝ a x) ∘L
          (normalLinearReflection ℝ : N →L[ℝ] N)) :
    ‖L.compLpL 2 ν W‖ ^ 2 =
      2 * ‖L.compLpL 2 ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set N)) D‖ ^ 2 := by
  let S := (normalHalfSpace (E := ℝ) a : Set N)
  let g := fun x => L (D x)
  have hg : MemLp g 2 ((Vol).restrict S) := L.comp_memLp' (Lp.memLp D)
  have hLind (x : N) : L (S.indicator D x) = S.indicator g x := by
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, map_zero]
  rw [lp_two_scalar_norm_sq, lp_two_scalar_norm_sq]
  let q := fun x => S.indicator g x - s * S.indicator g (normalReflection ℝ a x)
  have hν : (Vol) ≤ ν := by simp only [Opens.coe_top, Measure.restrict_univ, le_rfl]
  have hQ : ((L.compLpL 2 ν W : Lp ℝ 2 ν) : N → ℝ) =ᵐ[Vol] q := by
    filter_upwards [(L.coeFn_compLpL W).filter_mono (ae_mono hν), hW] with x hLx hx
    rw [hLx, hx, map_sub, hR, hLind, hLind]
  have hD := L.coeFn_compLpL D
  have he : (∫ x, (L.compLpL 2 ν W) x ^ 2 ∂ν) = ∫ x, q x ^ 2 ∂Vol :=
    (integral_congr_ae ((hQ.mono fun x hx => congrArg (· ^ 2) hx).filter_mono
      (ae_mono (Measure.restrict_le_self : ν ≤ Vol)))).trans
      (by rw [Opens.coe_top, Measure.restrict_univ])
  rw [he, integral_congr_ae (hD.mono fun x hx => congrArg (· ^ 2) hx)]
  exact integral_sq_normalReflection_readout hs hg.integrable_sq

end PLaplaceGenus

#print axioms PLaplaceGenus.norm_sq_oddHessian_readout
