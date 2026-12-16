import Proof.GreenTraceSupplement.TauCeti.Analysis.Sobolev.Trace.OddReflection
import Mathlib.MeasureTheory.Function.L2Space

open Function Set MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal

noncomputable section

namespace PLaplaceGenus

private abbrev N := WithLp 2 (ℝ × ℝ)
local notation "Vol" => (volume : Measure N)

set_option maxHeartbeats 700000 in
/-- Each signed odd reflection of a scalar readout has exactly twice the
original square integral. The two indicator terms have disjoint supports. -/
theorem integral_sq_normalReflection_readout {a c : ℝ} (hc : c ^ 2 = 1)
    {f : N → ℝ}
    (hf : Integrable (fun x => f x ^ 2) ((Vol).restrict (normalHalfSpace (E := ℝ) a : Set N))) :
    let S := (normalHalfSpace (E := ℝ) a : Set N)
    let g := S.indicator f
    (∫ x, (g x - c * g (normalReflection ℝ a x)) ^ 2 ∂Vol) =
      2 * ∫ x in S, f x ^ 2 ∂Vol := by
  intro S g
  have hS : MeasurableSet S := (normalHalfSpace (E := ℝ) a).isOpen.measurableSet
  have hρ := measurePreserving_normalReflection (E := ℝ) a
  have hInd : (fun x => g x ^ 2) = S.indicator (fun x => f x ^ 2) := by
    funext x
    by_cases hx : x ∈ S <;> simp [g, hx]
  have hg : Integrable (fun x => g x ^ 2) Vol := by
    rw [hInd, integrable_indicator_iff hS]
    exact hf
  have hprod (x : N) : g x * g (normalReflection ℝ a x) = 0 := by
    by_cases hx : x ∈ S
    · have hx' : normalReflection ℝ a x ∉ S := by
        change ¬ normalReflection ℝ a x ∈ normalHalfSpace (E := ℝ) a
        rw [normalReflection_mem_normalHalfSpace_iff]
        change a < (WithLp.ofLp x).1 at hx
        exact not_lt_of_ge hx.le
      rw [show g (normalReflection ℝ a x) = 0 from indicator_of_notMem hx' f, mul_zero]
    · rw [show g x = 0 from indicator_of_notMem hx f, zero_mul]
  have hsplit (x : N) :
  
      (g x - c * g (normalReflection ℝ a x)) ^ 2 =
        g x ^ 2 + g (normalReflection ℝ a x) ^ 2 := by
    calc
      _ = g x ^ 2 + c ^ 2 * g (normalReflection ℝ a x) ^ 2 -
          (2 * c) * (g x * g (normalReflection ℝ a x)) := by ring
      _ = _ := by rw [hc, hprod x, mul_zero, sub_zero, one_mul]
  let q (x : N) : ℝ := g x ^ 2
  let ρ : N ≃ᵃⁱ[ℝ] N := normalReflection ℝ a
  have hqρ : Integrable (q ∘ ρ) Vol :=
    (hρ.integrable_comp_emb (g := q) ρ.toHomeomorph.measurableEmbedding).2 hg
  have hChange : (∫ x, (q ∘ ρ) x ∂Vol) = ∫ x, q x ∂Vol :=
    integral_comp_normalReflection (E := ℝ) a q
  have hIndInt : (∫ x, q x ∂Vol) = ∫ x in S, f x ^ 2 ∂Vol := by
    change (∫ x, g x ^ 2 ∂Vol) = _
    rw [hInd, integral_indicator hS]
  calc
    _ = ∫ x, (q + q ∘ ρ) x ∂Vol := integral_congr_ae (Filter.Eventually.of_forall hsplit)
    _ = (∫ x, q x ∂Vol) + ∫ x, (q ∘ ρ) x ∂Vol := integral_add hg hqρ
    _ = _ := by rw [hChange, hIndInt, two_mul]

end PLaplaceGenus

#print axioms PLaplaceGenus.integral_sq_normalReflection_readout
