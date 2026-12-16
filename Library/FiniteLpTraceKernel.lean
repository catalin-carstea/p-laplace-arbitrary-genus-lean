import FiniteLpEmbedding
import ReflexiveSubmodule
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

open MeasureTheory NormedSpace
open scoped ENNReal NNReal

namespace PLaplaceGenus

theorem reflexive_traceKer_of_finiteLp_bound
    {ι Z E V Y : Type*} [Fintype ι] [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [UniformConvexSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (μ : ι → Measure Z) (T : V →L[ℝ] Y) (D : V →L[ℝ] ∀ i, Lp E p (μ i))
    {C : ℝ≥0} (hD : ∀ v, T v = 0 → ‖v‖ ≤ (C : ℝ) * ‖D v‖) :
    Function.Surjective (inclusionInDoubleDual ℝ T.ker) := by
  let : MeasurableSpace ι := ⊤
  let : MeasurableSingletonClass ι := ⟨fun _ => trivial⟩
  let : CompleteSpace T.ker := T.isClosed_ker.completeSpace_coe
  have hpR : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  let assemble : (∀ i, Lp E p (μ i)) →L[ℝ] Lp E p (FiniteLpEmbedding.chartSum μ) :=
    FiniteLpEmbedding.assemble μ hpR
  let N := T.ker
  let A := assemble.comp (D.comp N.subtypeL)
  have hA (v : N) : ‖v‖ ≤ (C : ℝ) * ‖A v‖ :=
    (hD v.val v.property).trans (mul_le_mul_of_nonneg_left
      (FiniteLpEmbedding.norm_le_assemble_norm hpR (D v.val)) C.coe_nonneg)
  exact surjective_inclusionInDoubleDual_of_norm_bound A hA
    (Lp.surjective_inclusionInDoubleDual hp hpTop)

end PLaplaceGenus

#print axioms PLaplaceGenus.reflexive_traceKer_of_finiteLp_bound
