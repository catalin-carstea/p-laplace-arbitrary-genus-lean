import BoundaryNaturalTraceGraphSlope
import NaturalGradientPower
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.InnerProductSpace.ProdL2

open Set Function
open scoped NNReal

noncomputable section

namespace PLaplaceGenus

theorem naturalTraceNormal_surjective {s : ℝ} (hs : 0 ≤ s) (b : ℝ) :
    Surjective (naturalTraceNormal s b) := by
  intro z
  let R := |z| + 1
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg z]
  have hQ : 1 ≤ R ^ 2 + b ^ 2 := by nlinarith [sq_nonneg b]
  have hpow : 1 ≤ (R ^ 2 + b ^ 2) ^ (s / 2) := by
    rw [← Real.one_rpow (s / 2)]
    exact Real.rpow_le_rpow zero_le_one hQ (by positivity)
  have hL : naturalTraceNormal s b (-R) ≤ z := by
    simp only [naturalTraceNormal, neg_sq, neg_mul]
    nlinarith [neg_abs_le z, mul_le_mul_of_nonneg_left hpow (show 0 ≤ R by linarith)]
  have hU : z ≤ naturalTraceNormal s b R := by
    simp only [naturalTraceNormal]
    nlinarith [le_abs_self z, mul_le_mul_of_nonneg_left hpow (show 0 ≤ R by linarith)]
  have hC : Continuous (naturalTraceNormal s b) := by
    apply continuous_id.mul
    exact ((continuous_id.pow 2).add continuous_const).rpow_const (fun _ => Or.inr (by positivity))
  obtain ⟨a, _, ha⟩ := intermediate_value_Icc (show -R ≤ R by linarith) hC.continuousOn ⟨hL, hU⟩
  exact ⟨a, ha⟩

/-- The tangential natural gradient as a graph over the normal natural gradient
when the ordinary tangential component is prescribed. -/
def naturalTraceGraph {s : ℝ} (hs : 0 ≤ s) (b z : ℝ) : ℝ :=
  naturalTraceTangent s b (Function.surjInv (naturalTraceNormal_surjective hs b) z)

theorem naturalTraceGraph_read {s : ℝ} (hs : 0 ≤ s) (a b : ℝ) :
    naturalTraceGraph hs b (naturalTraceNormal s b a) = naturalTraceTangent s b a := by
  let z := naturalTraceNormal s b a
  let a' := Function.surjInv (naturalTraceNormal_surjective hs b) z
  have ha : naturalTraceNormal s b a' = z :=
    Function.rightInverse_surjInv (naturalTraceNormal_surjective hs b) z
  have h := naturalTraceTangent_lipschitz_in_normal hs b a a'
  change |naturalTraceGraph hs b z - naturalTraceTangent s b a| ≤ _ at h
  rw [ha, show naturalTraceNormal s b a = z from rfl, sub_self, abs_zero, mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

theorem lipschitz_naturalTraceGraph {s : ℝ} (hs : 0 ≤ s) (b : ℝ) :
    LipschitzWith ⟨s / 2, by positivity⟩ (naturalTraceGraph hs b) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  let a := Function.surjInv (naturalTraceNormal_surjective hs b) x
  let c := Function.surjInv (naturalTraceNormal_surjective hs b) y
  have ha : naturalTraceNormal s b a = x :=
    Function.rightInverse_surjInv (naturalTraceNormal_surjective hs b) x
  have hc : naturalTraceNormal s b c = y :=
    Function.rightInverse_surjInv (naturalTraceNormal_surjective hs b) y
  have h := naturalTraceTangent_lipschitz_in_normal hs b c a
  rw [ha, hc] at h
  rw [Real.dist_eq, Real.dist_eq]
  change |naturalTraceTangent s b a - naturalTraceTangent s b c| ≤ (s / 2) * |x - y|
  exact h

end PLaplaceGenus

#print axioms PLaplaceGenus.naturalTraceGraph_read
#print axioms PLaplaceGenus.lipschitz_naturalTraceGraph
