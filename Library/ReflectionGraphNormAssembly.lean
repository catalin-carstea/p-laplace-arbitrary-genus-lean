import CoordinateLpNorm
import CanonicalH2Norm
open MeasureTheory TauCeti TopologicalSpace
open scoped ENNReal
namespace PLaplaceGenus

/-- Seven scalar coordinate estimates give a uniform bound in the actual
canonical W²,² graph norm. -/
theorem canonical_graph_norm_le_of_coordinate_bounds
    (u : Wkp (volume : Measure P) (normalHalfSpace (E := ℝ) 0) 2 2)
    (U : Wkp (volume : Measure P) ⊤ 2 2) (C : ℝ) (_hC : 0 ≤ C)
    (hv : ‖Wkp.value 2 U‖ ≤ C * ‖u‖)
    (hg0 : ‖(scalar0.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P)))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 U))‖ ≤ C * ‖u‖)
    (hg1 : ‖(scalar1.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P)))
      (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 U))‖ ≤ C * ‖u‖)
    (h00 : ‖(scalar0.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P)))
      ((column0.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P))) (Wkp.iteratedGradient 1 U))‖ ≤ C * ‖u‖)
    (h01 : ‖(scalar0.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P)))
      ((column1.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P))) (Wkp.iteratedGradient 1 U))‖ ≤ C * ‖u‖)
    (h10 : ‖(scalar1.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P)))
      ((column0.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P))) (Wkp.iteratedGradient 1 U))‖ ≤ C * ‖u‖)
    (h11 : ‖(scalar1.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P)))
      ((column1.compLpL 2 ((volume : Measure P).restrict (⊤ : Opens P))) (Wkp.iteratedGradient 1 U))‖ ≤ C * ‖u‖) :
    ‖U‖ ≤ (7 * C) * ‖u‖ := by
  have hgraph := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 U
  have hfirst := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 0 (Wkp.lowerOrder 1 U)
  have hvalue : Wkp.lowerOrder 0 (Wkp.lowerOrder 1 U) = Wkp.value 2 U := by
    rw [Wkp.value_succ, Wkp.value_succ, Wkp.value_zero]
  rw [hvalue] at hfirst
  have hgrad := lp_vector_norm_le_coordinates (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 U))
  have hhess := lp_operator_norm_le_coordinates (Wkp.iteratedGradient 1 U)
  linarith

#print axioms canonical_graph_norm_le_of_coordinate_bounds
end PLaplaceGenus
