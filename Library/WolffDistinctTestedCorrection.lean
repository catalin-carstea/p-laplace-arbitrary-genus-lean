import WolffDistinctGraphContraction
import WolffNestedSubdomainLp

noncomputable section

set_option maxHeartbeats 950000

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι T : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem pair_fixed_point {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (out : X →+ Y) (pair : Y →+ ℝ) {x r : X} {value : ℝ}
    (hFix : -x = r) (hPair : pair (out x) = value) :
    pair (out r) + value = 0 := by
  rw [← hFix, map_neg, map_neg, hPair]
  exact neg_add_cancel _

/-- At the fixed point the physical correction solves the tested
equation on the original forcing region. -/
theorem distinctSubdomain_testedOfFixedPoint
    (μ : Measure M) {D U : Opens M} (hDU : D ≤ U) {Ω V : ι → Opens E}
    {J : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ D) →L[ℝ] ChartValue (Ω i)}
    {K : ∀ i, Lp ℝ 2 (developingSubdomainMeasure μ U) →L[ℝ] ChartValue (V i)}
    (R : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph V 4 K)
    (r : ChartSobolevGraph V 4 K) (s : ChartSobolevGraph Ω 4 J)
    (err rem : ChartSobolevGraph Ω 2 J)
    (hFix : -R (err + rem) = r)
    (hRestrict : s.val.1 = developingNestedSubdomainLpRestrictionL μ hDU r.val.1)
    (φ ψ : T → Lp ℝ 2 (developingSubdomainMeasure μ D))
    (hTest : ∀ t, ⟪developingNestedSubdomainLpRestrictionL μ hDU (R (err + rem)).val.1, ψ t⟫_ℝ =
      ⟪(err + rem).val.1, φ t⟫_ℝ) :
    ∀ t, ⟪s.val.1, ψ t⟫_ℝ + ⟪err.val.1, φ t⟫_ℝ + ⟪rem.val.1, φ t⟫_ℝ = 0 := by
  intro t
  let out := developingNestedSubdomainLpRestrictionL μ hDU
  let pair : Lp ℝ 2 (developingSubdomainMeasure μ D) →+ ℝ :=
    { toFun := fun u => ⟪u, ψ t⟫_ℝ
      map_zero' := inner_zero_left _
      map_add' := fun _ _ => inner_add_left _ _ _ }
  let v : ChartSobolevGraph V 4 K := R (err + rem)
  let value (x : ChartSobolevGraph V 4 K) := x.val.1
  have hv : -v = r := hFix
  have hField : -value v = value r := congrArg value hv
  have hOut : -out (value v) = out (value r) :=
    (map_neg out (value v)).symm.trans (congrArg (fun w => out w) hField)
  have hPair : pair (out (value v)) = ⟪err.val.1 + rem.val.1, φ t⟫_ℝ := hTest t
  have hScalar := pair_fixed_point (AddMonoidHom.id _) pair hOut hPair
  have hAt : out (value r) = s.val.1 := hRestrict.symm
  change ⟪out (value r), ψ t⟫_ℝ + ⟪err.val.1 + rem.val.1, φ t⟫_ℝ = 0 at hScalar
  have hFirst := congrArg (fun z : Lp ℝ 2 (developingSubdomainMeasure μ D) => ⟪z, ψ t⟫_ℝ) hAt.symm
  have hSecond : ⟪err.val.1 + rem.val.1, φ t⟫_ℝ = ⟪err.val.1, φ t⟫_ℝ + ⟪rem.val.1, φ t⟫_ℝ :=
    inner_add_left _ _ _
  exact (add_assoc _ _ _).trans ((congrArg₂ (· + ·) hFirst hSecond.symm).trans hScalar)


end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.distinctSubdomain_testedOfFixedPoint
