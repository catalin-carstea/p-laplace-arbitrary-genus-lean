import SurfaceInwardNormalizedField

noncomputable section

open Set
open scoped Manifold ContDiff

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS 1 M]

/-- If the derivative of the defining function is one on a vector, then its
normal coefficient is strictly inward in every boundary chart. -/
theorem surface_normal_pos_of_mvfderiv_eq_one {f : M → ℝ}
    (hneg : ∀ x (v : TangentSpace HS x), TauCeti.IsOutwardPointing (n := 1) x v →
      mvfderiv HS f x v < 0)
    {x a : M} (hx : x ∈ (𝓡∂ 2).boundary M) (ha : x ∈ (extChartAt HS a).source)
    {v : TangentSpace HS x} (hv : mvfderiv HS f x v = 1) :
    0 < (tangentCoordChange HS x a x v) 0 := by
  let vv : EuclideanSpace ℝ (Fin 2) := v
  have hself : 0 < vv 0 := by
    by_contra! hnv
    let w : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    let wT : TangentSpace HS x := w
    have hwout : TauCeti.IsOutwardPointing (n := 1) x wT := by
      apply (TauCeti.isOutwardPointing_iff_tangentCoordChange hx
        (mem_extChartAt_source x) wT).2
      rw [tangentCoordChange_self (mem_extChartAt_source x)]
      change (- EuclideanSpace.single (𝕜 := ℝ) 0 (1 : ℝ)) 0 < 0
      simp
    have hwneg := hneg x wT hwout
    let c : ℝ := 1 - mvfderiv HS f x wT
    have hc : 0 ≤ c := by dsimp [c]; linarith
    have hwv : TauCeti.IsOutwardPointing (n := 1) x (wT + c • v) := by
      apply (TauCeti.isOutwardPointing_iff_tangentCoordChange hx
        (mem_extChartAt_source x) (wT + c • v)).2
      change (tangentCoordChange HS x x x (w + c • vv)) 0 < 0
      rw [tangentCoordChange_self (mem_extChartAt_source x)]
      simp [w, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      linarith [mul_nonpos_of_nonneg_of_nonpos hc hnv]
    have hcneg := hneg x (wT + c • v) hwv
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one] at hcneg
    dsimp only [c] at hcneg
    linarith
  obtain ⟨b, hb, hfactor⟩ :=
    TauCeti.tangentCoordChange_normal_pos hx (mem_extChartAt_source x) ha
  change 0 < (tangentCoordChange HS x a x vv) 0
  exact (hfactor vv).symm ▸ mul_pos hb hself

end PLaplaceGenus

#print axioms PLaplaceGenus.surface_normal_pos_of_mvfderiv_eq_one
