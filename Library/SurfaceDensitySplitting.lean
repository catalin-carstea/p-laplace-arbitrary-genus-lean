import SurfaceInverseUniquenessInterface
import DensityConformal

/-!
# Step B3 of Theorem A.1: smooth conformal splitting of a density

A smooth conductivity density splits in each chart as `C = σ • N` with
`σ = √det C` smooth and positive, and `N = normalizedDensity C` smooth, positive
definite and of determinant one. The weight is chart-independent
(`linearDensity_det_change_coordinates`), and `N` transforms as a density
(`normalizedDensity_change_coordinates`).
-/

open Set Matrix
open scoped Manifold ContDiff

namespace PLaplaceGenus

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
theorem SurfaceConductivityDensity.IsSmooth.det_contDiffOn {C : SurfaceConductivityDensity c}
    (hC : C.IsSmooth c) (i : ι) :
    ContDiffOn ℝ ∞ (fun x => (C.coeff i x).det) (c i).coordinateClosure := by
  simp only [Matrix.det_fin_two]
  exact ((hC i 0 0).mul (hC i 1 1)).sub ((hC i 0 1).mul (hC i 1 0))

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The conformal weight `√det C` is smooth up to the closed chart cores. -/
theorem SurfaceConductivityDensity.IsSmooth.sqrtDet_contDiffOn {C : SurfaceConductivityDensity c}
    (hC : C.IsSmooth c) (i : ι) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (C.coeff i x).det) (c i).coordinateClosure :=
  (hC.det_contDiffOn i).sqrt fun x hx => (C.posDef i x hx).det_pos.ne'

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The determinant-one part is smooth up to the closed chart cores. -/
theorem SurfaceConductivityDensity.IsSmooth.normalized_contDiffOn
    {C : SurfaceConductivityDensity c} (hC : C.IsSmooth c) (i : ι) (k l : Fin 2) :
    ContDiffOn ℝ ∞ (fun x => normalizedDensity (C.coeff i x) k l) (c i).coordinateClosure := by
  simp only [normalizedDensity, Matrix.smul_apply, smul_eq_mul]
  exact ((hC.sqrtDet_contDiffOn i).inv fun x hx =>
    (Real.sqrt_pos.2 (C.posDef i x hx).det_pos).ne').mul (hC i k l)

omit [T2Space M] [Fintype ι] [IsManifold (𝓡∂ 2) ∞ M] in
/-- The splitting `C = σ • N` with `σ > 0`, `N` positive definite and `det N = 1`. -/
theorem SurfaceConductivityDensity.splitting (C : SurfaceConductivityDensity c) (i : ι)
    {x} (hx : x ∈ (c i).coordinateClosure) :
    0 < Real.sqrt (C.coeff i x).det ∧
      C.coeff i x = Real.sqrt (C.coeff i x).det • normalizedDensity (C.coeff i x) ∧
      (normalizedDensity (C.coeff i x)).PosDef ∧ (normalizedDensity (C.coeff i x)).det = 1 := by
  have hpos := Real.sqrt_pos.2 (C.posDef i x hx).det_pos
  refine ⟨hpos, ?_, ?_, normalizedDensity_det (C.posDef i x hx)⟩
  · rw [normalizedDensity, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  · exact (C.posDef i x hx).smul (inv_pos.2 hpos)

end PLaplaceGenus

#print axioms PLaplaceGenus.SurfaceConductivityDensity.IsSmooth.sqrtDet_contDiffOn
#print axioms PLaplaceGenus.SurfaceConductivityDensity.IsSmooth.normalized_contDiffOn
#print axioms PLaplaceGenus.SurfaceConductivityDensity.splitting
