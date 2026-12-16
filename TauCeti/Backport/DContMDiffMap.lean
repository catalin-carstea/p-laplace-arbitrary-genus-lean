-- Backport of `ContMDiffMap.toContinuousMap` and `ContMDiffMap.coe_toContinuousMap` from Mathlib
-- a7bad5ae42e320dcf36ebf887120108d5239c727 `Mathlib/Geometry/Manifold/ContMDiffMap.lean`
-- (the Mathlib pinned by Tau Ceti 66dd4d8); absent from the project's Mathlib 2ddf59c8.
module

public import Mathlib.Geometry.Manifold.ContMDiffMap

@[expose] public section

open scoped Manifold ContDiff

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] {n : WithTop ℕ∞}

/-- Reinterpret a continuously differentiable map `C^n⟮I, M; I', M'⟯`
as a continuous map `C(M, M')`. -/
def toContinuousMap (f : C^n⟮I, M; I', M'⟯) : C(M, M') where
  toFun := f
  continuous_toFun := f.contMDiff.continuous

@[simp]
lemma coe_toContinuousMap (f : C^n⟮I, M; I', M'⟯) : ⇑f.toContinuousMap = f := rfl

end ContMDiffMap
