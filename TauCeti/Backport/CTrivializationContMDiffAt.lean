-- Backport of `Bundle.Trivialization.contMDiffAt` and `Bundle.Trivialization.contMDiffAt_symm` from
-- `Mathlib/Geometry/Manifold/VectorBundle/Basic.lean` of Mathlib
-- a7bad5ae42e320dcf36ebf887120108d5239c727, missing from the project's Mathlib 2ddf59c8.
-- Statements and proofs copied (they use `contMDiffOn` and `contMDiffOn_symm`, which exist).
module

public import Mathlib.Geometry.Manifold.VectorBundle.Basic

@[expose] public section

open Bundle Filter Set OpenPartialHomeomorph
open scoped Manifold Topology ContDiff

variable {n : ℕ∞ω} {𝕜 B F : Type*} {E : B → Type*}
  [NontriviallyNormedField 𝕜] {EB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [ContMDiffVectorBundle n F E IB]

namespace Bundle.Trivialization

/-- From Mathlib a7bad5ae `VectorBundle/Basic.lean`. -/
theorem contMDiffAt (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    {x} (hx : x ∈ e.source) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n e x :=
  e.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)

/-- From Mathlib a7bad5ae `VectorBundle/Basic.lean`. -/
theorem contMDiffAt_symm (e : Trivialization F (π F E)) [MemTrivializationAtlas e]
    {x} (hx : x ∈ e.target) :
    ContMDiffAt (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F)) n e.toOpenPartialHomeomorph.symm x :=
  e.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hx)

end Bundle.Trivialization
