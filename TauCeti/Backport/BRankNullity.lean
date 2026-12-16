-- Backport of `LinearMap.lift_rank_comap` and `LinearMap.rank_comap`, which exist in
-- `Mathlib/LinearAlgebra/Dimension/RankNullity.lean` of Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- (the Mathlib pinned by Tau Ceti 66dd4d8) but not in the project's Mathlib 2ddf59c8.
-- Statements are copied from the cited file; proofs are re-derived for Mathlib 2ddf59c8.
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity

@[expose] public section

universe u v

open Function Set Cardinal Module Submodule LinearMap

variable {R : Type*} {M M₁ : Type u} {M' : Type v} [Ring R]
variable [AddCommGroup M] [AddCommGroup M₁] [AddCommGroup M']
variable [Module R M] [Module R M₁] [Module R M']

/-- From `Mathlib/LinearAlgebra/Dimension/RankNullity.lean` (Mathlib a7bad5ae). -/
theorem LinearMap.lift_rank_comap [hu : HasRankNullity.{u} R] [HasRankNullity.{v} R]
    (f : M →ₗ[R] M') (p : Submodule R M') :
    lift.{v} (Module.rank R (comap f p)) =
      lift.{u} (Module.rank R (f.range ⊓ p :)) + lift.{v} (Module.rank R f.ker) := by
  let f' : comap f p →ₗ[R] p := f.restrict (fun x hx ↦ hx)
  have h := @LinearMap.lift_rank_range_add_rank_ker R (comap f p) p _ _ _ _ _ hu f'
  have hr : map p.subtype f'.range = f.range ⊓ p := by
    ext y
    rw [mem_map, mem_inf, LinearMap.mem_range]
    constructor
    · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
      exact ⟨⟨w.1, rfl⟩, (f' w).2⟩
    · rintro ⟨⟨x, rfl⟩, hy⟩
      exact ⟨f' ⟨x, hy⟩, ⟨_, rfl⟩, rfl⟩
  have hk : map (comap f p).subtype f'.ker = f.ker := by
    ext x
    rw [mem_map, LinearMap.mem_ker]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have := congrArg Subtype.val ((LinearMap.mem_ker).1 hw)
      exact this
    · intro hx
      refine ⟨⟨x, show f x ∈ p by rw [hx]; exact p.zero_mem⟩, ?_, rfl⟩
      exact Subtype.ext hx
  rw [(Submodule.equivMapOfInjective p.subtype p.injective_subtype f'.range).rank_eq,
    hr] at h
  rw [(Submodule.equivMapOfInjective (comap f p).subtype (comap f p).injective_subtype
    f'.ker).rank_eq, hk] at h
  exact h.symm

/-- From `Mathlib/LinearAlgebra/Dimension/RankNullity.lean` (Mathlib a7bad5ae). -/
theorem LinearMap.rank_comap [HasRankNullity.{u} R] (f : M →ₗ[R] M₁) (p : Submodule R M₁) :
    Module.rank R (comap f p) = Module.rank R (f.range ⊓ p :) + Module.rank R f.ker := by
  simpa using lift_rank_comap f p
