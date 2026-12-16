-- Backport of `SimplexCategory.δ_apply` and `SimplexCategory.σ_apply` from Mathlib
-- a7bad5ae42e320dcf36ebf887120108d5239c727 `Mathlib/AlgebraicTopology/SimplexCategory/Basic.lean`
-- (the Mathlib pinned by Tau Ceti 66dd4d8); absent from the project's Mathlib 2ddf59c8, which has
-- only `coe_δ` and `coe_σ`.
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

namespace SimplexCategory

lemma δ_apply {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    SimplexCategory.δ i j = Fin.succAbove i j := rfl

lemma σ_apply {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    SimplexCategory.σ i j = Fin.predAbove i j := rfl

end SimplexCategory
