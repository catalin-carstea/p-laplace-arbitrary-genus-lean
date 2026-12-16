-- Backport helper (no a7bad5ae counterpart): on the project's older Mathlib 2ddf59c8, searching for
-- `∀ J : Type w, HasColimitsOfShape (Discrete J) (ModuleCat.{w} k)` exceeds the default
-- `synthInstance` heartbeat limit; this instance supplies it directly.
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits

public section

open CategoryTheory CategoryTheory.Limits

universe w

instance dModuleCatHasColimitsOfShapeDiscrete (k : Type w) [Ring k] :
    ∀ J : Type w, HasColimitsOfShape (Discrete J) (ModuleCat.{w} k) := fun _ => inferInstance
