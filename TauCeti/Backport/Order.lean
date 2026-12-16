-- Backport of basic set/finset lemmas that exist in Mathlib a7bad5ae42e320dcf36ebf887120108d5239c727
-- (the Mathlib pinned by Tau Ceti 66dd4d8) but not in the project's Mathlib 2ddf59c8.
-- Statements are copied from the cited Mathlib files; proofs are re-derived for Mathlib 2ddf59c8.
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Finset.Empty

public section

/-- From `Mathlib/Data/Set/Basic.lean` (Mathlib a7bad5ae). -/
lemma Set.ne_empty_iff_nonempty {α : Type*} {s : Set α} : s ≠ ∅ ↔ s.Nonempty :=
  Set.nonempty_iff_ne_empty.symm

/-- From `Mathlib/Data/Finset/Empty.lean` (Mathlib a7bad5ae). -/
lemma Finset.ne_empty_iff_nonempty {α : Type*} {s : Finset α} : s ≠ ∅ ↔ s.Nonempty :=
  Finset.nonempty_iff_ne_empty.symm
