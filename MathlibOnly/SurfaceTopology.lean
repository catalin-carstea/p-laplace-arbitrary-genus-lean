module

public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Module Set Topology Topology.RelCWComplex

namespace PLaplaceGenus.MathlibOnly
universe u

/-- A space has finite CW type if it is homotopy equivalent to a finite classical CW complex. -/
class FiniteCWType (X : Type u) [TopologicalSpace X] : Prop where
  exists_model : ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y)
    (_ : CWComplex C) (_ : RelCWComplex.Finite C), Nonempty (ContinuousMap.HomotopyEquiv X C)

theorem hasCellCount (X : Type u) [TopologicalSpace X] [FiniteCWType X] :
    ∃ χ : ℤ, ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : T2Space Y) (C : Set Y)
      (_ : CWComplex C) (_ : RelCWComplex.Finite C),
      Nonempty (ContinuousMap.HomotopyEquiv X C) ∧
        (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (cell C n)) = χ := by
  obtain ⟨Y, ht, hT2, C, hC, hF, he⟩ := FiniteCWType.exists_model (X := X)
  exact ⟨(∑ᶠ n : ℕ, (-1 : ℤ) ^ n * Nat.card (cell C n)), Y, ht, hT2, C, hC, hF, he, rfl⟩

/-- The alternating cell count of a finite CW model of the space. -/
def eulerCharacteristic (X : Type u) [TopologicalSpace X] [FiniteCWType X] : ℤ :=
  (hasCellCount X).choose

/-- Genus for a capped surface, read as half the rank of its first rational homology. -/
def cappedGenus (X : Type) [TopologicalSpace X] : ℕ :=
  finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj (ModuleCat.of ℚ ℚ)).obj
    (TopCat.of X)) / 2

abbrev ComplexDisk := Metric.closedBall (0 : ℂ) 1

/-- Include the unit circle into the closed complex unit disk. -/
def circleInDisk (z : Circle) : ComplexDisk :=
  ⟨z.val, by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (Circle.norm_coe z).le⟩

/-- Identifications attaching one disk by each of the specified parametrized boundary circles. -/
inductive CapGlue {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]
    (incl : C(B, M)) (e : ConnectedComponents B → C(Circle, B)) :
    M ⊕ (ConnectedComponents B × ComplexDisk) →
    M ⊕ (ConnectedComponents B × ComplexDisk) → Prop where
  | glue (i : ConnectedComponents B) (z : Circle) :
      CapGlue incl e (Sum.inl (incl (e i z))) (Sum.inr (i, circleInDisk z))

/-- The surface obtained by attaching the closed disks along their unit circles. -/
def CappedSurface {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]
    (incl : C(B, M)) (e : ConnectedComponents B → C(Circle, B)) :=
  Quot (CapGlue incl e)

instance {M B : Type*} [TopologicalSpace M] [TopologicalSpace B]
    (incl : C(B, M)) (e : ConnectedComponents B → C(Circle, B)) :
    TopologicalSpace (CappedSurface incl e) :=
  inferInstanceAs (TopologicalSpace (Quot (CapGlue incl e)))

end PLaplaceGenus.MathlibOnly
