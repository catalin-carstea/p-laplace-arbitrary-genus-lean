import CoreMorseCW
import ChartDiskFundamentalGroupoid
import TauCeti.Topology.CWComplex.Classical.Skeleton.Compression
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.CWComplex.Classical.Graph

noncomputable section

open Set Function Topology Topology.RelCWComplex CategoryTheory
open scoped Topology ContinuousMap

namespace PLaplaceGenus.PeriodTopology

universe u

section Compression

variable {X : Type u} [TopologicalSpace X] [T2Space X]
  {C : Set X} [CWComplex C]

/-- The map on fundamental groups from the one-skeleton to the full CW
complex is surjective at each basepoint of the one-skeleton. -/
theorem oneSkeleton_fundamentalGroup_surjective
    {A : Set X} (hA : (skeletonLT C 2 : Set X) = A) (hAC : A ⊆ C) (x : A) :
    Surjective (FundamentalGroup.map (⟨inclusion hAC, continuous_inclusion hAC⟩ : C(A, C)) x) := by
  intro p
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective p.toPath
  obtain ⟨γ', hγ'⟩ := TauCeti.exists_path_homotopic_skeletonLT (n := 1)
    (by decide) hA hAC γ
  refine ⟨FundamentalGroup.fromPath ⟦γ'⟧, ?_⟩
  change FundamentalGroup.fromPath ⟦γ'.map (continuous_inclusion hAC)⟧ = p
  exact congrArg FundamentalGroup.fromPath ((Quotient.sound hγ').trans hγ)

end Compression

section HomotopyEquiv

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem homotopyEquiv_fundamentalGroup_surjective (e : X ≃ₕ Y) (x : X) :
    Surjective (FundamentalGroup.map e.toFun x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  change Surjective (E.functor.mapEnd (FundamentalGroupoid.mk x))
  intro p
  obtain ⟨q, hq⟩ := E.functor.map_surjective p.asHom
  exact ⟨End.of q, congrArg End.of hq⟩

variable {Z : Type*} [TopologicalSpace Z]

private theorem fundamentalGroup_map_comp (g : C(Y, Z)) (f : C(X, Y)) (x : X) :
    FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
  ext ⟨p⟩ : 1
  induction p using Path.Homotopic.Quotient.ind
  rfl

end HomotopyEquiv

namespace BoundedFiniteCWModel

variable {Y : Type u} [TopologicalSpace Y] {n : ℕ} (m : BoundedFiniteCWModel Y n)

local instance : TopologicalSpace m.carrier := m.topology
local instance : T2Space m.carrier := m.hausdorff
local instance : CWComplex (univ : Set m.carrier) := m.cw

abbrev oneSkeleton : Set m.carrier := skeletonLT (univ : Set m.carrier) 2

/-- Read the one-skeleton in the target by the chosen CW equivalence. -/
def oneSkeletonRead : C(m.oneSkeleton, Y) :=
  m.equivalence.toFun.comp (ContinuousMap.subtypeVal m.oneSkeleton)

theorem oneSkeletonRead_fundamentalGroup_surjective (x : m.oneSkeleton) :
    Surjective (FundamentalGroup.map m.oneSkeletonRead x) := by
  let W := (univ : Set m.carrier)
  let A := m.oneSkeleton
  have hi : A ⊆ W := subset_univ _
  let i : C(A, W) := ⟨inclusion hi, continuous_inclusion hi⟩
  let e : W ≃ₕ Y := (Homeomorph.Set.univ m.carrier).toHomotopyEquiv.trans m.equivalence
  have h₁ : Surjective (FundamentalGroup.map i x) :=
    oneSkeleton_fundamentalGroup_surjective rfl hi x
  have h₂ := homotopyEquiv_fundamentalGroup_surjective e (i x)
  have hcomp : e.toFun.comp i = m.oneSkeletonRead := by ext; rfl
  rw [← hcomp]
  rw [fundamentalGroup_map_comp]
  exact h₂.comp h₁

/-- The graph underlying the model's one-skeleton has finitely many vertices
and edges, given by its zero-cells and one-cells. -/
theorem finite_oneSkeletonGraph :
    (Topology.CWComplex.OneSkeletonGraph (univ : Set m.carrier)).vertexSet.Finite ∧
    (Topology.CWComplex.OneSkeletonGraph (univ : Set m.carrier)).edgeSet.Finite := by
  have hv := m.finite.finite_cell 0
  have he := m.finite.finite_cell 1
  exact ⟨Set.toFinite _, Set.toFinite _⟩

/-- A CW equivalence to a nonempty space has a nonempty one-skeleton. -/
theorem nonempty_oneSkeleton [Nonempty Y] : Nonempty m.oneSkeleton := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let w := m.equivalence.invFun y
  obtain ⟨x, _⟩ := TauCeti.exists_joined_skeletonLT
    (C := (univ : Set m.carrier)) (n := 1) (A := m.oneSkeleton)
    rfl (subset_univ _) ⟨w, mem_univ _⟩
  exact ⟨x⟩

end BoundedFiniteCWModel

namespace ChartDisk

variable {X : Type*} [TopologicalSpace X] [T2Space X] {p : X} {V : Set X}
  (D : ChartDisk p V) {n : ℕ} (m : BoundedFiniteCWModel D.core n)

local instance : TopologicalSpace m.carrier := m.topology

/-- Read the finite CW model's one-skeleton in the actual punctured ambient
space through the chosen core equivalence and geometric inclusion. -/
def oneSkeletonRead : C(m.oneSkeleton, ↑({p}ᶜ : Set X)) :=
  D.includeCore.comp m.oneSkeletonRead

theorem oneSkeletonRead_fundamentalGroup_surjective (x : m.oneSkeleton) :
    Surjective (FundamentalGroup.map (D.oneSkeletonRead m) x) := by
  have hi := homotopyEquiv_fundamentalGroup_surjective D.coreHomotopyEquiv.symm (m.oneSkeletonRead x)
  change Surjective (FundamentalGroup.map D.includeCore (m.oneSkeletonRead x)) at hi
  rw [oneSkeletonRead, fundamentalGroup_map_comp]
  exact hi.comp (m.oneSkeletonRead_fundamentalGroup_surjective x)

end ChartDisk

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.oneSkeleton_fundamentalGroup_surjective
#print axioms PLaplaceGenus.PeriodTopology.BoundedFiniteCWModel.oneSkeletonRead_fundamentalGroup_surjective

#print axioms PLaplaceGenus.PeriodTopology.BoundedFiniteCWModel.finite_oneSkeletonGraph

#print axioms PLaplaceGenus.PeriodTopology.ChartDisk.oneSkeletonRead_fundamentalGroup_surjective
