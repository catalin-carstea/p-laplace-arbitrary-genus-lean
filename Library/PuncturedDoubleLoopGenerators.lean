import CompactCoreLoopCover
import CoreCWSkeleton

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold Topology ContDiff

namespace PLaplaceGenus.PeriodTopology

universe u

namespace ChartDisk

variable {X : Type u} [TopologicalSpace X] [T2Space X] [MetrizableSpace X] [CompactSpace X]
  {p : X} {V : Set X} [PathConnectedSpace ↑({p}ᶜ : Set X)]

/-- Continuous based loops generating the punctured ambient fundamental
group, constructed using a finite cover of the actual compact core. -/
theorem exists_generating_loops (D : ChartDisk p V) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E ↑({p}ᶜ : Set X)] (x : D.core) :
    ∃ (ι : Type u) (_ : Finite ι) (γ : ι → Path (D.includeCore x) (D.includeCore x)),
      Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ := by
  let : MetricSpace X := metrizableSpaceMetric X
  let P := ↑({p}ᶜ : Set X)
  let : MetricSpace P := inferInstanceAs (MetricSpace ↑({p}ᶜ : Set X))
  let S : Set P := range D.includeCore
  let : CompactSpace D.core := isCompact_iff_compactSpace.mp D.isCompact_core
  have hcompact : IsCompact S := isCompact_range D.includeCore.continuous
  obtain ⟨ι, hι, U, hU, hpath, hcomparison, hcover⟩ :=
    exists_finite_small_cover S hcompact
      (fun c _ W hW => exists_isOpen_isSimplyConnected_subset_nhds E c hW)
  have hsurj := homotopyEquiv_fundamentalGroup_surjective D.coreHomotopyEquiv.symm x
  change Surjective (FundamentalGroup.map D.includeCore x) at hsurj
  have hrep (q : Path (D.includeCore x) (D.includeCore x)) :
      ∃ q' : Path (D.includeCore x) (D.includeCore x), range q' ⊆ S ∧ q'.Homotopic q := by
    obtain ⟨g, hg⟩ := hsurj (FundamentalGroup.fromPath ⟦q⟧)
    obtain ⟨r, hr⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    have hrg : FundamentalGroup.fromPath ⟦r⟧ = g := congrArg End.of hr
    rw [← hrg] at hg
    let q' := r.map D.includeCore.continuous
    refine ⟨q', fun _ ⟨t, ht⟩ => ⟨r t, ht⟩, ?_⟩
    exact Path.Homotopic.Quotient.eq.mp (congrArg End.asHom hg)
  obtain ⟨γ, hγ⟩ := exists_generating_loops_of_small_cover S U hU hpath hcomparison hcover hrep
  exact ⟨ι × ι, inferInstance, γ, hγ⟩

end ChartDisk

section Surface

open SurfaceExtension SurfaceDouble

local notation "HS" => (𝓡∂ 2)
local notation "H₂" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- The actual punctured double admits finitely many based continuous loops
which generate its fundamental group. The basepoint is in the regular
compact core, and may be chosen anywhere in that core. -/
theorem exists_generating_loops_of_puncturedDouble (d : Data M) (b : Boundary M) :
    ∃ (D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)}),
      IsCompact D.core ∧ ConnectedSpace D.core ∧
      range (front d) ⊆ D.core ∧
      range (Subtype.val ∘ retainedCylinder d b) ⊆ D.core ∧
      ∀ x : D.core,
        ∃ (ι : Type u) (_ : Finite ι) (γ : ι → Path (D.includeCore x) (D.includeCore x)),
          Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ := by
  obtain ⟨D, _, hcompact, hconn, hfront, hcollar, _⟩ :=
    exists_regularCompactCore_of_puncturedDouble d b
  refine ⟨D, hcompact, hconn, hfront, hcollar, fun x => ?_⟩
  let : MetrizableSpace (Space d) := Manifold.metrizableSpace (𝓡 2) (Space d)
  let : LocallyPathConnectedSpace (Punctured d b) :=
    ChartedSpace.locallyPathConnectedSpace E₂ (Punctured d b)
  let : PathConnectedSpace (Punctured d b) := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  let : PathConnectedSpace ↑({backPoint d b}ᶜ : Set (Space d)) :=
    inferInstanceAs (PathConnectedSpace (Punctured d b))
  let : ChartedSpace E₂ ↑({backPoint d b}ᶜ : Set (Space d)) :=
    inferInstanceAs (ChartedSpace E₂ (Punctured d b))
  exact D.exists_generating_loops E₂ x

end Surface

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.ChartDisk.exists_generating_loops
#print axioms PLaplaceGenus.PeriodTopology.exists_generating_loops_of_puncturedDouble
