import SurfaceClosedCapEuler
import SurfaceCapRationalFundamentalClass
import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient.CapDuality
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.OrientedSurface

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicTopology Module Set Topology TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus

section ClosedSurface

variable {X E : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The degree-one rational cap pairing with the actual fundamental class
selected by the supplied surface orientation. -/
def RationalSurfaceCapInjective (o : Manifold.Orientation 𝓘(ℝ,E) X (Fin 2))
    (hn : finrank ℝ E = 2) : Prop :=
  Function.Injective ((TopCat.of X).singularCapLinearMap ℚ
    (p := 1) (q := 1) (n := 2) rfl
    (rationalFundamentalClass (o.toHomologicalOrientation (n := 1) hn) hn))

/-- Injectivity of the actual rational cap pairing gives the closed Euler
identity via evenness of the first Betti number. -/
theorem exists_closedSurfaceHalfBetti_eulerChar_of_rationalCap
    [ConnectedSpace X] [FiniteCWType X]
    (o : Manifold.Orientation 𝓘(ℝ,E) X (Fin 2)) (hn : finrank ℝ E = 2)
    (hcap : RationalSurfaceCapInjective o hn) :
    ∃ g : ℕ, finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) = 2*g ∧
      eulerChar X = 2 - 2*(g : ℤ) := by
  have hEven := (TopCat.of X).even_finrank_singularHomology_of_injective_singularCapLinearMap
    ℚ (by norm_num) (p := 1) (n := 2) (by decide) rfl
    (rationalFundamentalClass (o.toHomologicalOrientation (n := 1) hn) hn) hcap
  change Even (finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X))) at hEven
  obtain ⟨g,hg⟩ := hEven
  have hb : finrank ℚ (((singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) = 2*g := by
    omega
  refine ⟨g,hb,?_⟩
  have hχ := o.eulerChar_eq_two_sub_finrank_singularHomology_one hn
  rw [hb] at hχ
  exact_mod_cast hχ

end ClosedSurface

namespace SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "I" => (𝓡 2)
local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- The bordered Euler identity follows from the rational degree-one cap
pairing on the actual closed cap with the same disk attachments. -/
theorem Data.exists_capHalfBetti_eulerChar_of_rationalCap
    [Fintype (ConnectedComponents (Boundary M))]
    (d : Data M)
    (e : ConnectedComponents (Boundary M) → C(Circle, Boundary M))
    (he : ∀ i, Function.Injective (e i))
    (hd : Pairwise (fun i j => Disjoint (range (e i)) (range (e j))))
    (hc : (⋃ i, range (e i)) = univ)
    (hl : ∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i))
    (o : Manifold.Orientation HS M (Fin 2))
    (hcap :
      let Cap := BoundaryCappedSpace capBoundaryInclusion e
      let _ : T2Space Cap := t2Space_attachDisks (boundaryCapMaps capBoundaryInclusion e)
      let _ : CompactSpace Cap := compactSpace_attachDisks (boundaryCapMaps capBoundaryInclusion e)
      let _ := d.cappedSurfaceSmoothChartedSpace e he hd hc
      let _ := d.isManifold_cappedSurface e he hd hc hl
      ∀ v : Manifold.Orientation I Cap (Fin 2), RationalSurfaceCapInjective v (by simp)) :
    ∃ (hM : FiniteCWType M) (g : ℕ),
      @eulerChar M _ hM = 2 - 2*(g : ℤ) - Fintype.card (ConnectedComponents (Boundary M)) := by
  let Cap := BoundaryCappedSpace capBoundaryInclusion e
  obtain ⟨hM,hχCap,hEuler,hComp,hConn,hT2,_,_,_⟩ :=
    d.exists_closed_cappedSurface_eulerChar e he hd hc hl o
  have : FiniteCWType Cap := hχCap
  have : CompactSpace Cap := hComp
  have : ConnectedSpace Cap := hConn
  have : T2Space Cap := hT2
  let _ := d.cappedSurfaceSmoothChartedSpace e he hd hc
  have := d.isManifold_cappedSurface e he hd hc hl
  obtain ⟨v⟩ := d.exists_orientation_cappedSurface e he hd hc hl o
  obtain ⟨g,_,hG⟩ := exists_closedSurfaceHalfBetti_eulerChar_of_rationalCap v (by simp) (hcap v)
  refine ⟨hM,g,?_⟩
  linarith

end SurfaceExtension
end PLaplaceGenus

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_capHalfBetti_eulerChar_of_rationalCap
