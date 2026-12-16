import SurfaceCollarTime
import TauCeti.Geometry.Manifold.Boundary.Collar.Diffeomorph
import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
private abbrev NormalSpace := EuclideanHalfSpace 1
private abbrev Bd (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :=
  ↥((𝓡∂ 2).boundary M)
set_option quotPrecheck false in
local notation "BModel" => ((𝓡 1).prod (𝓡∂ 1))

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace H M] [IsManifold HS ∞ M]

/-- A consistent family of local smooth inward products on a compact
boundary gives a uniform smooth collar. Its prescribed defining-function
readout and zero slice survive the restriction to the uniform strip. -/
theorem exists_surfaceSmoothCollar_of_localProduct [Nonempty (Bd M)]
    {f : M → ℝ} {Φ : Bd M × NormalSpace → M}
    (hbase : ∀ x : Bd M, Φ (x, 0) = (x : M))
    (hLocal : ∀ x : Bd M, IsLocalDiffeomorphAt BModel HS ∞ Φ (x, 0))
    {W : Set (Bd M × NormalSpace)} (hW : IsOpen W) (hWzero : ∀ x : Bd M, (x, 0) ∈ W)
    (hRead : ∀ q ∈ W, f (Φ q) = q.2.val 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ e : PartialDiffeomorph BModel HS (Bd M × NormalSpace) M ∞,
        e.source = (univ : Set (Bd M)) ×ˢ TauCeti.EuclideanHalfSpace.normalIio ε ∧
        (𝓡∂ 2).boundary M ⊆ e.target ∧
        (∀ x : Bd M, e (x, 0) = (x : M)) ∧
        ∀ q ∈ e.source, f (e q) = q.2.val 0 := by
  let : CompactSpace (Bd M) :=
    isCompact_iff_compactSpace.mp (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact)
  let K : Set (Bd M × NormalSpace) := (univ : Set (Bd M)) ×ˢ ({0} : Set NormalSpace)
  have hK : IsCompact K := isCompact_univ.prod isCompact_singleton
  have hInj : InjOn Φ K := by
    rintro ⟨x, t⟩ ⟨_, ht⟩ ⟨y, s⟩ ⟨_, hs⟩ hxy
    have ht' : t = 0 := by simpa using ht
    have hs' : s = 0 := by simpa using hs
    subst t
    subst s
    exact Prod.ext (Subtype.ext ((hbase x).symm.trans (hxy.trans (hbase y)))) rfl
  have hEach (q : Bd M × NormalSpace) (hq : q ∈ K) : IsLocalDiffeomorphAt BModel HS ∞ Φ q := by
    rcases q with ⟨x, t⟩
    have ht : t = 0 := by simpa using hq.2
    subst t
    exact hLocal x
  obtain ⟨V, hV, hKV, hVI, hVL⟩ :=
    hInj.exists_isOpen_superset_isLocalDiffeomorphOn hK hEach
  have hKW : K ⊆ W := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have ht' : t = 0 := by simpa using ht
    subst t
    exact hWzero x
  obtain ⟨A, B, hA, hB, hAll, hZero, hTube⟩ :=
    generalized_tube_lemma (isCompact_univ : IsCompact (univ : Set (Bd M)))
      (isCompact_singleton (x := (0 : NormalSpace))) (hV.inter hW) (subset_inter hKV hKW)
  obtain ⟨ε, hε, hεB⟩ :=
    TauCeti.EuclideanHalfSpace.exists_normalIio_subset hB (hZero (mem_singleton 0))
  let strip := (univ : Set (Bd M)) ×ˢ TauCeti.EuclideanHalfSpace.normalIio ε
  have hstrip (q : Bd M × NormalSpace) (hq : q ∈ strip) : q ∈ V ∩ W :=
    hTube ⟨hAll hq.1, hεB hq.2⟩
  have hStripOpen : IsOpen strip := isOpen_univ.prod (TauCeti.EuclideanHalfSpace.isOpen_normalIio ε)
  have hStripLoc : IsLocalDiffeomorphOn BModel HS ∞ Φ strip :=
    fun q => hVL ⟨q.val, (hstrip q.val q.property).1⟩
  have hStripInj : InjOn Φ strip := hVI.mono (fun q hq => (hstrip q hq).1)
  let e := hStripLoc.partialDiffeomorphOfInjOn hStripOpen hStripInj
  refine ⟨ε, hε, e, rfl, ?_, hbase, ?_⟩
  · intro x hx
    let y : Bd M := ⟨x, hx⟩
    have hSource : (y, (0 : NormalSpace)) ∈ e.source :=
      ⟨mem_univ _, TauCeti.EuclideanHalfSpace.zero_mem_normalIio hε⟩
    have hTarget := e.map_source hSource
    change Φ (y, 0) ∈ e.target at hTarget
    rwa [hbase y] at hTarget
  · intro q hq
    exact hRead q (hstrip q hq).2

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_surfaceSmoothCollar_of_localProduct
#print axioms TauCeti.IsProductCollarChart.diffeomorphProd
#print axioms TauCeti.isCollared_subtypeVal_boundary_of_compactSpace
