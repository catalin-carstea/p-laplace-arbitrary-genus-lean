import PhaseGoodPointsHol
import PhaseGoodPointsBoundary
import ConformalInteriorHolomorphic

/-!
# The phase data of `SurfaceCGOPhaseGoodPoints`

Let `f : M → ℂ` be holomorphic on the Riemann surface `ConformalInterior hA N` (the interior
`M°` with the complex structure of a determinant-one density), smooth up to the boundary, and
nonconstant on the connected `M°`. Then

* (a) `f` is an open map on `M°`;
* (b) the set `Z` of critical values `f p`, `p ∈ M°` with vanishing chart derivative (in one,
  equivalently every, isothermal chart), is countable;
* (c) `f '' ∂M` lies on finitely many `C¹` curves `γᵢ = f ∘ faceMap c kᵢ` on compact intervals
  `Icc aᵢ bᵢ` inside the inner boundary windows (which also cover `∂M`).

`phaseGoodPoints_data` produces exactly the `(f, Z, n, a, b, γ)` fields of
`SurfaceCGOPhaseGoodPoints` (`ScalarRecoveryGood.lean`) together with the fact that a point
`p ∈ M°` whose value avoids `Z ∪ ⋃ γᵢ '' Icc` is a regular point (nonzero derivative in every
isothermal chart) whose value is not a boundary value.
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}

namespace ConformalInterior

variable {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}

instance instIsManifoldOne : IsManifold 𝓘(ℂ, ℂ) 1 (ConformalInterior hA N) :=
  IsManifold.of_le (n := ⊤) le_top

theorem secondCountableTopology [CompactSpace M] :
    SecondCountableTopology (ConformalInterior hA N) := by
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) M
  exact inferInstanceAs (SecondCountableTopology (surfaceInteriorOpens M))

theorem connectedSpace (hconn : IsConnected ((𝓡∂ 2).interior M)) :
    ConnectedSpace (ConformalInterior hA N) :=
  isConnected_iff_connectedSpace.1 hconn

end ConformalInterior

/-- Local non-constancy on `M°` transfers to the conformal interior. -/
theorem ConformalInterior.not_eventually_const_of {hA : OrientedSurfaceCover c}
    {N : InteriorConformalDensity c} {f : M → ℂ}
    (hloc : ∀ p ∈ (𝓡∂ 2).interior M, ¬ ∀ᶠ q in 𝓝 p, f q = f p) (x : ConformalInterior hA N) :
    ¬ ∀ᶠ y in 𝓝 x, f y.val = f x.val := by
  intro h
  apply hloc x.val x.val_mem_interior
  rw [← ConformalInterior.isOpenEmbedding_val.map_nhds_eq x]
  exact Filter.eventually_map.2 h

/-- **The phase data of `SurfaceCGOPhaseGoodPoints`, from local non-constancy.** For `f`
holomorphic on the conformal interior, smooth up to the boundary and locally constant at no
point of the conformal interior, with `Z = f '' (critical points)` and the curves
`γᵢ = f ∘ faceMap c kᵢ` on compact subintervals of the inner boundary windows:
* `f` is open on `M°`, `Z` is countable, the `γᵢ` are `C¹` on `Icc (a i) (b i)`;
* if `p ∈ M°` has value avoiding `Z ∪ ⋃ᵢ γᵢ '' Icc (a i) (b i)`, then every interior point `q` of
  the fiber `f q = f p` is regular in every isothermal chart, and `f p ∉ f '' ∂M`;
* the faces `faceMap c kᵢ '' Icc (a i) (b i)` cover `∂M` and their images under `f` cover
  `f '' ∂M`. -/
theorem phaseGoodPoints_data_of_not_eventually_const [CompactSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c} {f : M → ℂ}
    (hhol : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : ConformalInterior hA N => f x.val))
    (hsmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (hloc : ∀ x : ConformalInterior hA N, ¬ ∀ᶠ y in 𝓝 x, f y.val = f x.val) :
    ∃ (Z : Set ℂ) (n : ℕ) (a b : Fin n → ℝ) (γ : Fin n → ℝ → ℂ),
      (∀ U ⊆ (𝓡∂ 2).interior M, IsOpen U → IsOpen (f '' U)) ∧ Z.Countable ∧
      (∀ i, ContDiffOn ℝ 1 (γ i) (Icc (a i) (b i))) ∧
      Z = (fun x : ConformalInterior hA N => f x.val) ''
        holCriticalSet (fun x : ConformalInterior hA N => f x.val) ∧
      (∀ p ∈ (𝓡∂ 2).interior M,
        f p ∉ Z ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), γ i '' Icc (a i) (b i) →
          (∀ q (hq : q ∈ (𝓡∂ 2).interior M), f q = f p →
            ∀ φ ∈ atlas ℂ (ConformalInterior hA N),
              (ConformalInterior.mk q hq : ConformalInterior hA N) ∈ φ.source →
              deriv ((fun x : ConformalInterior hA N => f x.val) ∘ φ.symm)
                (φ (ConformalInterior.mk q hq)) ≠ 0) ∧
          f p ∉ f '' (𝓡∂ 2).boundary M) ∧
      f '' (𝓡∂ 2).boundary M ⊆ ⋃ i, γ i '' Icc (a i) (b i) ∧
      ∃ k : Fin n → ι, (∀ i, Icc (a i) (b i) ⊆ (c (k i)).innerBoundaryWindow) ∧
        (∀ i, γ i = fun y => f (faceMap c (k i) y)) ∧
        (𝓡∂ 2).boundary M ⊆ ⋃ i, faceMap c (k i) '' Icc (a i) (b i) := by
  have := ConformalInterior.secondCountableTopology (M := M) (hA := hA) (N := N)
  set g : ConformalInterior hA N → ℂ := fun x => f x.val with hgdef
  obtain ⟨n, k, a, b, hW, hγ, hface, hbd⟩ := exists_finite_boundary_faces hc hcover hsmooth
  refine ⟨g '' holCriticalSet g, n, a, b, fun i y => f (faceMap c (k i) y), ?_,
    (countable_holCriticalSet_of_not_eventually_const hhol hloc).image g, hγ, rfl, ?_, hbd, k,
    hW, fun _ => rfl, hface⟩
  · intro U hU hUo
    have himg : f '' U = g '' (ConformalInterior.val ⁻¹' U) := by
      apply Subset.antisymm
      · rintro _ ⟨u, hu, rfl⟩
        exact ⟨ConformalInterior.mk u (hU hu), hu, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.val, hx, rfl⟩
    rw [himg]
    exact isOpenMap_of_not_eventually_const hhol hloc _
      (hUo.preimage ConformalInterior.continuous_val)
  · intro p _ hpZ
    refine ⟨fun q hq hqp φ hφ hqφ => deriv_chart_ne_zero_of_not_mem
      (fun hcrit => hpZ (Or.inl ⟨ConformalInterior.mk q hq, hcrit, hqp⟩)) hφ hqφ, fun hpb => hpZ (Or.inr ?_)⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hbd hpb)
    exact mem_iUnion₂.2 ⟨i, Finset.mem_univ _, hi⟩

/-- **The phase data of `SurfaceCGOPhaseGoodPoints`** for `f` nonconstant on the connected
interior `M°` (local non-constancy by the identity theorem). -/
theorem phaseGoodPoints_data [CompactSpace M]
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {hA : OrientedSurfaceCover c} {N : InteriorConformalDensity c}
    (hconn : IsConnected ((𝓡∂ 2).interior M)) {f : M → ℂ}
    (hhol : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : ConformalInterior hA N => f x.val))
    (hsmooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ f)
    (hne : ∃ p ∈ (𝓡∂ 2).interior M, ∃ q ∈ (𝓡∂ 2).interior M, f p ≠ f q) :
    ∃ (Z : Set ℂ) (n : ℕ) (a b : Fin n → ℝ) (γ : Fin n → ℝ → ℂ),
      (∀ U ⊆ (𝓡∂ 2).interior M, IsOpen U → IsOpen (f '' U)) ∧ Z.Countable ∧
      (∀ i, ContDiffOn ℝ 1 (γ i) (Icc (a i) (b i))) ∧
      Z = (fun x : ConformalInterior hA N => f x.val) ''
        holCriticalSet (fun x : ConformalInterior hA N => f x.val) ∧
      (∀ p ∈ (𝓡∂ 2).interior M,
        f p ∉ Z ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), γ i '' Icc (a i) (b i) →
          (∀ q (hq : q ∈ (𝓡∂ 2).interior M), f q = f p →
            ∀ φ ∈ atlas ℂ (ConformalInterior hA N),
              (ConformalInterior.mk q hq : ConformalInterior hA N) ∈ φ.source →
              deriv ((fun x : ConformalInterior hA N => f x.val) ∘ φ.symm)
                (φ (ConformalInterior.mk q hq)) ≠ 0) ∧
          f p ∉ f '' (𝓡∂ 2).boundary M) ∧
      f '' (𝓡∂ 2).boundary M ⊆ ⋃ i, γ i '' Icc (a i) (b i) ∧
      ∃ k : Fin n → ι, (∀ i, Icc (a i) (b i) ⊆ (c (k i)).innerBoundaryWindow) ∧
        (∀ i, γ i = fun y => f (faceMap c (k i) y)) ∧
        (𝓡∂ 2).boundary M ⊆ ⋃ i, faceMap c (k i) '' Icc (a i) (b i) := by
  have := ConformalInterior.connectedSpace (hA := hA) (N := N) hconn
  have hgne : ∃ x y : ConformalInterior hA N, f x.val ≠ f y.val := by
    obtain ⟨p, hp, q, hq, hpq⟩ := hne
    exact ⟨ConformalInterior.mk p hp, ConformalInterior.mk q hq, hpq⟩
  exact phaseGoodPoints_data_of_not_eventually_const hc hcover hhol hsmooth
    (not_eventually_const hhol hgne)

end PLaplaceGenus

#print axioms PLaplaceGenus.ConformalInterior.secondCountableTopology
#print axioms PLaplaceGenus.ConformalInterior.not_eventually_const_of
#print axioms PLaplaceGenus.phaseGoodPoints_data_of_not_eventually_const
#print axioms PLaplaceGenus.phaseGoodPoints_data
