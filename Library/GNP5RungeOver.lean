import GNP5Over
import GNP5RungePlanar
import GNRungeAlgebra
import GNHolomorphicPoly

/-!
# The analytic input of P5 over a proper holomorphic map, reduced to planar density and
# separation of points

`GNP5Over` reduces P5 to `P5LoopsOver d b F` and `RungeOverPreimages d b J F`, where the latter is
Runge–Mergelyan on `F⁻¹ L` for **all** compact `L` with empty interior and no holes. The chain
only uses `RungeOn` on the single `F⁻¹ L` chosen by the loops side. This file proves that
`RungeOn (F⁻¹ L)` follows from three facts, each much weaker than Mergelyan on `S`:

* **planar density on the chosen `L`** (`RungeFiber.PolyDense L`: complex polynomials are dense
  in `C(L)`; proved for compact subsets of real level sets of polynomials in `GNP5RungePlanar`,
  and for all compact null sets without holes, e.g. planar stars, in `GNP5RungeHartogs`);
* **finite fibres of `F`** (proved: `exists_open_proper_finite_holomorphic_doubleJ`, from the
  Tau Ceti `FiniteHolomorphicMap` structure of the meromorphic function);
* **holomorphic functions on `S` separate the points of each fibre of `F`**
  (`HolSeparatesFibers`; a Riemann–Roch consequence on the compact double, proved in
  `GNP5RungeSeparate`).

The lift is `RungeFiber.topologicalClosure_eq_top_of_fiber`: the closure of the holomorphic
restrictions contains `g ∘ F` for every continuous `g` (polynomials `P ∘ F` are holomorphic and
`PolyDense L`), and separating functions give exact Lagrange interpolation on the finite fibres;
a partition of unity on `L` glues.

## Main results

* `rungeOn_preimage_of_polyDense`: the lifting theorem on any complex surface.
* `GNChain.P5LoopsIn`, `GNChain.P5LoopsOverPoly`: the loops premise over a planar `L`
  with `PolyDense L` (instead of empty interior and no holes).
* `GNChain.p5_of_doubleJ_overPoly`: P5 on the compact double from `HolSeparatesPoints` and
  `P5LoopsOverPoly` for every holomorphic, open, proper `F` with finite fibres.
* `GNChain.p5_of_doubleJ_over_planarMergelyan`: P5 from the unchanged `P5LoopsOver`,
  `HolSeparatesPoints` and polynomial density on the planar sets the loops side may use
  (`PlanarMergelyan`).
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

open RungeFiber

section Lift

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [T2Space X]
  {Jf : X → EM →L[ℝ] EM}

/-- **Runge on the preimage of a planar set with polynomial density.** Let `F : X → ℂ` be
holomorphic with finite fibres, and suppose holomorphic functions separate the points of each
fibre. If complex polynomials are dense in `C(L)`, then holomorphic restrictions are dense in
`C(F⁻¹ L)` whenever `F⁻¹ L` is compact. -/
theorem rungeOn_preimage_of_polyDense {F : X → ℂ} (hF : IsHolomorphicFun Jf F)
    (hfin : ∀ w : ℂ, (F ⁻¹' {w}).Finite)
    (hsep : ∀ x y, F x = F y → x ≠ y → ∃ h : X → ℂ, IsHolomorphicFun Jf h ∧ h x ≠ h y)
    {L : Set ℂ} (hL : PolyDense L) [CompactSpace (F ⁻¹' L)] :
    RungeOn Jf (F ⁻¹' L) := by
  set K := F ⁻¹' L
  set A := holRestrictSubalgebraC Jf K
  have hmem : ∀ (h : X → ℂ) (hh : IsHolomorphicFun Jf h),
      (⟨fun k : K => h k, hh.1.continuous.comp continuous_subtype_val⟩ : C(K, ℂ)) ∈ A :=
    fun h hh => ⟨h, hh, fun _ => rfl⟩
  set π : C(K, ℂ) := ⟨fun k => F k, hF.1.continuous.comp continuous_subtype_val⟩
  have hbase : ∀ g : C(ℂ, ℂ), g.comp π ∈ A.topologicalClosure := by
    intro g
    have hBc : IsClosed (A.topologicalClosure : Set C(K, ℂ)) := A.isClosed_topologicalClosure
    show g.comp π ∈ (A.topologicalClosure : Set C(K, ℂ))
    rw [← hBc.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨P, hP⟩ := hL g g.continuous (ε / 2) (by positivity)
    refine ⟨_, A.le_topologicalClosure (hmem _ (hF.polynomial_eval P)), ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (b := ε / 2)
      ((ContinuousMap.norm_le _ (by positivity)).2 fun k => ?_) (half_lt_self hε)
    simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk, π]
    rw [norm_sub_rev]
    exact (hP _ k.2).le
  have hfin' : ∀ w : ℂ, (π ⁻¹' {w}).Finite := fun w =>
    ((hfin w).preimage Subtype.val_injective.injOn).subset fun k hk => hk
  have hsep' : ∀ x y : K, π x = π y → x ≠ y → ∃ a ∈ A, a x ≠ a y := by
    intro x y hxy hne
    obtain ⟨h, hh, hne'⟩ := hsep x y hxy fun e => hne (Subtype.ext e)
    exact ⟨_, hmem h hh, hne'⟩
  have htop := topologicalClosure_eq_top_of_fiber A π hbase hfin' hsep'
  rw [rungeOn_iff, dense_iff_closure_eq]
  have : closure (holRestrict Jf K : Set C(K, ℂ)) = (A.topologicalClosure : Set C(K, ℂ)) := by
    rw [Subalgebra.topologicalClosure_coe]
    rfl
  rw [this, htop]
  rfl

end Lift

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open ComplexAtlas SurfaceDouble SurfaceExtension GNNonvanishing GNHolForm
open TauCeti.RiemannSurface RungeFiber

section Over

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **Separation of points by holomorphic functions on `S`.** The Riemann–Roch input: for
`x ≠ y` in `S` some `doubleJ`-holomorphic function takes different values. -/
def HolSeparatesPoints (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) : Prop :=
  ∀ x y : Punctured d b, x ≠ y → ∃ h : Punctured d b → ℂ,
    IsHolomorphicFun (doubleJ b J) h ∧ h x ≠ h y

/-- **Separation of the points of each fibre of `F`.** The weakest form used by the lift. -/
def HolSeparatesFibers (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (F : Punctured d b → ℂ) : Prop :=
  ∀ x y : Punctured d b, F x = F y → x ≠ y → ∃ h : Punctured d b → ℂ,
    IsHolomorphicFun (doubleJ b J) h ∧ h x ≠ h y

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
theorem HolSeparatesPoints.fibers {d : Data M} {b : Boundary M}
    {J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)}
    (h : HolSeparatesPoints d b J) (F : Punctured d b → ℂ) : HolSeparatesFibers d b J F :=
  fun x y _ hne => h x y hne

/-- **Runge over preimages of planar sets with polynomial density.** The analytic input in the
form the chain needs, for the `L` chosen by the loops side. -/
def RungeOverPolyDense (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (F : Punctured d b → ℂ) : Prop :=
  ∀ L : Set ℂ, PolyDense L → ∀ (_ : CompactSpace (F ⁻¹' L)), RungeOn (doubleJ b J) (F ⁻¹' L)

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **The analytic input over `F`, proved from finite fibres and fibre separation.** -/
theorem rungeOverPolyDense_of_separates (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    {F : Punctured d b → ℂ} (hF : IsHolomorphicFun (doubleJ b J) F)
    (hfin : ∀ w : ℂ, (F ⁻¹' {w}).Finite) (hsep : HolSeparatesFibers d b J F) :
    RungeOverPolyDense d b J F := fun _ hL _ =>
  rungeOn_preimage_of_polyDense hF hfin hsep hL

/-- **Loops inside a set `K ⊆ S`.** Based loops of smooth pieces inside `K` generating `π₁(S)`,
each with two private regular points (the data of `P5LoopsOver` after the choice of `L`). -/
def P5LoopsIn (d : Data M) (b : Boundary M) (K : Set (Punctured d b)) : Prop :=
  ∃ (o : Punctured d b) (ι : Type v) (_ : Fintype ι) (n : ι → ℕ)
    (z : ∀ i, Fin (n i + 1) → Punctured d b) (h₀ : ∀ i, z i 0 = o)
    (h₁ : ∀ i, z i (Fin.last (n i)) = o)
    (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ)),
    (∀ i k, ContMDiff 𝓘(ℝ) I₂ ∞ (Q i k).extend) ∧
    Subgroup.closure (range (fun i => FundamentalGroup.fromPath
      ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧)) = ⊤ ∧
    ∃ (κ : ∀ a : ι × Fin 2, Fin (n a.1)) (τ : ι × Fin 2 → ℝ),
      (∀ a, τ a ∈ Ioo (0 : ℝ) 1) ∧
      (∀ a, Manifold.curveVelocity I₂ (Q a.1 (κ a)).extend (τ a) ≠ 0) ∧
      (∀ a j k, ∀ t ∈ Icc (0 : ℝ) 1,
        (Q j k).extend t = (Q a.1 (κ a)).extend (τ a) →
          (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨a.1, κ a⟩ ∧ t = τ a) ∧
      Injective (fun a => (Q a.1 (κ a)).extend (τ a)) ∧
      ∀ i k, range (Q i k) ⊆ K

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- `P5LoopsOver` is `P5LoopsIn (F⁻¹ L)` for some compact `L` with empty interior and no
holes. -/
theorem p5LoopsOver_iff (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ) :
    P5LoopsOver d b F ↔ ∃ L : Set ℂ, IsCompact L ∧ interior L = ∅ ∧ NoHoles L ∧
      P5LoopsIn d b (F ⁻¹' L) :=
  Iff.rfl

/-- **Topological input over `F` with planar polynomial density.** A compact `L ⊆ ℂ` on which
polynomials are dense, and loops in `F⁻¹ L` as in `P5LoopsOver`. -/
def P5LoopsOverPoly (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ) : Prop :=
  ∃ L : Set ℂ, IsCompact L ∧ PolyDense L ∧ P5LoopsIn d b (F ⁻¹' L)

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **P5 from loops over a planar set with polynomial density and the analytic input.** -/
theorem p5_of_loopsOverPoly (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) {F : Punctured d b → ℂ}
    (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L))
    (hT : P5LoopsOverPoly d b F) (hR : RungeOverPolyDense d b J F) : P5 d b J := by
  obtain ⟨L, hLc, hLd, o, ι, hι, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ, hreg, honce, hinj,
    hsub⟩ := hT
  have hc : CompactSpace (F ⁻¹' L) := isCompact_iff_compactSpace.mp (hFp L hLc)
  exact p5_of_p5PrivatePieces d b J hJ ⟨o, ι, hι, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ, hreg,
    honce, hinj, F ⁻¹' L, hc, hsub, hR L hLd hc⟩

/-- **Planar Mergelyan, restricted to a class of planar sets.** Polynomials are dense on every
compact `L ⊆ ℂ` with empty interior and no holes. (Only the sets `L` actually produced by the
loops side are needed; see `p5LoopsOverPoly_of_p5LoopsOver`.) -/
def PlanarMergelyan : Prop :=
  ∀ L : Set ℂ, IsCompact L → interior L = ∅ → NoHoles L → PolyDense L

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- The unchanged loops premise gives the polynomial-density version under `PlanarMergelyan`. -/
theorem p5LoopsOverPoly_of_p5LoopsOver (d : Data M) (b : Boundary M) {F : Punctured d b → ℂ}
    (hM : PlanarMergelyan) (hT : P5LoopsOver d b F) : P5LoopsOverPoly d b F := by
  obtain ⟨L, hLc, hLi, hLh, rest⟩ := hT
  exact ⟨L, hLc, hM L hLc hLi hLh, rest⟩

end Over

section CompactDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **An open proper holomorphic function with finite fibres on the punctured double.** As
`exists_open_proper_holomorphic_doubleJ`, and in addition every fibre is finite (the
meromorphic function is a Tau Ceti `FiniteHolomorphicMap`). -/
theorem exists_open_proper_finite_holomorphic_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    ∃ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F ∧ IsOpenMap F ∧
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) ∧ ∀ w : ℂ, (F ⁻¹' {w}).Finite := by
  classical
  set A : AlmostComplexStructure (Space d) := ⟨J, hJ⟩
  have : CompactSpace (CRSurface A) := inferInstanceAs (CompactSpace (Space d))
  have : T2Space (CRSurface A) := inferInstanceAs (T2Space (Space d))
  have : ConnectedSpace (CRSurface A) := inferInstanceAs (ConnectedSpace (Space d))
  set p₀ : Space d := backPoint d b
  obtain ⟨f, hf⟩ := exists_meromorphic_unique_pole_of_finiteCohomology (toCRSurface A p₀)
  set F : CRSurface A → ℂ := f.finitePart
  set W : Set (Space d) := {p₀}ᶜ
  have hW : IsOpen W := isOpen_compl_singleton
  have hFW : ∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (toCRSurface A y) := fun y hy =>
    f.mdifferentiableAt_finitePart (fun h => hy ((hf _).1 h))
  have hSW : ∀ q : Punctured d b, q.val ∈ W := fun q => q.2
  set G : Space d → ℂ := F ∘ toCRSurface A
  set Fs : Punctured d b → ℂ := fun y => G y.val
  have hGsm : ∀ y ∈ W, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ G y := fun y hy =>
    (readout_at A hW hFW hy (mem_crChartAt_source A y)).1
  have hFs : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ Fs := fun q =>
    contMDiffAt_comp_val (Punctured d b) (hGsm q.val (hSW q))
  have hdFs : ∀ (q : Punctured d b) (v : EM), cDeriv (I := I₂) Fs q v = crDeriv G q.val v :=
    fun q v => cDeriv_comp_val (Punctured d b) ((hGsm q.val (hSW q)).mdifferentiableAt
      (by simp)) v
  have hhol : IsHolomorphicFun (doubleJ b J) Fs := by
    refine ⟨hFs, fun q v => ?_⟩
    rw [hdFs, hdFs]
    exact cr_readout_at A hW hFW (hSW q) v
  -- values: off the puncture `f` is the coercion of its finite part
  have hne : ∀ y : Space d, y ≠ p₀ → f (toCRSurface A y) ≠ OnePoint.infty := fun y hy h =>
    hy ((hf _).1 h)
  have hcoe : ∀ q : Punctured d b, ((Fs q : ℂ) : OnePoint ℂ) = f (toCRSurface A q.val) :=
    fun q => MeromorphicFunction.coe_finitePart (hne q.val q.2)
  -- `f` is not constant: it is `∞` only at the puncture
  have hchart := (chartAt ℂ (toCRSurface A p₀)).nhdsNE_neBot
    (mem_chart_source ℂ (toCRSurface A p₀))
  obtain ⟨y, hy⟩ := Filter.nonempty_of_mem
    (self_mem_nhdsWithin : ({toCRSurface A p₀}ᶜ : Set (CRSurface A)) ∈ 𝓝[≠] (toCRSurface A p₀))
  have hnc : ∃ x x', f x ≠ f x' :=
    ⟨toCRSurface A p₀, y, fun h => hy ((hf y).1 (h ▸ (hf _).2 rfl))⟩
  set FH := FiniteHolomorphicMap.ofMDifferentiable f.mdifferentiable hnc
  have hopen : IsOpenMap (f : CRSurface A → OnePoint ℂ) :=
    isOpenMap_of_forall_not_eventuallyConst f.mdifferentiable fun x => FH.not_eventuallyConst x
  refine ⟨Fs, hhol, ?_, ?_, ?_⟩
  · intro U hU
    have hU1 : IsOpen (Subtype.val '' U) := (Punctured d b).isOpen.isOpenMap_subtype_val _ hU
    have hU2 : IsOpen (toCRSurface A '' (Subtype.val '' U)) :=
      (toCRSurface A).isOpenMap _ hU1
    have hU3 : IsOpen ((f : CRSurface A → OnePoint ℂ) '' (toCRSurface A '' (Subtype.val '' U))) :=
      hopen _ hU2
    have heq : Fs '' U = ((↑) : ℂ → OnePoint ℂ) ⁻¹'
        ((f : CRSurface A → OnePoint ℂ) '' (toCRSurface A '' (Subtype.val '' U))) := by
      ext w
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨toCRSurface A q.val, ⟨q.val, ⟨q, hq, rfl⟩, rfl⟩, (hcoe q).symm⟩
      · rintro ⟨_, ⟨_, ⟨q, hq, rfl⟩, rfl⟩, hw⟩
        exact ⟨q, hq, OnePoint.coe_injective ((hcoe q).trans hw)⟩
    rw [heq]
    exact hU3.preimage OnePoint.continuous_coe
  · intro L hL
    set L' : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' L
    have hL' : IsCompact L' := hL.image OnePoint.continuous_coe
    set Y : Set (Space d) := (fun x => f (toCRSurface A x)) ⁻¹' L'
    have hYc : IsCompact Y :=
      (hL'.isClosed.preimage (f.mdifferentiable.continuous.comp
        (toCRSurface A).continuous)).isCompact
    have hYp : p₀ ∉ Y := by
      rintro ⟨w, -, hw⟩
      exact OnePoint.coe_ne_infty w (hw.trans ((hf _).2 rfl))
    have hpre : Fs ⁻¹' L = Subtype.val ⁻¹' Y := by
      ext q
      simp only [mem_preimage, Y, L']
      rw [← hcoe q]
      exact (OnePoint.coe_injective.mem_set_image).symm
    rw [hpre, Subtype.isCompact_iff]
    convert hYc using 1
    ext w
    simp only [mem_image, mem_preimage]
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hw
      have hwp : w ≠ p₀ := fun h => hYp (h ▸ hw)
      exact ⟨⟨w, hwp⟩, hw, rfl⟩
  · intro w
    have h1 : ((f : CRSurface A → OnePoint ℂ) ⁻¹' {(w : OnePoint ℂ)}).Finite :=
      FH.finite_fiber _
    refine (h1.preimage (f := fun q : Punctured d b => toCRSurface A q.val) ?_).subset ?_
    · intro x _ y _ hxy
      exact Subtype.ext ((toCRSurface A).injective hxy)
    · intro q hq
      simp only [mem_preimage, mem_singleton_iff] at hq ⊢
      rw [← hcoe q, hq]

/-- **P5 on the compact double from separation of points and loops over planar sets with
polynomial density.** For every holomorphic, open, proper `F : S → ℂ` with finite fibres the
loops side supplies `P5LoopsOverPoly d b F`; the analytic side needs only that holomorphic
functions separate points of `S`. -/
theorem p5_of_doubleJ_overPoly (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → (∀ w : ℂ, (F ⁻¹' {w}).Finite) →
      HolSeparatesFibers d b J F ∧ P5LoopsOverPoly d b F) :
    P5 d b J := by
  obtain ⟨F, hF, hFo, hFp, hfin⟩ := exists_open_proper_finite_holomorphic_doubleJ d b J hJ
  obtain ⟨hsep, hL⟩ := hT F hF hFo hFp hfin
  exact p5_of_loopsOverPoly d b J hJ hFp hL (rungeOverPolyDense_of_separates d b J hF hfin hsep)

/-- **P5 on the compact double from the unchanged loops premise.** `P5LoopsOver` for every
holomorphic, open, proper `F`, separation of points by holomorphic functions, and planar
Mergelyan give P5. -/
theorem p5_of_doubleJ_over_planarMergelyan (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (hS : HolSeparatesPoints d b J) (hM : PlanarMergelyan)
    (hT : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) → P5LoopsOver d b F) :
    P5 d b J :=
  p5_of_doubleJ_overPoly d b J hJ fun F hF hFo hFp _ =>
    ⟨hS.fibers F, p5LoopsOverPoly_of_p5LoopsOver d b hM (hT F hF hFo hFp)⟩

end CompactDouble

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.rungeOn_preimage_of_polyDense
#print axioms PLaplaceGenus.GNIntegrate.GNChain.HolSeparatesPoints.fibers
#print axioms PLaplaceGenus.GNIntegrate.GNChain.rungeOverPolyDense_of_separates
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOver_iff
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_loopsOverPoly
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5LoopsOverPoly_of_p5LoopsOver
#print axioms PLaplaceGenus.GNIntegrate.GNChain.exists_open_proper_finite_holomorphic_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_overPoly
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_over_planarMergelyan
