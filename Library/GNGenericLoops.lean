import GNLassoLoops
import GNPrivateLoopsCurve

/-!
# Generic private loops: splitting P5 into loop topology and a Runge theorem

`GNChain.P5PrivatePieces` asks for generating smooth-piece loops with two private regular points
per loop **and** the Runge premise `RungeOn (doubleJ b J) K` on some compact `K` containing the
pieces. This file separates the two ingredients.

* `GNIntegrate.NoHoles K`: no connected component of `Kᶜ` has compact closure (the hypothesis
  of Runge's theorem; for the whole space it is `TauCeti.IsFilledIn K univ` upstream).
* `GNChain.P5LoopTopology d b`: the purely topological part, i.e. the loop data of
  `P5PrivatePieces` together with `NoHoles` for the union of the piece images.
* `GNChain.RungeTheorem d b J`: holomorphic restrictions are uniformly dense in `C(K, ℂ)` for
  every compact `K` with **empty interior** and no holes (the Mergelyan–Bishop theorem on the
  open Riemann surface `Punctured d b`). The interior hypothesis cannot be dropped, because
  `RungeOn` asks for density in all of `C(K, ℂ)`: see `GNGenericLoopsInterior`.
* `GNChain.p5PrivatePieces_of_loopTopology`: `P5LoopTopology d b → RungeTheorem d b J →
  P5PrivatePieces d b J` (the union of the finitely many smooth pieces is compact with empty
  interior), hence `P5 d b J` and the immersion.
-/

noncomputable section
open Set Function Filter Topology TauCeti Module
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section NoHoles

variable {X : Type*} [TopologicalSpace X]

/-- `K` has **no holes**: no connected component of `Kᶜ` has compact closure. For compact `K`
this is the topological hypothesis of Runge's theorem (`TauCeti.IsFilledIn K univ` upstream). -/
def NoHoles (K : Set X) : Prop :=
  ∀ x ∈ Kᶜ, ¬ IsCompact (closure (connectedComponentIn Kᶜ x))

theorem noHoles_iff (K : Set X) :
    NoHoles K ↔ ∀ x ∉ K, ¬ IsCompact (closure (connectedComponentIn Kᶜ x)) :=
  Iff.rfl

end NoHoles

section Pieces

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

/-- The image of a smooth piece has empty interior in a surface. -/
theorem interior_range_path_eq_empty {x y : X} (Q : Path x y)
    (hQ : ContMDiff 𝓘(ℝ) I₂ ∞ Q.extend) : interior (range Q) = ∅ := by
  have hE : 1 < finrank ℝ EM := by rw [finrank_euclideanSpace_fin]; norm_num
  have h := PeriodTopology.interior_range_eq_empty_of_mdifferentiable (X := X) hE
    (hQ.mdifferentiable (by simp))
  refine subset_empty_iff.mp ?_
  rw [← h]
  exact interior_mono fun _ ⟨t, ht⟩ => ⟨t, (Path.extend_extends' _ t).trans ht⟩

omit [ChartedSpace EM X] [IsManifold I₂ ∞ X] in
/-- The union of finitely many smooth pieces is compact. -/
theorem isCompact_iUnion_range_pieces {ι : Type*} [Finite ι] {n : ι → ℕ}
    {z : ∀ i, Fin (n i + 1) → X} (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ)) :
    IsCompact (⋃ i, ⋃ k, range (Q i k)) :=
  isCompact_iUnion fun i => isCompact_iUnion fun k => isCompact_range (Q i k).continuous

/-- The union of finitely many smooth pieces has empty interior. -/
theorem interior_iUnion_range_pieces [T2Space X] {ι : Type*} [Finite ι] {n : ι → ℕ}
    {z : ∀ i, Fin (n i + 1) → X} (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ))
    (hQ : ∀ i k, ContMDiff 𝓘(ℝ) I₂ ∞ (Q i k).extend) :
    interior (⋃ i, ⋃ k, range (Q i k)) = ∅ := by
  have hnd : IsNowhereDense (⋃ i, ⋃ k, range (Q i k)) :=
    IsNowhereDense.iUnion fun i => IsNowhereDense.iUnion fun k =>
      ((isCompact_range (Q i k).continuous).isClosed.isNowhereDense_iff).mpr
        (interior_range_path_eq_empty (Q i k) (hQ i k))
  refine subset_empty_iff.mp ?_
  rw [← hnd]
  exact interior_mono subset_closure

end Pieces

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **The loop topology of P5.** Based loops `γ_i = Q i 0 ⬝ ⋯ ⬝ Q i (n i - 1)` of smooth pieces
generating `π₁` of the punctured double, with two pairwise distinct private regular points per
loop on its own pieces (interior parameters met by no other piece and only once by their own
piece on `[0,1]`), such that the union of all pieces has **no holes**. -/
def P5LoopTopology (d : Data M) (b : Boundary M) : Prop :=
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
      NoHoles (⋃ i, ⋃ k, range (Q i k))

/-- **The Runge (Mergelyan–Bishop) theorem on the punctured double**, in the form needed by
P5: on every compact `K` with empty interior and no holes, restrictions of `doubleJ b J`-
holomorphic functions are uniformly dense in `C(K, ℂ)`. -/
def RungeTheorem (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) : Prop :=
  ∀ (K : Set (Punctured d b)) (_ : CompactSpace K), interior K = ∅ → NoHoles K →
    RungeOn (doubleJ b J) K

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **Loop topology + Runge theorem ⟹ `P5PrivatePieces`.** The Runge set is the union of the
pieces, which is compact with empty interior. -/
theorem p5PrivatePieces_of_loopTopology (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hT : P5LoopTopology d b) (hR : RungeTheorem d b J) : P5PrivatePieces d b J := by
  obtain ⟨o, ι, hι, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ, hreg, honce, hinj, hholes⟩ := hT
  have hc : CompactSpace (⋃ i, ⋃ k, range (Q i k)) :=
    isCompact_iff_compactSpace.mp (isCompact_iUnion_range_pieces Q)
  exact ⟨o, ι, hι, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ, hreg, honce, hinj,
    ⋃ i, ⋃ k, range (Q i k), hc,
    fun i k => subset_iUnion_of_subset i (subset_iUnion (fun k => range (Q i k)) k),
    hR _ hc (interior_iUnion_range_pieces Q hQ) hholes⟩

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **Loop topology + Runge theorem ⟹ P5.** -/
theorem p5_of_loopTopology (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (hT : P5LoopTopology d b) (hR : RungeTheorem d b J) :
    P5 d b J :=
  p5_of_p5PrivatePieces d b J hJ (p5PrivatePieces_of_loopTopology d b J hT hR)

/-- **The chain E3 + loop topology + Runge theorem ⟹ E6.** -/
theorem immersion_of_P3_loopTopology (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h3 : P3 d b J) (hT : P5LoopTopology d b)
    (hR : RungeTheorem d b J) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  immersion_of_P3_P5PrivatePieces d b J hJ h3 (p5PrivatePieces_of_loopTopology d b J hT hR)

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.noHoles_iff
#print axioms PLaplaceGenus.GNIntegrate.interior_range_path_eq_empty
#print axioms PLaplaceGenus.GNIntegrate.isCompact_iUnion_range_pieces
#print axioms PLaplaceGenus.GNIntegrate.interior_iUnion_range_pieces
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5PrivatePieces_of_loopTopology
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_loopTopology
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_P3_loopTopology
