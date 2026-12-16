import GNP5Preimage
import GNP5Closure

/-!
# Gunning–Narasimhan E5 on the compact double: the two open inputs over a planar set

Fix `F : S → ℂ` continuous, open and proper, for instance the finite part of a meromorphic
function on the compact double whose only pole is the puncture
(`GNChain.exists_open_proper_holomorphic_doubleJ`). This file splits P5 into two premises about
this `F` only.

* `GNChain.RungeOverPreimages d b J F` (**analytic input**): `RungeOn` on every `F⁻¹ L`, `L ⊆ ℂ`
  compact with empty interior and no holes. It follows from the general Mergelyan theorem
  `GNChain.RungeTheorem` (`rungeOverPreimages_of_rungeTheorem`, by
  `runge_hypotheses_preimage`), but only preimages are needed. There the branched covering
  `F : F⁻¹ L → L` brings the problem down to planar approximation on `L` (Tau Ceti has planar
  Runge, `TauCeti.IsFilledIn.exists_differentiableOn_norm_sub_lt`) plus a local analysis at the
  finitely many branch points.
* `GNChain.P5LoopsOver d b F` (**topological input**): some compact `L ⊆ ℂ` with empty interior
  and no holes, and based smooth-piece loops in `F⁻¹ L` that generate `π₁(S)` and own two private
  regular points each.
* `GNChain.p5_of_loopsOver_rungeOver`: these two inputs for one `F` give P5.
* `GNChain.p5_of_doubleJ_over`: on the compact double it suffices that the two inputs hold for
  every holomorphic, open, proper `F`. Such an `F` exists by Riemann–Roch.
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension

section Over

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **Analytic input over `F`.** Runge–Mergelyan on the preimages `F⁻¹ L` of compact planar
sets `L` with empty interior and no holes: every continuous function on `F⁻¹ L` is a uniform
limit of restrictions of `doubleJ`-holomorphic functions on `S`. -/
def RungeOverPreimages (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (F : Punctured d b → ℂ) : Prop :=
  ∀ L : Set ℂ, IsCompact L → interior L = ∅ → NoHoles L →
    ∀ (_ : CompactSpace (F ⁻¹' L)), RungeOn (doubleJ b J) (F ⁻¹' L)

/-- **Topological input over `F`.** A compact `L ⊆ ℂ` with empty interior and no holes, and based
loops of smooth pieces inside `F⁻¹ L` that generate `π₁(S)`, each with two private regular
points (as in `P5LoopTopology`). -/
def P5LoopsOver (d : Data M) (b : Boundary M) (F : Punctured d b → ℂ) : Prop :=
  ∃ L : Set ℂ, IsCompact L ∧ interior L = ∅ ∧ NoHoles L ∧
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
      ∀ i k, range (Q i k) ⊆ F ⁻¹' L

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- The Mergelyan theorem `RungeTheorem` implies the analytic input over any continuous open
proper `F`. -/
theorem rungeOverPreimages_of_rungeTheorem (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    {F : Punctured d b → ℂ} (hFc : Continuous F) (hFo : IsOpenMap F)
    (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L)) (hR : RungeTheorem d b J) :
    RungeOverPreimages d b J F := by
  intro L hLc hLi hLh hc
  obtain ⟨-, hKi, hKh⟩ := runge_hypotheses_preimage d b hFc hFo hFp hLc hLi hLh
  exact hR _ hc hKi hKh

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **P5 from the two inputs over one `F`.** -/
theorem p5_of_loopsOver_rungeOver (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) {F : Punctured d b → ℂ}
    (hFp : ∀ L, IsCompact L → IsCompact (F ⁻¹' L))
    (hT : P5LoopsOver d b F) (hR : RungeOverPreimages d b J F) : P5 d b J := by
  obtain ⟨L, hLc, hLi, hLh, o, ι, hι, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ, hreg, honce, hinj,
    hsub⟩ := hT
  have hc : CompactSpace (F ⁻¹' L) := isCompact_iff_compactSpace.mp (hFp L hLc)
  exact p5_of_p5PrivatePieces d b J hJ ⟨o, ι, hι, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ, hreg,
    honce, hinj, F ⁻¹' L, hc, hsub, hR L hLc hLi hLh hc⟩

end Over

section CompactDouble

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **P5 on the compact double from the inputs over holomorphic proper maps.** If for every
`doubleJ`-holomorphic, open, proper `F : S → ℂ` the topological and analytic inputs hold, then
P5 holds. Such an `F` exists by Riemann–Roch (`exists_open_proper_holomorphic_doubleJ`). -/
theorem p5_of_doubleJ_over (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (h : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) →
      P5LoopsOver d b F ∧ RungeOverPreimages d b J F) :
    P5 d b J := by
  obtain ⟨F, hF, hFo, hFp⟩ := exists_open_proper_holomorphic_doubleJ d b J hJ
  obtain ⟨hT, hR⟩ := h F hF hFo hFp
  exact p5_of_loopsOver_rungeOver d b J hJ hFp hT hR

/-- **The immersion on the compact double from I1 and the two inputs over `F`.** P3 from the
`∂̄` input I1 (`GNHolForm.GNChain.p3_of_I1`), and P5 from `p5_of_doubleJ_over`. -/
theorem immersion_of_I1_over (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (h1 : GNNonvanishing.DbarFrameSolvable (doubleJ b J))
    (h : ∀ F : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) F → IsOpenMap F →
      (∀ L, IsCompact L → IsCompact (F ⁻¹' L)) →
      P5LoopsOver d b F ∧ RungeOverPreimages d b J F) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  immersion_of_P3_P5 d b J hJ (GNHolForm.GNChain.p3_of_I1 d b J hJ h1)
    (p5_of_doubleJ_over d b J hJ h)

end CompactDouble

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.GNChain.rungeOverPreimages_of_rungeTheorem
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_loopsOver_rungeOver
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_doubleJ_over
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_I1_over
