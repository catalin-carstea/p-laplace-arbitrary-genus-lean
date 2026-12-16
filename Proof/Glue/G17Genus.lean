import Proof.Glue.G17Components
import Topology.SurfaceCapNativeGenus

/-!
# The topological conjunct of Theorem 1.7

From a collar extension datum `d` and an orientation `o` of `M`, using the checked
`Data.exists_eulerChar_eq_genus_cappedSurface`: `M` has finite CW type and for every smooth
capping datum `e`, `-χ(M) = 2 g(M ∪_e discs) + b - 2`, where `b` is the number of reference
boundary circles `γ`.
-/

noncomputable section

open Set Function Topology TauCeti
open scoped Manifold ContDiff

namespace PLaplaceGenus.Genus17

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

/-- The reference boundary circles, as curves in the boundary. -/
def boundaryCurve {κ : Type} (γ : κ → ℝ → M) (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (k : κ) (t : ℝ) : (𝓡∂ 2).boundary M :=
  ⟨γ k t, hγboundary k t⟩

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] [IsManifold (𝓡∂ 2) ∞ M] in
theorem continuous_boundaryCurve {κ : Type} (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k))
    (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M) (k : κ) :
    Continuous (boundaryCurve γ hγboundary k) :=
  (hγ k).continuous.subtype_mk _

/-- The genus conjunct. -/
theorem exists_finiteCW_genus (d : SurfaceExtension.Data M)
    (o : Manifold.Orientation (𝓡∂ 2) M (Fin 2))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (𝓡∂ 2).boundary M)
    (hγinj : ∀ k k' t t', γ k t = γ k' t' → k = k' ∧ ∃ n : ℤ, t' = t + n)
    (hγcover : ∀ y ∈ (𝓡∂ 2).boundary M, ∃ k t, γ k t = y) :
    ∃ hCW : FiniteCWType M,
      ∀ e : ConnectedComponents ((𝓡∂ 2).boundary M) → C(Circle, (𝓡∂ 2).boundary M),
        (∀ i, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (e i)) → (∀ i, Injective (e i)) →
        Pairwise (fun i j => Disjoint (range (e i)) (range (e j))) → (⋃ i, range (e i)) = univ →
        -(@eulerChar M _ hCW) =
          2 * (surfaceGenus (BoundaryCappedSpace SurfaceExtension.capBoundaryInclusion e) : ℤ) +
            Fintype.card κ - 2 := by
  let β := boundaryCurve γ hγboundary
  have hβ := continuous_boundaryCurve γ hγ hγboundary
  have hper : ∀ k t, β k (t + 1) = β k t := fun k t => Subtype.ext (hγperiodic k t)
  have hinj : ∀ k k' t t', β k t = β k' t' → k = k' :=
    fun k k' t t' h => (hγinj k k' t t' (congrArg Subtype.val h)).1
  have hcover : ∀ y, ∃ k t, β k t = y := by
    intro y
    obtain ⟨k, t, h⟩ := hγcover y.1 y.2
    exact ⟨k, t, Subtype.ext h⟩
  have hfin := finite_components β hβ hper hinj hcover
  let _ : Fintype (ConnectedComponents ((𝓡∂ 2).boundary M)) := Fintype.ofFinite _
  have hcard := card_components β hβ hper hinj hcover
  obtain ⟨hCW, -⟩ := d.exists_morseEulerCharacteristic
  refine ⟨hCW, fun e hl he hd hc => ?_⟩
  obtain ⟨hM, hχ⟩ := d.exists_eulerChar_eq_genus_cappedSurface e he hd hc hl o
  have hχ' : @eulerChar M _ hCW = @eulerChar M _ hM := rfl
  rw [hχ', hχ]
  rw [hcard]
  ring

end PLaplaceGenus.Genus17
