import SmoothLoopPieces

noncomputable section

open Set Function Topology TopologicalSpace CategoryTheory
open scoped Manifold Topology ContDiff

namespace PLaplaceGenus.PeriodTopology

universe u

section SmoothPieces

variable {X : Type*} [TopologicalSpace X] {a b : X}

/-- A path is represented by a finite concatenation of pieces which have
smooth constant extensions at both ends. -/
def IsConcatSmoothPieces (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] (p : Path a b) : Prop :=
  ∃ (n : ℕ) (z : Fin (n + 1) → X) (h₀ : z 0 = a) (h₁ : z (Fin.last n) = b)
    (Q : (k : Fin n) → Path (z k.castSucc) (z k.succ)),
    (∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ,E) ∞ (Q k).extend) ∧
    p = (Path.concat z Q).cast h₀.symm h₁.symm

end SmoothPieces

section Surface

open SurfaceExtension SurfaceDouble

local notation "HS" => (𝓡∂ 2)
local notation "H₂" => EuclideanHalfSpace 2
local notation "E₂" => EuclideanSpace ℝ (Fin 2)

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- The finite generators on the actual punctured double may be chosen
as paths assembled from pieces with smooth real-line extensions. -/
theorem exists_smoothPiece_generating_loops_of_puncturedDouble (d : Data M) (b : Boundary M) :
    ∃ (D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)}),
      IsCompact D.core ∧ ConnectedSpace D.core ∧
      range (front d) ⊆ D.core ∧
      range (Subtype.val ∘ retainedCylinder d b) ⊆ D.core ∧
      ∀ x : D.core,
        ∃ (ι : Type u) (_ : Finite ι)
          (γ : ι → Path (X := Punctured d b) (D.includeCore x : Punctured d b) (D.includeCore x : Punctured d b)),
          (∀ i, IsConcatSmoothPieces (X := Punctured d b) E₂ (γ i)) ∧
          Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ := by
  classical
  obtain ⟨D, hc, hconn, hfront, hcollar, hgen⟩ := exists_generating_loops_of_puncturedDouble d b
  refine ⟨D, hc, hconn, hfront, hcollar, fun x => ?_⟩
  obtain ⟨ι, hι, γ, hγ⟩ := hgen x
  let P := Punctured d b
  let : ChartedSpace E₂ P := inferInstanceAs (ChartedSpace E₂ (Punctured d b))
  let : IsManifold (𝓡 2) ∞ P := inferInstanceAs (IsManifold (𝓡 2) ∞ (Punctured d b))
  let x₀ : P := D.includeCore x
  let γ' : ι → Path x₀ x₀ := γ
  have hγ' : Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ' i⟧)) = ⊤ := hγ
  have hrep (i : ι) :
      ∃ p : Path x₀ x₀, IsConcatSmoothPieces E₂ p ∧ (γ' i).Homotopic p := by
    obtain ⟨n, z, h₀, h₁, Q, hQ, h⟩ := exists_homotopic_concat_smoothPieces E₂ (γ' i)
    exact ⟨(Path.concat z Q).cast h₀.symm h₁.symm, ⟨n, z, h₀, h₁, Q, hQ, rfl⟩, h⟩
  choose p hp hh using hrep
  refine ⟨ι, hι, p, hp, ?_⟩
  have he (i : ι) : FundamentalGroup.fromPath ⟦p i⟧ = FundamentalGroup.fromPath ⟦γ' i⟧ :=
    congrArg End.of (Path.Homotopic.Quotient.eq.mpr (hh i).symm)
  change Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦p i⟧)) = ⊤
  simpa only [he] using hγ'

end Surface

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_smoothPiece_generating_loops_of_puncturedDouble
