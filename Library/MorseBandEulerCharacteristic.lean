import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType

noncomputable section

open Function Set Topology Topology.RelCWComplex TauCeti
open scoped ContDiff Manifold

universe u

namespace PLaplaceGenus

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A regular compact Morse band starting below the range gives the
Euler characteristic of the upper sublevel as its signed critical count. -/
theorem exists_finiteCWType_eulerChar_of_empty_lower_morseBand
    {f : M → ℝ} (hf : IsMorse I f) {a b : ℝ} (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b)
    (hempty : f ⁻¹' Iic a = ∅) :
    ∃ hCW : FiniteCWType {x : M | f x ≤ b},
      @eulerChar {x : M | f x ≤ b} _ hCW =
        ∑ᶠ n : ℕ, (-1 : ℤ)^n * Nat.card
          {x ∈ criticalPoints I f ∩ f ⁻¹' Ioc a b | manifoldMorseIndex I f x = n} := by
  have : IsEmpty {x : M | f x ≤ a} := ⟨fun x => by
    have hx : (x : M) ∈ f ⁻¹' Iic a := x.property
    rw [hempty] at hx
    exact hx⟩
  obtain ⟨W, _, _, _, _, e, hfinite, _, _, _, hcells, _⟩ :=
    hf.exists_finite_cwComplex_extension_homotopyEquiv_sublevel
      hab hcompact ha hb PEmpty.{u+1} Homeomorph.empty.toHomotopyEquiv
  let _ := hfinite
  let E := e.symm.trans (Homeomorph.Set.univ W).symm.toHomotopyEquiv
  let hCW := E.finiteCWType
  refine ⟨hCW,?_⟩
  rw [eulerChar_eq_cwEulerChar E, cwEulerChar_def]
  apply finsum_congr
  intro n
  have : IsEmpty (cell (univ : Set PEmpty.{u+1}) n) := ⟨fun k => (map n k 0).elim⟩
  rw [Nat.card_congr ((hcells n).trans (Equiv.emptySum _ _))]

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_finiteCWType_eulerChar_of_empty_lower_morseBand
