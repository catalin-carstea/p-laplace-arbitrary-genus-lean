import CoreMorsePerturbation
import TauCeti.Geometry.Manifold.Morse.CWModel
import PuncturedDoubleRegularCore

noncomputable section

open Set Function Topology TauCeti Topology.CWComplex
open scoped Manifold ContDiff Topology ContinuousMap

namespace PLaplaceGenus.PeriodTopology

universe u

/-- A finite CW model, with a specified equivalence and the dimension bound on its cells. -/
structure BoundedFiniteCWModel (Y : Type u) [TopologicalSpace Y] (dimension : ℕ) where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [cw : CWComplex (univ : Set carrier)]
  finite : RelCWComplex.Finite (univ : Set carrier)
  equivalence : carrier ≃ₕ Y
  noHighCells : ∀ n, dimension < n → IsEmpty (cell (univ : Set carrier) n)

variable {E H : Type*} {X : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [Nonempty X]
  [ChartedSpace H X] [IsManifold I ∞ X]

/-- The exact regular compact sublevel has a finite CW model of dimension at most
the ambient dimension. Start the Morse bands at an empty sublevel. -/
theorem exists_boundedFiniteCWModel_regularSublevel
    (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯)
    (hreg : ∀ x, f x = 0 → mfderiv I 𝓘(ℝ) f x ≠ 0) :
    Nonempty (BoundedFiniteCWModel {x | f x ≤ 0} (Module.finrank ℝ E)) := by
  obtain ⟨g, hgm, hgreg, hsame, _⟩ := exists_morse_same_regularSublevel f hreg
  obtain ⟨x, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
    g.contMDiff.continuous.continuousOn
  let a := min (g x) 0 - 1
  have ha : a ≤ 0 := (sub_le_self _ zero_le_one).trans (min_le_right ..)
  have halt (y : X) : a < g y := by
    calc
      a < min (g x) 0 := sub_lt_self _ zero_lt_one
      _ ≤ g x := min_le_left ..
      _ ≤ g y := hmin (mem_univ y)
  have haReg : IsRegularValue I 𝓘(ℝ) g a := by
    intro y hy
    exact ((halt y).ne hy.symm).elim
  have hempty : IsEmpty {y : X | g y ≤ a} :=
    ⟨fun y => (halt y).not_ge y.property⟩
  have hcompact : IsCompact (g ⁻¹' Icc a 0) :=
    (isClosed_Icc.preimage g.contMDiff.continuous).isCompact
  obtain ⟨W, hT, hH, hCW, _, e, hfin, _, _, _, ec, _⟩ :=
    hgm.exists_finite_cwComplex_extension_homotopyEquiv_sublevel
      ha hcompact haReg hgreg PEmpty.{u+1} Homeomorph.empty.toHomotopyEquiv
  refine ⟨{ carrier := W
            topology := hT
            hausdorff := hH
            cw := hCW
            finite := hfin
            equivalence := e.trans (Homeomorph.setCongr hsame).toHomotopyEquiv
            noHighCells := ?_ }⟩
  intro n hn
  refine ⟨fun j => ?_⟩
  rcases ec n j with k | q
  · exact (map n k 0).elim
  · exact (manifoldMorseIndex_le_finrank.trans_lt hn).ne q.property.2

section Surface

open SurfaceExtension SurfaceDouble

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- A regular compact core of the actual punctured double, with its finite
two-dimensional CW model and its relative deformation retraction. -/
theorem exists_boundedFiniteCWModel_of_puncturedDouble (d : Data M) (b : Boundary M) :
    ∃ (D : ChartDisk (backPoint d b) {z | signedTime d z < -(d.a / 4)})
      (F : Space d → ℝ),
      IsCompact D.core ∧ ConnectedSpace D.core ∧
      range (front d) ⊆ D.core ∧
      range (Subtype.val ∘ retainedCylinder d b) ⊆ D.core ∧
      D.core = {z | 0 ≤ F z} ∧ ContMDiff (𝓡 2) 𝓘(ℝ) ∞ F ∧
      (∀ z, F z = 0 → mfderiv (𝓡 2) 𝓘(ℝ) F z ≠ 0) ∧
      D.retractCore.comp D.includeCore = ContinuousMap.id _ ∧
      Nonempty ((ContinuousMap.id (Punctured d b)).HomotopyRel
        (D.includeCore.comp D.retractCore) (range D.includeCore)) ∧
      Nonempty (BoundedFiniteCWModel D.core 2) := by
  obtain ⟨D, F, hcompact, hconn, hfront, hcollar, hcore, hF, hreg, hretract, hrel, _, _⟩ :=
    exists_regularCompactCore_of_puncturedDouble d b
  refine ⟨D, F, hcompact, hconn, hfront, hcollar, hcore, hF, hreg, hretract, hrel, ?_⟩
  let f : C^∞⟮𝓡 2, Space d; 𝓘(ℝ), ℝ⟯ := ⟨fun z => -F z, hF.neg⟩
  have hfreg (z : Space d) (hz : f z = 0) : mfderiv (𝓡 2) 𝓘(ℝ) f z ≠ 0 := by
    change -F z = 0 at hz
    change mfderiv (𝓡 2) 𝓘(ℝ) (-F) z ≠ 0
    rw [mfderiv_neg]
    exact neg_ne_zero.mpr (hreg z (neg_eq_zero.mp hz))
  have hsame : {z | f z ≤ 0} = D.core := by
    rw [hcore]
    ext z
    change -F z ≤ 0 ↔ 0 ≤ F z
    exact neg_nonpos
  obtain ⟨model⟩ := exists_boundedFiniteCWModel_regularSublevel f hfreg
  let : TopologicalSpace model.carrier := model.topology
  exact ⟨{ carrier := model.carrier
           topology := model.topology
           hausdorff := model.hausdorff
           cw := model.cw
           finite := model.finite
           equivalence := model.equivalence.trans (Homeomorph.setCongr hsame).toHomotopyEquiv
           noHighCells := fun n hn => model.noHighCells n (by simpa using hn) }⟩

end Surface

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_boundedFiniteCWModel_regularSublevel

#print axioms PLaplaceGenus.PeriodTopology.exists_boundedFiniteCWModel_of_puncturedDouble
