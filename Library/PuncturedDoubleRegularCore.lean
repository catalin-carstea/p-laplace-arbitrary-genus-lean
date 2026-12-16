import PuncturedDoubleCompactCore
import ChartDiskPuncturedEnd
import ChartDiskRegularCore

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.PeriodTopology

open SurfaceExtension SurfaceDouble

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [Nonempty (Boundary M)]

namespace ChartDisk

variable {X : Type*} [TopologicalSpace X] {p : X} {V : Set X}

theorem puncturedEnd_eq_compl_range_includeCore (D : ChartDisk p V) :
    D.puncturedEnd = (range D.includeCore)ᶜ := by
  ext z
  constructor
  · intro hz h
    obtain ⟨q, rfl⟩ := h
    exact q.property hz
  · intro hz
    by_contra h
    exact hz ⟨⟨z.val, h⟩, Subtype.ext rfl⟩

end ChartDisk

/-- An actual regular compact core of the punctured double, containing
the original front and the retained signed collar. The deleted end is
connected and its closure is noncompact in the punctured surface. -/
theorem exists_regularCompactCore_of_puncturedDouble (d : Data M) (b : Boundary M) :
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
      IsConnected (range D.includeCore)ᶜ ∧ ¬ IsCompact (closure ((range D.includeCore)ᶜ)) := by
  have hp : signedTime d (backPoint d b) < -(d.a / 4) := by
    rw [backPoint_time]
    linarith [d.width_pos]
  let V : Set (Space d) := {z | signedTime d z < -(d.a / 4)}
  have hV : IsOpen V := isOpen_lt (continuous_signedTime d) continuous_const
  have hpV : backPoint d b ∈ V := hp
  obtain ⟨D, hchart, hwide⟩ := exists_chartDisk_with_margin hV hpV
  obtain ⟨F, hF, hcore, _, hreg⟩ := D.exists_regularCoreDefiningFunction hchart hwide
  let : ConnectedSpace ↑({backPoint d b}ᶜ : Set (Space d)) :=
    inferInstanceAs (ConnectedSpace (Punctured d b))
  have hsurj : Surjective D.retractCore := by
    intro x
    exact ⟨D.includeCore x, congrFun (congrArg (fun f : C(D.core,D.core) ↦ ⇑f)
      D.retractCore_includeCore) x⟩
  have hconn : IsConnected (range D.retractCore) := isConnected_range D.retractCore.continuous
  rw [hsurj.range_eq] at hconn
  refine ⟨D, F, D.isCompact_core, connectedSpace_iff_univ.mpr hconn, ?_, ?_, hcore, hF, hreg,
    D.retractCore_includeCore, ⟨D.coreHomotopy⟩, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    apply D.keptOutside
    change ¬ d.f x < -(d.a / 4)
    linarith [d.nonneg x, d.width_pos]
  · rintro _ ⟨q, rfl⟩
    apply D.keptOutside
    change ¬ signedTime d (retainedCylinder d b q).val < -(d.a / 4)
    rw [retainedCylinder_time]
    exact not_lt_of_ge q.property.2.1.le
  · have h := D.isConnected_puncturedEnd
    rw [D.puncturedEnd_eq_compl_range_includeCore] at h
    exact h
  · have h := D.not_isCompact_closure_puncturedEnd
    rw [D.puncturedEnd_eq_compl_range_includeCore] at h
    exact h

end PLaplaceGenus.PeriodTopology

#print axioms PLaplaceGenus.PeriodTopology.exists_regularCompactCore_of_puncturedDouble
