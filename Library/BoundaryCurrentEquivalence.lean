import Mathlib.Topology.Algebra.Module.Equiv.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace PLaplaceGenus

variable {V W X Y : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
  [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y]

/-- Transport a trace datum, its bulk witness, and the corresponding
boundary current through equivalences preserving the traces and pairings. -/
theorem boundaryCurrent_witness_iff_of_equiv
    (E : V ≃L[ℝ] W) (D : X ≃L[ℝ] Y)
    (T : V →L[ℝ] X) (S : W →L[ℝ] Y)
    (F : V → V → ℝ) (G : W → W → ℝ)
    (htrace : ∀ u, D (T u) = S (E u))
    (hflux : ∀ u w, F u w = G (E u) (E w))
    (f : X) (u : V) (Λ : X →L[ℝ] ℝ) :
    (T u = f ∧ ∀ w, Λ (T w) = F u w) ↔
      (S (E u) = D f ∧ ∀ z,
        (Λ.comp D.symm.toContinuousLinearMap) (S z) = G (E u) z) := by
  have htest (w : V) :
      (Λ.comp D.symm.toContinuousLinearMap) (S (E w)) = Λ (T w) := by
    change Λ (D.symm (S (E w))) = Λ (T w)
    rw [← htrace w, D.symm_apply_apply]
  constructor
  · rintro ⟨hu, hF⟩
    refine ⟨(htrace u).symm.trans (congrArg D hu), ?_⟩
    intro z
    obtain ⟨w, rfl⟩ := E.surjective z
    rw [htest w, hF w, hflux u w]
  · rintro ⟨hu, hG⟩
    refine ⟨D.injective ((htrace u).trans hu), ?_⟩
    intro w
    rw [← htest w, hG (E w), hflux u w]

#print axioms boundaryCurrent_witness_iff_of_equiv

end PLaplaceGenus
