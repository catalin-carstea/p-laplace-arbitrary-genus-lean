import ShiftedFlatHalfBallSobolevMorrey
import PlanarContinuousWeakJet

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Set Filter TopologicalSpace MeasureTheory TauCeti
open scoped NNReal ENNReal ContDiff Topology

namespace PLaplaceGenus

open DirichletHolder

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A scalar W⁴,² field on the planar half-ball has a genuine C²,α closed-core jet
for every exponent α in (0,1). The jet value agrees almost everywhere with the
given Sobolev field. -/
theorem exists_shiftedFlatHalfBall_jet_of_W4 {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (k : Fin 2) (c : E) (hc : c k = 0) {r : ℝ} (hr : 0 < r)
    (u : Wkp volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2 4) :
    ∃ J : dirichletGraph (F := ℝ) α (shiftedFlatHalfBallCore k c r) (shiftedFlatHalfBallOpen k c r) ∅,
      domainRead (shiftedFlatHalfBallCore k c r) (⇑J.val.1) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
        (Wkp.value 4 u : E → ℝ) := by
  let Ω : Opens E := ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩
  let S := shiftedFlatHalfBallCore k c r
  let μ := (volume : Measure E).restrict (Ω : Set E)
  have hs : (Ω : Set E) ⊆ S := shiftedFlatHalfBallOpen_subset_core k c r
  obtain ⟨M, hM⟩ := exists_shiftedFlatHalfBall_sobolevMorreyL hα hα1 k c hc hr
  have hRep (v : Wkp volume Ω 2 2) :
      domainRead S (M v) =ᵐ[μ] (Wkp.value 2 v : E → ℝ) := by
    filter_upwards [hM v, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hΩx
    rw [domainRead_of_mem _ _ (hs hΩx)]
    exact hx hΩx
  choose du hdu using fun i : Fin 2 => Wkp.exists_hasWeakLineDerivOn_value 3 u (b i)
  choose du₂ hdu₂ using fun i j : Fin 2 => Wkp.exists_hasWeakLineDerivOn_value 2 (du i) (b j)
  let uM := M (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u))
  let dM (i : Fin 2) := M (Wkp.lowerOrder 2 (du i))
  let hessM (i j : Fin 2) := M (du₂ i j)
  have hU : domainRead S uM =ᵐ[μ] (Wkp.value 4 u : E → ℝ) := by
    simpa only [uM, Wkp.value_succ] using hRep (Wkp.lowerOrder 2 (Wkp.lowerOrder 3 u))
  have hD (i : Fin 2) : domainRead S (dM i) =ᵐ[μ] (Wkp.value 3 (du i) : E → ℝ) := by
    simpa only [dM, Wkp.value_succ] using hRep (Wkp.lowerOrder 2 (du i))
  obtain ⟨J, hJ⟩ := exists_planarDirichletJet_of_weak_coordinateFields hs ∅ uM dM hessM
    (fun _ hx => (notMem_empty _ hx).elim)
    (fun i => ((hdu i).congr_ae hU.symm).congr_ae_deriv (hD i).symm)
    (fun i j => ((hdu₂ i j).congr_ae (hD i).symm).congr_ae_deriv (hRep (du₂ i j)).symm)
  refine ⟨J, ?_⟩
  rw [hJ]
  exact hU

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_shiftedFlatHalfBall_jet_of_W4
