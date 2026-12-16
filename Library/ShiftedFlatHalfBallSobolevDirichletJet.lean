import FlatContinuousZeroTrace
import ShiftedFlatHalfBallSobolevFourJet

noncomputable section

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 165000

open Filter Function Set Metric TopologicalSpace MeasureTheory TauCeti
open scoped NNReal ENNReal ContDiff Topology

namespace PLaplaceGenus

open DirichletHolder

local notation "E" => EuclideanSpace ℝ (Fin 2)

def coordinateHalfSpace (k : Fin 2) : Opens E :=
  ⟨{x | 0 < x k}, isOpen_lt continuous_const (flatCoordinateL k).continuous⟩

/-- A planar W⁴,² field agreeing with a global zero-trace half-space field
has a genuine C²,α Dirichlet jet on the local half-ball. -/
theorem exists_shiftedFlatHalfBall_dirichletJet_of_W4 {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (k : Fin 2) (c : E) (hc : c k = 0) {r : ℝ} (hr : 0 < r)
    (u : Wkp volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2 4)
    (w : W1p0 volume (coordinateHalfSpace k) 2)
    (hw : (Wkp.value 4 u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
      (W1p.value w.val : E → ℝ)) :
    ∃ J : dirichletGraph (F := ℝ) α (shiftedFlatHalfBallCore k c r) (shiftedFlatHalfBallOpen k c r)
        {x | (x : E) ∈ ball c r ∧ (x : E) k = 0},
      domainRead (shiftedFlatHalfBallCore k c r) (⇑J.val.1) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
        (Wkp.value 4 u : E → ℝ) := by
  let P := WithLp 2 (ℝ × ℝ)
  let H : Opens P := normalHalfSpace 0
  let z := Complex.orthonormalBasisOneI.repr.symm
  let e : E ≃ₗᵢ[ℝ] P := z.trans
    (if k = 0 then Complex.equivRealProdL2 else Complex.equivRealProdL2Swap)
  have hfst (x : E) : (e x).fst = x k := by
    fin_cases k
    · change (z x).re = x 0
      simp [z, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_re]
    · change (z x).im = x 1
      simp [z, Complex.orthonormalBasisOneI_repr_symm_apply, Complex.mul_im]
  have hfsts (x : P) : (e.symm x) k = x.fst := by
    rw [← hfst, e.apply_symm_apply]
  let g := e.symm.toAffineIsometryEquiv
  have hH : (H : Set P) = g ⁻¹' (coordinateHalfSpace k : Set E) := by
    ext x
    change 0 < x.fst ↔ 0 < (e.symm x) k
    rw [hfsts]
  let w' := W1p.compAffineIsometryEquivL g hH w.val
  have hw' : w' ∈ w1p0Submodule volume H 2 :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule g hH w.property
  obtain ⟨J, hJ⟩ := exists_shiftedFlatHalfBall_jet_of_W4 hα hα1 k c hc hr u
  let S := shiftedFlatHalfBallCore k c r
  let O := shiftedFlatHalfBallOpen k c r
  let f := domainRead S (⇑J.val.1)
  let V := ball (e c) r
  have hVs : (H : Set P) ∩ V = g ⁻¹' O := by
    ext x
    change (0 < x.fst ∧ dist x (e c) < r) ↔
      dist (e.symm x) c < r ∧ 0 < (e.symm x) k
    rw [hfsts, ← e.dist_map (e.symm x) c, e.apply_symm_apply, and_comm]
  have hMap : MapsTo g ({x : P | 0 ≤ x.fst} ∩ V) S := by
    intro x hx
    refine ⟨?_, ?_⟩
    · change dist (e.symm x) c ≤ r
      rw [← e.dist_map, e.apply_symm_apply]
      exact le_of_lt hx.2
    · change 0 ≤ (e.symm x) k
      rw [hfsts]
      exact hx.1
  have hfc : ContinuousOn (f ∘ g) ({x : P | 0 ≤ x.fst} ∩ V) :=
    (continuousOn_domainRead S J.val.1).comp g.continuous.continuousOn hMap
  have hmp : MeasurePreserving g (volume.restrict ((H : Set P) ∩ V)) (volume.restrict O) :=
    hVs ▸ g.measurePreserving.restrict_preimage (isOpen_shiftedFlatHalfBallOpen k c r).measurableSet
  have hv : (W1p.value w' : P → ℝ) =ᵐ[volume.restrict ((H : Set P) ∩ V)] f ∘ g := by
    have hval : (W1p.value w' : P → ℝ) =ᵐ[volume.restrict ((H : Set P) ∩ V)]
        (W1p.value w.val : E → ℝ) ∘ g := ae_restrict_of_ae_restrict_of_subset inter_subset_left
      (W1p.value_compAffineIsometryEquivL_ae g hH w.val)
    exact hval.trans (hmp.quasiMeasurePreserving.ae_eq_comp (hw.symm.trans hJ.symm))
  refine ⟨⟨J.val, J.property.1, J.property.2.1, ?_⟩, hJ⟩
  intro x hx
  have hxV : e x.val ∈ V := by simpa only [V, mem_ball, e.dist_map] using hx.1
  have hz : (e x.val).fst = 0 := (hfst _).trans hx.2
  have hz' := flat_continuous_value_eq_zero_of_localAgreement isOpen_ball hfc ⟨w', hw'⟩ hv hxV hz
  change f (e.symm (e x.val)) = 0 at hz'
  rw [e.symm_apply_apply] at hz'
  change domainRead S J.val.1 x.val = 0 at hz'
  rw [domainRead_of_mem S J.val.1 x.property] at hz'
  exact hz' 

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_shiftedFlatHalfBall_dirichletJet_of_W4
