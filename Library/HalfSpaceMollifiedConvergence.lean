import HalfSpaceMollifiedGraph
import TranslateExtensionIdentification
open MeasureTheory Set TauCeti TopologicalSpace Filter
open scoped ENNReal Topology
namespace PLaplaceGenus

/-- At a fixed inward shift, canonical graphs formed from the three mollified fields
converge in the full W²,² graph norm as the bump radius tends to zero. -/
theorem halfSpace_mollified_graph_tendsto {I : Type*} {l : Filter I} (a t : ℝ) (ht : 0 ≤ t)
    (u : Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2)
    (phi : I → ContDiffBump (0 : MollifierNormalPlane))
    (hphi : Tendsto (fun i => (phi i).rOut) l (𝓝 0))
    (v : I → Wkp (volume : Measure MollifierNormalPlane) (normalHalfSpace (E := ℝ) a) 2 2)
    (hv : ∀ i, Wkp.value 2 (v i) =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)]
      fun x => Wkp.smoothField (phi i) (Wkp.value 2 u) (x + WithLp.toLp 2 (t, (0 : ℝ))))
    (hg : ∀ i, Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (v i)) =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)]
      fun x => Wkp.smoothField (phi i) (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) (x + WithLp.toLp 2 (t, (0 : ℝ))))
    (hH : ∀ i, Wkp.iteratedGradient 1 (v i) =ᵐ[volume.restrict (normalHalfSpace (E := ℝ) a)]
      fun x => Wkp.smoothField (phi i) (Wkp.iteratedGradient 1 u) (x + WithLp.toLp 2 (t, (0 : ℝ)))) :
    Tendsto v l (𝓝 (translateH2 (halfSpace_inward_maps a t ht) u)) := by
  let h := WithLp.toLp 2 (t, (0 : ℝ))
  let w := translateH2 (halfSpace_inward_maps a t ht) u
  have hw := translateH2_components_zeroExtension (halfSpace_inward_maps a t ht) u
  apply (Wkp.tendsto_iff_lowerOrder_iteratedGradient 1).2
  constructor
  · apply (Wkp.tendsto_iff_lowerOrder_iteratedGradient 0).2
    constructor
    · have hh := shifted_smoothField_tendsto (by norm_num) phi hphi (Wkp.value 2 u) h
        (fun i => Wkp.value 2 (v i)) hv
      convert hh using 1
      · funext i
        rw [Wkp.value_succ, Wkp.value_succ, Wkp.value_zero]
      · apply congrArg
        apply Lp.ext
        exact hw.1.trans (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).symm
    · have hh := shifted_smoothField_tendsto (by norm_num) phi hphi
        (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u)) h
        (fun i => Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (v i))) hg
      convert hh using 1
      apply congrArg
      apply Lp.ext
      exact hw.2.1.trans (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).symm
  · have hh := shifted_smoothField_tendsto (by norm_num) phi hphi (Wkp.iteratedGradient 1 u) h
      (fun i => Wkp.iteratedGradient 1 (v i)) hH
    convert hh using 1
    apply congrArg
    apply Lp.ext
    exact hw.2.2.trans (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).symm

#print axioms halfSpace_mollified_graph_tendsto
end PLaplaceGenus
