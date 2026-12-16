import WolffDevelopingScalarAtlas
import WolffSurfaceRemainderGraphBound
import WolffWeakRemainderOverlap

noncomputable section
set_option maxHeartbeats 1600000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Assemble the actual weak nonlinear remainder on an atlas of local
branches of the same developing map. The rough input reads and all
physical coefficients are pulled from the same surface sections. -/
theorem exists_developingAtlas_weak_remainder
    {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
    {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω)
    (J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i))
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    (p : ℝ) {h K : ℝ} (hh : 0 < h) (hK : 0 ≤ K)
    (a : M → E) (c P G : (Fin 2 × Fin 2) → M → ℝ) (q : M → ℝ)
    (r s : ChartSobolevGraph Ω 4 J)
    (hLocal : ∀ i, ∃ w : ChartVector (Ω i) 3, ∃ z : AffineSobolevSpace (Ω i) 2,
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalWeightedFluxDifference h p (a ∘ A.read i)
          (fun k => c k ∘ A.read i) (fun k => P k ∘ A.read i) (fun k => G k ∘ A.read i)
          (r.val.2 i) (s.val.2 i) j) ∧
      (Wkp.value 2 z : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalAfterFlux h p (fun k => c k ∘ A.read i) (q ∘ A.read i) w ∧
      normalizedChartNorm h 2 z ≤ K *
        (normalizedChartNorm h 4 (r.val.2 i) + normalizedChartNorm h 4 (s.val.2 i)) *
        normalizedChartNorm h 4 ((r - s).val.2 i)) :
    ∃ g : M → ℝ, Measurable g ∧ ∃ v : ChartSobolevGraph Ω 2 J,
      (v.val.1 : M → ℝ) =ᵐ[μ] g ∧
      normalizedSurfaceGraphNorm h v ≤ (Real.sqrt 2 * K) *
        (normalizedSurfaceGraphNorm h r + normalizedSurfaceGraphNorm h s) *
        normalizedSurfaceGraphNorm h (r - s) ∧
      ∀ i, ∃ w : ChartVector (Ω i) 3,
        (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
          physicalWeightedFluxDifference h p (a ∘ A.read i)
            (fun k => c k ∘ A.read i) (fun k => P k ∘ A.read i) (fun k => G k ∘ A.read i)
            (r.val.2 i) (s.val.2 i) j) ∧
        physicalAfterFlux h p (fun k => c k ∘ A.read i) (q ∘ A.read i) w
          =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ A.read i := by
  let w (i : ι) := (hLocal i).choose
  let z : ChartSobolevProduct Ω 2 := fun i => (hLocal i).choose_spec.choose
  have hw (i : ι) := (hLocal i).choose_spec.choose_spec.1
  have hz (i : ι) := (hLocal i).choose_spec.choose_spec.2.1
  have hn (i : ι) := (hLocal i).choose_spec.choose_spec.2.2
  have hZ (i j : ι) : (Wkp.value 2 (z i) : E → ℝ)
      =ᵐ[(volume : Measure E).restrict (A.overlap i j)] (Wkp.value 2 (z j) : E → ℝ) := by
    let L := Measure.restrict_mono_set (volume : Measure E) (A.overlap_le_left i j)
    let R := Measure.restrict_mono_set (volume : Measure E) (A.overlap_le_right i j)
    have hAgree {F : Type} (f : M → F) : f ∘ A.read i
        =ᵐ[(volume : Measure E).restrict (A.overlap i j)] f ∘ A.read j :=
      (A.read_eq_overlap i j).mono fun x hx => congrArg f hx
    have hVal (f : ChartSobolevGraph Ω 4 J) (k : ι) :
        (Wkp.value 4 (f.val.2 k) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω k)]
          (f.val.1 : M → ℝ) ∘ A.read k := by
      have he := mem_chartSobolevGraph_iff.mp f.property k
      have hh := congrArg (fun v : ChartValue (Ω k) => (v : E → ℝ)) he
      exact hh.eventuallyEq.trans (hJ f.val.1 k)
    have hInp (f : ChartSobolevGraph Ω 4 J) :
        (Wkp.value 4 (f.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (A.overlap i j)]
          (Wkp.value 4 (f.val.2 j) : E → ℝ) :=
      Filter.EventuallyEq.trans (ae_mono L (hVal f i))
        ((hAgree (f.val.1 : M → ℝ)).trans (Filter.EventuallyEq.symm (ae_mono R (hVal f j))))
    have hW (l : Fin 2) : (Wkp.value 3 (w i l) : E → ℝ)
        =ᵐ[(volume : Measure E).restrict (A.overlap i j)] (Wkp.value 3 (w j l) : E → ℝ) := by
      have hM := physicalWeightedFluxDifference_ae_eq_on_open_overlap
        (A.overlap_le_left i j) (A.overlap_le_right i j) h p
        (a ∘ A.read i) (a ∘ A.read j) (fun k => c k ∘ A.read i) (fun k => c k ∘ A.read j)
        (fun k => P k ∘ A.read i) (fun k => P k ∘ A.read j)
        (fun k => G k ∘ A.read i) (fun k => G k ∘ A.read j)
        (r.val.2 i) (s.val.2 i) (r.val.2 j) (s.val.2 j) (hInp r) (hInp s)
        (hAgree a) (fun k => hAgree (c k)) (fun k => hAgree (P k)) (fun k => hAgree (G k)) l
      exact Filter.EventuallyEq.trans (ae_mono L (hw i l))
        (hM.trans (Filter.EventuallyEq.symm (ae_mono R (hw j l))))
    have hM := physicalAfterFlux_ae_eq_on_open_overlap (A.overlap_le_left i j) (A.overlap_le_right i j)
      h p (fun k => c k ∘ A.read i) (fun k => c k ∘ A.read j)
      (q ∘ A.read i) (q ∘ A.read j) (w i) (w j) hW (fun k => hAgree (c k)) (hAgree q)
    exact Filter.EventuallyEq.trans (ae_mono L (hz i))
      (hM.trans (Filter.EventuallyEq.symm (ae_mono R (hz j))))
  have hg₀ := exists_surfaceScalar_of_developingAtlas_readings A z hZ
  let g := hg₀.choose
  have hg := hg₀.choose_spec.1
  have hgz := hg₀.choose_spec.2
  have hv₀ := exists_surfaceGraph_nonlinear_remainder_bound
    A.patch A.read A.covers A.chartMeasure hJ hh hK r s g hg z hgz hn
  let v := hv₀.choose
  have hv := hv₀.choose_spec
  exact ⟨g, hg, v, hv.1, hv.2, fun i => ⟨w i, hw i, (hz i).symm.trans (hgz i)⟩⟩

#print axioms exists_developingAtlas_weak_remainder
end PLaplaceGenus.Wolff
