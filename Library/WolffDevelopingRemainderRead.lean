import WolffDevelopingScalarAtlas
import WolffPhysicalFluxCocycle
import WolffPhysicalAfterFluxLinearity

noncomputable section
set_option maxHeartbeats 1000000

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [MeasurableSpace M] [Fintype ι] {μ : Measure M}
variable {Ω : ι → Opens E} {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}

/-- The graph value and each Euclidean chart value represent the same
physical scalar. Thus equality of all chart values determines the graph. -/
theorem developingAtlas_graph_eq_of_chart_eq
    (A : DevelopingScalarAtlas μ Ω)
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    {k : ℕ} {u v : ChartSobolevGraph Ω k J}
    (he : ∀ i, u.val.2 i = v.val.2 i) : u = v := by
  apply Subtype.ext
  apply Prod.ext
  · apply Lp.ext
    have hLoc (i : ι) : (u.val.1 : M → ℝ) =ᵐ[μ.restrict (A.patch i)] (v.val.1 : M → ℝ) := by
      rw [← (A.chartMeasure i).map_eq]
      apply (ae_map_iff (A.chartMeasure i).aemeasurable
        (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable (Lp.stronglyMeasurable _).measurable)).2
      have hreadU := mem_chartSobolevGraph_iff.mp u.property i
      have hreadV := mem_chartSobolevGraph_iff.mp v.property i
      have hmid := congrArg (Wkp.value k) (he i)
      have hUV := (hreadU.symm.trans hmid).trans hreadV
      have hAE : (J i u.val.1 : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)] (J i v.val.1 : E → ℝ) :=
        (congrArg (fun f : ChartValue (Ω i) => (f : E → ℝ)) hUV).eventuallyEq
      exact (hJ u.val.1 i).symm.trans (hAE.trans (hJ v.val.1 i))
    have hCov : μ ≤ μ.restrict (⋃ i, A.patch i) := by
      rw [Set.eq_univ_of_univ_subset A.covers, Measure.restrict_univ]
    have hUnion : (u.val.1 : M → ℝ) =ᵐ[μ.restrict (⋃ i, A.patch i)] (v.val.1 : M → ℝ) :=
      (ae_restrict_iUnion_iff _ _).2 hLoc
    exact ae_mono hCov hUnion
  · exact funext he

/-- The scalar graph produced by the actual rough weighted flux remainder
and its weak postprocessor on each developing chart. -/
def DevelopingRemainderRead (A : DevelopingScalarAtlas μ Ω) (p h : ℝ)
    (a : M → E) (c P G : (Fin 2 × Fin 2) → M → ℝ) (q : M → ℝ)
    (r s : ChartSobolevGraph Ω 4 J) (v : ChartSobolevGraph Ω 2 J) : Prop :=
  ∀ i, ∃ w : ChartVector (Ω i) 3,
    (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      physicalWeightedFluxDifference h p (a ∘ A.read i)
        (fun k => c k ∘ A.read i) (fun k => P k ∘ A.read i)
        (fun k => G k ∘ A.read i) (r.val.2 i) (s.val.2 i) j) ∧
    (Wkp.value 2 (v.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      physicalAfterFlux h p (fun k => c k ∘ A.read i) (q ∘ A.read i) w

theorem DevelopingRemainderRead.unique
    {A : DevelopingScalarAtlas μ Ω}
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    {p h : ℝ} {a : M → E} {c P G : (Fin 2 × Fin 2) → M → ℝ} {q : M → ℝ}
    {r s : ChartSobolevGraph Ω 4 J} {u v : ChartSobolevGraph Ω 2 J}
    (hu : DevelopingRemainderRead A p h a c P G q r s u)
    (hv : DevelopingRemainderRead A p h a c P G q r s v) : u = v := by
  apply developingAtlas_graph_eq_of_chart_eq A hJ
  intro i
  let U := (hu i).choose
  let V := (hv i).choose
  have hU := (hu i).choose_spec.1
  have hV := (hv i).choose_spec.1
  have hu' := (hu i).choose_spec.2
  have hv' := (hv i).choose_spec.2
  have hUV : U = V := funext fun j => Wkp.ext 3 (Lp.ext ((hU j).trans (hV j).symm))
  have hpost := congrArg (physicalAfterFlux h p (fun k => c k ∘ A.read i) (q ∘ A.read i)) hUV
  exact Wkp.ext 2 (Lp.ext (hu'.trans (hpost.eventuallyEq.trans hv'.symm)))

private theorem chartValue_sub_ae {O : Opens E} (k : ℕ)
    (u v : AffineSobolevSpace O k) :
    (Wkp.value k (u - v) : E → ℝ) =ᵐ[(volume : Measure E).restrict O]
      fun x => Wkp.value k u x - Wkp.value k v x := by
  have h := congrArg (fun w : ChartValue O => (w : E → ℝ)) (Wkp.value_sub k u v)
  exact h.eventuallyEq.trans (Lp.coeFn_sub (Wkp.value k u) (Wkp.value k v))

omit [Fintype ι] in
theorem DevelopingRemainderRead.sub
    {A : DevelopingScalarAtlas μ Ω}
    {p h : ℝ} {a : M → E} {c P G : (Fin 2 × Fin 2) → M → ℝ} {q : M → ℝ}
    {r s t : ChartSobolevGraph Ω 4 J} {u v : ChartSobolevGraph Ω 2 J}
    (hu : DevelopingRemainderRead A p h a c P G q r t u)
    (hv : DevelopingRemainderRead A p h a c P G q s t v) :
    DevelopingRemainderRead A p h a c P G q r s (u - v) := by
  intro i
  let U := (hu i).choose
  let V := (hv i).choose
  have hU := (hu i).choose_spec.1
  have hV := (hv i).choose_spec.1
  have hu' := (hu i).choose_spec.2
  have hv' := (hv i).choose_spec.2
  refine ⟨U - V, ?_, ?_⟩
  · intro j
    change (Wkp.value 3 (U j - V j) : E → ℝ) =ᵐ[_] _
    filter_upwards [chartValue_sub_ae 3 (U j) (V j), hU j, hV j]
      with x hx hU' hV'
    change Wkp.value 3 (U j) x = _ at hU'
    change Wkp.value 3 (V j) x = _ at hV'
    exact hx.trans ((congrArg₂ (· - ·) hU' hV').trans
      (physicalWeightedFluxDifference_sub h p (a ∘ A.read i)
        (fun k => c k ∘ A.read i) (fun k => P k ∘ A.read i) (fun k => G k ∘ A.read i)
        (r.val.2 i) (s.val.2 i) (t.val.2 i) j x))
  · change (Wkp.value 2 (u.val.2 i - v.val.2 i) : E → ℝ) =ᵐ[_] _
    filter_upwards [chartValue_sub_ae 2 (u.val.2 i) (v.val.2 i), hu', hv',
      physicalAfterFlux_sub_ae h p (fun k => c k ∘ A.read i) (q ∘ A.read i) U V]
      with x hx hu'' hv'' hsub
    exact hx.trans ((congrArg₂ (· - ·) hu'' hv'').trans hsub.symm)

#print axioms DevelopingRemainderRead.unique
#print axioms DevelopingRemainderRead.sub
end PLaplaceGenus.Wolff
