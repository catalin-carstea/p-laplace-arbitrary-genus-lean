import WolffDevelopingRemainderRead

noncomputable section

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Convert the glued physical scalar and its weak chart readings to the
chart-valued formulation of a remainder graph. -/
theorem DevelopingRemainderRead.of_surfaceScalar
    {M ι : Type*} [MeasurableSpace M] {μ : Measure M} {Ω : ι → Opens E}
    {A : DevelopingScalarAtlas μ Ω} {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    (hJ : ∀ (f : Lp ℝ 2 μ) i, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ A.read i)
    {p h : ℝ} {a : M → E} {c P G : (Fin 2 × Fin 2) → M → ℝ} {q : M → ℝ}
    {r s : ChartSobolevGraph Ω 4 J} {v : ChartSobolevGraph Ω 2 J} {g : M → ℝ}
    (hvg : (v.val.1 : M → ℝ) =ᵐ[μ] g)
    (hW : ∀ i, ∃ w : ChartVector (Ω i) 3,
      (∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
        physicalWeightedFluxDifference h p (a ∘ A.read i)
          (fun k => c k ∘ A.read i) (fun k => P k ∘ A.read i) (fun k => G k ∘ A.read i)
          (r.val.2 i) (s.val.2 i) j) ∧
      physicalAfterFlux h p (fun k => c k ∘ A.read i) (q ∘ A.read i) w
        =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ A.read i) :
    DevelopingRemainderRead A p h a c P G q r s v := by
  intro i
  let w := (hW i).choose
  have hw := (hW i).choose_spec.1
  have hWv := (hW i).choose_spec.2
  refine ⟨w, hw, ?_⟩
  have hvgMap : (v.val.1 : M → ℝ) =ᵐ[Measure.map (A.read i) ((volume : Measure E).restrict (Ω i))] g := by
    rw [(A.chartMeasure i).map_eq]
    exact ae_mono Measure.restrict_le_self hvg
  have hvgRead : (v.val.1 : M → ℝ) ∘ A.read i
      =ᵐ[(volume : Measure E).restrict (Ω i)] g ∘ A.read i :=
    ae_of_ae_map (A.chartMeasure i).aemeasurable hvgMap
  have he := mem_chartSobolevGraph_iff.mp v.property i
  have hread : (Wkp.value 2 (v.val.2 i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (J i v.val.1 : E → ℝ) := (congrArg (fun f : ChartValue (Ω i) => (f : E → ℝ)) he).eventuallyEq
  exact hread.trans ((hJ v.val.1 i).trans (hvgRead.trans hWv.symm))

#print axioms DevelopingRemainderRead.of_surfaceScalar
end PLaplaceGenus.Wolff
