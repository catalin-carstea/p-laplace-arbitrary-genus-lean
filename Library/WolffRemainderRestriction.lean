import WolffDevelopingRemainderRead
import WolffWeakRemainderOverlap

noncomputable section
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Vol" => (volume : Measure E)

private theorem physicalRemainder_restrict
    {Ω U : Opens E} (hΩ : Ω ≤ U) (h p : ℝ)
    (a a₀ : E → E) (c c₀ P P₀ G G₀ : (Fin 2 × Fin 2) → E → ℝ) (q q₀ : E → ℝ)
    (r s : ChartH U 4) (r₀ s₀ : ChartH Ω 4)
    (w : ChartVector U 3) (v : ChartH U 2) (v₀ : ChartH Ω 2)
    (hr : (Wkp.value 4 r₀ : E → ℝ) =ᵐ[(Vol).restrict Ω] (Wkp.value 4 r : E → ℝ))
    (hs : (Wkp.value 4 s₀ : E → ℝ) =ᵐ[(Vol).restrict Ω] (Wkp.value 4 s : E → ℝ))
    (hv : (Wkp.value 2 v₀ : E → ℝ) =ᵐ[(Vol).restrict Ω] (Wkp.value 2 v : E → ℝ))
    (ha : a =ᵐ[(Vol).restrict Ω] a₀)
    (hc : ∀ j, c j =ᵐ[(Vol).restrict Ω] c₀ j)
    (hP : ∀ j, P j =ᵐ[(Vol).restrict Ω] P₀ j)
    (hG : ∀ j, G j =ᵐ[(Vol).restrict Ω] G₀ j)
    (hq : q =ᵐ[(Vol).restrict Ω] q₀)
    (hw : ∀ j, (Wkp.value 3 (w j) : E → ℝ) =ᵐ[(Vol).restrict U]
      physicalWeightedFluxDifference h p a c P G r s j)
    (hp : (Wkp.value 2 v : E → ℝ) =ᵐ[(Vol).restrict U] physicalAfterFlux h p c q w) :
    ∃ w₀ : ChartVector Ω 3,
      (∀ j, (Wkp.value 3 (w₀ j) : E → ℝ) =ᵐ[(Vol).restrict Ω]
        physicalWeightedFluxDifference h p a₀ c₀ P₀ G₀ r₀ s₀ j) ∧
      (Wkp.value 2 v₀ : E → ℝ) =ᵐ[(Vol).restrict Ω] physicalAfterFlux h p c₀ q₀ w₀ := by
  let w₀ : ChartVector Ω 3 := fun j => Wkp.restrictL hΩ 3 (w j)
  have hval (j : Fin 2) :
      (Wkp.value 3 (w₀ j) : E → ℝ) =ᵐ[(Vol).restrict Ω] (Wkp.value 3 (w j) : E → ℝ) :=
    Wkp.value_restrictL_ae hΩ 3 (w j)
  have hself : Ω ≤ Ω := le_rfl
  refine ⟨w₀, fun j => ?_, ?_⟩
  · exact (hval j).trans (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hΩ (hw j))
      (physicalWeightedFluxDifference_ae_eq_on_open_overlap hΩ hself h p
        a a₀ c c₀ P P₀ G G₀ r s r₀ s₀ hr.symm hs.symm ha hc hP hG j))
  · exact hv.trans (Filter.EventuallyEq.trans
      (ae_restrict_of_ae_restrict_of_subset hΩ hp)
      (physicalAfterFlux_ae_eq_on_open_overlap hΩ hself h p c c₀ q q₀ w w₀
        (fun j => (hval j).symm) hc hq))

/-- Restrict the same ambient remainder read, including its weak derivatives,
to a matched open piece of every developing sheet. -/
theorem DevelopingRemainderRead.restrict
    {M Y ι : Type*} [MeasurableSpace M] [MeasurableSpace Y]
    {μ : Measure M} {ν : Measure Y} {Ω U : ι → Opens E}
    {A : DevelopingScalarAtlas μ Ω} {B : DevelopingScalarAtlas ν U}
    {J : ∀ i, Lp ℝ 2 μ →L[ℝ] ChartValue (Ω i)}
    {L : ∀ i, Lp ℝ 2 ν →L[ℝ] ChartValue (U i)}
    (hΩ : ∀ i, Ω i ≤ U i) (f : M → Y)
    (hread : ∀ i, EqOn (B.read i) (f ∘ A.read i) (Ω i))
    {p h : ℝ} {a : Y → E} {c P G : (Fin 2 × Fin 2) → Y → ℝ} {q : Y → ℝ}
    {r s : ChartSobolevGraph U 4 L} {v : ChartSobolevGraph U 2 L}
    {r₀ s₀ : ChartSobolevGraph Ω 4 J} {v₀ : ChartSobolevGraph Ω 2 J}
    (hr : ∀ i, (Wkp.value 4 (r₀.val.2 i) : E → ℝ) =ᵐ[(Vol).restrict (Ω i)]
      (Wkp.value 4 (r.val.2 i) : E → ℝ))
    (hs : ∀ i, (Wkp.value 4 (s₀.val.2 i) : E → ℝ) =ᵐ[(Vol).restrict (Ω i)]
      (Wkp.value 4 (s.val.2 i) : E → ℝ))
    (hv : ∀ i, (Wkp.value 2 (v₀.val.2 i) : E → ℝ) =ᵐ[(Vol).restrict (Ω i)]
      (Wkp.value 2 (v.val.2 i) : E → ℝ))
    (hR : DevelopingRemainderRead B p h a c P G q r s v) :
    DevelopingRemainderRead A p h (a ∘ f) (fun k => c k ∘ f)
      (fun k => P k ∘ f) (fun k => G k ∘ f) (q ∘ f) r₀ s₀ v₀ := by
  intro i
  have hcomp {F : Type} (g : Y → F) :
      g ∘ B.read i =ᵐ[(Vol).restrict (Ω i)] (g ∘ f) ∘ A.read i :=
    (ae_restrict_mem (Ω i).isOpen.measurableSet).mono fun x hx => congrArg g (hread i hx)
  let w := (hR i).choose
  have hw := (hR i).choose_spec.1
  have hpost := (hR i).choose_spec.2
  exact physicalRemainder_restrict (hΩ i) h p
    (a ∘ B.read i) ((a ∘ f) ∘ A.read i)
    (fun k => c k ∘ B.read i) (fun k => (c k ∘ f) ∘ A.read i)
    (fun k => P k ∘ B.read i) (fun k => (P k ∘ f) ∘ A.read i)
    (fun k => G k ∘ B.read i) (fun k => (G k ∘ f) ∘ A.read i)
    (q ∘ B.read i) ((q ∘ f) ∘ A.read i)
    (r.val.2 i) (s.val.2 i) (r₀.val.2 i) (s₀.val.2 i) w (v.val.2 i) (v₀.val.2 i)
    (hr i) (hs i) (hv i) (hcomp a) (fun k => hcomp (c k)) (fun k => hcomp (P k))
    (fun k => hcomp (G k)) (hcomp q) hw hpost

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.DevelopingRemainderRead.restrict
