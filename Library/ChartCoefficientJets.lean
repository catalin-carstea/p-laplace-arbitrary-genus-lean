import SurfaceJetsFromSmooth
import Proof.InteriorAnalyticSupplement.TauCeti.Analysis.Holder.Algebra

noncomputable section

set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

open Filter Set TauCeti
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace PLaplaceGenus.DirichletHolder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "G" => E →L[ℝ] ℝ

/-- Bounded Hölder value and first derivative on a closed chart core. -/
abbrev ChartCoefficientFields (α : ℝ≥0) (s : Set E) :=
  HolderSpace α s ℝ × HolderSpace α s G

/-- The stored first derivative is the ordinary derivative on the open core.
Uniform limits of both stored Hölder fields preserve this condition. -/
def chartCoefficientJets (α : ℝ≥0) (s : Set E) :
    Submodule ℝ (ChartCoefficientFields α s) where
  carrier := {a | ∀ x ∈ interior s,
    HasFDerivAt (domainRead s a.1.toBoundedContinuousFunction)
      (domainRead s a.2.toBoundedContinuousFunction x) x}
  zero_mem' := by
    intro x _
    simpa only [Prod.fst_zero, Prod.snd_zero, HolderSpace.toBoundedContinuousFunction_zero,
      FunLike.coe_zero, domainRead_zero, Pi.zero_apply] using hasFDerivAt_zero (𝕜 := ℝ) (F := ℝ) x
  add_mem' := by
    intro a b ha hb x hx
    change HasFDerivAt (domainRead s
      ((HolderSpace.toBoundedContinuousFunctionCLM) (a.1 + b.1)))
      (domainRead s ((HolderSpace.toBoundedContinuousFunctionCLM) (a.2 + b.2)) x) x
    simp only [map_add, FunLike.coe_add, domainRead_add, Pi.add_apply]
    exact (ha x hx).add (hb x hx)
  smul_mem' := by
    intro r a ha x hx
    change HasFDerivAt (domainRead s
      ((HolderSpace.toBoundedContinuousFunctionCLM) (r • a.1)))
      (domainRead s ((HolderSpace.toBoundedContinuousFunctionCLM) (r • a.2)) x) x
    simp only [map_smul, FunLike.coe_smul, domainRead_smul]
    rw [domainRead_of_mem _ _ (interior_subset hx)]
    have h := (ha x hx).const_smul r
    rw [domainRead_of_mem _ _ (interior_subset hx)] at h
    exact h

theorem isClosed_chartCoefficientJets (α : ℝ≥0) (s : Set E) :
    IsClosed (chartCoefficientJets α s : Set (ChartCoefficientFields α s)) := by
  let B (a : ChartCoefficientFields α s) : (s →ᵇ ℝ) × (s →ᵇ G) :=
    (a.1.toBoundedContinuousFunction, a.2.toBoundedContinuousFunction)
  have hB : Continuous B :=
    (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp continuous_fst).prodMk
      (HolderSpace.toBoundedContinuousFunctionCLM.continuous.comp continuous_snd)
  exact (isClosed_domainDerivativeGraph (Y := ℝ) s isOpen_interior interior_subset id
    uniformContinuous_id).preimage hB

instance completeSpace_chartCoefficientJets (α : ℝ≥0) (s : Set E) :
    CompleteSpace (chartCoefficientJets α s) :=
  (isClosed_chartCoefficientJets α s).completeSpace_coe

variable {α : ℝ≥0} {s : Set E}
local notation "J" => chartCoefficientJets α s

/-- Bounded value projection in the closed chart norm. -/
def chartCoefficientValueL : J →L[ℝ] HolderSpace α s ℝ :=
  (ContinuousLinearMap.fst ℝ _ _).comp (chartCoefficientJets α s).subtypeL

/-- Bounded projection to a directional first derivative. -/
def chartCoefficientPartialL (v : E) : J →L[ℝ] HolderSpace α s ℝ :=
  ((ContinuousLinearMap.apply ℝ ℝ).compHolder₂ (HolderSpace.const v)).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (chartCoefficientJets α s).subtypeL)

@[simp] theorem chartCoefficientValueL_apply (a : J) :
    chartCoefficientValueL a = a.val.1 := rfl

@[simp] theorem chartCoefficientPartialL_apply (v : E) (a : J) (x : s) :
    chartCoefficientPartialL v a x = a.val.2 x v := rfl

theorem chartCoefficient_hasFDerivAt (a : J) {x : E} (hx : x ∈ interior s) :
    HasFDerivAt (domainRead s a.val.1.toBoundedContinuousFunction)
      (a.val.2 ⟨x, interior_subset hx⟩) x := by
  simpa only [domainRead_of_mem _ _ (interior_subset hx), HolderSpace.toBoundedContinuousFunction_apply]
    using a.property x hx

/-- Constant data have zero first derivative in every chart. -/
def chartCoefficientConst (r : ℝ) : J := by
  refine ⟨(HolderSpace.const r, 0), ?_⟩
  intro x hx
  have hn := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  have he : domainRead s (HolderSpace.const (α := α) r).toBoundedContinuousFunction =ᶠ[𝓝 x]
      (fun _ => r) := by
    filter_upwards [hn] with y hy
    rw [domainRead_of_mem _ _ hy, HolderSpace.toBoundedContinuousFunction_apply, HolderSpace.const_apply]
  have h := (hasFDerivAt_const (𝕜 := ℝ) r x).congr_of_eventuallyEq he
  simpa only [HolderSpace.toBoundedContinuousFunction_zero, FunLike.coe_zero,
    domainRead_zero, Pi.zero_apply] using h

@[simp] theorem chartCoefficientConst_value (r : ℝ) (x : s) :
    (chartCoefficientConst (α := α) r : J).val.1 x = r := HolderSpace.const_apply r x

/-- A (C^2) coefficient on a compact convex core belongs to the closed
first-order Hölder coefficient graph. -/
def chartCoefficientOfContDiffOn
    (hs : IsCompact s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f s) (hα : α ≤ 1) : J := by
  let fv := holderOfContDiffOnCompactConvex hs hc (hf.of_le (by decide)) hα
  let gder := fderivWithin ℝ f s
  have hG : ContDiffOn ℝ 1 gder s := hf.fderivWithin (uniqueDiffOn_convex hc hi) (by decide)
  let gv := holderOfContDiffOnCompactConvex hs hc hG hα
  refine ⟨(fv, gv), ?_⟩
  intro x hx
  have hxs : x ∈ s := interior_subset hx
  have hsn := mem_of_superset (isOpen_interior.mem_nhds hx) interior_subset
  change HasFDerivAt (domainRead s fv.toBoundedContinuousFunction)
    (domainRead s gv.toBoundedContinuousFunction x) x
  rw [domainRead_of_mem _ _ hxs, HolderSpace.toBoundedContinuousFunction_apply,
    holderOfContDiffOnCompactConvex_apply]
  exact ((hf.differentiableOn (by decide) x hxs).hasFDerivWithinAt.hasFDerivAt
    hsn).congr_of_eventuallyEq
      (Filter.mem_of_superset hsn fun y hy => by
        change domainRead s fv.toBoundedContinuousFunction y = f y
        rw [domainRead_of_mem _ _ hy, HolderSpace.toBoundedContinuousFunction_apply,
          holderOfContDiffOnCompactConvex_apply])

@[simp] theorem chartCoefficientOfContDiffOn_value
    (hs : IsCompact s) (hc : Convex ℝ s) (hi : (interior s).Nonempty)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f s) (hα : α ≤ 1) (x : s) :
    (chartCoefficientOfContDiffOn hs hc hi hf hα).val.1 x = f x := rfl

#print axioms isClosed_chartCoefficientJets
#print axioms chartCoefficient_hasFDerivAt

end PLaplaceGenus.DirichletHolder
