import ClosedHolderJets

noncomputable section

open Set
open scoped BoundedContinuousFunction NNReal

namespace PLaplaceGenus.DirichletHolder

variable {ι E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Finite collections of closed chart cores, with derivatives on their interiors
and possible value constraints on the boundary. -/
abbrev ChartJets (α : ℝ≥0) (K : ι → Set E) (B : (i : ι) → Set (K i)) :=
  (i : ι) → dirichletGraph (F := F) α (K i) (interior (K i)) (B i)

/-- Closed-core point evaluation is bounded for the full jet norm. -/
def chartJetEval (α : ℝ≥0) (K : ι → Set E) (B : (i : ι) → Set (K i))
    (i : ι) (x : K i) : ChartJets (F := F) α K B →L[ℝ] F :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp
      ((dirichletGraph (F := F) α (K i) (interior (K i)) (B i)).subtypeL.comp
        (ContinuousLinearMap.proj i)))

@[simp] theorem chartJetEval_apply (α : ℝ≥0) (K : ι → Set E)
    (B : (i : ι) → Set (K i)) (i : ι) (x : K i) (J : ChartJets (F := F) α K B) :
    chartJetEval α K B i x J = (J i).val.1 x := rfl

/-- Chart values give a single function when their evaluations agree at every overlap.
The comparison maps need only send chart points to the underlying common point. -/
def compatibleChartJets (α : ℝ≥0) (K : ι → Set E) (B : (i : ι) → Set (K i))
    (loc : (i : ι) → K i → M) : Submodule ℝ (ChartJets (F := F) α K B) :=
  ⨅ (i : ι) (j : ι) (x : K i) (y : K j) (_ : loc i x = loc j y),
    (chartJetEval (F := F) α K B i x - chartJetEval α K B j y).ker

theorem mem_compatibleChartJets_iff {α : ℝ≥0} {K : ι → Set E}
    {B : (i : ι) → Set (K i)} {loc : (i : ι) → K i → M} {J : ChartJets (F := F) α K B} :
    J ∈ compatibleChartJets α K B loc ↔
      ∀ i j x y, loc i x = loc j y → (J i).val.1 x = (J j).val.1 y := by
  simp [compatibleChartJets, sub_eq_zero]

theorem isClosed_compatibleChartJets (α : ℝ≥0) (K : ι → Set E)
    (B : (i : ι) → Set (K i)) (loc : (i : ι) → K i → M) :
    IsClosed (compatibleChartJets (F := F) α K B loc : Set (ChartJets (F := F) α K B)) := by
  change IsClosed {J | J ∈ compatibleChartJets (F := F) α K B loc}
  simp only [mem_compatibleChartJets_iff, Set.ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun x =>
    isClosed_iInter fun y => isClosed_iInter fun _ => ?_
  exact isClosed_eq (chartJetEval α K B i x).continuous (chartJetEval α K B j y).continuous

/-- A finite atlas gives a Banach space of compatible chart jets. -/
instance completeSpace_compatibleChartJets [Fintype ι] [CompleteSpace F] (α : ℝ≥0)
    (K : ι → Set E) (B : (i : ι) → Set (K i)) (loc : (i : ι) → K i → M) :
    CompleteSpace (compatibleChartJets (F := F) α K B loc) :=
  (isClosed_compatibleChartJets α K B loc).completeSpace_coe

/-- A covering collection of compatible chart values represents a unique global function. -/
theorem existsUnique_globalChartValue {α : ℝ≥0} {K : ι → Set E}
    {B : (i : ι) → Set (K i)} {loc : (i : ι) → K i → M}
    (J : compatibleChartJets (F := F) α K B loc)
    (hcover : ∀ z : M, ∃ i x, loc i x = z) :
    ∃! u : M → F, ∀ i x, u (loc i x) = (J.val i).val.1 x := by
  classical
  have hpre (z : M) : ∃ p : Σ i, K i, loc p.1 p.2 = z := by
    obtain ⟨i, x, h⟩ := hcover z
    exact ⟨⟨i, x⟩, h⟩
  let point (z : M) := (hpre z).choose
  have hpoint (z : M) : loc (point z).1 (point z).2 = z := (hpre z).choose_spec
  let u (z : M) := (J.val (point z).1).val.1 (point z).2
  have hj := mem_compatibleChartJets_iff.mp J.property
  refine ⟨u, fun i x => hj _ _ _ _ (hpoint (loc i x)), ?_⟩
  intro v hv
  funext z
  exact (congrArg v (hpoint z)).symm.trans (hv _ _)

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.isClosed_compatibleChartJets
#print axioms PLaplaceGenus.DirichletHolder.existsUnique_globalChartValue
