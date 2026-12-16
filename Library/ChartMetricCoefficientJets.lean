import ChartCoefficientJets
import HolderMetricFirstJets

noncomputable section

set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

open Filter Set Matrix TauCeti
open scoped NNReal Topology Matrix

namespace PLaplaceGenus.DirichletHolder

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {s : Set E}

local notation "J" => chartCoefficientJets α s
local notation "H" => HolderSpace α s ℝ
local notation "M" T => Matrix (Fin 2) (Fin 2) T

/-- The scalar value of a coefficient jet on its core. -/
def chartCoefficientRead (a : J) : E → ℝ := domainRead s a.val.1.toBoundedContinuousFunction

/-- The entrywise metric represented by a matrix of coefficient jets. -/
def chartMetricCoefficientRead (A : M J) (x : E) : Mat₂ :=
  Matrix.of fun i j => chartCoefficientRead (A i j) x

@[simp] theorem chartCoefficientRead_of_mem (a : J) {x : E} (hx : x ∈ s) :
    chartCoefficientRead a x = a.val.1 ⟨x, hx⟩ := by
  rw [chartCoefficientRead, domainRead_of_mem _ _ hx, HolderSpace.toBoundedContinuousFunction_apply]

/-- Actual closed-core coefficient jets give analytic Hölder fields for the
inverse metric and weighted density and their ordinary directional
derivatives on the open core. -/
theorem exists_chartMetricCoefficientJets_analytic
    [Nonempty s] (e : Fin 2 → E) (A : W → M J) (a : W → J) (w₀ : W)
    (hA : ∀ i j, AnalyticAt ℝ (fun w => A w i j) w₀) (ha : AnalyticAt ℝ a w₀)
    {m : ℝ} (hm : 0 < m) (hmA : ∀ x : s, m ≤ (chartMetricCoefficientRead (A w₀) x).det) :
    ∃ (C B : W → M H) (DC DB : W → Fin 2 → M H),
      (∀ i j, AnalyticAt ℝ (fun w => C w i j) w₀) ∧
      (∀ i j, AnalyticAt ℝ (fun w => B w i j) w₀) ∧
      (∀ k i j, AnalyticAt ℝ (fun w => DC w k i j) w₀) ∧
      (∀ k i j, AnalyticAt ℝ (fun w => DB w k i j) w₀) ∧
      ∀ᶠ w in 𝓝 w₀,
        (∀ x : s, ∀ i j, C w i j x = (chartMetricCoefficientRead (A w) x)⁻¹ i j ∧
          B w i j x = chartCoefficientRead (a w) x *
            Real.sqrt (chartMetricCoefficientRead (A w) x).det * (chartMetricCoefficientRead (A w) x)⁻¹ i j) ∧
        ∀ (x : s), (x : E) ∈ interior s → ∀ i j,
          let inv := domainRead s (C w i j)
          let weighted := domainRead s (B w i j)
          DifferentiableAt ℝ inv (x : E) ∧ DifferentiableAt ℝ weighted (x : E) ∧
            ∀ k, DC w k i j x = fderiv ℝ inv (x : E) (e k) ∧
              DB w k i j x = fderiv ℝ weighted (x : E) (e k) := by
  let g (w : W) : M H := Matrix.of fun i j => chartCoefficientValueL (A w i j)
  let dg (w : W) (k : Fin 2) : M H := Matrix.of fun i j => chartCoefficientPartialL (e k) (A w i j)
  let wσ (w : W) : H := chartCoefficientValueL (a w)
  let dwσ (w : W) (k : Fin 2) : H := chartCoefficientPartialL (e k) (a w)
  have hg (w : W) (x : s) :
      Matrix.of (fun i j => g w i j x) = chartMetricCoefficientRead (A w) x := by
    ext i j
    simp [g, chartMetricCoefficientRead, chartCoefficientRead_of_mem, x.2]
  obtain ⟨C, B, DC, DB, hC, hB, hDC, hDB, hRead⟩ :=
    exists_holder_metricFirstJets_analytic (E := E) g dg wσ dwσ w₀
      (fun i j => ((chartCoefficientValueL (α := α) (s := s)).analyticAt _).comp (hA i j))
      (fun k i j => ((chartCoefficientPartialL (α := α) (s := s) (e k)).analyticAt _).comp (hA i j))
      ((chartCoefficientValueL (α := α) (s := s)).analyticAt _ |>.comp ha)
      (fun k => ((chartCoefficientPartialL (α := α) (s := s) (e k)).analyticAt _).comp ha)
      hm (fun x => hg w₀ x ▸ hmA x)
  refine ⟨C, B, DC, DB, hC, hB, hDC, hDB, ?_⟩
  filter_upwards [hRead] with w hw
  have hvalues (x : s) :
      0 < (chartMetricCoefficientRead (A w) x).det ∧
      ∀ i j, C w i j x = (chartMetricCoefficientRead (A w) x)⁻¹ i j ∧
        B w i j x = chartCoefficientRead (a w) x *
          Real.sqrt (chartMetricCoefficientRead (A w) x).det * (chartMetricCoefficientRead (A w) x)⁻¹ i j := by
    simpa only [hg w x, wσ, chartCoefficientValueL_apply, chartCoefficientRead_of_mem _ x.2]
      using And.intro (hw x).1 (hw x).2.1
  refine ⟨fun x => (hvalues x).2, ?_⟩
  intro x hx i j inv weighted
  let G := chartMetricCoefficientRead (A w)
  let d := Matrix.of fun l j => (A w l j).val.2 x
  let dσ := (a w).val.2 x
  let σ := chartCoefficientRead (a w)
  have hG (i j : Fin 2) : HasFDerivAt (fun y => G y i j) (d i j) (x : E) :=
    chartCoefficient_hasFDerivAt (A w i j) hx
  have hσ : HasFDerivAt σ dσ (x : E) := chartCoefficient_hasFDerivAt (a w) hx
  have hdet : (G x).det ≠ 0 := (hvalues x).1.ne'
  have heInv : inv =ᶠ[𝓝 (x : E)] fun y => (G y)⁻¹ i j := by
    filter_upwards [isOpen_interior.eventually_mem hx] with y hy
    rw [show inv y = C w i j ⟨y, interior_subset hy⟩ from domainRead_of_mem _ _ (interior_subset hy)]
    exact ((hvalues ⟨y, interior_subset hy⟩).2 i j).1
  have heB : weighted =ᶠ[𝓝 (x : E)] fun y => σ y * Real.sqrt (G y).det * (G y)⁻¹ i j := by
    filter_upwards [isOpen_interior.eventually_mem hx] with y hy
    rw [show weighted y = B w i j ⟨y, interior_subset hy⟩ from domainRead_of_mem _ _ (interior_subset hy)]
    exact ((hvalues ⟨y, interior_subset hy⟩).2 i j).2
  have hdI := (hasFDerivAt_chartMetricInverse hG hdet i j).congr_of_eventuallyEq heInv
  have hdB := (hasFDerivAt_chartMetricWeightedInverse hG hσ hdet i j).congr_of_eventuallyEq heB
  refine ⟨hdI.differentiableAt, hdB.differentiableAt, ?_⟩
  intro k
  rw [hdI.fderiv, hdB.fderiv]
  have h := (hw x).2.2 k d dσ (e k)
    (fun l j => chartCoefficientPartialL_apply (e k) (A w l j) x)
    (chartCoefficientPartialL_apply (e k) (a w) x) i j
  simpa only [hg w x, G, σ, wσ, chartCoefficientValueL_apply, chartCoefficientRead_of_mem _ x.2]
    using h

#print axioms exists_chartMetricCoefficientJets_analytic

end PLaplaceGenus.DirichletHolder
