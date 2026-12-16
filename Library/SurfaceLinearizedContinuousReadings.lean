import SurfaceDirichletCompactReadings
import SurfaceLinearizedCoefficientReadings

noncomputable section

set_option maxHeartbeats 3200000

open Filter Function Set TauCeti
open scoped NNReal ContDiff Manifold Topology BigOperators BoundedContinuousFunction

namespace PLaplaceGenus.DirichletHolder

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)

local notation "D₀" => SurfaceDirichletJets α c
local notation "E" => ChartPlane
local notation "G" => E →L[ℝ] ℝ
local notation "H" => E →L[ℝ] G
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

local instance : NormedAddCommGroup H := ContinuousLinearMap.toNormedAddCommGroup
local instance {X : Type*} [TopologicalSpace X] :
    NormedAddCommGroup (BoundedContinuousFunction X H) :=
  @BoundedContinuousFunction.instNormedAddCommGroup X H _ ContinuousLinearMap.toNormedAddCommGroup

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

include coeff in
omit [Fintype ι] in
/-- Continuous convergence of the value, gradient and Hessian fields
implies pointwise convergence of the actual residual on each open core. -/
theorem tendsto_surfaceLinearized_reading
    (hα : α ≤ 1) (p : ℝ) (z₀ : SurfaceJets α c)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D₀ →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (w̃ w) hnc) i x)
    {T : Type*} {l : Filter T} {w : T → D₀} {z : D₀}
    (h : Tendsto (fun n => surfaceDirichletContinuousReadingsL c (w n)) l
      (𝓝 (surfaceDirichletContinuousReadingsL c z)))
    (i : ι) (x : (c i).coordinateClosure) (hx : (x : E) ∈ (c i).domain) :
    Tendsto (fun n => (L (w n)).val i x) l (𝓝 ((L z).val i x)) := by
  obtain ⟨A, B, _, hAB⟩ := exists_surfaceJetLinearized_coefficientReadings c hc horient coeff hα p z₀ hnc i
  let R := SurfaceDirichletContinuousReadings c
  let P (X : R) (k t : Fin 2) := (X i).2.2 x (e k) (e t)
  let V (X : R) (k : Fin 2) := (X i).2.1 x (e k)
  let F (X : R) := (∑ k, ∑ t, A k t x * P X k t) + ∑ k, B k x * V X k
  have hH : Continuous (fun X : R => (X i).2.2 x) :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
      (continuous_snd.comp (continuous_snd.comp (continuous_apply i)))
  have hG : Continuous (fun X : R => (X i).2.1 x) :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
      (continuous_fst.comp (continuous_snd.comp (continuous_apply i)))
  have hP (k t : Fin 2) : Continuous (fun X : R => P X k t) :=
    (hH.clm_apply continuous_const).clm_apply continuous_const
  have hV (k : Fin 2) : Continuous (fun X : R => V X k) :=
    hG.clm_apply continuous_const
  have hF : Continuous F :=
    (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun t _ =>
      continuous_const.mul (hP k t)).add (continuous_finsetSum _ fun k _ =>
        continuous_const.mul (hV k))
  have hread (u : D₀) : (L u).val i x = F (surfaceDirichletContinuousReadingsL c u) := by
    rw [hL u i x hx, hAB (w̃ u) x hx]
    simp only [F, P, V, surfaceJetSecond, surfaceJetCovector, surfaceJetFirst,
      domainRead_of_mem _ _ x.property, surfaceDirichletContinuousReadingsL_apply,
      surfaceDirichletJetsToSurfaceJets_apply_reading]
  simpa only [hread, Function.comp_def] using (hF.tendsto (surfaceDirichletContinuousReadingsL c z)).comp h

#print axioms tendsto_surfaceLinearized_reading

end PLaplaceGenus.DirichletHolder
