import SurfaceHolderRange
import ClosedSubmoduleAnalysis

noncomputable section

open Filter Function Set TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

variable {ι E M W : Type*} [MetricSpace E] [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {α : ℝ≥0} {K : ι → Set E} (loc : (i : ι) → K i → M)
  (R : (i : ι) → W → HolderSpace α (K i) ℝ) (w₀ : W)

omit [Fintype ι] [NormedSpace ℝ W] in
/-- Pointwise overlap compatibility is precisely the condition for a family of
chart residuals to be locally represented in the global Hölder range. -/
theorem exists_compatibleChartHolderLift_iff :
    (∃ F : W → compatibleChartHolder α K loc, ∀ᶠ w in 𝓝 w₀, ∀ i, (F w).val i = R i w) ↔
      ∀ᶠ w in 𝓝 w₀, ∀ i j x y, loc i x = loc j y → R i w x = R j w y := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    filter_upwards [hF] with w hw
    simpa only [hw] using (mem_compatibleChartHolder_iff.mp (F w).property)
  · intro hc
    let r (w : W) : ChartHolder α K := fun i => R i w
    let F (w : W) : compatibleChartHolder α K loc :=
      if h : r w ∈ compatibleChartHolder α K loc then ⟨r w, h⟩ else 0
    refine ⟨F, ?_⟩
    filter_upwards [hc] with w hw i
    have h : r w ∈ compatibleChartHolder α K loc := mem_compatibleChartHolder_iff.mpr hw
    simp only [F, dite_eq_left h, r]

/-- An analytic global residual germ exists exactly when each chart residual
is analytic and the chart values agree on overlaps near the reference point. -/
theorem exists_analyticAt_compatibleChartHolderLift_iff :
    (∃ F : W → compatibleChartHolder α K loc,
      AnalyticAt ℝ F w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ i, (F w).val i = R i w) ↔
      (∀ i, AnalyticAt ℝ (R i) w₀) ∧
        (∀ᶠ w in 𝓝 w₀, ∀ i j x y, loc i x = loc j y → R i w x = R j w y) := by
  constructor
  · rintro ⟨F, ha, hF⟩
    refine ⟨fun i => ?_, (exists_compatibleChartHolderLift_iff loc R w₀).mp ⟨F, hF⟩⟩
    let ev := (ContinuousLinearMap.proj i).comp (compatibleChartHolder α K loc).subtypeL
    exact ((ev.analyticAt _).comp ha).congr (hF.mono fun w hw => hw i)
  · rintro ⟨ha, hc⟩
    obtain ⟨F, hF⟩ := (exists_compatibleChartHolderLift_iff loc R w₀).mpr hc
    have hEq : (fun w i => R i w) =ᶠ[𝓝 w₀] fun w => (F w).val :=
      hF.mono fun w hw => (funext hw).symm
    exact ⟨F, analyticAt_closedSubmodule_subtype _ (isClosed_compatibleChartHolder α K loc)
      ((AnalyticAt.pi ha).congr hEq), hF⟩

/-- If the chart derivatives exist and the chart residuals agree nearby, the
global residual has their assembled derivative in the compatible subspace. -/
theorem exists_hasFDerivAt_compatibleChartHolderLift
    (D : (i : ι) → W →L[ℝ] HolderSpace α (K i) ℝ)
    (hd : ∀ i, HasFDerivAt (R i) (D i) w₀)
    (hc : ∀ᶠ w in 𝓝 w₀, ∀ i j x y, loc i x = loc j y → R i w x = R j w y) :
    ∃ (F : W → compatibleChartHolder α K loc) (L : W →L[ℝ] compatibleChartHolder α K loc),
      HasFDerivAt F L w₀ ∧
      (compatibleChartHolder α K loc).subtypeL.comp L = ContinuousLinearMap.pi D ∧
      ∀ᶠ w in 𝓝 w₀, ∀ i, (F w).val i = R i w := by
  obtain ⟨F, hF⟩ := (exists_compatibleChartHolderLift_iff loc R w₀).mpr hc
  have hEq : (fun w => (F w).val) =ᶠ[𝓝 w₀] fun w i => R i w :=
    hF.mono fun w hw => funext hw
  have hD := (hasFDerivAt_pi.mpr hd).congr_of_eventuallyEq hEq
  have h := hasFDerivAt_closedSubmodule_subtype (compatibleChartHolder α K loc)
    (isClosed_compatibleChartHolder α K loc) hD
  dsimp only at h
  exact ⟨F, _, h, rfl, hF⟩

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_compatibleChartHolderLift_iff
#print axioms PLaplaceGenus.DirichletHolder.exists_analyticAt_compatibleChartHolderLift_iff
#print axioms PLaplaceGenus.DirichletHolder.exists_hasFDerivAt_compatibleChartHolderLift

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {ι M W : Type*} [Fintype ι] [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (c : ι → RelativelyCompactSurfaceChart M) {α : ℝ≥0}

/-- A surface residual has an analytic global Hölder germ exactly when the chart
residuals are analytic and agree on the open interior overlaps near the base
point. The cover extends the agreement to the closed chart cores. -/
theorem exists_analyticAt_surfaceHolderResidual_iff
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (R : (i : ι) → W → HolderSpace α (c i).coordinateClosure ℝ) (w₀ : W) :
    (∃ F : W → SurfaceHolder c α,
      AnalyticAt ℝ F w₀ ∧ ∀ᶠ w in 𝓝 w₀, ∀ i, (F w).val i = R i w) ↔
      (∀ i, AnalyticAt ℝ (R i) w₀) ∧
        (∀ᶠ w in 𝓝 w₀, ∀ i j x (hi : x ∈ (c i).source) (hj : x ∈ (c j).source),
          x ∈ (𝓡∂ 2).interior M →
          R i w ⟨(c i).coordinates x, ⟨x, subset_closure hi, rfl⟩⟩ =
            R j w ⟨(c j).coordinates x, ⟨x, subset_closure hj, rfl⟩⟩) := by
  refine (exists_analyticAt_compatibleChartHolderLift_iff
    (K := fun i => (c i).coordinateClosure) (fun i x => (c i).coordinates.symm x) R w₀).trans ?_
  refine and_congr_right fun _ => ?_
  apply eventually_congr
  filter_upwards [] with w
  exact (mem_compatibleChartHolder_iff (J := fun i => R i w)).symm.trans
    (mem_surfaceHolder_iff_eq_on_interiorOverlaps c hcover (fun i => R i w))

private abbrev chartCoreHolder (α : ℝ≥0) (i : ι) := HolderSpace α (c i).coordinateClosure ℝ
local notation "H" i => chartCoreHolder c α i

set_option maxHeartbeats 1500000 in
/-- Glue the checked scalar residual polynomials into an analytic surface
residual. The factor `density` allows normalization by the reference volume
form before comparing scalar values on open overlaps. -/
theorem exists_surfaceJetResidual_analytic
    [hnonempty : ∀ i, Nonempty (c i).coordinateClosure]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (density : ∀ i, H i)
    (C B dB : ∀ i, Fin 2 → Fin 2 → H i)
    (dC : ∀ i, Fin 2 → Fin 2 → Fin 2 → H i)
    (v : ∀ i, Fin 2 → W →L[ℝ] H i)
    (h : ∀ i, Fin 2 → Fin 2 → W →L[ℝ] H i) (w₀ : W) (r : ℝ)
    (m : ι → ℝ) (hm : ∀ i, 0 < m i)
    (hq : ∀ i x, m i ≤ jetQ (C i) (v i) w₀ x) :
    let formula (i : ι) (w : W) (x : (c i).coordinateClosure) : ℝ :=
      density i x * ((jetQ (C i) (v i) w x) ^ r * jetP (B i) (dB i) (v i) (h i) w x +
        r * (jetQ (C i) (v i) w x) ^ (r - 1) * jetR (C i) (B i) (dC i) (v i) (h i) w x)
    (∀ᶠ w in 𝓝 w₀, ∀ i j x (hi : x ∈ (c i).source) (hj : x ∈ (c j).source),
      x ∈ (𝓡∂ 2).interior M →
      formula i w ⟨(c i).coordinates x, ⟨x, subset_closure hi, rfl⟩⟩ =
        formula j w ⟨(c j).coordinates x, ⟨x, subset_closure hj, rfl⟩⟩) →
    ∃ F : W → SurfaceHolder c α, AnalyticAt ℝ F w₀ ∧
      ∀ᶠ w in 𝓝 w₀, ∀ i x, (F w).val i x = formula i w x := by
  intro formula hcompat
  classical
  have hlocal (i : ι) := exists_jet_residual_analytic (C i) (B i) (dB i) (dC i)
    (v i) (h i) w₀ r (hm i) (hq i)
  choose R ha hR using hlocal
  let S (i : ι) (w : W) : H i := density i * R i w
  have hSa (i : ι) : AnalyticAt ℝ (S i) w₀ := analyticAt_const.mul (ha i)
  have hSe : ∀ᶠ w in 𝓝 w₀, ∀ i x, S i w x = formula i w x := by
    filter_upwards [eventually_all.mpr hR] with w hw i x
    rw [HolderSpace.mul_apply, hw i x]
  obtain ⟨F, hFa, hFe⟩ :=
    (exists_analyticAt_surfaceHolderResidual_iff c hcover S w₀).mpr
      ⟨hSa, by
        filter_upwards [hcompat, hSe] with w hw he i j x hi hj hx
        exact (he i _).trans ((hw i j x hi hj hx).trans (he j _).symm)⟩
  refine ⟨F, hFa, ?_⟩
  filter_upwards [hSe, hFe] with w hw he i x
  rw [he i, hw i x]

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_analyticAt_surfaceHolderResidual_iff

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceJetResidual_analytic
