import HolderJointResidual
import SurfaceResidualGerm

noncomputable section

set_option maxHeartbeats 3400000
set_option synthInstance.maxHeartbeats 170000
set_option backward.isDefEq.respectTransparency false

open Filter Set Matrix TauCeti
open scoped NNReal ContDiff Manifold Matrix Topology

namespace PLaplaceGenus.DirichletHolder
open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0} (hα : α ≤ 1)

local notation "J" => SurfaceJets α c
local notation "E" => ChartPlane
local notation "a" => toSobolevChartFamily c hc horient

include hc horient hα in
/-- An analytic coefficient family and a noncritical reference jet give a
jointly analytic surface residual for the actual weighted nonlinear flux. -/
theorem exists_surfaceJets_jointResidual_analytic
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (reference : SurfaceMetricInCharts c) (p : K → ℝ)
    (g : K → SurfaceMetricInCharts c) (σ : K → M → ℝ)
    (coeff : ∀ y, SurfaceResidualCoefficients c α reference (g y) (σ y))
    (y₀ : K) (z₀ : J) (hp₀ : 1 < p y₀) (hp : AnalyticAt ℝ p y₀)
    (hC : ∀ i j k, AnalyticAt ℝ (fun y => (coeff y).inverse i j k) y₀)
    (hB : ∀ i j k, AnalyticAt ℝ (fun y => (coeff y).weighted i j k) y₀)
    (hdB : ∀ i j k, AnalyticAt ℝ (fun y => (coeff y).dWeighted i j k) y₀)
    (hdC : ∀ i l j k, AnalyticAt ℝ (fun y => (coeff y).dInverse i l j k) y₀)
    (hN : ∀ i, AnalyticAt ℝ (fun y => (coeff y).densityInv i) y₀)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :
    ∃ F : K × J → SurfaceHolder c α, AnalyticAt ℝ F (y₀, z₀) ∧
      (∀ᶠ w in 𝓝 (y₀, z₀), ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
        (F w).val i x = normalizedChartResidual c reference
          (weightedSurfaceChartFlux c (p w.1) (g w.1) (σ w.1) (surfaceJetCovector c w.2)) i x) ∧
      ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧
        ∀ᶠ w in 𝓝 (y₀, z₀), ∀ i (x : (c i).coordinateClosure),
          m i / 2 < lengthSq ((g w.1).coeff i x) (surfaceJetCovector c w.2 i x) := by
  let w₀ : K × J := (y₀, z₀)
  let v i j := (surfaceJetFirstL c hc (B := fun _ => ∅) hα i j).comp
    (ContinuousLinearMap.snd ℝ K J)
  let h i j k := (surfaceJetSecondL c (B := fun _ => ∅) i j k).comp
    (ContinuousLinearMap.snd ℝ K J)
  let r (w : K × J) := (p w.1 - 2) / 2
  have hpa : AnalyticAt ℝ (fun w : K × J => p w.1) w₀ := hp.comp analyticAt_fst
  have hra : AnalyticAt ℝ r w₀ := by
    unfold r
    exact (hpa.sub (analyticAt_const (v := (2 : ℝ)))).div_const
  obtain ⟨m, hm, hq₀⟩ := exists_surfaceJet_positive_lower_bound c hc (coeff y₀) hα z₀ hnc
  have hChart (i : ι) :
      ∃ S : K × J → HolderSpace α (c i).coordinateClosure ℝ, AnalyticAt ℝ S w₀ ∧
        (∀ᶠ w in 𝓝 w₀, ∀ x : (c i).coordinateClosure, (x : E) ∈ (c i).domain →
          S w x = normalizedChartResidual c reference
            (weightedSurfaceChartFlux c (p w.1) (g w.1) (σ w.1) (surfaceJetCovector c w.2)) i x ∧
          DifferentiableAt ℝ
            (weightedSurfaceChartFlux c (p w.1) (g w.1) (σ w.1) (surfaceJetCovector c w.2) i) (x : E)) ∧
        ∀ᶠ w in 𝓝 w₀, ∀ x : (c i).coordinateClosure,
          m i / 2 < lengthSq ((g w.1).coeff i x) (surfaceJetCovector c w.2 i x) := by
    let : Nonempty (c i).coordinateClosure := by
      obtain ⟨x, hx⟩ := (c i).domain_nonempty
      exact ⟨⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩⟩
    let C (w : K × J) := (coeff w.1).inverse i
    let B (w : K × J) := (coeff w.1).weighted i
    let dB (w : K × J) := (coeff w.1).dWeighted i
    let dC (w : K × J) := (coeff w.1).dInverse i
    let N (w : K × J) := (coeff w.1).densityInv i
    have hfst : AnalyticAt ℝ (Prod.fst : K × J → K) w₀ := analyticAt_fst
    have hCa : ∀ j k, AnalyticAt ℝ (fun w => C w j k) w₀ := by
      intro j k
      simpa only [C, Function.comp_def] using (hC i j k).comp hfst
    have hQa := jetQ_joint_analytic C (v i) w₀ hCa
    have hq : ∀ x, m i ≤ jetQ (C w₀) (v i) w₀ x := hq₀ i
    have hpos := hQa.continuousAt.eventually
      (eventually_holder_half_lower_bound _ (hm i) hq)
    have hBa (j k : Fin 2) : AnalyticAt ℝ (fun w => B w j k) w₀ := by
      simpa only [B, Function.comp_def] using (hB i j k).comp hfst
    have hdBa (j k : Fin 2) : AnalyticAt ℝ (fun w => dB w j k) w₀ := by
      simpa only [dB, Function.comp_def] using (hdB i j k).comp hfst
    have hdCa (l j k : Fin 2) : AnalyticAt ℝ (fun w => dC w l j k) w₀ := by
      simpa only [dC, Function.comp_def] using (hdC i l j k).comp hfst
    obtain ⟨R, hRa, hRe⟩ := exists_jet_residual_joint_analytic C B dB dC
      (v i) (h i) r w₀ hCa hBa hdBa hdCa hra (hm i) hq
    have hNa : AnalyticAt ℝ N w₀ := by
      simpa only [N, Function.comp_def] using (hN i).comp hfst
    refine ⟨fun w => N w * R w, hNa.mul hRa, ?_, ?_⟩
    · filter_upwards [hRe, hpos] with w hr hq wcoord hx
      have hloc := surfaceWeightedFlux_local_residual c hc (coeff w.1) hα (p := p w.1)
        w.2 i wcoord hx ((half_pos (hm i)).trans (hq wcoord))
      refine ⟨?_, hloc.1⟩
      rw [HolderSpace.mul_apply, hloc.2]
      exact congrArg (N w wcoord * ·) (hr wcoord)
    · filter_upwards [hpos] with w hw x
      rw [← surfaceJetQ_eq_lengthSq c hc (coeff w.1) hα]
      exact hw x
  choose R hRa hRe hNoncritical using hChart
  have hPa : ∀ᶠ w in 𝓝 w₀, 1 < p w.1 := by
    exact hpa.continuousAt.eventually ((isOpen_lt continuous_const continuous_id).mem_nhds hp₀)
  let V (w : K × J) := weightedSurfaceChartFlux c (p w.1) (g w.1) (σ w.1) (surfaceJetCovector c w.2)
  have hV : ∀ᶠ w in 𝓝 w₀, ∀ i j x, x ∈ (c i).overlapInterior (c j) →
      let φ := (a).transition i j
      WithLp.ofLp (V w j (φ.toFun x)) =
        (φ.jacobianMatrix x).det⁻¹ • (φ.jacobianMatrix x *ᵥ WithLp.ofLp (V w i x)) := by
    filter_upwards [hPa] with w hw
    apply weightedSurfaceChartFlux_change_coordinates c hc horient hw (g w.1) (σ w.1)
    intro i j x hx φ
    have hdet : 0 < (φ.jacobianMatrix x).det := by
      rw [φ.jacobianMatrix_det]
      exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)
    exact surfaceJetCovector_change_coordinates c hc w.2 i j hx hdet.ne'
  have hLoc := eventually_all.mpr hRe
  have hVd : ∀ᶠ w in 𝓝 w₀, ∀ i, DifferentiableOn ℝ (V w i) (c i).domain := by
    filter_upwards [hLoc] with w hw i x hx
    let x' : (c i).coordinateClosure := ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩
    exact (hw i x' hx).2.differentiableWithinAt
  have hRead : ∀ᶠ w in 𝓝 w₀, ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      R i w x = normalizedChartResidual c reference (V w) i x :=
    hLoc.mono fun _ hw i x hx => (hw i x hx).1
  obtain ⟨F, hFa, hFe⟩ := exists_analyticAt_surfaceHolderResidual_of_flux
    c hc horient hcover R w₀ hRa reference V hV hVd hRead
  refine ⟨F, hFa, ?_, m, hm, eventually_all.mpr hNoncritical⟩
  filter_upwards [hFe, hRead] with w hf hr i x hx
  rw [hf i, hr i x hx]

#print axioms exists_surfaceJets_jointResidual_analytic
end PLaplaceGenus.DirichletHolder
