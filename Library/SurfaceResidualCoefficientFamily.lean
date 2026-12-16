import ChartMetricCoefficientJets
import SurfaceResidualLocal

noncomputable section

set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 185000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti
open scoped NNReal ContDiff Manifold Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι W : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M) {α : ℝ≥0}

private abbrev coreHolder (α : ℝ≥0) (i : ι) := HolderSpace α (c i).coordinateClosure ℝ
private abbrev coreJet (α : ℝ≥0) (i : ι) := chartCoefficientJets α (c i).coordinateClosure
local notation "H" i => coreHolder c α i
local notation "J" i => coreJet c α i

include hc in
/-- Analytic compatible first-order metric and weight fields supply the
actual surface residual coefficients. All the coefficient derivatives are
read from the classical open-chart flux. -/
theorem exists_surfaceResidualCoefficients_analytic_of_chartJets
    (reference : SurfaceMetricInCharts c) (g : W → SurfaceMetricInCharts c)
    (σ : W → M → ℝ) (w₀ : W)
    (A : ∀ (_w : W) (i : ι), Matrix (Fin 2) (Fin 2) (J i))
    (b : ∀ (_w : W) (i : ι), J i)
    (hA : ∀ i j k, AnalyticAt ℝ (fun w => A w i j k) w₀)
    (hb : ∀ i, AnalyticAt ℝ (fun w => b w i) w₀)
    (hRep : ∀ᶠ w in 𝓝 w₀, ∀ i (x : (c i).coordinateClosure),
      chartMetricCoefficientRead (A w i) x = (g w).coeff i x ∧
        chartCoefficientRead (b w i) x = σ w ((c i).coordinates.symm x))
    (V : ∀ i, H i) (hV : ∀ i (x : (c i).coordinateClosure),
      V i x = (Real.sqrt (reference.coeff i x).det)⁻¹) :
    ∃ t : W → W, t =ᶠ[𝓝 w₀] id ∧
      ∃ Q : ∀ w, SurfaceResidualCoefficients c α reference (g (t w)) (σ (t w)),
        (∀ i j k, AnalyticAt ℝ (fun w => (Q w).inverse i j k) w₀) ∧
        (∀ i j k, AnalyticAt ℝ (fun w => (Q w).weighted i j k) w₀) ∧
        (∀ i k l j, AnalyticAt ℝ (fun w => (Q w).dInverse i k l j) w₀) ∧
        (∀ i k j, AnalyticAt ℝ (fun w => (Q w).dWeighted i k j) w₀) ∧
        ∀ i, AnalyticAt ℝ (fun w => (Q w).densityInv i) w₀ := by
  classical
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hLocal (i : ι) :
      ∃ (C B : W → Matrix (Fin 2) (Fin 2) (H i))
        (DC DB : W → Fin 2 → Matrix (Fin 2) (Fin 2) (H i)),
        (∀ j k, AnalyticAt ℝ (fun w => C w j k) w₀) ∧
        (∀ j k, AnalyticAt ℝ (fun w => B w j k) w₀) ∧
        (∀ l j k, AnalyticAt ℝ (fun w => DC w l j k) w₀) ∧
        (∀ l j k, AnalyticAt ℝ (fun w => DB w l j k) w₀) ∧
        ∀ᶠ w in 𝓝 w₀,
          (∀ (x : (c i).coordinateClosure) j k, C w j k x = ((g w).coeff i x)⁻¹ j k ∧
            B w j k x = σ w ((c i).coordinates.symm x) * Real.sqrt ((g w).coeff i x).det *
              ((g w).coeff i x)⁻¹ j k) ∧
          ∀ (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain → ∀ j k,
            let I := domainRead (c i).coordinateClosure (C w j k)
            let U := domainRead (c i).coordinateClosure (B w j k)
            DifferentiableAt ℝ I (x : ChartPlane) ∧ DifferentiableAt ℝ U (x : ChartPlane) ∧
              ∀ l, DC w l j k x = fderiv ℝ I (x : ChartPlane) (e l) ∧
                DB w l j k x = fderiv ℝ U (x : ChartPlane) (e l) := by
    let : Nonempty (c i).coordinateClosure := by
      obtain ⟨x, hx⟩ := (c i).domain_nonempty
      exact ⟨⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩⟩
    let : CompactSpace (c i).coordinateClosure :=
      isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
    have hcd : Continuous (fun x : (c i).coordinateClosure => ((g w₀).coeff i x).det) :=
      ((g w₀).continuousOn i).domRestrict.matrix_det
    have hd (x : (c i).coordinateClosure) : 0 < ((g w₀).coeff i x).det :=
      ((g w₀).posDef i x x.2).det_pos
    obtain ⟨m, hm, hmG⟩ := isCompact_univ.exists_forall_le' hcd.continuousOn fun x _ => hd x
    have hmA (x : (c i).coordinateClosure) : m ≤ (chartMetricCoefficientRead (A w₀ i) x).det :=
      (hRep.self_of_nhds i x).1 ▸ hmG x (mem_univ x)
    obtain ⟨C, B, DC, DB, hC, hB, hDC, hDB, hRead⟩ :=
      exists_chartMetricCoefficientJets_analytic e (fun w => A w i) (fun w => b w i)
        w₀ (hA i) (hb i) hm hmA
    refine ⟨C, B, DC, DB, hC, hB, hDC, hDB, ?_⟩
    filter_upwards [hRead, hRep] with w hw hrep
    refine ⟨fun x j k => ?_, fun x hx => hw.2 x ?_⟩
    · simpa only [(hrep i x).1, (hrep i x).2] using hw.1 x j k
    · rwa [(c i).interior_coordinateClosure_eq_domain (hc i)]
  choose C B DC DB hC hB hDC hDB hRead using hLocal
  let Good (w : W) : Prop :=
    ∃ R : SurfaceResidualCoefficients c α reference (g w) (σ w),
      R.inverse = (fun i => C i w) ∧
      R.weighted = (fun i => B i w) ∧
      R.dInverse = (fun i => DC i w) ∧
      R.dWeighted = (fun i k j => DB i w k k j) ∧
      R.densityInv = V
  have hGood : ∀ᶠ w in 𝓝 w₀, Good w := by
    filter_upwards [eventually_all.mpr hRead] with w hw
    let R : SurfaceResidualCoefficients c α reference (g w) (σ w) :=
      { inverse := fun i => C i w
        weighted := fun i => B i w
        dInverse := fun i => DC i w
        dWeighted := fun i k j => DB i w k k j
        densityInv := V
        inverse_value := fun i j k x => ((hw i).1 x j k).1
        weighted_value := fun i j k x => ((hw i).1 x j k).2
        densityInv_value := hV
        inverse_differentiable := fun i j k x hx =>
          ((hw i).2 ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩ hx j k).1
        weighted_differentiable := fun i j k x hx =>
          ((hw i).2 ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩ hx j k).2.1
        dInverse_value := fun i l j k x hx => (((hw i).2 x hx j k).2.2 l).1
        dWeighted_value := fun i k j x hx => (((hw i).2 x hx k j).2.2 k).2 }
    exact ⟨R, rfl, rfl, rfl, rfl, rfl⟩
  let t (w : W) := if Good w then w else w₀
  have hT₀ : ∀ w, Good (t w) := by
    intro w
    by_cases hw : Good w
    · simpa only [t, ite_eq_left hw] using hw
    · simpa only [t, ite_eq_right hw] using hGood.self_of_nhds
  have ht : t =ᶠ[𝓝 w₀] id := hGood.mono fun w hw => ite_eq_left hw
  let Q (w : W) := (hT₀ w).choose
  have hQ (w : W) := (hT₀ w).choose_spec
  refine ⟨t, ht, Q, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j k
    apply (hC i j k).congr
    filter_upwards [ht] with w hw
    rw [(hQ w).1, hw, id_eq]
  · intro i j k
    apply (hB i j k).congr
    filter_upwards [ht] with w hw
    rw [(hQ w).2.1, hw, id_eq]
  · intro i l j k
    apply (hDC i l j k).congr
    filter_upwards [ht] with w hw
    rw [(hQ w).2.2.1, hw, id_eq]
  · intro i k j
    apply (hDB i k k j).congr
    filter_upwards [ht] with w hw
    rw [(hQ w).2.2.2.1, hw, id_eq]
  · intro i
    apply (analyticAt_const (v := V i)).congr
    exact Eventually.of_forall fun w => congrFun ((hQ w).2.2.2.2).symm i

#print axioms exists_surfaceResidualCoefficients_analytic_of_chartJets

end PLaplaceGenus.DirichletHolder
