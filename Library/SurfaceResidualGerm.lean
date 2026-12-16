import SurfaceResidualLocal

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 90000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti TopologicalSpace
open scoped NNReal ContDiff Manifold Matrix BigOperators Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "a" => toSobolevChartFamily c hc horient

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)
  (hα : α ≤ 1)

local notation "J" => SurfaceJets α c

variable [Fintype ι]

omit [Fintype ι] [T2Space M] in
include hc in
private theorem core_nonempty (i : ι) : Nonempty (c i).coordinateClosure := by
  obtain ⟨x, hx⟩ := (c i).domain_nonempty
  exact ⟨⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩⟩

set_option maxHeartbeats 1800000 in
/-- A nonzero reference covector on each compact closed core gives a uniform
positive bound for the corresponding squared metric lengths. -/
theorem exists_surfaceJet_positive_lower_bound (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :
    ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧
      ∀ i x, m i ≤ jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z₀ x := by
  have hbound (i : ι) : ∃ m : ℝ, 0 < m ∧
      ∀ x : (c i).coordinateClosure, m ≤ jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z₀ x := by
    let : CompactSpace (c i).coordinateClosure :=
      isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
    let Q := jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z₀
    have hpos (x : (c i).coordinateClosure) : 0 < Q x := by
      rw [show Q x = lengthSq (g.coeff i x) (surfaceJetCovector c z₀ i x) from
        surfaceJetQ_eq_lengthSq c hc coeff hα z₀ i x]
      exact (g.posDef i x x.2).inv.dotProduct_mulVec_pos (hnc i x)
    have hK : IsCompact (univ : Set (c i).coordinateClosure) := isCompact_univ
    obtain ⟨m, hm, hmq⟩ := hK.exists_forall_le' Q.continuous.continuousOn (fun x _ => hpos x)
    exact ⟨m, hm, fun x => hmq x (mem_univ x)⟩
  choose m hm hmq using hbound
  exact ⟨m, hm, hmq⟩

set_option maxHeartbeats 2200000 in
theorem surfaceJet_positive_neighborhood (z₀ : J) (m : ι → ℝ)
    (hm : ∀ i, 0 < m i)
    (hq : ∀ i x, m i ≤ jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z₀ x) :
    ∀ᶠ z in 𝓝 z₀, ∀ i x, m i / 2 < jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z x := by
  apply eventually_all.mpr
  intro i
  let Q := jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i)
  have hcQ : ContinuousAt Q z₀ := (jetQ_analytic (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z₀).continuousAt
  have hsmall : ∀ᶠ z in 𝓝 z₀, ‖Q z - Q z₀‖ < m i / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using
      hcQ.eventually (Metric.ball_mem_nhds (Q z₀) (half_pos (hm i)))
  filter_upwards [hsmall] with z hz x
  have he := (Q z - Q z₀).norm_apply_le x
  rw [HolderSpace.sub_apply, Real.norm_eq_abs] at he
  change m i / 2 < Q z x
  linarith [(abs_lt.mp (he.trans_lt hz)).1, hq i x]

set_option maxHeartbeats 2500000 in
private theorem exists_analyticAt_chart_normalizedResidual
    {p : ℝ} (z₀ : J) (i : ι) {m : ℝ} (hm : 0 < m)
    (hq : ∀ x, m ≤ jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z₀ x)
    (hpos : ∀ᶠ z in 𝓝 z₀, ∀ x,
      0 < jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z x) :
    ∃ S : J → HolderSpace α (c i).coordinateClosure ℝ, AnalyticAt ℝ S z₀ ∧
      ∀ᶠ z in 𝓝 z₀, ∀ x : (c i).coordinateClosure, (x : E) ∈ (c i).domain →
        S z x = normalizedChartResidual c reference
          (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c z)) i x := by
  let : Nonempty (c i).coordinateClosure := core_nonempty c hc i
  let r := (p - 2) / 2
  obtain ⟨R, hRa, hRe⟩ := exists_jet_residual_analytic
    (coeff.inverse i) (coeff.weighted i) (coeff.dWeighted i) (coeff.dInverse i)
    (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) (surfaceJetSecondL c (B := fun _ => ∅) i) z₀ r hm hq
  let S (z : J) := coeff.densityInv i * R z
  refine ⟨S, analyticAt_const.mul hRa, ?_⟩
  filter_upwards [hpos, hRe] with z hz hr x hx
  have heq := (surfaceWeightedFlux_local_residual c hc coeff hα (p := p) z i x hx (hz x)).2
  have hread : R z x = surfaceHolderResidualValue c hc coeff hα r z i x := hr x
  rw [heq]
  change (coeff.densityInv i * R z) x = _
  rw [HolderSpace.mul_apply, hread]

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
include hc horient coeff hα in
/-- The genuine fixed-exponent nonlinear residual is analytic in the compatible
jet norm near a noncritical jet. Its chart values are the normalized
coordinate divergences of the weighted p-flux. -/
theorem exists_surfaceJets_nonlinearResidual_analytic
    (hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :
    ∃ F : J → SurfaceHolder c α, AnalyticAt ℝ F z₀ ∧
      (∀ᶠ z in 𝓝 z₀, ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
        (F z).val i x = normalizedChartResidual c reference
          (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c z)) i x) ∧
      ∃ m : ι → ℝ, (∀ i, 0 < m i) ∧
        ∀ᶠ z in 𝓝 z₀, ∀ i (x : (c i).coordinateClosure),
          m i / 2 < lengthSq (g.coeff i x) (surfaceJetCovector c z i x) := by
  obtain ⟨m, hm, hq⟩ := exists_surfaceJet_positive_lower_bound c hc coeff hα z₀ hnc
  have hpos := surfaceJet_positive_neighborhood c hc coeff hα z₀ m hm hq
  have hChart (i : ι) := exists_analyticAt_chart_normalizedResidual c hc coeff hα (p := p) z₀
    i (hm i) (hq i) (hpos.mono fun z hz x => (half_pos (hm i)).trans (hz i x))
  choose S hSa hRead using hChart
  have hv : ∀ᶠ z in 𝓝 z₀, ∀ i j x, x ∈ (c i).overlapInterior (c j) →
      let φ := (a).transition i j
      surfaceJetCovector c z j (φ.toFun x) =
        (φ.jacobianMatrix x)⁻¹ᵀ *ᵥ surfaceJetCovector c z i x := by
    apply Eventually.of_forall
    intro z i j x hx φ
    have hdet : 0 < (φ.jacobianMatrix x).det := by
      rw [φ.jacobianMatrix_det]
      exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)
    exact surfaceJetCovector_change_coordinates c hc z i j hx hdet.ne'
  have hFd : ∀ᶠ z in 𝓝 z₀, ∀ i,
      DifferentiableOn ℝ (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c z) i) (c i).domain := by
    filter_upwards [hpos] with z hz i x hx
    let x' : (c i).coordinateClosure := ⟨x, (c i).domain_subset_coordinateClosure (hc i) hx⟩
    have hxpos := (half_pos (hm i)).trans (hz i x')
    exact (surfaceWeightedFlux_local_residual c hc coeff hα (p := p) z i x' hx hxpos).1.differentiableWithinAt
  have hS := eventually_all.mpr hRead
  obtain ⟨F, hFa, hF⟩ := exists_analyticAt_surfaceHolderResidual_of_weightedFlux
    c hc horient hcover S z₀ hSa hp reference g σ (surfaceJetCovector c) hv hFd hS
  refine ⟨F, hFa, ?_, m, hm, ?_⟩
  · filter_upwards [hF, hS] with z hz hs i x hx
    rw [hz i, hs i x hx]
  · filter_upwards [hpos] with z hz i x
    rw [← surfaceJetQ_eq_lengthSq c hc coeff hα]
    exact hz i x


end PLaplaceGenus.DirichletHolder


#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceJet_positive_lower_bound
#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceJets_nonlinearResidual_analytic
