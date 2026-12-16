import SurfaceJetLinearizedResidual

noncomputable section

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti TopologicalSpace
open scoped NNReal ContDiff Manifold Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)

local notation "E" => ChartPlane

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)
  (hα : α ≤ 1)

local notation "J" => SurfaceJets α c

local instance : NormedAddCommGroup J :=
  normedAddCommGroup_surfaceChartJets c (B := fun _ => ∅)

local instance : NormedSpace ℝ J :=
  normedSpace_surfaceChartJets c (B := fun _ => ∅)

local instance : SMul ℝ J :=
  (SurfaceJets α c).module.toDistribMulAction.toMulAction.toSemigroupAction.toSMul

private def surfaceHolderEval (i : ι) (x : (c i).coordinateClosure) :
    SurfaceHolder c α →L[ℝ] ℝ :=
  (chartHolderEval α (fun i => (c i).coordinateClosure) i x).comp (SurfaceHolder c α).subtypeL

private theorem hasDerivAt_affineLine
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (z w : W) :
    HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
  change HasDerivAt ((fun _ : ℝ => z) + fun t : ℝ => t • w) w 0
  simpa only [id_eq, one_smul, zero_add] using
    (hasDerivAt_const (0 : ℝ) z).add ((hasDerivAt_id (0 : ℝ)).smul_const w)

include coeff in
/-- The Fréchet derivative of the compatible residual germ is read in each
chart as the genuine normalized divergence of the weighted conductivity
flux of the variation. -/
theorem fderiv_surfaceJetResidual_reading
    {p : ℝ} {z₀ : J}
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    {F : J → SurfaceHolder c α} (hFd : DifferentiableAt ℝ F z₀)
    (hF : ∀ᶠ z in 𝓝 z₀, ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (F z).val i x = normalizedChartResidual c reference
        (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c z)) i x)
    (w : J) (i : ι) (x : (c i).coordinateClosure) (hx : (x : E) ∈ (c i).domain) :
    (fderiv ℝ F z₀ w).val i x = normalizedChartResidual c reference
      (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ w hnc) i x := by
  let u (t : ℝ) := z₀ + t • w
  have hu : HasDerivAt u w 0 := hasDerivAt_affineLine z₀ w
  have hu₀ : u 0 = z₀ := by simp [u]
  have hut : Tendsto u (𝓝 0) (𝓝 z₀) := hu₀ ▸ hu.continuousAt
  let ev := surfaceHolderEval c (α := α) i x
  have h1 : HasDerivAt (fun t : ℝ => (F (u t)).val i x)
      ((fderiv ℝ F z₀ w).val i x) 0 :=
    (ev.hasFDerivAt.comp z₀ hFd.hasFDerivAt).comp_hasDerivAt_of_eq 0 hu hu₀.symm
  have h2 := hasDerivAt_surfaceJet_normalizedResidualLine c hc horient coeff p z₀ w hnc i x hx
  have he : (fun t : ℝ => (F (u t)).val i x) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => normalizedChartResidual c reference
        (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (u t))) i x) :=
    (hut.eventually hF).mono fun t ht => ht i x hx
  exact h1.unique (h2.congr_of_eventuallyEq he)

set_option maxHeartbeats 2000000 in
include coeff in
/-- The same linearization for any affine family of compatible jets,
including the homogeneous Dirichlet variation space. -/
theorem fderiv_surfaceJetAffineResidual_reading
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : W →L[ℝ] J)
    {p : ℝ} {z₀ : J}
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    {F : W → SurfaceHolder c α} (hFd : DifferentiableAt ℝ F 0)
    (hF : ∀ᶠ w in 𝓝 (0 : W), ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (F w).val i x = normalizedChartResidual c reference
        (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (z₀ + L w))) i x)
    (w : W) (i : ι) (x : (c i).coordinateClosure) (hx : (x : E) ∈ (c i).domain) :
    (fderiv ℝ F 0 w).val i x = normalizedChartResidual c reference
      (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (L w) hnc) i x := by
  let u (t : ℝ) := t • w
  have hu : HasDerivAt u w 0 := by
    simpa only [u, id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hu₀ : u 0 = 0 := zero_smul _ _
  have hut : Tendsto u (𝓝 0) (𝓝 0) := hu₀ ▸ hu.continuousAt
  let ev := surfaceHolderEval c (α := α) i x
  have h1 : HasDerivAt (fun t : ℝ => (F (u t)).val i x)
      ((fderiv ℝ F 0 w).val i x) 0 :=
    (ev.hasFDerivAt.comp 0 hFd.hasFDerivAt).comp_hasDerivAt_of_eq 0 hu hu₀.symm
  have h2 := hasDerivAt_surfaceJet_normalizedResidualLine c hc horient coeff p z₀ (L w) hnc i x hx
  have he : (fun t : ℝ => (F (u t)).val i x) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => normalizedChartResidual c reference
        (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (z₀ + t • L w))) i x) := by
    filter_upwards [hut.eventually hF] with t ht
    simpa only [u, map_smul] using ht i x hx
  exact h1.unique (h2.congr_of_eventuallyEq he)

set_option maxHeartbeats 2400000 in
include coeff hα in
/-- An affine family of compatible jets admits a nonlinear residual germ and
its Fréchet derivative with the exact linearized chart operator. -/
theorem exists_analyticAt_surfaceJetAffineResidual_linearized
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : W →L[ℝ] J)
    (hcover : (⋃ i, (c i).innerSource) = univ) {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :
    ∃ F : W → SurfaceHolder c α, AnalyticAt ℝ F 0 ∧
      (∀ᶠ w in 𝓝 (0 : W), ∀ i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
        (F w).val i x = normalizedChartResidual c reference
          (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (z₀ + L w))) i x) ∧
      ∃ D : W →L[ℝ] SurfaceHolder c α, HasFDerivAt F D 0 ∧
        ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
          (D w).val i x = normalizedChartResidual c reference
            (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (L w) hnc) i x := by
  obtain ⟨F, hFa, hF, _⟩ :=
    exists_surfaceJetAffine_nonlinearResidual_analytic c hc horient coeff hα L hcover hp z₀ hnc
  have hFd := hFa.differentiableAt
  refine ⟨F, hFa, hF, fderiv ℝ F 0, hFd.hasFDerivAt, ?_⟩
  exact fderiv_surfaceJetAffineResidual_reading c hc horient coeff L hnc hFd hF

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.fderiv_surfaceJetResidual_reading
#print axioms PLaplaceGenus.DirichletHolder.fderiv_surfaceJetAffineResidual_reading

#print axioms PLaplaceGenus.DirichletHolder.exists_analyticAt_surfaceJetAffineResidual_linearized
