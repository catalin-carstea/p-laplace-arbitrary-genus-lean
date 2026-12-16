import SurfaceJointDirichlet
import SurfaceDirichletDerivativeApplication
import SurfaceDirichletLinearizedKernel

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TauCeti
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder
open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0}

local notation "J" => SurfaceJets α c
local notation "D" => SurfaceDirichletJets α c
local notation "Y" => SurfaceHolder c α
local notation "I" => surfaceDirichletJetsToSurfaceJets c

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
variable {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}

include hc horient in
/-- The homogeneous Dirichlet partial derivative of a joint residual agrees
with the checked conductivity operator. Only the trace-preserving slice of
the joint residual is needed for this identification. -/
theorem surfaceJointDirichletDerivative_eq
    (coeff : SurfaceResidualCoefficients c α reference g σ)
    (hα : α ≤ 1) (hcover : (⋃ i, (c i).innerSource) = univ)
    {p : ℝ} (hp : 1 < p) (y₀ : K) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (F : K × J → Y) (hFa : AnalyticAt ℝ F (y₀, z₀))
    (hRead : ∀ᶠ v in 𝓝 (0 : D), ∀ i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      (F (y₀, z₀ + I v)).val i x = normalizedChartResidual c reference
        (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (z₀ + I v))) i x)
    (L : D →L[ℝ] Y)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (I w) hnc) i x) :
    fderiv ℝ (fun w : K × D => F (w.1, z₀ + I w.2)) (y₀, 0) ∘L
      ContinuousLinearMap.inr ℝ K D = L := by
  obtain ⟨R, _, hR, L₀, hRd, hL₀⟩ :=
    exists_surfaceDirichletJetsResidual_linearized c hc horient coeff hα hcover hp z₀ hnc
  have hEq : (fun v : D => F (y₀, z₀ + I v)) =ᶠ[𝓝 0] R := by
    filter_upwards [hRead, hR] with v hv hw
    exact surfaceHolder_eq_of_domain c hc (fun i x hx => (hv i x hx).trans (hw i x hx).symm)
  have hL₀L : L₀ = L := by
    ext w : 1
    exact surfaceHolder_eq_of_domain c hc (fun i x hx => (hL₀ w i x hx).trans (hL w i x hx).symm)
  let A (w : K × D) := (w.1, z₀ + I w.2)
  let G := F ∘ A
  have hA : AnalyticAt ℝ A (y₀, 0) :=
    analyticAt_fst.prod (analyticAt_const.add ((ContinuousLinearMap.comp I (ContinuousLinearMap.snd ℝ K D)).analyticAt _))
  have hA₀ : A (y₀, 0) = (y₀, z₀) := by simp [A]
  have hG : DifferentiableAt ℝ G (y₀, 0) := (hFa.comp_of_eq hA hA₀).differentiableAt
  let j (w : D) : K × D := (y₀, w)
  have hj : HasFDerivAt j (ContinuousLinearMap.inr ℝ K D) 0 := by
    have hj' := (ContinuousLinearMap.inr ℝ K D).hasFDerivAt (x := (0 : D)).const_add (y₀, 0)
    simpa only [j, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using hj'
  have hGc : HasFDerivAt G (fderiv ℝ G (y₀, 0)) (j 0) := hG.hasFDerivAt
  have hd := (hGc.comp 0 hj).congr_of_eventuallyEq hEq.symm
  exact (hd.unique hRd).trans hL₀L

#print axioms surfaceJointDirichletDerivative_eq

variable [CompactSpace M] [PreconnectedSpace M]

include hc horient in
/-- Surjectivity of the actual conductivity operator gives bounded
invertibility since the homogeneous Dirichlet kernel is trivial. -/
theorem surfaceDirichletLinearized_isInvertible_of_surjective
    (coeff : SurfaceResidualCoefficients c α reference g σ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {p : ℝ} (hp : 1 < p) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D →L[ℝ] Y) (hSurj : Surjective L)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : ChartPlane) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (I w) hnc) i x) :
    L.IsInvertible := by
  have hi := surfaceDirichletResidual_linearized_injective
    c hc horient coeff hσ hσpos hcover root hroot ρ hρ hp z₀ hnc L hL
  let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr hSurj)
  have he : (e : D →L[ℝ] Y) = L := rfl
  rw [← he]
  exact ContinuousLinearMap.isInvertible_equiv

#print axioms surfaceDirichletLinearized_isInvertible_of_surjective

end PLaplaceGenus.DirichletHolder
