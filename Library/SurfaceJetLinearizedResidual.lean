import SurfaceResidualPullback
import SurfaceLinearizedMetric
import ChartResidualDifferentiation

noncomputable section

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 100000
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

local notation "J" => SurfaceJets α c

local instance : SMul ℝ J :=
  (SurfaceJets α c).module.toDistribMulAction.toMulAction.toSemigroupAction.toSMul

/-- The stored gradient of a noncritical compatible jet is a continuous
nonzero background differential in the chart representation. -/
def surfaceJetNoncriticalCovectors (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0) :
    NoncriticalCovectors c where
  value := surfaceJetCovector c z₀
  continuousOn i := by
    apply continuousOn_pi.2
    intro k
    exact (ContinuousLinearMap.apply ℝ ℝ (e k)).continuous.comp_continuousOn (continuousOn_domainRead _ _)
  ne_zero i x hx := hnc i ⟨x, hx⟩
  change_coordinates i j x hx := by
    let φ := (a).transition i j
    have hdet : 0 < (φ.jacobianMatrix x).det := by
      rw [φ.jacobianMatrix_det]
      exact φ.jacobianLower_pos.trans_le (φ.jacobian_bound x hx)
    exact surfaceJetCovector_change_coordinates c hc z₀ i j hx hdet.ne'

include hc in
private theorem surfaceJetCovector_differentiableAt (z : J) (i : ι) {x : E}
    (hx : x ∈ (c i).domain) :
    DifferentiableAt ℝ (surfaceJetCovector c z i) x := by
  apply differentiableAt_pi.mpr
  intro k
  exact (ContinuousLinearMap.apply ℝ ℝ (e k)).differentiableAt.comp x
    (surfaceJetFirst_hasFDerivAt c hc z i hx).differentiableAt

omit [T2Space M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] in
private theorem surfaceJetCovector_add_smul (z w : J) (t : ℝ) (i : ι)
    {x : E} (hx : x ∈ (c i).coordinateClosure) :
    surfaceJetCovector c (z + t • w) i x =
      surfaceJetCovector c z i x + t • surfaceJetCovector c w i x := by
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, surfaceJetCovector, surfaceJetFirst,
    domainRead_of_mem _ _ hx]
  rfl

private abbrev MatrixEntries := Fin 2 → Fin 2 → ℝ
private abbrev FluxState := MatrixEntries × MatrixEntries × Covector

private def stateLength (S : FluxState) : ℝ :=
  ∑ j, ∑ l, S.1 j l * S.2.2 j * S.2.2 l

private def stateFlux (p : ℝ) (k : Fin 2) (S : FluxState) : ℝ :=
  stateLength S ^ ((p - 2) / 2) * ∑ j, S.2.1 k j * S.2.2 j

private theorem stateFlux_contDiffAt (p : ℝ) (k : Fin 2) (S : FluxState)
    (hS : stateLength S ≠ 0) : ContDiffAt ℝ 2 (stateFlux p k) S := by
  have hℓ : ContDiffAt ℝ 2 stateLength S := by
    unfold stateLength
    fun_prop
  have hT : ContDiffAt ℝ 2 (fun P : FluxState => ∑ j, P.2.1 k j * P.2.2 j) S := by
    fun_prop
  exact (hℓ.rpow_const_of_ne hS).mul hT

private theorem stateLength_metric (A : Mat₂) (B : MatrixEntries) (u : Covector) :
    stateLength ((A⁻¹ : Mat₂), B, u) = lengthSq A u := by
  unfold stateLength lengthSq Matrix.mulVec dotProduct
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ac_rfl

private theorem stateFlux_metric (p s : ℝ) (A : Mat₂) (u : Covector) (k : Fin 2) :
    stateFlux p k ((A⁻¹ : Mat₂), fun j l => s * Real.sqrt A.det * A⁻¹ j l, u) =
      (s • fluxVector p A u) k := by
  unfold stateFlux fluxVector
  rw [stateLength_metric]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The conductivity flux of a chartwise gradient variation, interpreted as
a Euclidean vector density. -/
def surfaceJetLinearizedChartFlux (p : ℝ) (z₀ w : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (i : ι) (x : E) : E :=
  WithLp.toLp 2
    (linearizedChartDensity p g σ (surfaceJetNoncriticalCovectors c hc horient z₀ hnc) i x
      *ᵥ surfaceJetCovector c w i x)

set_option maxHeartbeats 2900000 in
include coeff in
/-- Variation of the true normalized residual along a jet line equals the
normalized divergence of the weighted conductivity times the variation
gradient. Both spatial derivatives are actual Euclidean derivatives. -/
theorem hasDerivAt_surfaceJet_normalizedResidualLine
    (p : ℝ) (z₀ w : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (i : ι) (x : E) (hx : x ∈ (c i).domain) :
    HasDerivAt
      (fun t : ℝ => normalizedChartResidual c reference
        (weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (z₀ + t • w))) i x)
      (normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ w hnc) i x) 0 := by
  let C (y : E) (j l : Fin 2) := domainRead (c i).coordinateClosure (coeff.inverse i j l) y
  let B (y : E) (j l : Fin 2) := domainRead (c i).coordinateClosure (coeff.weighted i j l) y
  let U (y : E) : FluxState := (C y, B y, surfaceJetCovector c z₀ i y)
  let W (y : E) : FluxState := (0, 0, surfaceJetCovector c w i y)
  let V (t : ℝ) := weightedSurfaceChartFlux c p g σ (surfaceJetCovector c (z₀ + t • w)) i
  let L := surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ w hnc i
  have hCd : DifferentiableAt ℝ C x :=
    differentiableAt_pi.mpr fun j => differentiableAt_pi.mpr fun l =>
      coeff.inverse_differentiable i j l x hx
  have hBd : DifferentiableAt ℝ B x :=
    differentiableAt_pi.mpr fun j => differentiableAt_pi.mpr fun l =>
      coeff.weighted_differentiable i j l x hx
  have hUd : DifferentiableAt ℝ U x :=
    hCd.prodMk (hBd.prodMk (surfaceJetCovector_differentiableAt c hc z₀ i hx))
  have hWd : DifferentiableAt ℝ W x :=
    differentiableAt_const _ |>.prodMk
      ((differentiableAt_const _).prodMk (surfaceJetCovector_differentiableAt c hc w i hx))
  have hCval (y : E) (hy : y ∈ (c i).coordinateClosure) : C y = ((g.coeff i y)⁻¹ : Mat₂) := by
    funext j l
    rw [show C y j l = _ from domainRead_of_mem _ _ hy]
    exact coeff.inverse_value i j l ⟨y, hy⟩
  have hBval (y : E) (hy : y ∈ (c i).coordinateClosure) :
      B y = fun j l => σ ((c i).coordinates.symm y) * Real.sqrt (g.coeff i y).det * (g.coeff i y)⁻¹ j l := by
    funext j l
    rw [show B y j l = _ from domainRead_of_mem _ _ hy]
    exact coeff.weighted_value i j l ⟨y, hy⟩
  have hQ (y : E) (hy : y ∈ (c i).coordinateClosure) : 0 < stateLength (U y) := by
    change 0 < stateLength (C y, B y, surfaceJetCovector c z₀ i y)
    rw [hCval y hy, stateLength_metric]
    exact (g.posDef i y hy).inv.dotProduct_mulVec_pos (hnc i ⟨y, hy⟩)
  have hWflux (t : ℝ) (y : E) (hy : y ∈ (c i).coordinateClosure) (k : Fin 2) :
      V t y k = stateFlux p k (U y + t • W y) := by
    have he : U y + t • W y = (C y, B y, surfaceJetCovector c z₀ i y + t • surfaceJetCovector c w i y) := by
      simp [U, W]
    rw [he, hCval y hy, hBval y hy, stateFlux_metric]
    change (σ ((c i).coordinates.symm y) • fluxVector p (g.coeff i y)
      (surfaceJetCovector c (z₀ + t • w) i y)) k = _
    rw [surfaceJetCovector_add_smul c z₀ w t i hy]
  have hlin (y : E) (hy : y ∈ (c i).coordinateClosure) (k : Fin 2) :
      L y k = fderiv ℝ (stateFlux p k) (U y) (W y) := by
    have hline : HasDerivAt (fun t : ℝ => U y + t • W y) (W y) 0 := by
      change HasDerivAt ((fun _ : ℝ => U y) + fun t : ℝ => t • W y) (W y) 0
      simpa only [id_eq, one_smul, zero_add] using
        (hasDerivAt_const (0 : ℝ) (U y)).add ((hasDerivAt_id (0 : ℝ)).smul_const (W y))
    have hfromState := ((stateFlux_contDiffAt p k (U y) (hQ y hy).ne').differentiableAt (by decide))
      |>.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hfromFlux := (hasDerivAt_fluxPair p (g.posDef i y hy)
      (hnc i ⟨y, hy⟩) (surfaceJetCovector c w i y) (Pi.single k 1)).const_mul
        (σ ((c i).coordinates.symm y))
    simp only [← dotProduct_fluxVector, single_dotProduct, one_mul] at hfromFlux
    have hflux : HasDerivAt (fun t => V t y k) (L y k) 0 := by
      convert hfromFlux using 1
      · funext t
        change (σ ((c i).coordinates.symm y) • fluxVector p (g.coeff i y)
          (surfaceJetCovector c (z₀ + t • w) i y)) k = _
        rw [surfaceJetCovector_add_smul c z₀ w t i hy]
        rfl
      · change (linearizedChartDensity p g σ (surfaceJetNoncriticalCovectors c hc horient z₀ hnc) i y
            *ᵥ surfaceJetCovector c w i y) k = _
        rw [linearizedChartDensity, smul_mulVec]
        rfl
    exact hflux.unique (hfromState.congr_of_eventuallyEq
      (Eventually.of_forall fun t => hWflux t y hy k))
  have hCmem : ∀ᶠ y in 𝓝 x, y ∈ (c i).coordinateClosure :=
    ((c i).domain.isOpen.eventually_mem hx).mono fun _ hy =>
      (c i).domain_subset_coordinateClosure (hc i) hy
  have hD := hasDerivAt_coordinateDivergence_affine_comp
    (fun k => stateFlux_contDiffAt p k (U x) (hQ x ((c i).domain_subset_coordinateClosure (hc i) hx)).ne')
    hUd hWd
    (fun t k => hCmem.mono fun y hy => hWflux t y hy k)
    (fun k => hCmem.mono fun y hy => hlin y hy k)
  exact hD.div_const _

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceJetNoncriticalCovectors
#print axioms PLaplaceGenus.DirichletHolder.hasDerivAt_surfaceJet_normalizedResidualLine
