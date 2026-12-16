import SurfaceDevelopingDualSmooth
import CoordinatePiola

noncomputable section

set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 175000
set_option backward.isDefEq.respectTransparency false

open Filter Set Function Matrix
open scoped ContDiff Manifold Topology Matrix

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

theorem coordinateDivergence_smul_of_differentiableAt {u : E → ℝ} {V : E → E} {x : E}
    (hu : DifferentiableAt ℝ u x) (hV : DifferentiableAt ℝ V x) :
    coordinateDivergence (fun y => u y • V y) x =
      fderiv ℝ u x (V x) + u x * coordinateDivergence V x := by
  rw [coordinateDivergence_eq_sum, coordinateDivergence_eq_sum, Finset.mul_sum]
  have h (i : Fin 2) :
      fderiv ℝ (fun y => (u y • V y) i) x (e i) =
        V x i * fderiv ℝ u x (e i) + u x * fderiv ℝ (fun y => V y i) x (e i) := by
    let ev : E →L[ℝ] ℝ := EuclideanSpace.proj i
    have hi : DifferentiableAt ℝ (fun y => V y i) x := ev.differentiableAt.comp x hV
    change fderiv ℝ (fun y => u y * V y i) x (e i) = _
    have hmul := (hu.hasFDerivAt.mul hi.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => u y * V y i) x = _ at hmul
    rw [hmul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib]
  congr 1
  have hre := (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (V x)
  simp only [EuclideanSpace.basisFun_repr] at hre
  conv_rhs => rw [← hre, map_sum]
  simp only [map_smul, smul_eq_mul]

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (κ : M → E) (hκ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ κ)
  (hImm : ∀ x, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) κ x))
  (c : RelativelyCompactSurfaceChart M) (hc : c.chart ∈ atlas (EuclideanHalfSpace 2) M)
  (hdet : ∀ q ∈ c.domain,
    0 < (euclideanJacobian (fderiv ℝ (κ ∘ c.coordinates.symm) q)).det)

local notation "J" => surfaceDevelopingAreaDensity κ c
local notation "B" => surfaceDevelopingDualChartVector κ c

include hc hκ hdet in
theorem contDiffOn_surfaceDevelopingAreaDensity :
    ContDiffOn ℝ ∞ J c.domain := by
  let F := κ ∘ c.coordinates.symm
  have hF₀ := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
    (fun _ => hc) hκ ()
  have hF := (hF₀.mono (c.domain_subset_coordinateClosure hc)).fderiv_of_isOpen
    (m := ∞) c.domain.isOpen (by simp)
  have hEntry (i j : Fin 2) : ContDiffOn ℝ ∞ (fun q => euclideanJacobian (fderiv ℝ F q) i j) c.domain := by
    let ev : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ E (e j))
    apply (ev.contDiff.comp_contDiffOn hF).congr
    intro q _
    rw [euclideanJacobian, LinearMap.toMatrix_apply]
    rfl
  have hD : ContDiffOn ℝ ∞ (fun q => (euclideanJacobian (fderiv ℝ F q)).det) c.domain := by
    simp_rw [Matrix.det_fin_two]
    exact ((hEntry 0 0).mul (hEntry 1 1)).sub ((hEntry 0 1).mul (hEntry 1 0))
  apply hD.congr
  intro q hq
  rw [surfaceDevelopingAreaDensity, surfaceDevelopingJacobian_eq_fderiv κ hκ c hc hq,
    abs_of_pos (hdet q hq)]

include hc hκ hdet in
/-- The density-weighted dual frame is divergence-free on its chart.
This identity is local even if the developing immersion has coincident sheets. -/
theorem coordinateDivergence_surfaceDevelopingArea_smul_dualChartVector
    (k : Fin 2) {q : E} (hq : q ∈ c.domain) :
    coordinateDivergence (fun y => J y • B k y) q = 0 := by
  let F := κ ∘ c.coordinates.symm
  let W : E → E := fun _ => e k
  have hF₀ := DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
    (fun _ => hc) hκ ()
  have hN : (c.domain : Set E) ∈ 𝓝 q := c.domain.isOpen.mem_nhds hq
  have hF : ContDiffAt ℝ 2 F q :=
    (((hF₀.mono (c.domain_subset_coordinateClosure hc)) q hq).contDiffAt hN).of_le (by simp)
  have hV : ∀ᶠ y in 𝓝 q, WithLp.ofLp (J y • B k y) =
    (euclideanJacobian (fderiv ℝ F y)).adjugate *ᵥ WithLp.ofLp (W (F y)) := by
    filter_upwards [hN] with y hy
    let P := euclideanJacobian (fderiv ℝ F y)
    have hP : 0 < P.det := hdet y hy
    have hJac : surfaceDevelopingJacobian κ c y = P :=
      surfaceDevelopingJacobian_eq_fderiv κ hκ c hc hy
    have hA : J y = P.det := by rw [surfaceDevelopingAreaDensity, hJac, abs_of_pos hP]
    change J y • ((surfaceDevelopingJacobian κ c y)⁻¹ *ᵥ Pi.single k 1) =
      P.adjugate *ᵥ WithLp.ofLp (e k)
    rw [hA, hJac, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      smul_smul, mul_inv_cancel₀ hP.ne', one_smul, EuclideanSpace.basisFun_apply]
    rfl
  rw [coordinateDivergence_piola_pullback hF (differentiableAt_const _) hV]
  simp [coordinateDivergence_eq_sum]

/-- The unsigned-coordinate transpose of a dual derivative, with its
minus sign suppressed. -/
def surfaceDevelopingChartDiv (k : Fin 2) (f : E → ℝ) (q : E) : ℝ :=
  coordinateDivergence (fun x => f x • B k x) q

include hc hκ hImm hdet in
/-- Moving the adapted density inside the dual derivative gives the exact
Lebesgue divergence of the chart vector times the weighted test. -/
theorem surfaceDevelopingChartDiv_density_read
    {f : M → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) (k : Fin 2) {q : E}
    (hq : q ∈ c.domain) :
    surfaceDevelopingChartDiv κ c k (fun y => J y * f (c.coordinates.symm y)) q =
      J q * surfaceDevelopingDualDerivative κ k f (c.coordinates.symm q) := by
  let u := f ∘ c.coordinates.symm
  have hN : (c.domain : Set E) ∈ 𝓝 q := c.domain.isOpen.mem_nhds hq
  have hu := (((DirichletHolder.contDiffOn_coordinateClosure_infty_of_contMDiff (fun _ : Unit => c)
    (fun _ => hc) hf ()).mono (c.domain_subset_coordinateClosure hc) q hq).contDiffAt
      hN).differentiableAt (by simp)
  have hJ := (((contDiffOn_surfaceDevelopingAreaDensity κ hκ c hc hdet) q hq).contDiffAt
    hN).differentiableAt (by simp)
  have hB := ((contDiffOn_surfaceDevelopingDualChartVector κ hκ hImm c hc k q hq).contDiffAt
    hN).differentiableAt (by simp)
  have hBR : surfaceDevelopingDualDerivative κ k f (c.coordinates.symm q) = fderiv ℝ u q (B k q) :=
    (surfaceDevelopingDualDerivative_eq_chart κ hκ hImm f c hc k
      (c.domain_subset_coordinateClosure hc hq)).trans
      (surfaceDevelopingDualChartDerivative_eq_fderiv κ hf c hc k hq)
  have hEq : (fun y => (J y * f (c.coordinates.symm y)) • B k y) =
      (fun y => u y • (J y • B k y)) := by
    funext y
    rw [smul_smul, mul_comm]
    rfl
  change DifferentiableAt ℝ u q at hu
  have hJB : DifferentiableAt ℝ (fun y => J y • B k y) q := hJ.smul hB
  rw [surfaceDevelopingChartDiv, hEq, coordinateDivergence_smul_of_differentiableAt hu hJB,
    coordinateDivergence_surfaceDevelopingArea_smul_dualChartVector κ hκ c hc hdet k hq,
    mul_zero, add_zero, map_smul, smul_eq_mul, hBR]

omit [T2Space M] [IsManifold (𝓡∂ 2) ∞ M] in
/-- Chart divergence only depends on the input scalar locally. -/
theorem surfaceDevelopingChartDiv_congr {k : Fin 2} {f g : E → ℝ} {q : E}
    (hEq : f =ᶠ[𝓝 q] g) :
    surfaceDevelopingChartDiv κ c k f q = surfaceDevelopingChartDiv κ c k g q := by
  rw [surfaceDevelopingChartDiv, surfaceDevelopingChartDiv, coordinateDivergence_eq_sum,
    coordinateDivergence_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h : (fun x => (f x • B k x) i) =ᶠ[𝓝 q] fun x => (g x • B k x) i :=
    hEq.mono fun x hx => by
      change (f x • B k x) i = (g x • B k x) i
      rw [hx]
  rw [h.fderiv_eq]

end PLaplaceGenus

#print axioms PLaplaceGenus.contDiffOn_surfaceDevelopingAreaDensity
#print axioms PLaplaceGenus.surfaceDevelopingChartDiv_density_read
