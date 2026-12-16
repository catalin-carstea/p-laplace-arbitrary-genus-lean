import SurfaceJetLinearizedResidual
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set Matrix TauCeti TopologicalSpace
open scoped NNReal Manifold ContDiff BigOperators Matrix Topology

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

variable {M ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source q).det)

local notation "E" => ChartPlane
local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)

local notation "J" => SurfaceJets α c

private theorem weighted_conductivity_mulVec_formula (p s : ℝ) (G : Mat₂) (v h : Covector) :
    let q := lengthSq G v
    let d := G⁻¹ *ᵥ v
    let B := (s * Real.sqrt G.det) • G⁻¹
    (s • conductivity p G v) *ᵥ h =
      Real.sqrt q ^ (p - 2) •
        (B *ᵥ h + (((p - 2) / q) * (d ⬝ᵥ h)) • (B *ᵥ v)) := by
  intro q d B
  funext k
  simp only [conductivity, q, d, B, smul_mulVec, add_mulVec, vecMulVec_mulVec,
    op_smul_eq_smul, smul_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

include hc in
private theorem surfaceJetCovector_differentiableAt' (z : J) (i : ι) {x : E}
    (hx : x ∈ (c i).domain) : DifferentiableAt ℝ (surfaceJetCovector c z i) x := by
  apply differentiableAt_pi.mpr
  intro k
  exact (ContinuousLinearMap.apply ℝ ℝ (e k)).differentiableAt.comp x
    (surfaceJetFirst_hasFDerivAt c hc z i hx).differentiableAt

include coeff in
/-- The linearized chart conductivity paired with the variation gradient
is differentiable on the open cores. Only first coordinate derivatives of
the coefficient readings and the second jets are needed. -/
theorem surfaceJetLinearizedChartFlux_differentiableOn
    (p : ℝ) (z₀ w : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (i : ι) :
    DifferentiableOn ℝ (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ w hnc i)
      (c i).domain := by
  intro x hx
  let C (y : E) : Mat₂ := of fun j k => domainRead (c i).coordinateClosure (coeff.inverse i j k) y
  let B (y : E) : Mat₂ := of fun j k => domainRead (c i).coordinateClosure (coeff.weighted i j k) y
  let v := surfaceJetCovector c z₀ i
  let h := surfaceJetCovector c w i
  let d (y : E) := C y *ᵥ v y
  let Q (y : E) := v y ⬝ᵥ d y
  let P (y : E) := Real.sqrt (Q y) ^ (p - 2)
  let A (y : E) := (p - 2) / Q y * (d y ⬝ᵥ h y)
  let L := surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ w hnc i
  let eqv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
  change DifferentiableWithinAt ℝ (⇑eqv ∘ (fun y k => L y k)) (c i).domain x
  apply DifferentiableAt.differentiableWithinAt
  apply eqv.differentiableAt.comp
  apply differentiableAt_pi.mpr
  intro k
  have hv := surfaceJetCovector_differentiableAt' c hc z₀ i hx
  have hh := surfaceJetCovector_differentiableAt' c hc w i hx
  have hCd (j l : Fin 2) : DifferentiableAt ℝ (fun y => C y j l) x :=
    coeff.inverse_differentiable i j l x hx
  have hBd (j l : Fin 2) : DifferentiableAt ℝ (fun y => B y j l) x :=
    coeff.weighted_differentiable i j l x hx
  have hC (y : E) (hy : y ∈ (c i).coordinateClosure) : C y = (g.coeff i y)⁻¹ := by
    ext j l
    change domainRead (c i).coordinateClosure (coeff.inverse i j l) y = _
    rw [domainRead_of_mem _ _ hy, coeff.inverse_value]
  have hB (y : E) (hy : y ∈ (c i).coordinateClosure) :
      B y = (σ ((c i).coordinates.symm y) * Real.sqrt (g.coeff i y).det) • (g.coeff i y)⁻¹ := by
    ext j l
    change domainRead (c i).coordinateClosure (coeff.weighted i j l) y = _
    rw [domainRead_of_mem _ _ hy, coeff.weighted_value]
    rfl
  have hd (j : Fin 2) : DifferentiableAt ℝ (fun y => d y j) x := by
    change DifferentiableAt ℝ (fun y => ∑ l, C y j l * v y l) x
    apply DifferentiableAt.fun_sum
    intro l _
    exact (hCd j l).mul ((differentiableAt_pi.mp hv) l)
  have hQ : DifferentiableAt ℝ Q x := by
    apply DifferentiableAt.fun_sum
    intro j _
    exact ((differentiableAt_pi.mp hv) j).mul (hd j)
  have hx' := (c i).domain_subset_coordinateClosure (hc i) hx
  have hQpos : 0 < Q x := by
    change 0 < v x ⬝ᵥ C x *ᵥ v x
    rw [hC x hx']
    exact (g.posDef i x hx').inv.dotProduct_mulVec_pos (hnc i ⟨x, hx'⟩)
  have hP : DifferentiableAt ℝ P x :=
    ((hQ.sqrt hQpos.ne').hasFDerivAt.rpow_const (Or.inl (Real.sqrt_pos.2 hQpos).ne')).differentiableAt
  have hdh : DifferentiableAt ℝ (fun y => d y ⬝ᵥ h y) x := by
    apply DifferentiableAt.fun_sum
    intro j _
    exact (hd j).mul ((differentiableAt_pi.mp hh) j)
  have hpc : DifferentiableAt ℝ (fun _ : E => p - 2) x := differentiableAt_const _
  have hA : DifferentiableAt ℝ A x := by
    have he : A = (fun _ : E => p - 2) * Q⁻¹ * (fun y => d y ⬝ᵥ h y) := by
      funext y
      change (p - 2) / Q y * (d y ⬝ᵥ h y) = (p - 2) * (Q y)⁻¹ * (d y ⬝ᵥ h y)
      rw [div_eq_mul_inv]
    rw [he]
    exact (hpc.mul (hQ.inv hQpos.ne')).mul hdh
  have hBv : DifferentiableAt ℝ (fun y => (B y *ᵥ v y) k) x := by
    change DifferentiableAt ℝ (fun y => ∑ j, B y k j * v y j) x
    apply DifferentiableAt.fun_sum
    intro l _
    exact (hBd k l).mul ((differentiableAt_pi.mp hv) l)
  have hBh : DifferentiableAt ℝ (fun y => (B y *ᵥ h y) k) x := by
    change DifferentiableAt ℝ (fun y => ∑ j, B y k j * h y j) x
    apply DifferentiableAt.fun_sum
    intro l _
    exact (hBd k l).mul ((differentiableAt_pi.mp hh) l)
  have hform : (fun y => L y k) =ᶠ[𝓝 x]
      (fun y => P y * ((B y *ᵥ h y) k + A y * (B y *ᵥ v y) k)) := by
    filter_upwards [(c i).domain.isOpen.eventually_mem hx] with y hy
    have hy' := (c i).domain_subset_coordinateClosure (hc i) hy
    change ((σ ((c i).coordinates.symm y) • conductivity p (g.coeff i y) (v y)) *ᵥ h y) k = _
    have heq := congrFun (weighted_conductivity_mulVec_formula p (σ ((c i).coordinates.symm y))
      (g.coeff i y) (v y) (h y)) k
    simpa only [P, Q, A, d, hC y hy', hB y hy', lengthSq, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using heq
  exact (hP.mul (hBh.add (hA.mul hBv))).congr_of_eventuallyEq hform

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceJetLinearizedChartFlux_differentiableOn
