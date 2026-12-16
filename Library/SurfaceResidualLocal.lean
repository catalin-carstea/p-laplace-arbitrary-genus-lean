import SurfaceJetReadings
import SurfacePiola
import CoordinateResidualFormula
import HolderResidualPolynomials
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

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

private abbrev CoreHolder (α : ℝ≥0) (i : ι) := HolderSpace α (c i).coordinateClosure ℝ
private abbrev read (i : ι) {α : ℝ≥0} (f : CoreHolder c α i) : E → ℝ :=
  domainRead (c i).coordinateClosure f
private abbrev dx (k : Fin 2) (f : E → ℝ) (x : E) := fderiv ℝ f x (e k)

/-- The fixed metric and weight are supplied in closed-chart Hölder coordinates.
The first-derivative fields are required to read the classical derivatives on
the open chart domains. The density field is the inverse reference volume. -/
structure SurfaceResidualCoefficients (α : ℝ≥0)
    (reference g : SurfaceMetricInCharts c) (σ : M → ℝ) where
  inverse : ∀ i, Fin 2 → Fin 2 → CoreHolder c α i
  weighted : ∀ i, Fin 2 → Fin 2 → CoreHolder c α i
  dInverse : ∀ i, Fin 2 → Fin 2 → Fin 2 → CoreHolder c α i
  dWeighted : ∀ i, Fin 2 → Fin 2 → CoreHolder c α i
  densityInv : ∀ i, CoreHolder c α i
  inverse_value : ∀ i j k (x : (c i).coordinateClosure),
    inverse i j k x = (g.coeff i x)⁻¹ j k
  weighted_value : ∀ i j k (x : (c i).coordinateClosure),
    weighted i j k x =
      σ ((c i).coordinates.symm x) * Real.sqrt (g.coeff i x).det * (g.coeff i x)⁻¹ j k
  densityInv_value : ∀ i (x : (c i).coordinateClosure),
    densityInv i x = (Real.sqrt (reference.coeff i x).det)⁻¹
  inverse_differentiable : ∀ i j k x, x ∈ (c i).domain →
    DifferentiableAt ℝ (read c i (inverse i j k)) x
  weighted_differentiable : ∀ i j k x, x ∈ (c i).domain →
    DifferentiableAt ℝ (read c i (weighted i j k)) x
  dInverse_value : ∀ i k l j (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
    dInverse i k l j x = dx k (read c i (inverse i l j)) x
  dWeighted_value : ∀ i k j (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
    dWeighted i k j x = dx k (read c i (weighted i k j)) x

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)
  (hα : α ≤ 1)

local notation "J" => SurfaceJets α c

variable [Fintype ι]

theorem surfaceJetQ_eq_lengthSq (z : J) (i : ι) (x : (c i).coordinateClosure) :
    jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z x =
      lengthSq (g.coeff i x) (surfaceJetCovector c z i x) := by
  unfold jetQ lengthSq Matrix.mulVec dotProduct
  simp only [HolderSpace.sum_apply, HolderSpace.mul_apply, coeff.inverse_value, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  have hz (l : Fin 2) : surfaceJetFirstL c hc (B := fun _ => ∅) hα i l z x = surfaceJetCovector c z i x l := by
    rw [surfaceJetFirstL_apply, surfaceJetCovector, surfaceJetFirst, domainRead_of_mem _ _ x.2]
  rw [hz, hz]
  ring

omit [Fintype ι] in
include hc in
private theorem surfaceJetCovector_has_component_derivative (z : J) (i : ι) (l : Fin 2)
    (x : (c i).coordinateClosure) (hx : (x : E) ∈ (c i).domain) :
    let V (y : E) := surfaceJetCovector c z i y l
    DifferentiableAt ℝ V x ∧
      ∀ k, dx k V x = surfaceJetSecondL c (B := fun _ => ∅) i k l z x := by
  intro V
  let ev : (E →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e l)
  have hv : HasFDerivAt V (ev.comp (surfaceJetSecond c z i x)) (x : E) :=
    ev.hasFDerivAt.comp _ (surfaceJetFirst_hasFDerivAt c hc z i hx)
  refine ⟨hv.differentiableAt, fun k => ?_⟩
  have he : fderiv ℝ V x = ev.comp (surfaceJetSecond c z i x) := hv.fderiv
  change fderiv ℝ V x (e k) = _
  rw [he, surfaceJetSecondL_apply]
  change surfaceJetSecond c z i x (e k) (e l) = _
  rw [surfaceJetSecond, domainRead_of_mem _ _ x.2]
  rfl

private theorem weightedFlux_eq_jetFlux {p : ℝ} (z : J) (i : ι) (x : (c i).coordinateClosure)
    (k : Fin 2) :
    weightedSurfaceChartFlux c p g σ (surfaceJetCovector c z) i x k =
      (jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z x) ^ ((p - 2) / 2) *
        (∑ j, coeff.weighted i k j x * surfaceJetFirstL c hc (B := fun _ => ∅) hα i j z x) := by
  rw [surfaceJetQ_eq_lengthSq c hc coeff hα]
  unfold weightedSurfaceChartFlux fluxVector
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff.weighted_value]
  have hz : surfaceJetFirstL c hc (B := fun _ => ∅) hα i j z x = surfaceJetCovector c z i x j := by
    rw [surfaceJetFirstL_apply, surfaceJetCovector, surfaceJetFirst, domainRead_of_mem _ _ x.2]
  rw [hz]
  ring


def surfaceHolderResidualValue (r : ℝ) (z : J) (i : ι) (x : (c i).coordinateClosure) : ℝ :=
  let v := surfaceJetFirstL c hc (B := fun _ => ∅) hα i
  let h := surfaceJetSecondL c (B := fun _ => ∅) i
  let Q := jetQ (coeff.inverse i) v z x
  Q ^ r * jetP (coeff.weighted i) (coeff.dWeighted i) v h z x +
    r * Q ^ (r - 1) * jetR (coeff.inverse i) (coeff.weighted i) (coeff.dInverse i) v h z x

set_option maxHeartbeats 2500000 in
theorem surfaceWeightedFlux_local_residual {p : ℝ} (z : J) (i : ι)
    (x : (c i).coordinateClosure) (hx : (x : E) ∈ (c i).domain)
    (hq : 0 < jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z x) :
    let r := (p - 2) / 2
    let V := weightedSurfaceChartFlux c p g σ (surfaceJetCovector c z)
    DifferentiableAt ℝ (V i) (x : E) ∧
    normalizedChartResidual c reference V i x =
      coeff.densityInv i x * surfaceHolderResidualValue c hc coeff hα r z i x := by
  intro r V
  let C (k l : Fin 2) := read c i (coeff.inverse i k l)
  let B (k l : Fin 2) := read c i (coeff.weighted i k l)
  let v (k : Fin 2) (y : E) := surfaceJetCovector c z i y k
  let Q (y : E) := ∑ k, ∑ l, C k l y * v k y * v l y
  let T (k : Fin 2) (y : E) := ∑ l, B k l y * v l y
  have hveq (y : (c i).coordinateClosure) (k : Fin 2) :
      v k y = surfaceJetFirstL c hc (B := fun _ => ∅) hα i k z y := by
    rw [surfaceJetFirstL_apply]
    change surfaceJetFirst c z i y (e k) = _
    rw [surfaceJetFirst, domainRead_of_mem _ _ y.2]
  have hQ (y : (c i).coordinateClosure) :
      Q y = jetQ (coeff.inverse i) (surfaceJetFirstL c hc (B := fun _ => ∅) hα i) z y := by
    simp only [Q, C, domainRead_of_mem _ _ y.2, hveq, jetQ,
      HolderSpace.sum_apply, HolderSpace.mul_apply]
  have hT (y : (c i).coordinateClosure) (k : Fin 2) :
      T k y = ∑ j, coeff.weighted i k j y * surfaceJetFirstL c hc (B := fun _ => ∅) hα i j z y := by
    simp only [T, B, domainRead_of_mem _ _ y.2, hveq]
  have hF : ∀ᶠ y in 𝓝 (x : E), ∀ k, V i y k = Q y ^ r * T k y := by
    filter_upwards [(c i).domain.isOpen.mem_nhds hx] with y hy k
    let q : (c i).coordinateClosure := ⟨y, (c i).domain_subset_coordinateClosure (hc i) hy⟩
    change V i q k = Q q ^ r * T k q
    rw [hQ q, hT q]
    exact weightedFlux_eq_jetFlux c hc coeff hα z i q k
  have hCd (k l : Fin 2) : DifferentiableAt ℝ (C k l) (x : E) :=
    coeff.inverse_differentiable i k l x hx
  have hBd (k l : Fin 2) : DifferentiableAt ℝ (B k l) (x : E) :=
    coeff.weighted_differentiable i k l x hx
  have hvd (k : Fin 2) := (surfaceJetCovector_has_component_derivative c hc z i k x hx).1
  have hvDeriv (k l : Fin 2) : dx k (v l) x = surfaceJetSecondL c (B := fun _ => ∅) i k l z x :=
    (surfaceJetCovector_has_component_derivative c hc z i l x hx).2 k
  have hQ₀ : Q x ≠ 0 := by rw [hQ x]; exact hq.ne'
  constructor
  · let equiv := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm
    change DifferentiableAt ℝ (⇑equiv ∘ (fun y k => V i y k)) (x : E)
    apply equiv.differentiableAt.comp
    apply differentiableAt_pi.mpr
    intro k
    have hQd : DifferentiableAt ℝ Q (x : E) := by
      apply DifferentiableAt.fun_sum
      intro j _
      apply DifferentiableAt.fun_sum
      intro l _
      exact ((hCd j l).mul (hvd j)).mul (hvd l)
    have hTd : DifferentiableAt ℝ (T k) (x : E) :=
      DifferentiableAt.fun_sum (fun j _ => (hBd k j).mul (hvd j))
    exact ((hQd.hasFDerivAt.rpow_const (p := r) (Or.inl hQ₀)).differentiableAt.mul hTd)
      |>.congr_of_eventuallyEq (hF.mono fun y hy => hy k)
  · have hdiv := coordinateDivergence_eq_jetResidual r C B v hCd hBd hvd hQ₀ hF
    change coordinateDivergence (V i) x = Q x ^ r *
        (∑ k, ∑ j, (B k j x * dx k (v j) x + dx k (B k j) x * v j x)) +
      r * Q x ^ (r - 1) * (∑ k, (∑ l, ∑ j, (dx k (C l j) x * v l x * v j x +
        C l j x * (dx k (v l) x * v j x + v l x * dx k (v j) x))) * T k x) at hdiv
    have hThird (k l j : Fin 2) : dx k (C l j) x = coeff.dInverse i k l j x :=
      (coeff.dInverse_value i k l j x hx).symm
    have hLower (k j : Fin 2) : dx k (B k j) x = coeff.dWeighted i k j x :=
      (coeff.dWeighted_value i k j x hx).symm
    have hraw : coordinateDivergence (V i) x = surfaceHolderResidualValue c hc coeff hα r z i x := by
      simpa only [surfaceHolderResidualValue, jetP, jetR, HolderSpace.sum_apply, HolderSpace.mul_apply,
        HolderSpace.add_apply, hQ x, hT x, hveq x, hvDeriv, hThird, hLower, C, B,
        domainRead_of_mem _ _ x.2] using hdiv
    unfold normalizedChartResidual
    rw [hraw, coeff.densityInv_value]
    exact div_eq_inv_mul _ _

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.SurfaceResidualCoefficients
#print axioms PLaplaceGenus.DirichletHolder.surfaceJetQ_eq_lengthSq
#print axioms PLaplaceGenus.DirichletHolder.surfaceWeightedFlux_local_residual
