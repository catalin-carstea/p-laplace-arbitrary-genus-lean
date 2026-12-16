import SurfaceJetLinearizedResidual
import DirectionalHolderReadings
import CoordinateJetDivergenceReadings

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 170000

open Filter Function Set Matrix TauCeti
open scoped NNReal ContDiff Manifold Matrix BigOperators Topology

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
local notation "G" => E →L[ℝ] ℝ

variable {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ) (hα : α ≤ 1)

local notation "J" => SurfaceJets α c

include coeff hα in
/-- The normalized linearized surface residual has actual Hölder principal and drift
readings. The principal form is the conductivity divided by reference volume. -/
theorem exists_surfaceJetLinearized_coefficientReadings
    (p : ℝ) (z₀ : J)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (i : ι) :
    ∃ (A : Fin 2 → Fin 2 → HolderSpace α (c i).coordinateClosure ℝ)
      (B : Fin 2 → HolderSpace α (c i).coordinateClosure ℝ),
      (∀ x : (c i).coordinateClosure, Matrix.of (fun k l => A k l x) =
        (Real.sqrt (reference.coeff i x).det)⁻¹ •
          linearizedChartDensity p g σ (surfaceJetNoncriticalCovectors c hc horient z₀ hnc) i x) ∧
      ∀ (w : J) (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
        normalizedChartResidual c reference
          (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ w hnc) i x =
          (∑ k, ∑ l, A k l x * surfaceJetSecond c w i x (e k) (e l)) +
            ∑ l, B l x * surfaceJetCovector c w i x l := by
  let S := (c i).coordinateClosure
  let U := ((c i).domain : Set E)
  have hU : IsOpen U := (c i).domain.isOpen
  have hUS : U ⊆ S := (c i).domain_subset_coordinateClosure (hc i)
  let : CompactSpace S := isCompact_iff_compactSpace.mp (c i).isCompact_coordinateClosure
  let r := (p - 2) / 2
  let cov := surfaceJetCovector c z₀ i
  let K := linearizedChartDensity p g σ (surfaceJetNoncriticalCovectors c hc horient z₀ hnc) i
  let CC (k l j : Fin 2) : DirectionalHolderReading α S U (e k) :=
    ⟨coeff.inverse i l j, coeff.dInverse i k l j,
      coeff.inverse_differentiable i l j, coeff.dInverse_value i k l j⟩
  let BB (k j : Fin 2) : DirectionalHolderReading α S U (e k) :=
    ⟨coeff.weighted i k j, coeff.dWeighted i k j,
      coeff.weighted_differentiable i k j, coeff.dWeighted_value i k j⟩
  let vv (j : Fin 2) := surfaceJetFirstL c hc (B := fun _ => ∅) hα i j z₀
  let dv (k j : Fin 2) := surfaceJetSecondL c (B := fun _ => ∅) i k j z₀
  have hv (j : Fin 2) (x : S) : vv j x = cov x j := by
    rw [show vv j x = surfaceJetFirstL c hc (B := fun _ => ∅) hα i j z₀ x from rfl,
      surfaceJetFirstL_apply]
    unfold cov surfaceJetCovector surfaceJetFirst
    rw [domainRead_of_mem _ _ x.property]
  have hvD (j : Fin 2) (x : E) (hx : x ∈ U) : HasFDerivAt (domainRead S (vv j))
      ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (surfaceJetSecond c z₀ i x)) x := by
    have hh := (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x
      (surfaceJetFirst_hasFDerivAt c hc z₀ i hx)
    have he : domainRead S (vv j) =ᶠ[𝓝 x] fun y => cov y j := by
      apply (hU.eventually_mem hx).mono
      intro y hy
      rw [domainRead_of_mem _ _ (hUS hy)]
      exact hv j ⟨y, hUS hy⟩
    exact hh.congr_of_eventuallyEq he
  let VV (k j : Fin 2) : DirectionalHolderReading α S U (e k) := {
    value := vv j
    deriv := dv k j
    diff := fun x hx => (hvD j x hx).differentiableAt
    deriv_spec := by
      intro x hx
      rw [(hvD j x hx).fderiv]
      simp only [ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply]
      unfold surfaceJetSecond
      rw [domainRead_of_mem _ _ x.property]
      rfl }
  let DD (k j : Fin 2) : DirectionalHolderReading α S U (e k) :=
    DirectionalHolderReading.sum hU hUS Finset.univ fun l => (CC k j l).mul hU hUS (VV k l)
  let TT (k : Fin 2) : DirectionalHolderReading α S U (e k) :=
    DirectionalHolderReading.sum hU hUS Finset.univ fun j => (BB k j).mul hU hUS (VV k j)
  let QQ (k : Fin 2) : DirectionalHolderReading α S U (e k) :=
    DirectionalHolderReading.sum hU hUS Finset.univ fun j => (VV k j).mul hU hUS (DD k j)
  have hDread (k j : Fin 2) (x : S) :
      (DD k j).value x = ((g.coeff i x)⁻¹ *ᵥ cov x) j := by
    change (∑ l, coeff.inverse i j l * vv l) x = _
    simp only [HolderSpace.sum_apply, HolderSpace.mul_apply, coeff.inverse_value, hv, Matrix.mulVec, dotProduct]
  have hTread (k : Fin 2) (x : S) :
      (TT k).value x = (σ ((c i).coordinates.symm x) * Real.sqrt (g.coeff i x).det) *
        ((g.coeff i x)⁻¹ *ᵥ cov x) k := by
    change (∑ l, coeff.weighted i k l * vv l) x = _
    simp only [HolderSpace.sum_apply, HolderSpace.mul_apply, coeff.weighted_value, hv, Matrix.mulVec, dotProduct,
      Finset.mul_sum, mul_assoc]
  have hQread (k : Fin 2) (x : S) : (QQ k).value x = lengthSq (g.coeff i x) (cov x) := by
    change (∑ j, vv j * (DD k j).value) x = _
    simp only [HolderSpace.sum_apply, HolderSpace.mul_apply, hv, hDread, lengthSq, dotProduct]
  have hQpos (k : Fin 2) (x : S) : 0 < (QQ k).value x := by
    rw [hQread]
    exact (g.posDef i x x.property).inv.dotProduct_mulVec_pos (hnc i x)
  let AA (k j : Fin 2) : DirectionalHolderReading α S U (e k) :=
    (((QQ k).rpow hU hUS r (hQpos k)).mul hU hUS (BB k j)).add hU hUS
      (((((QQ k).rpow hU hUS (r - 1) (hQpos k)).mul hU hUS (TT k)).mul hU hUS (DD k j)).scale hU hUS
        (p - 2))
  have hAread (k j : Fin 2) (x : S) : (AA k j).value x = K x k j := by
    change ((((QQ k).rpow hU hUS r (hQpos k)).value * coeff.weighted i k j) +
      (p - 2) • (((QQ k).rpow hU hUS (r - 1) (hQpos k)).value * (TT k).value * (DD k j).value)) x = _
    simp only [HolderSpace.add_apply, HolderSpace.mul_apply, HolderSpace.smul_apply,
      DirectionalHolderReading.rpow_value, hQread, hTread, hDread, coeff.weighted_value, smul_eq_mul]
    let q := lengthSq (g.coeff i x) (cov x)
    have hq : 0 < q := (g.posDef i x x.property).inv.dotProduct_mulVec_pos (hnc i x)
    change q ^ r * _ + (p - 2) * (q ^ (r - 1) * _ * _) = _
    unfold K linearizedChartDensity conductivity
    change _ = σ ((c i).coordinates.symm x) *
      ((Real.sqrt (g.coeff i x).det * Real.sqrt q ^ (p - 2)) *
        ((g.coeff i x)⁻¹ k j + (p - 2) / q *
          (((g.coeff i x)⁻¹ *ᵥ cov x) k * ((g.coeff i x)⁻¹ *ᵥ cov x) j)))
    rw [← Real.rpow_div_two_eq_sqrt (p - 2) hq.le, Real.rpow_sub hq, Real.rpow_one]
    change _ = σ ((c i).coordinates.symm x) *
      ((Real.sqrt (g.coeff i x).det * q ^ r) * _)
    ring
  let A (k j : Fin 2) := coeff.densityInv i * (AA k j).value
  let B (j : Fin 2) := coeff.densityInv i * ∑ k, (AA k j).deriv
  refine ⟨A, B, ?_, ?_⟩
  · intro x
    ext k j
    simp [A, K, HolderSpace.mul_apply, coeff.densityInv_value, hAread]
  · intro w x hx
    have he (k j : Fin 2) :
        domainRead S (AA k j).value =ᶠ[𝓝 (x : E)] fun y => K y k j := by
      apply (hU.eventually_mem hx).mono
      intro y hy
      rw [domainRead_of_mem _ _ (hUS hy)]
      exact hAread k j ⟨y, hUS hy⟩
    have ha (k j : Fin 2) : DifferentiableAt ℝ (fun y => K y k j) (x : E) :=
      ((AA k j).diff _ hx).congr_of_eventuallyEq (he k j).symm
    have hAd (k j : Fin 2) :
        (AA k j).deriv x = fderiv ℝ (fun y => K y k j) (x : E) (e k) := by
      rw [(AA k j).deriv_spec x hx, (he k j).fderiv_eq (𝕜 := ℝ)]
    let F := surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ w hnc i
    have hF : ∀ᶠ y in 𝓝 (x : E), ∀ k, F y k = ∑ j, K y k j * surfaceJetFirst c w i y (e j) :=
      Eventually.of_forall fun _ _ => rfl
    have hd := coordinateDivergence_of_matrix_gradient_reading ha
      (surfaceJetFirst_hasFDerivAt c hc w i hx) hF
    unfold normalizedChartResidual
    change coordinateDivergence F x / Real.sqrt (reference.coeff i x).det = _
    rw [hd, div_eq_mul_inv, add_mul, Finset.sum_mul]
    simp only [A, B, HolderSpace.mul_apply, HolderSpace.sum_apply, coeff.densityInv_value, hAread,
      coordinateJetDrift, map_sum, map_smul, smul_eq_mul, hAd, surfaceJetCovector]
    rw [Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    · exact Finset.sum_congr rfl fun l _ => by ring

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.exists_surfaceJetLinearized_coefficientReadings
