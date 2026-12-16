import SurfaceFlatTraceSolution
import SurfaceJetClosedRegularity

noncomputable section

open Set Function TauCeti
open scoped ContDiff Manifold NNReal ENNReal

namespace PLaplaceGenus.DirichletHolder

open RelativelyCompactSurfaceChart

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace H M] [IsManifold HS ∞ M]
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas H M) {α : ℝ≥0}

include hc in
set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The jet norm bounds the actual value, first derivative, second derivative
and the second derivative's Hölder constant on the closed chart cores. -/
theorem surfaceJetValue_quantitative_chart_read
    (z : SurfaceJets α c) {f : M → ℝ}
    (hRead : ∀ i (x : (c i).coordinateClosure),
      f ((c i).coordinates.symm x) = surfaceJetChartValue c z i x) (i : ι) :
    let K := (c i).coordinateClosure
    let F := f ∘ (c i).coordinates.symm
    let D := fderivWithin ℝ F K
    let Hess := fderivWithin ℝ D K
    (∀ x ∈ K, surfaceJetCovector c z i x =
        fun j => D x ((EuclideanSpace.basisFun (Fin 2) ℝ) j)) ∧
      (∀ x ∈ K, ‖F x‖ ≤ ‖z‖ ∧ ‖D x‖ ≤ ‖z‖ ∧ ‖Hess x‖ ≤ ‖z‖) ∧
      HolderOnWith ‖z‖₊ α Hess K := by
  intro K F D Hess
  let jet := z.val i
  let f₀ := domainRead K jet.val.1
  let D₀ := domainRead K jet.val.2.1
  let H₀ := domainRead K jet.val.2.2.toBoundedContinuousFunction
  have hK : K = closure ((c i).domain : Set ChartPlane) :=
    (c i).coordinateClosure_eq_closure_domain (hc i)
  have hInt : interior K = (c i).domain := (c i).interior_coordinateClosure_eq_domain (hc i)
  have hKU : UniqueDiffOn ℝ K :=
    uniqueDiffOn_convex (hK ▸ (c i).convex_domain.closure) (hInt ▸ (c i).domain_nonempty)
  have hFC : ContinuousOn f₀ K := continuousOn_domainRead _ _
  have hDC : ContinuousOn D₀ K := continuousOn_domainRead _ _
  have hHC : ContinuousOn H₀ K := continuousOn_domainRead _ _
  have hDf : ∀ x ∈ K, HasFDerivWithinAt f₀ (D₀ x) K x := by
    rw [hK] at hFC hDC ⊢
    refine fun x hx => hasFDerivWithinAt_closure_of_convex (c i).convex_domain hFC hDC ?_ hx
    simpa only [← hInt] using jet.property.1
  have hDD : ∀ x ∈ K, HasFDerivWithinAt D₀ (H₀ x) K x := by
    rw [hK] at hDC hHC ⊢
    refine fun x hx => hasFDerivWithinAt_closure_of_convex (c i).convex_domain hDC hHC ?_ hx
    simpa only [← hInt] using jet.property.2.1
  have hF : EqOn F f₀ K := fun x hx => hRead i ⟨x,hx⟩
  have hD : EqOn D D₀ K := fun x hx => by
    change fderivWithin ℝ F K x = D₀ x
    rw [fderivWithin_congr hF (hF hx)]
    exact (hDf x hx).fderivWithin (hKU x hx)
  have hH : EqOn Hess H₀ K := fun x hx => by
    change fderivWithin ℝ D K x = H₀ x
    rw [fderivWithin_congr hD (hD hx)]
    exact (hDD x hx).fderivWithin (hKU x hx)
  have hJet : ‖jet.val‖ ≤ ‖z‖ := norm_le_pi_norm z.val i
  have h₀ : ‖jet.val.1‖ ≤ ‖z‖ := (norm_fst_le jet.val).trans hJet
  have h₁ : ‖jet.val.2.1‖ ≤ ‖z‖ := (norm_fst_le jet.val.2).trans ((norm_snd_le jet.val).trans hJet)
  have h₂ : ‖jet.val.2.2‖ ≤ ‖z‖ := (norm_snd_le jet.val.2).trans ((norm_snd_le jet.val).trans hJet)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [hD hx]
    rfl
  · intro x hx
    rw [hF hx,hD hx,hH hx]
    change ‖domainRead K jet.val.1 x‖ ≤ ‖z‖ ∧ ‖domainRead K jet.val.2.1 x‖ ≤ ‖z‖ ∧
      ‖domainRead K jet.val.2.2.toBoundedContinuousFunction x‖ ≤ ‖z‖
    simp only [domainRead_of_mem _ _ hx]
    exact ⟨(jet.val.1.norm_coe_le_norm _).trans h₀,(jet.val.2.1.norm_coe_le_norm _).trans h₁,
      (jet.val.2.2.toBoundedContinuousFunction.norm_coe_le_norm _).trans
        (jet.val.2.2.norm_toBoundedContinuousFunction_le.trans h₂)⟩
  · intro x hx y hy
    rw [hH hx,hH hy]
    change edist (domainRead K jet.val.2.2.toBoundedContinuousFunction x)
      (domainRead K jet.val.2.2.toBoundedContinuousFunction y) ≤ _
    simp only [domainRead_of_mem _ _ hx,domainRead_of_mem _ _ hy]
    have hBound : ‖jet.val.2.2‖₊ ≤ ‖z‖₊ := by exact_mod_cast h₂
    exact (jet.val.2.2.holderWith_nnnorm.mono hBound) ⟨x,hx⟩ ⟨y,hy⟩

set_option maxHeartbeats 3800000 in
set_option synthInstance.maxHeartbeats 160000 in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the finite atlas jet estimate to the actual difference of the
fixed-trace solution and its affine reference. -/
theorem SurfaceFlatFixedTraceSolution.chart_quantitative_difference
    (ho : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source x).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp : 1 < p} {hfin : p ≠ ⊤}
    {ρ : SmoothPartitionOfUnity ι HS M univ}
    {hρ : ρ.IsSubordinate (fun i => (c i).source)}
    {A : surfaceMetricCoefficientSpace c α} {z z₀ : SurfaceJets α c} {ℓ : M → ℝ}
    (u : SurfaceFlatFixedTraceSolution c hc ho hp hfin ρ hρ A z ℓ)
    (hℓ : ∀ i (x : (c i).coordinateClosure),
      ℓ ((c i).coordinates.symm x) = surfaceJetChartValue c z₀ i x) (i : ι) :
    let K := (c i).coordinateClosure
    let F := (fun y => u.value y - ℓ y) ∘ (c i).coordinates.symm
    let D := fderivWithin ℝ F K
    let Hess := fderivWithin ℝ D K
    (∀ x ∈ K, ‖F x‖ ≤ ‖z-z₀‖ ∧ ‖D x‖ ≤ ‖z-z₀‖ ∧ ‖Hess x‖ ≤ ‖z-z₀‖) ∧
      HolderOnWith ‖z-z₀‖₊ α Hess K := by
  have hRead (j : ι) (x : (c j).coordinateClosure) :
      (fun y => u.value y - ℓ y) ((c j).coordinates.symm x) =
        surfaceJetChartValue c (z-z₀) j x := by
    change u.value ((c j).coordinates.symm x) - ℓ ((c j).coordinates.symm x) = _
    rw [u.chart_value j x,hℓ j x]
    simp only [surfaceJetChartValue,domainRead_of_mem _ _ x.property]
    rfl
  exact (surfaceJetValue_quantitative_chart_read c hc (z-z₀) hRead i).2

end PLaplaceGenus.DirichletHolder

#print axioms PLaplaceGenus.DirichletHolder.surfaceJetValue_quantitative_chart_read

#print axioms PLaplaceGenus.DirichletHolder.SurfaceFlatFixedTraceSolution.chart_quantitative_difference
