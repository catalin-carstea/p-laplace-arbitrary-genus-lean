import SurfaceReducedResponse

open Filter Set MeasureTheory TopologicalSpace Matrix TauCeti
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace PLaplaceGenus

theorem apply_self_eq_exponent_mul_of_local_homogeneity
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : X → ℝ) (L : X →L[ℝ] ℝ) (f : X) (hE : HasFDerivAt E L f)
    (r : ℝ) (hr : ∀ᶠ t : ℝ in 𝓝 1, E (t • f) = t ^ r * E f) :
    L f = r * E f := by
  have hLine : HasDerivAt (fun t : ℝ => t • f) f 1 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (1 : ℝ)).smul_const f
  have h₁ : HasDerivAt (fun t : ℝ => E (t • f)) (L f) 1 :=
    (show HasFDerivAt E L ((1 : ℝ) • f) from by rwa [one_smul]).comp_hasDerivAt 1 hLine
  have h₂ : HasDerivAt (fun t : ℝ => t ^ r * E f) (r * E f) 1 := by
    simpa only [Real.one_rpow, mul_one] using
      (Real.hasDerivAt_rpow_const (x := 1) (p := r) (Or.inl one_ne_zero)).mul_const (E f)
  exact h₁.unique (h₂.congr_of_eventuallyEq hr)

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [Fintype ι] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

include hc horient hp in
set_option maxHeartbeats 2800000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- The weak boundary current applied to its own trace equals the
exponent times the reduced Dirichlet energy. -/
theorem surfaceReducedEnergy_euler
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g : SurfaceMetricInCharts c) (σ : M → ℝ) (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (f : BoundaryTraceSpace (p := p) c hc) :
    let E := surfaceReducedEnergy hp hpTop c hc horient g σ ρ hρ
    fderiv ℝ E f f = p.toReal * E f := by
  intro E
  obtain ⟨u, _, _, _, hD, _, hscale⟩ := surfaceReducedEnergy_spec hp hpTop c hc horient hinner root hroot
    g σ hσ hσpos ρ hρ
  apply apply_self_eq_exponent_mul_of_local_homogeneity E _ f (hD f).hasFDerivAt _
  have h1 : (1 : ℝ) ∈ Ioi (0 : ℝ) := by norm_num
  have hnear : ∀ᶠ t : ℝ in 𝓝 1, t ∈ Ioi (0 : ℝ) := isOpen_Ioi.mem_nhds h1
  exact hnear.mono (fun t ht => hscale t ht f)

include hc horient hp in
/-- Equality of the weak current on the trace diagonal recovers the
entire reduced energy for a fixed exponent. -/
theorem surfaceReducedEnergy_eq_of_currentDiagonal
    (hinner : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (g₀ g₁ : SurfaceMetricInCharts c) (σ₀ σ₁ : M → ℝ)
    (hσ₀ : Continuous σ₀) (hσ₁ : Continuous σ₁)
    (hσP₀ : ∀ x, 0 < σ₀ x) (hσP₁ : ∀ x, 0 < σ₁ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source)) :
    let E₀ := surfaceReducedEnergy hp hpTop c hc horient g₀ σ₀ ρ hρ
    let E₁ := surfaceReducedEnergy hp hpTop c hc horient g₁ σ₁ ρ hρ
    (∀ f : BoundaryTraceSpace (p := p) c hc, fderiv ℝ E₀ f f = fderiv ℝ E₁ f f) →
    E₀ = E₁ := by
  intro E₀ E₁ hEq
  funext f
  have h₀ : fderiv ℝ E₀ f f = p.toReal * E₀ f := surfaceReducedEnergy_euler hc horient hp hpTop
    hinner root hroot g₀ σ₀ hσ₀ hσP₀ ρ hρ f
  have h₁ : fderiv ℝ E₁ f f = p.toReal * E₁ f := surfaceReducedEnergy_euler hc horient hp hpTop
    hinner root hroot g₁ σ₁ hσ₁ hσP₁ ρ hρ f
  have hpR := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hpTop
  exact mul_left_cancel₀ hpR.ne' (h₀.symm.trans ((hEq f).trans h₁))

end PLaplaceGenus

#print axioms PLaplaceGenus.surfaceReducedEnergy_eq_of_currentDiagonal
