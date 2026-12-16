import Proof.Glue.G17InvCompat
import Proof.Glue.G17InvClauses

/-!
# Theorem 1.7: premise P2 (instance invariance)

`Decompose17.instanceInvariance17 : Decompose17.InstanceInvariance17`. In the presentation `b`
the clauses are first moved from the endpoint family `c'` to the reference family `c`
(`Transport17.presentationInvariance17`, partition transported from `a`); then
`Invariance17.analyticClauses_cross` identifies the clauses for `c` in `b` (metric
`surfaceAtlasMetric hMax g`) with those in `a` (metric `g`).
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedSectionVars false

namespace PLaplaceGenus.Invariance17
open RelativelyCompactSurfaceChart Transport17
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

variable {M ι : Type} [top : TopologicalSpace M] [T2Space M] [Fintype ι] {a b : ChartedSpace H M}
  [ha : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top a] [hb : @IsManifold ℝ _ _ _ _ _ _ HS ∞ M top b]

local notation "Max(" cs ")" => @IsManifold.maximalAtlas ℝ _ _ _ _ _ _ HS ∞ M top cs
/-! ## The analytic clauses for the same family in the two presentations -/

theorem analyticClauses_cross [CompactSpace M] [ConnectedSpace M] (hMax : Max(a) = Max(b))
    (c : ι → RelativelyCompactSurfaceChart M)
    (hca : ∀ i, (c i).chart ∈ @atlas H _ M top a) (hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b)
    (horient : @OrientedFamily M ι top a c) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpTop : p ≠ ⊤)
    (g : letI := a; letI := ha
      ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (ρ : letI := a; SmoothPartitionOfUnity ι HS M univ)
    (hρ : letI := a; ρ.IsSubordinate (fun i => (c i).source))
    (hρ' : letI := b; (transportPartition hMax ρ).IsSubordinate (fun i => (c i).source))
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M) (dens : κ → ℝ → ℝ) (χ : ℤ) :
    (letI := b; letI := hb; AnalyticClauses17 c hcb horient hp hpTop
      (@surfaceAtlasMetric M top a b ha hb hMax g) σ (transportPartition hMax ρ) hρ' γ dens χ) →
    (letI := a; letI := ha; AnalyticClauses17 c hca horient hp hpTop g σ ρ hρ γ dens χ) := by
  intro h
  obtain ⟨C⟩ := exists_crossCompat hMax c hca hcb horient hp hpTop g σ ρ hρ hρ'
  refine clauses_instance γ dens hMax
    (⇑(letI := a; letI := ha; surfaceBoundaryTraceL c hca horient hp hpTop))
    (letI := a; letI := ha; surfaceReducedEnergy hp hpTop c hca horient
      (SurfaceMetricInCharts.ofIntrinsic c hca g.toContinuousRiemannianMetric) σ ρ hρ)
    (letI := a; letI := ha; surfaceBulk hpTop c hca horient
      (SurfaceMetricInCharts.ofIntrinsic c hca g.toContinuousRiemannianMetric) σ ρ hρ)
    (letI := a; letI := ha; Transport17.Rep c hca horient hpTop) χ ?_
  exact (letI := b; letI := hb; clauses_transport γ dens C χ h)

theorem orientedFamily_sum_self {ι : Type} (c : ι → RelativelyCompactSurfaceChart M)
    (h : @OrientedFamily M ι top a c) : @OrientedFamily M (ι ⊕ ι) top a (Sum.elim c c) := by
  rintro (i | i) (j | j) <;> exact h i j

end PLaplaceGenus.Invariance17

namespace PLaplaceGenus.Decompose17

open RelativelyCompactSurfaceChart Transport17 Invariance17

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2

set_option maxHeartbeats 8000000 in
/-- **Premise P2 (instance invariance)**, proved. -/
theorem instanceInvariance17 : InstanceInvariance17 := by
  intro M ι top _ _ _ a ha _ c hc horient hcover p _ hp hpTop g σ hσ hσpos κ _ γ dens b hb hMax
    hab h
  obtain ⟨ι', _, c', hc', horient', hcover', ρ', hρ', hcross, hCW, hcl⟩ := h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (letI := a; SmoothPartitionOfUnity ι HS M univ),
      (letI := a; ρ.IsSubordinate (fun i => (c i).source)) := by
    let _ : ChartedSpace H M := a
    exact SmoothPartitionOfUnity.exists_isSubordinate HS isClosed_univ (fun i => (c i).source)
      (fun i => (c i).isOpen_source) (by rw [source_cover_of_inner c hcover])
  have hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b := fun i => hab (hc i)
  have hρ'' := transportPartition_isSubordinate hMax ρ _ hρ
  have hσb := contMDiff_real_transfer hMax le_rfl hσ
  have hclb := (letI := b; letI := hb; presentationInvariance17 M c' hc' horient' hcover' c hcb
    horient hcover hcross hp hpTop (@surfaceAtlasMetric M top a b ha hb hMax g) σ hσb hσpos
    ρ' hρ' (transportPartition hMax ρ) hρ'' γ dens _ hcl)
  have hcla := analyticClauses_cross hMax c hc hcb horient hp hpTop g σ ρ hρ hρ'' γ dens _ hclb
  exact ⟨ι, inferInstance, c, hc, horient, hcover, ρ, hρ, orientedFamily_sum_self c horient,
    hCW, hcla⟩

end PLaplaceGenus.Decompose17

#print axioms PLaplaceGenus.Decompose17.instanceInvariance17