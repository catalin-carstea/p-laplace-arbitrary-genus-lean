import Proof.Glue.G17InvEnergy

/-!
# G17InvCompat

The compatibility data `Transport17.Compat` between the clauses of one family in two
presentations with the same maximal atlas. Cross-instance identifications are routed through
lemmas stated on explicit sections (`trace_eq`, `crossEquiv_apply`, `rep_iff`): direct `rfl`
between the two chart families unfolds both families and exhausts memory.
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
/-! ## The compatibility data -/

include ha hb in
/-- The section spaces of the same family in the two presentations. -/
def crossEquiv (hMax : Max(a) = Max(b))
    (c : ι → RelativelyCompactSurfaceChart M)
    (hca : ∀ i, (c i).chart ∈ @atlas H _ M top a) (hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b)
    (horient : @OrientedFamily M ι top a c) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) :
    (letI := b; letI := hb; (toSobolevChartFamily c hcb horient).compatibleSubmodule (p := p) hpTop) ≃
      (letI := a; letI := ha;
        (toSobolevChartFamily c hca horient).compatibleSubmodule (p := p) hpTop) where
  toFun v := ⟨v.1, (mem_compat_iff (interior_eq hMax) c hca hcb horient hpTop v.1).2 v.2⟩
  invFun v := ⟨v.1, (mem_compat_iff (interior_eq hMax) c hca hcb horient hpTop v.1).1 v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

section RepNormal

variable {N κ' : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace H N] [IsManifold HS ∞ N]

/-- The representation relation in terms of the chart domains. -/
theorem rep_iff (c : κ' → RelativelyCompactSurfaceChart N)
    (hc : ∀ i, (c i).chart ∈ atlas H N) (horient : OrientedFamily c)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤) (u : ∀ i, W1p volume (c i).domain p)
    (hu : u ∈ (toSobolevChartFamily c hc horient).compatibleSubmodule hpTop) (F : N → ℝ) :
    Transport17.Rep c hc horient hpTop ⟨u, hu⟩ F ↔
      ∀ i, (W1p.value (u i) : ChartPlane → ℝ) =ᵐ[volume.restrict ((c i).domain : Set ChartPlane)]
        F ∘ (c i).coordinates.symm :=
  Iff.rfl

end RepNormal

theorem trace_eq (c : ι → RelativelyCompactSurfaceChart M)
    (hca : ∀ i, (c i).chart ∈ @atlas H _ M top a) (hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b)
    (horient : @OrientedFamily M ι top a c) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)
    (u : ∀ i, W1p volume (c i).domain p)
    (hua : (letI := a; u ∈ (toSobolevChartFamily c hca horient).compatibleSubmodule hpTop))
    (hub : (letI := b; u ∈ (toSobolevChartFamily c hcb horient).compatibleSubmodule hpTop)) :
    (letI := a; letI := ha; surfaceBoundaryTraceL c hca horient hp hpTop ⟨u, hua⟩) =
    (letI := b; letI := hb; surfaceBoundaryTraceL c hcb horient hp hpTop ⟨u, hub⟩) := rfl

theorem crossEquiv_apply (hMax : Max(a) = Max(b))
    (c : ι → RelativelyCompactSurfaceChart M)
    (hca : ∀ i, (c i).chart ∈ @atlas H _ M top a) (hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b)
    (horient : @OrientedFamily M ι top a c) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpTop : p ≠ ⊤)
    (v : letI := b; letI := hb;
      (toSobolevChartFamily c hcb horient).compatibleSubmodule (p := p) hpTop) :
    crossEquiv hMax c hca hcb horient hpTop v =
      ⟨v.1, (mem_compat_iff (interior_eq hMax) c hca hcb horient hpTop v.1).2 v.2⟩ := rfl

theorem exists_crossCompat [CompactSpace M] (hMax : Max(a) = Max(b))
    (c : ι → RelativelyCompactSurfaceChart M)
    (hca : ∀ i, (c i).chart ∈ @atlas H _ M top a) (hcb : ∀ i, (c i).chart ∈ @atlas H _ M top b)
    (horient : @OrientedFamily M ι top a c) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpTop : p ≠ ⊤)
    (g : letI := a; letI := ha
      ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (σ : M → ℝ) (ρ : letI := a; SmoothPartitionOfUnity ι HS M univ)
    (hρ : letI := a; ρ.IsSubordinate (fun i => (c i).source))
    (hρ' : letI := b; (transportPartition hMax ρ).IsSubordinate (fun i => (c i).source)) :
    letI := b; letI := hb
    Nonempty (Compat (M := M)
      ⇑(surfaceBoundaryTraceL c hcb horient hp hpTop)
      ⇑(letI := a; letI := ha; surfaceBoundaryTraceL c hca horient hp hpTop)
      (surfaceReducedEnergy hp hpTop c hcb horient
        (SurfaceMetricInCharts.ofIntrinsic c hcb
          (@surfaceAtlasMetric M top a b ha hb hMax g).toContinuousRiemannianMetric) σ
        (transportPartition hMax ρ) hρ')
      (letI := a; letI := ha; surfaceReducedEnergy hp hpTop c hca horient
        (SurfaceMetricInCharts.ofIntrinsic c hca g.toContinuousRiemannianMetric) σ ρ hρ)
      (surfaceBulk hpTop c hcb horient
        (SurfaceMetricInCharts.ofIntrinsic c hcb
          (@surfaceAtlasMetric M top a b ha hb hMax g).toContinuousRiemannianMetric) σ
        (transportPartition hMax ρ) hρ')
      (letI := a; letI := ha; surfaceBulk hpTop c hca horient
        (SurfaceMetricInCharts.ofIntrinsic c hca g.toContinuousRiemannianMetric) σ ρ hρ)
      (Transport17.Rep c hcb horient hpTop)
      (letI := a; letI := ha; Transport17.Rep c hca horient hpTop)) :=
  ⟨{ A := crossEquiv hMax c hca hcb horient hpTop
     B := ContinuousLinearEquiv.refl ℝ _
     hT := fun v => trace_eq c hca hcb horient hp hpTop v.1 _ v.2
     hE := fun f => energy_eq hMax c hca hcb horient hp hpTop g σ ρ hρ hρ' f
     hbulk := fun v => by
       rw [crossEquiv_apply]
       exact bulk_eq hMax c hca hcb horient hpTop g σ ρ hρ hρ' v.1 _ v.2
     hRep := fun v F => by
       obtain ⟨u, hu⟩ := v
       rw [crossEquiv_apply]
       exact (letI := a; letI := ha; rep_iff c hca horient hpTop u _ F).trans
         (letI := b; letI := hb; rep_iff c hcb horient hpTop u hu F).symm }⟩
end PLaplaceGenus.Invariance17
