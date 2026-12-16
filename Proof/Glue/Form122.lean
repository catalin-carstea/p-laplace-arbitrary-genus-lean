import SurfaceCanonicalSuperquadraticSecondResponse
import SurfaceCanonicalSingularSecondResponse
import SurfaceTraceEnergyUniqueness
import SurfaceBulkProperties
import SurfaceMixedRecovery
import Proof.Glue.Form122Super
import Proof.Glue.Form122Sub
import Mathlib.Analysis.Calculus.Gradient.Basic

noncomputable section

open Set Filter MeasureTheory TopologicalSpace TauCeti Bundle Function Matrix
open scoped Manifold ContDiff ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 300000
set_option linter.unusedVariables false

namespace PLaplaceGenus

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M] [Fintype ι]

/-- **Theorem 12.2.**  Let `p ≠ 2`, let `F` be smooth with section `z`, and let `u` be the
weighted solution with trace `f = T z`.  Let `Γ ⊆ ∂M` be nonempty and relatively open, and let
`|du|_g ≥ δ > 0` almost everywhere on an open set `W ⊇ Γ` of `M` (a collar over `Γ`).  For a
smooth `K` supported in `W` whose boundary values `k` have compact support in `Γ`, define
`Q_f(k)` as the least value of `∫_M ⟨A dv, dv⟩ dV_g = ∫_M σ C_{g,u}(dv, dv)` (the chart density
`conductivity` contains `√det g` once):

* for `p > 2`, over `v ∈ W^{1,p}` with trace `k` (the minimum over `A^{1/2} dK + 𝓜` equals this
  infimum, `𝓜` being the `L²` closure of `A^{1/2} dW^{1,p}_0`);
* for `1 < p < 2`, over `v ∈ H¹` with the trace of `K`, `dv = 0` a.e. on the critical set `Z`
  and finite energy (this is `K + 𝒱`).

Then `2 (E(f+tk) - E(f) - t⟨Λ(f), k⟩)/t² → Q_f(k)` and the symmetric response tends to
`Q_f(k)` as `t → 0`. -/
theorem Glue.theorem_12_2
    (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ) (root : ι) (hroot : (c root).center.val 0 = 0)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤) (hp₂ : p ≠ 2)
    (g : ContMDiffRiemannianMetric (𝓡∂ 2) ∞ SurfacePlane (TangentSpace (𝓡∂ 2) : M → Type))
    (σ : M → ℝ) (hσ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ) (hρ : ρ.IsSubordinate (fun i => (c i).source))
    (F : M → ℝ) (hF : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ F)
    (z u : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient)
      hpTop)
    (hz : ∀ i, (W1p.value (z.1 i) : ChartPlane → ℝ) =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
      F ∘ (c i).coordinates.symm)
    (hu : surfaceBoundaryTraceL c hc horient hp hpTop u = surfaceBoundaryTraceL c hc horient hp hpTop z)
    (humin : ∀ w, surfaceBoundaryTraceL c hc horient hp hpTop w =
        surfaceBoundaryTraceL c hc horient hp hpTop z →
      surfaceBulk hpTop c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ u ≤
        surfaceBulk hpTop c hc horient
          (SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric) σ ρ hρ w)
    (Γ : Set M) (hΓbd : Γ ⊆ (𝓡∂ 2).boundary M) (hΓne : Γ.Nonempty)
    (hΓopen : IsOpen (Subtype.val ⁻¹' Γ : Set ((𝓡∂ 2).boundary M)))
    (W : Set M) (hW : IsOpen W) (hΓW : Γ ⊆ W) (δ : ℝ) (hδ : 0 < δ)
    (hcollar : ∀ i, ∀ᵐ q ∂(toSobolevChartFamily c hc horient).chartMeasure i,
      (c i).coordinates.symm q ∈ W →
        δ ^ 2 ≤ lengthSq ((SurfaceMetricInCharts.ofIntrinsic c hc
          g.toContinuousRiemannianMetric).coeff i q) (WithLp.ofLp (W1p.gradient (u.1 i) q)))
    (K : M → ℝ) (hK : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ K) (hKW : tsupport K ⊆ W)
    (hKΓ : tsupport (fun y : (𝓡∂ 2).boundary M => K y) ⊆ Subtype.val ⁻¹' Γ)
    (zK : SobolevChartFamily.compatibleSubmodule (p := p) (toSobolevChartFamily c hc horient)
      hpTop)
    (hzK : ∀ i, (W1p.value (zK.1 i) : ChartPlane → ℝ) =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
      K ∘ (c i).coordinates.symm)
    (zK₂ : SobolevChartFamily.compatibleSubmodule (p := 2) (toSobolevChartFamily c hc horient)
      ENNReal.ofNat_ne_top)
    (hzK₂ : ∀ i, (W1p.value (zK₂.1 i) : ChartPlane → ℝ) =ᵐ[(toSobolevChartFamily c hc horient).chartMeasure i]
      K ∘ (c i).coordinates.symm) :
    let A := toSobolevChartFamily c hc horient
    let T := surfaceBoundaryTraceL c hc horient hp hpTop
    let T₂ := surfaceBoundaryTraceL c hc horient (p := 2) (by norm_num) ENNReal.ofNat_ne_top
    let g₀ := SurfaceMetricInCharts.ofIntrinsic c hc g.toContinuousRiemannianMetric
    let part := surfaceWeightedPartition c hc horient g₀ σ ρ hρ
    let E := surfaceReducedEnergy hp hpTop c hc horient g₀ σ ρ hρ
    let f := T z
    let k := T zK
    let a : ι → ChartPlane → Fin 2 → ℝ := fun i x => WithLp.ofLp (W1p.gradient (u.1 i) x)
    let density : ι → (Fin 2 → ℝ) → ChartPlane → ℝ := fun i b x =>
      part.weighted i x * (b ⬝ᵥ conductivity p.toReal (g₀.coeff i x) (a i x) *ᵥ b)
    let Q : ℝ :=
      if 2 < p then
        sInf {e | ∃ v : SobolevChartFamily.compatibleSubmodule (p := p) A hpTop,
          T v = k ∧
          (∀ i, Integrable (fun x => density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x)
            (A.chartMeasure i)) ∧
          e = ∑ i, ∫ x, density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x ∂A.chartMeasure i}
      else
        sInf {e | ∃ v : SobolevChartFamily.compatibleSubmodule (p := 2) A ENNReal.ofNat_ne_top,
          T₂ v = T₂ zK₂ ∧
          (∀ i, ∀ᵐ x ∂A.chartMeasure i, a i x = 0 → W1p.gradient (v.1 i) x = 0) ∧
          (∀ i, Integrable (fun x => density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x)
            (A.chartMeasure i)) ∧
          e = ∑ i, ∫ x, density i (WithLp.ofLp (W1p.gradient (v.1 i) x)) x ∂A.chartMeasure i}
    Tendsto (fun t : ℝ => 2 / t ^ 2 * (E (f + t • k) - E f - t * fderiv ℝ E f k))
        (𝓝[≠] 0) (𝓝 Q) ∧
      Tendsto (symmetricSecondQuotient E f k) (𝓝[≠] 0) (𝓝 Q) := by
  have : Nonempty ↥((𝓡∂ 2).boundary M) := hbd.to_subtype
  obtain ⟨r, rfl⟩ : ∃ r : ℝ, p = ENNReal.ofReal r := ⟨_, (ENNReal.ofReal_toReal hpTop).symm⟩
  have hr : 1 < r := ENNReal.one_lt_ofReal.mp hp
  have hr0 : 0 ≤ r := by linarith
  have hr2 : r ≠ 2 := fun h => hp₂ (by rw [h]; simp)
  intro A T T₂ g₀ part E f k a density Q
  rcases lt_or_gt_of_ne hr2 with hlt | hgt
  · have h2 : ¬ 2 < ENNReal.ofReal r := by
      rw [not_lt]
      simpa using (ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ 2 by norm_num)).2 hlt.le
    have key := form122_sub c hc horient hr hlt hcover root hroot g hσ hσpos ρ hρ hF z u hz hu
      humin Γ W hW hΓW hδ hcollar K hK hKΓ zK hzK zK₂ hzK₂
    simp only [Q, h2, ↓reduceIte, density, a, ENNReal.toReal_ofReal hr0]
    exact key
  · have h2 : 2 < ENNReal.ofReal r := by
      simpa using (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)).2 hgt
    have key := form122_super c hc horient hr hgt hcover root hroot g hσ hσpos ρ hρ hF z u hz hu humin (T zK) ⟨zK, rfl⟩
    simp only [Q, h2, ↓reduceIte, density, a, ENNReal.toReal_ofReal hr0]
    exact key

end PLaplaceGenus

#print axioms PLaplaceGenus.Glue.theorem_12_2
