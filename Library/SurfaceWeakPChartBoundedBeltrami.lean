import SurfaceWeakPChartSmoothBeltrami
import WeightedChartBeltramiBounds
import ChartBeltramiCriticalExtension

open Filter Function Set MeasureTheory TopologicalSpace Matrix TauCeti Metric Complex
open scoped Manifold ContDiff ENNReal Topology ComplexConjugate Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

open RelativelyCompactSurfaceChart
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    {c : ι → RelativelyCompactSurfaceChart M}
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpTop : p ≠ ⊤)

local notation "a" => toSobolevChartFamily c hc horient
local notation "V" => SobolevChartFamily.compatibleSubmodule (p := p) a hpTop
local notation "T" => surfaceBoundaryTraceL c hc horient hp hpTop

include hc horient hp in
set_option maxHeartbeats 6500000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The actual surface weak law and smoothness off the critical set
give a uniform Wirtinger differential inequality on the noncritical
region of each relatively compact interior chart patch. -/
theorem surfacePChart_exists_Wirtinger_inequality
    (g : SurfaceMetricInCharts c) (σ : M → ℝ)
    (hσ : Continuous σ) (hσpos : ∀ x, 0 < σ x)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source)) (u : V)
    (hweak : let part := surfaceWeightedPartition c hc horient g σ ρ hρ
      ∀ w : V, T w = 0 → (a).metricFluxIntegral part.metric part.weighted u.val w.val = 0)
    (j : ι) (O : Set E) (hO : IsOpen O) (hOj : O ⊆ (c j).domain)
    (K : Set E) (hK : IsCompact K) (hKn : K.Nonempty) (hKO : K ⊆ O)
    (Ω : Opens E) (hΩK : (Ω : Set E) ⊆ K)
    (U : E → ℝ) (hU : ContDiffOn ℝ 1 U Ω)
    (hU2 : ContDiffOn ℝ 2 U {x | x ∈ (Ω : Set E) ∧ chartDifferential U x ≠ 0})
    (hv : ∀ᵐ q ∂(a).chartMeasure j, q ∈ (Ω : Set E) →
      WithLp.ofLp (W1p.gradient (u.val j) q) = chartDifferential U q)
    (hA : ContDiffOn ℝ 1
      (fun q => weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)) O)
    :
    ∃ k d : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 ≤ d ∧
      ∀ x ∈ (Ω : Set E), chartDifferential U x ≠ 0 →
        ‖chartWirtingerBarZ (chartComplexGradient U) x‖ ≤
          k * ‖chartWirtingerZ (chartComplexGradient U) x‖ + d * ‖chartComplexGradient U x‖ := by
  let A := fun q => weightedPChartMatrix p.toReal (σ ((c j).coordinates.symm q)) (g.coeff j q)
  let f := chartComplexGradient U
  have hfC : ContinuousOn f Ω := continuousOn_chartComplexGradient_of_contDiffOn_one Ω.isOpen hU
  let P : Set E := {x | x ∈ (Ω : Set E) ∧ chartDifferential U x ≠ 0}
  have heP : P = (Ω : Set E) ∩ f ⁻¹' ({0} : Set ℂ)ᶜ := by
    ext x
    simp [P, f, chartComplexGradient_eq_zero_iff]
  have hoP : IsOpen P := by
    rw [heP]
    exact hfC.isOpen_inter_preimage Ω.isOpen isOpen_compl_singleton
  have hPK : P ⊆ K := fun _ hx => hΩK hx.1
  have hPO : P ⊆ O := hPK.trans hKO
  have hAp (x : E) (hx : x ∈ K) : (A x).PosDef :=
    weightedPChartMatrix_posDef p.toReal (hσpos _)
      (g.posDef j x ((c j).domain_subset_coordinateClosure (hc j) (hOj (hKO hx))))
  have hC (i : Fin 2) : ContinuousOn (fun x => fderiv ℝ A x (e i)) K :=
    ((hA.continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply continuousOn_const).mono hKO
  have hpR : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hpTop hp
  obtain ⟨k, d, hk, hk1, hd, hB⟩ := exists_uniform_weightedChartBeltrami_bounds hpR hK hKn
    (hA.continuousOn.mono hKO) hAp hC
  have hV : ∀ᵐ q ∂(a).chartMeasure j, q ∈ P →
      WithLp.ofLp (W1p.gradient (u.val j) q) = chartDifferential U q :=
    hv.mono (fun _ h hq => h hq.1)
  have hEq := surfacePChart_complexGradientBeltrami_of_weak hc horient hp hpTop
    g σ hσ hσpos ρ hρ u hweak j P hoP (hPO.trans hOj) U hU2 hV (fun _ hx => hx.2) (hA.mono hPO)
  have hI (x : E) (hx : x ∈ P) :
      ‖chartWirtingerBarZ f x‖ ≤ k * ‖chartWirtingerZ f x‖ + d * ‖f x‖ := by
    let B := pChartPrincipal p.toReal (A x) (chartDifferential U x)
    let μ := gradientBeltramiCoeff B
    let F := (pChartScalarDrift p.toReal A U x / (B 0 0 + B 1 1) : ℝ)
    let z := chartWirtingerZ f x
    have hF : |F| ≤ d * ‖chartDifferential U x‖ := (hB x (hPK hx) _ hx.2).2
    have hμ : ‖μ‖ + ‖conj μ‖ ≤ k := (hB x (hPK hx) _ hx.2).1
    have hEqX : chartWirtingerBarZ f x = μ * z + conj μ * conj z - (F : ℂ) := (hEq x hx).2
    rw [hEqX]
    calc
      ‖μ * z + conj μ * conj z - (F : ℂ)‖ ≤ (‖μ * z‖ + ‖conj μ * conj z‖) + ‖(F : ℂ)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = (‖μ‖ + ‖conj μ‖) * ‖z‖ + |F| := by
        simp only [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, add_mul]
      _ ≤ k * ‖z‖ + d * ‖f x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hμ (norm_nonneg _))
          (hF.trans (mul_le_mul_of_nonneg_left (norm_chartDifferential_le_norm_chartComplexGradient U x) hd))
  exact ⟨k, d, hk, hk1, hd, fun x hx hnx => hI x ⟨hx, hnx⟩⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.surfacePChart_exists_Wirtinger_inequality
