import SurfaceLinearizedContinuousReadings
import SurfaceDirichletJetCompactLimit
import SurfaceHolderApproximationRange
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section

set_option maxHeartbeats 4600000
set_option synthInstance.maxHeartbeats 190000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function TauCeti Metric
open scoped NNReal ContDiff Manifold Topology

namespace PLaplaceGenus.DirichletHolder

variable {M ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  (c : ι → RelativelyCompactSurfaceChart M)
  (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
  (horient : ∀ i j, ∀ x ∈ ((c i).coordinateChange (c j)).source,
    0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
      ((c i).coordinateChange (c j)).source x).det)
  {α : ℝ≥0} {reference g : SurfaceMetricInCharts c} {σ : M → ℝ}
  (coeff : SurfaceResidualCoefficients c α reference g σ)

local notation "D₀" => SurfaceDirichletJets α c
local notation "E" => ChartPlane
local notation "w̃" w => surfaceDirichletJetsToSurfaceJets c w

local instance : NormedAddCommGroup D₀ :=
  normedAddCommGroup_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})
local instance : NormedSpace ℝ D₀ :=
  normedSpace_surfaceChartJets c
    (B := fun i => {q | (c i).coordinates.symm q ∉ (𝓡∂ 2).interior M})

include coeff in
/-- The exact linearized operator is onto if its coercive estimate holds
and it can solve globally smooth forcing. Approximation is uniform in
value and the full Hölder norms stay bounded. -/
theorem surfaceLinearized_surjective_of_smoothForcing
    (hα : 0 < α) (hα₁ : α ≤ 1) (p : ℝ) (z₀ : SurfaceJets α c)
    (hnc : ∀ i (x : (c i).coordinateClosure), surfaceJetCovector c z₀ i x ≠ 0)
    (L : D₀ →L[ℝ] SurfaceHolder c α)
    (hL : ∀ w i (x : (c i).coordinateClosure), (x : E) ∈ (c i).domain →
      (L w).val i x = normalizedChartResidual c reference
        (surfaceJetLinearizedChartFlux c hc horient (g := g) (σ := σ) p z₀ (w̃ w) hnc) i x)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (ρ : SmoothPartitionOfUnity ι (𝓡∂ 2) M univ)
    (hρ : ρ.IsSubordinate (fun i => (c i).source))
    {C : ℝ≥0} (hC : ∀ w, ‖w‖ ≤ (C : ℝ) * ‖L w‖)
    (hSmooth : ∀ (Q : SurfaceHolder c α) (f : M → ℝ),
      ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f →
      (∀ i (x : (c i).coordinateClosure), Q.val i x = f ((c i).coordinates.symm x)) →
      ∃ w, L w = Q) :
    Surjective L := by
  intro F
  obtain ⟨B, hB⟩ := exists_bounded_smooth_surfaceHolder_approximation hc hcover ρ hρ hα hα₁ F
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε₁ (n : ℕ) : ε n ≤ 1 := by
    dsimp [ε]
    exact (div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n))
  choose Q f hf hQn hQ hdist using fun n => hB (hε n) (hε₁ n)
  choose w hw using fun n => hSmooth (Q n) (f n) (hf n) (hQ n)
  have hbound (n : ℕ) : ‖w n‖ ≤ ((C * B : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul]
    apply (hC (w n)).trans
    rw [hw n]
    exact mul_le_mul_of_nonneg_left (hQn n) C.coe_nonneg
  obtain ⟨z, φ, hφ, hRead⟩ := exists_surfaceDirichletJet_subsequence c hc hα w (C * B) hbound
  have ht : Tendsto (fun n => ε n / 2) atTop (𝓝 0) := by
    simpa only [zero_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have heq (i : ι) (x : (c i).coordinateClosure) (hx : (x : E) ∈ (c i).domain) :
      (L z).val i x = F.val i x := by
    have h₁ := tendsto_surfaceLinearized_reading c hc horient coeff hα₁ p z₀ hnc L hL hRead i x hx
    have h₂ : Tendsto (fun n => (L (w (φ n))).val i x) atTop (𝓝 (F.val i x)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun n => dist_nonneg)
        (fun n => by rw [hw (φ n)]; exact hdist (φ n) i x)
        (ht.comp hφ.tendsto_atTop)
    exact tendsto_nhds_unique h₁ h₂
  use z
  apply Subtype.ext
  funext i
  ext x
  let U : Set (c i).coordinateClosure := Subtype.val ⁻¹' (c i).domain
  have hU : Dense U := by
    apply Subtype.dense_iff.mpr
    have hu : Subtype.val '' U = (c i).domain := by
      ext y
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hy
        exact ⟨⟨y, (c i).domain_subset_coordinateClosure (hc i) hy⟩, hy, rfl⟩
    rw [hu, ← (c i).coordinateClosure_eq_closure_domain (hc i)]
  have hExt : (fun x => (L z).val i x) = fun x => F.val i x :=
    Continuous.ext_on hU ((L z).val i).continuous (F.val i).continuous (fun x hx => heq i x hx)
  exact congrFun hExt x

#print axioms surfaceLinearized_surjective_of_smoothForcing

end PLaplaceGenus.DirichletHolder
