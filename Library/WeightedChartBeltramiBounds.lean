import WeightedChartGradientBeltrami
import Mathlib.Analysis.Matrix.Normed

open Set Matrix Complex
open scoped BigOperators ComplexConjugate ContDiff Matrix.Norms.Elementwise

noncomputable section

namespace PLaplaceGenus

private abbrev E := EuclideanSpace ℝ (Fin 2)
private abbrev e := EuclideanSpace.basisFun (Fin 2) ℝ

theorem pChartPrincipal_smul_covector (p : ℝ) (A : Mat₂) (v : Covector)
    {t : ℝ} (ht : t ≠ 0) : pChartPrincipal p A (t • v) = pChartPrincipal p A v := by
  have hq : (t • v) ⬝ᵥ A *ᵥ (t • v) = t * t * (v ⬝ᵥ A *ᵥ v) := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  unfold pChartPrincipal
  rw [hq, mulVec_smul]
  congr 1
  ext i j
  simp only [Pi.smul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  by_cases hv : v ⬝ᵥ A *ᵥ v = 0
  · simp [hv]
  · field_simp [ht, hv]

theorem pChartDrift_smul_covector (p : ℝ) (A B : Mat₂) (v : Covector)
    {t : ℝ} (ht : t ≠ 0) : pChartDrift p A B (t • v) = t • pChartDrift p A B v := by
  have hq (C : Mat₂) : (t • v) ⬝ᵥ C *ᵥ (t • v) = t * t * (v ⬝ᵥ C *ᵥ v) := by
    rw [mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul]
    ring
  unfold pChartDrift
  rw [hq A, hq B, mulVec_smul, mulVec_smul, smul_add]
  congr 1
  rw [smul_smul, smul_smul]
  congr 1
  by_cases hv : v ⬝ᵥ A *ᵥ v = 0
  · simp [hv]
  · field_simp [ht, hv]

private theorem continuousOn_mulVec_family {X : Type*} [TopologicalSpace X] {K : Set X}
    {A : X → Mat₂} {v : X → Covector} (hA : ContinuousOn A K) (hv : ContinuousOn v K) :
    ContinuousOn (fun x => A x *ᵥ v x) K := by
  apply continuousOn_pi.2
  intro i
  have h (j : Fin 2) : ContinuousOn (fun x => A x i j * v x j) K :=
    (continuousOn_pi.1 (continuousOn_pi.1 hA i) j).mul (continuousOn_pi.1 hv j)
  simp only [mulVec, dotProduct, Fin.sum_univ_two]
  exact (h 0).add (h 1)

private theorem continuousOn_dotProduct_family {X : Type*} [TopologicalSpace X] {K : Set X}
    {u v : X → Covector} (hu : ContinuousOn u K) (hv : ContinuousOn v K) :
    ContinuousOn (fun x => u x ⬝ᵥ v x) K := by
  have h (j : Fin 2) : ContinuousOn (fun x => u x j * v x j) K :=
    (continuousOn_pi.1 hu j).mul (continuousOn_pi.1 hv j)
  simp only [dotProduct, Fin.sum_univ_two]
  exact (h 0).add (h 1)

private theorem continuousOn_pChartPrincipal_family {K : Set E} {A : E → Mat₂}
    (hA : ContinuousOn A K) (hAp : ∀ x ∈ K, (A x).PosDef) (p : ℝ) :
    ContinuousOn (fun z : E × Covector => pChartPrincipal p (A z.1) z.2)
      (K ×ˢ Metric.sphere 0 1) := by
  let L := K ×ˢ Metric.sphere (0 : Covector) 1
  have hAf : ContinuousOn (A ∘ Prod.fst) L :=
    hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hW : ContinuousOn (fun z : E × Covector => A z.1 *ᵥ z.2) L :=
    continuousOn_mulVec_family hAf continuous_snd.continuousOn
  have hQ : ContinuousOn (fun z : E × Covector => z.2 ⬝ᵥ A z.1 *ᵥ z.2) L :=
    continuousOn_dotProduct_family continuous_snd.continuousOn hW
  have hQ₀ (z : E × Covector) (hz : z ∈ L) : z.2 ⬝ᵥ A z.1 *ᵥ z.2 ≠ 0 := by
    have hv : z.2 ≠ 0 := by
      intro he
      have h : dist z.2 0 = 1 := hz.2
      simp [he] at h
    exact ((hAp z.1 hz.1).dotProduct_mulVec_pos hv).ne'
  have hvec : ContinuousOn (fun z : E × Covector =>
      vecMulVec (A z.1 *ᵥ z.2) (A z.1 *ᵥ z.2)) L := by
    apply continuousOn_pi.2
    intro i
    apply continuousOn_pi.2
    intro j
    exact (continuousOn_pi.1 hW i).mul (continuousOn_pi.1 hW j)
  exact hAf.add ((continuousOn_const.div hQ hQ₀).smul hvec)

private theorem covector_ne_zero_of_mem_sphere {v : Covector}
    (hv : v ∈ Metric.sphere 0 1) : v ≠ 0 := by
  intro he
  simp [he] at hv

private theorem continuousOn_pChartDrift_family {K : Set E} {A C : E → Mat₂}
    (hA : ContinuousOn A K) (hC : ContinuousOn C K) (hAp : ∀ x ∈ K, (A x).PosDef)
    (p : ℝ) :
    ContinuousOn (fun z : E × Covector => pChartDrift p (A z.1) (C z.1) z.2)
      (K ×ˢ Metric.sphere 0 1) := by
  let L := K ×ˢ Metric.sphere (0 : Covector) 1
  have hAf : ContinuousOn (A ∘ Prod.fst) L :=
    hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hCf : ContinuousOn (C ∘ Prod.fst) L :=
    hC.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hW : ContinuousOn (fun z : E × Covector => A z.1 *ᵥ z.2) L :=
    continuousOn_mulVec_family hAf continuous_snd.continuousOn
  have hD : ContinuousOn (fun z : E × Covector => C z.1 *ᵥ z.2) L :=
    continuousOn_mulVec_family hCf continuous_snd.continuousOn
  have hQ := continuousOn_dotProduct_family (continuous_snd.continuousOn (s := L)) hW
  have hN := continuousOn_dotProduct_family (continuous_snd.continuousOn (s := L)) hD
  have hQ₀ (z : E × Covector) (hz : z ∈ L) : z.2 ⬝ᵥ A z.1 *ᵥ z.2 ≠ 0 :=
    ((hAp z.1 hz.1).dotProduct_mulVec_pos (covector_ne_zero_of_mem_sphere hz.2)).ne'
  exact hD.add (((continuousOn_const.mul hN).div hQ hQ₀).smul hW)

set_option maxHeartbeats 2500000 in
/-- A compact family of positive coefficients gives a uniform Beltrami
ellipticity bound for every nonzero covector. Continuous coefficient
drift families give a uniform first-order bound linear in the covector. -/
theorem exists_uniform_weightedChartBeltrami_bounds {p : ℝ} (hp : 1 < p)
    {K : Set E} (hK : IsCompact K) (hKn : K.Nonempty)
    {A : E → Mat₂} (hA : ContinuousOn A K) (hAp : ∀ x ∈ K, (A x).PosDef)
    {C : Fin 2 → E → Mat₂} (hC : ∀ i, ContinuousOn (C i) K) :
    ∃ k d : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 ≤ d ∧ ∀ x ∈ K, ∀ v : Covector, v ≠ 0 →
      let B := pChartPrincipal p (A x) v
      let μ := gradientBeltramiCoeff B
      ‖μ‖ + ‖conj μ‖ ≤ k ∧
        |(∑ i, pChartDrift p (A x) (C i x) v i) / (B 0 0 + B 1 1)| ≤ d * ‖v‖ := by
  let L := K ×ˢ Metric.sphere (0 : Covector) 1
  let B := fun z : E × Covector => pChartPrincipal p (A z.1) z.2
  let τ := fun z : E × Covector => B z 0 0 + B z 1 1
  let μ := fun z : E × Covector => gradientBeltramiCoeff (B z)
  let K₁ := fun z : E × Covector => ‖μ z‖ + ‖conj (μ z)‖
  let D := fun z : E × Covector => ∑ i, pChartDrift p (A z.1) (C i z.1) z.2 i
  let K₂ := fun z : E × Covector => |D z / τ z|
  have hL : IsCompact L := hK.prod (isCompact_sphere 0 1)
  have hLn : L.Nonempty := hKn.prod (NormedSpace.sphere_nonempty.2 zero_le_one)
  have hBp (z : E × Covector) (hz : z ∈ L) : (B z).PosDef :=
    pChartPrincipal_posDef hp (hAp z.1 hz.1) (covector_ne_zero_of_mem_sphere hz.2)
  have hτp (z : E × Covector) (hz : z ∈ L) : 0 < τ z :=
    add_pos (hBp z hz).diag_pos (hBp z hz).diag_pos
  have hB := continuousOn_pChartPrincipal_family hA hAp p
  have hBc (i j : Fin 2) : ContinuousOn (fun z => B z i j) L :=
    continuousOn_pi.1 (continuousOn_pi.1 hB i) j
  have hτ : ContinuousOn τ L := (hBc 0 0).add (hBc 1 1)
  have hμ : ContinuousOn μ L := by
    let R := fun z => -(B z 0 0 - B z 1 1) / (2 * τ z)
    let I := fun z => -B z 0 1 / τ z
    have hR : ContinuousOn R L :=
      ((hBc 0 0).sub (hBc 1 1)).neg.div (continuousOn_const.mul hτ)
        (fun z hz => mul_ne_zero two_ne_zero (hτp z hz).ne')
    have hI : ContinuousOn I L := (hBc 0 1).neg.div hτ (fun z hz => (hτp z hz).ne')
    have hc := Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (hR.prodMk hI)
    have he : (⇑Complex.equivRealProdCLM.symm ∘ fun z => (R z, I z)) = μ := by
      funext z
      apply Complex.ext <;> simp [R, I, τ, μ, gradientBeltramiCoeff]
    rwa [he] at hc
  have hK₁ : ContinuousOn K₁ L := by
    simp only [K₁, Complex.norm_conj]
    exact hμ.norm.add hμ.norm
  have hDc (i : Fin 2) : ContinuousOn (fun z : E × Covector => pChartDrift p (A z.1) (C i z.1) z.2 i) L :=
    continuousOn_pi.1 (continuousOn_pChartDrift_family hA (hC i) hAp p) i
  have hD : ContinuousOn D L := by
    simp only [D, Fin.sum_univ_two]
    exact (hDc 0).add (hDc 1)
  have hK₂ : ContinuousOn K₂ L := (hD.div hτ (fun z hz => (hτp z hz).ne')).abs
  obtain ⟨z₁, hz₁, hmax₁⟩ := hL.exists_isMaxOn hLn hK₁
  obtain ⟨z₂, _, hmax₂⟩ := hL.exists_isMaxOn hLn hK₂
  refine ⟨K₁ z₁, K₂ z₂, add_nonneg (norm_nonneg _) (norm_nonneg _),
    norm_gradientBeltramiCoeff_add_norm_conj_lt_one (hBp z₁ hz₁), abs_nonneg _, ?_⟩
  intro x hx v hv
  let r := ‖v‖
  have hr : 0 < r := norm_pos_iff.2 hv
  let w : Covector := r⁻¹ • v
  have hw : w ∈ Metric.sphere 0 1 := by
    rw [Metric.mem_sphere, dist_zero_right, show w = r⁻¹ • v from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hrec : r • w = v := by rw [show w = r⁻¹ • v from rfl, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hLv : (x, w) ∈ L := ⟨hx, hw⟩
  have hBv : pChartPrincipal p (A x) v = B (x, w) := by
    rw [← hrec, pChartPrincipal_smul_covector p _ _ hr.ne']
  have hDv : (∑ i, pChartDrift p (A x) (C i x) v i) = r * D (x, w) := by
    rw [← hrec, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [pChartDrift_smul_covector p _ _ _ hr.ne']
    rfl
  constructor
  · rw [hBv]
    exact hmax₁ hLv
  · rw [hBv, hDv, mul_div_assoc, abs_mul, abs_of_pos hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (hmax₂ hLv) hr.le

end PLaplaceGenus

#print axioms PLaplaceGenus.pChartPrincipal_smul_covector
#print axioms PLaplaceGenus.pChartDrift_smul_covector

#print axioms PLaplaceGenus.exists_uniform_weightedChartBeltrami_bounds
