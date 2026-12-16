import WolffChartSobolevGraphNorm
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp

noncomputable section

set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private abbrev ChartDerivativeValue (U : Opens E) (k : ℕ) :=
  Lp (IteratedGradient E k) 2 ((volume : Measure E).restrict U)

/-- The Euclidean product of the (L^2) spaces for the value and all
successive weak derivative readings on one chart. -/
def ChartJetProduct (U : Opens E) : ℕ → Type
  | 0 => ChartValue U
  | k+1 => WithLp 2 (ChartJetProduct U k × ChartDerivativeValue U k)

instance chartJetProductNormed (U : Opens E) (k : ℕ) :
    NormedAddCommGroup (ChartJetProduct U k) := by
  induction k with
  | zero => exact inferInstanceAs (NormedAddCommGroup (ChartValue U))
  | succ k prev =>
    letI := prev
    exact inferInstanceAs (NormedAddCommGroup
      (WithLp 2 (ChartJetProduct U k × ChartDerivativeValue U k)))

instance chartJetProductNormedSpace (U : Opens E) (k : ℕ) :
    NormedSpace ℝ (ChartJetProduct U k) := by
  induction k with
  | zero => exact inferInstanceAs (NormedSpace ℝ (ChartValue U))
  | succ k prev =>
    letI := prev
    exact inferInstanceAs (NormedSpace ℝ
      (WithLp 2 (ChartJetProduct U k × ChartDerivativeValue U k)))

/-- The weighted full chart-jet readout as a continuous linear map. -/
def weightedChartJet (h : ℝ) (U : Opens E) :
    (k : ℕ) → AffineSobolevSpace U k →L[ℝ] ChartJetProduct U k
  | 0 => Wkp.valueL 0
  | k+1 => (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
      (((weightedChartJet h U k).comp (Wkp.lowerOrderL k)).prod
        ((h ^ (k+1)) • Wkp.iteratedGradientL (Omega := U) (p := 2)
          (mu := (volume : Measure E)) k))

theorem norm_sq_weightedChartJet {h : ℝ} (hh : 0 ≤ h) (U : Opens E) (k : ℕ)
    (u : AffineSobolevSpace U k) :
    ‖weightedChartJet h U k u‖ ^ 2 = semiclassicalWkpNormSq h k u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ‖WithLp.toLp 2 (weightedChartJet h U k (Wkp.lowerOrder k u),
      (h ^ (k+1)) • Wkp.iteratedGradient k u)‖ ^ 2 = _
    rw [WithLp.prod_norm_sq_eq_of_L2, semiclassicalWkpNormSq]
    change ‖weightedChartJet h U k (Wkp.lowerOrder k u)‖ ^ 2 +
      ‖(h ^ (k+1)) • Wkp.iteratedGradient k u‖ ^ 2 = _
    rw [ih, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh _)]

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : ι → Opens E} {k : ℕ} {J : ∀ i, V →L[ℝ] ChartValue (Ω i)}

abbrev ChartGraphJetProduct (Ω : ι → Opens E) (k : ℕ) (V : Type*) :=
  WithLp 2 (V × PiLp 2 (fun i => ChartJetProduct (Ω i) k))

/-- The full graph readout keeps the physical value as well as the
weighted chart jets. Its ambient norm is the prescribed graph norm. -/
def weightedChartGraphJet (h : ℝ) :
    ChartSobolevGraph Ω k J →L[ℝ] ChartGraphJetProduct Ω k V :=
  let read := (ChartSobolevGraph Ω k J).subtypeL
  let first := (ContinuousLinearMap.fst ℝ V _).comp read
  let charts := (ContinuousLinearMap.snd ℝ V _).comp read
  let jets := ContinuousLinearMap.pi fun i =>
    (weightedChartJet h (Ω i) k).comp ((ContinuousLinearMap.proj i).comp charts)
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (first.prod (((PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap).comp jets))

theorem norm_sq_weightedChartGraphJet {h : ℝ} (hh : 0 ≤ h)
    (u : ChartSobolevGraph Ω k J) :
    ‖weightedChartGraphJet h u‖ ^ 2 = chartSobolevGraphNormSq h u := by
  rw [WithLp.prod_norm_sq_eq_of_L2, chartSobolevGraphNormSq]
  change ‖u.val.1‖ ^ 2 + ‖WithLp.toLp 2
    (fun i => weightedChartJet h (Ω i) k (u.val.2 i))‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2]
  congr 1
  exact Finset.sum_congr rfl fun i _ => norm_sq_weightedChartJet hh _ _ _

/-- At each positive wavelength, the weighted output controls the norm
of the original graph, so the range is closed whenever the graph is
complete. -/
theorem norm_le_weightedChartGraphJet {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1)
    (u : ChartSobolevGraph Ω k J) :
    ‖u‖ ≤ (1 / h^k) * ‖weightedChartGraphJet h u‖ := by
  let c := ‖weightedChartGraphJet h u‖
  have hc : 0 ≤ c := norm_nonneg _
  have hsum : ‖u.val.1‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h k (u.val.2 i) = c ^ 2 :=
    (norm_sq_weightedChartGraphJet hh.le u).symm
  have hnon (i : ι) : 0 ≤ semiclassicalWkpNormSq h k (u.val.2 i) :=
    semiclassicalWkpNormSq_nonneg h k _
  have hchart (i : ι) : semiclassicalWkpNormSq h k (u.val.2 i) ≤ c ^ 2 := by
    rw [← hsum]
    exact (Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (sq_nonneg _))
  have hphys : ‖u.val.1‖ ≤ c := by
    apply (sq_le_sq₀ (norm_nonneg _) hc).mp
    rw [← hsum]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hnon i)
  have hk : 0 ≤ 1 / h^k := by positivity
  change max ‖u.val.1‖ ‖u.val.2‖ ≤ _
  apply max_le
  · have hpow : h ^ k ≤ 1 := pow_le_one₀ hh.le h₁
    have hone : 1 ≤ 1 / h ^ k := (le_div_iff₀ (pow_pos hh k)).mpr (by rwa [one_mul])
    exact hphys.trans (le_mul_of_one_le_left hc hone)
  · apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk hc)).mpr
    intro i
    exact norm_le_of_semiclassicalWkpNormSq_le hh h₁ zero_le_one hc k (u.val.2 i)
      (by simpa only [one_mul] using hchart i)

theorem antilipschitz_weightedChartGraphJet {h : ℝ} (hh : 0 < h) (h₁ : h ≤ 1) :
    AntilipschitzWith ⟨1 / h^k, by positivity⟩
      (weightedChartGraphJet (Ω := Ω) (k := k) (J := J) h) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro u v
  let L := weightedChartGraphJet (Ω := Ω) (k := k) (J := J) h
  change dist u v ≤ (1 / h^k) * dist (L u) (L v)
  calc
    dist u v = ‖u-v‖ := by
      change dist u.val v.val = ‖u.val-v.val‖
      exact dist_eq_norm _ _
    _ ≤ (1 / h^k) * ‖L (u-v)‖ := norm_le_weightedChartGraphJet hh h₁ (u-v)
    _ = _ := by
      have hs : L (u-v) = L u - L v := L.map_sub u v
      rw [dist_eq_norm (L u) (L v), hs]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.norm_sq_weightedChartGraphJet
