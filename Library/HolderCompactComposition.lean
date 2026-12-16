import WeakDerivativeCompactChain
import TauCeti.Topology.MetricSpace.Holder

open Set Function Metric
open scoped NNReal ContDiff

noncomputable section

namespace PLaplaceGenus

/-- A locally C¹ map is Hölder of every exponent at most one on
a compact subset of its open domain. -/
theorem exists_holderOnWith_of_contDiffOn_compact
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K U : Set E} {α : ℝ≥0}
    (hα : α ≤ 1) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {f : E → F} (hf : ContDiffOn ℝ 1 f U) :
    ∃ C : ℝ≥0, HolderOnWith C α f K := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffOn_compact hK hU hKU hf
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  exact ⟨L + 2 * M.toNNReal, hL.holderOnWith_of_norm_le
    (fun x hx => (hM x hx).trans (Real.le_coe_toNNReal _)) hα⟩

/-- Compose a Hölder field with a locally C¹ map through its compact
image. There is no convexity condition on that image. -/
theorem exists_holderOnWith_comp_contDiffOn_compact
    {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Set X} {K : Set E} {α L : ℝ≥0}
    (hK : IsCompact K) {U : Set E} (hU : IsOpen U) (hKU : K ⊆ U)
    {f : X → E} {g : E → F} (hf : HolderOnWith L α f s) (hMaps : MapsTo f s K)
    (hg : ContDiffOn ℝ 1 g U) :
    ∃ C : ℝ≥0, HolderOnWith C α (g ∘ f) s := by
  obtain ⟨M, hM⟩ := exists_lipschitzOnWith_of_contDiffOn_compact hK hU hKU hg
  refine ⟨M * L, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  have h := (hM.dist_le_mul (f x) (hMaps hx) (f y) (hMaps hy)).trans
    (mul_le_mul_of_nonneg_left (hf.dist_le hx hy) M.coe_nonneg)
  simpa only [Function.comp_apply, NNReal.coe_mul, mul_assoc] using h

/-- Product fields retain the common Hölder exponent. -/
theorem holderOnWith_prodMk_of_sameExponent
    {X E F : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E] [PseudoMetricSpace F]
    {s : Set X} {f : X → E} {g : X → F} {α K L : ℝ≥0}
    (hf : HolderOnWith K α f s) (hg : HolderOnWith L α g s) :
    HolderOnWith (K + L) α (fun x => (f x,g x)) s := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  rw [Prod.dist_eq, max_le_iff, NNReal.coe_add]
  constructor
  · exact (hf.dist_le hx hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right L.coe_nonneg) (Real.rpow_nonneg dist_nonneg _))
  · exact (hg.dist_le hx hy).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left K.coe_nonneg) (Real.rpow_nonneg dist_nonneg _))

theorem holderOnWith_congr_eqOn
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {s : Set X} {f g : X → Y} {K α : ℝ≥0}
    (hf : HolderOnWith K α f s) (h : EqOn g f s) : HolderOnWith K α g s := by
  intro x hx y hy
  rw [h hx, h hy]
  exact hf x hx y hy

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_comp_contDiffOn_compact
