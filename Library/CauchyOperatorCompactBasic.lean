import CauchyTransformModulusEquicontinuity
import CauchyTransformModulusPieces
import CauchyTransformSmoothConj
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Tools for the compactness of the global inverses

* Elementary closure properties of `EquicontinuousAt` for families of complex functions:
  sums, finite sums, negation, multiplication by a fixed continuous function (with a bound at the
  base point), composition with a continuous map, local congruence, restriction to a subtype.
* `norm_cauchyTransform_le` : **sup bound** for the Cauchy transform of bounded data supported in
  `closedBall c R`: `‖L f z‖ ≤ 2 K (M + R + 1)` when `‖z - c‖ ≤ M`.
* `equicontinuous_cauchyTransform`, `equicontinuous_cauchyTransformConj` : equicontinuity of the
  (conjugate) Cauchy transforms of a family of uniformly bounded data supported in a fixed ball.
-/

open Set Filter Function MeasureTheory Metric
open scoped Topology Uniformity ComplexConjugate

noncomputable section

namespace PLaplaceGenus

section Equicontinuity

variable {κ X : Type*}

theorem equicontinuousAt_comp_of_tendsto [TopologicalSpace X] {W : Type*} [TopologicalSpace W]
    {F : κ → W → ℂ} {τ : X → W} {x₀ : X} (hF : EquicontinuousAt F (τ x₀))
    (hτ : ContinuousAt τ x₀) : EquicontinuousAt (fun k x => F k (τ x)) x₀ := by
  intro U hU
  exact hτ.eventually (hF U hU)

theorem equicontinuousAt_congr [TopologicalSpace X] {F G : κ → X → ℂ} {x₀ : X}
    (hF : EquicontinuousAt F x₀) (h : ∀ᶠ x in 𝓝 x₀, ∀ k, G k x = F k x) :
    EquicontinuousAt G x₀ := by
  intro U hU
  have h0 := h.self_of_nhds
  filter_upwards [hF U hU, h] with x hx hx' k
  rw [hx' k, h0 k]
  exact hx k

theorem equicontinuousAt_zero [TopologicalSpace X] {x₀ : X} :
    EquicontinuousAt (fun (_ : κ) (_ : X) => (0 : ℂ)) x₀ := by
  intro U hU
  exact Eventually.of_forall fun _ _ => refl_mem_uniformity hU

theorem equicontinuousAt_const_fun [TopologicalSpace X] {c : κ → ℂ} {x₀ : X} :
    EquicontinuousAt (fun k (_ : X) => c k) x₀ := by
  intro U hU
  exact Eventually.of_forall fun _ _ => refl_mem_uniformity hU

theorem equicontinuousAt_subtype [TopologicalSpace X] {s : Set X} {F : κ → X → ℂ} {x₀ : s}
    (hF : EquicontinuousAt F x₀) : EquicontinuousAt (fun k (x : s) => F k x) x₀ :=
  equicontinuousAt_comp_of_tendsto (τ := Subtype.val) hF continuous_subtype_val.continuousAt

variable [PseudoMetricSpace X]

theorem equicontinuousAt_add {F G : κ → X → ℂ} {x₀ : X} (hF : EquicontinuousAt F x₀)
    (hG : EquicontinuousAt G x₀) : EquicontinuousAt (fun k x => F k x + G k x) x₀ := by
  rw [Metric.equicontinuousAt_iff] at hF hG ⊢
  intro ε hε
  obtain ⟨δ1, hδ1, h1⟩ := hF (ε / 2) (by positivity)
  obtain ⟨δ2, hδ2, h2⟩ := hG (ε / 2) (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx k => ?_⟩
  calc dist (F k x₀ + G k x₀) (F k x + G k x) ≤ dist (F k x₀) (F k x) + dist (G k x₀) (G k x) :=
        dist_add_add_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h1 x (hx.trans_le (min_le_left _ _)) k)
        (h2 x (hx.trans_le (min_le_right _ _)) k)
    _ = ε := by ring

theorem equicontinuousAt_neg {F : κ → X → ℂ} {x₀ : X} (hF : EquicontinuousAt F x₀) :
    EquicontinuousAt (fun k x => -F k x) x₀ := by
  rw [Metric.equicontinuousAt_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hF ε hε
  exact ⟨δ, hδ, fun x hx k => by rw [dist_neg_neg]; exact h x hx k⟩

theorem equicontinuousAt_sub {F G : κ → X → ℂ} {x₀ : X} (hF : EquicontinuousAt F x₀)
    (hG : EquicontinuousAt G x₀) : EquicontinuousAt (fun k x => F k x - G k x) x₀ := by
  simpa [sub_eq_add_neg] using equicontinuousAt_add hF (equicontinuousAt_neg hG)

theorem equicontinuousAt_conj {F : κ → X → ℂ} {x₀ : X} (hF : EquicontinuousAt F x₀) :
    EquicontinuousAt (fun k x => conj (F k x)) x₀ := by
  rw [Metric.equicontinuousAt_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hF ε hε
  refine ⟨δ, hδ, fun x hx k => ?_⟩
  rw [dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
  exact h x hx k

theorem equicontinuousAt_finsetSum {ι : Type*} (s : Finset ι) {F : ι → κ → X → ℂ} {x₀ : X}
    (hF : ∀ i ∈ s, EquicontinuousAt (F i) x₀) :
    EquicontinuousAt (fun k x => ∑ i ∈ s, F i k x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (equicontinuousAt_zero (κ := κ) (x₀ := x₀))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact equicontinuousAt_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Multiplication by a fixed function continuous at the base point, for a family bounded at the
base point. -/
theorem equicontinuousAt_mul {g : X → ℂ} {F : κ → X → ℂ} {x₀ : X} {C : ℝ} (hC : 0 ≤ C)
    (hg : ContinuousAt g x₀) (hF : EquicontinuousAt F x₀) (hb : ∀ k, ‖F k x₀‖ ≤ C) :
    EquicontinuousAt (fun k x => g x * F k x) x₀ := by
  rw [Metric.equicontinuousAt_iff] at hF ⊢
  intro ε hε
  set A : ℝ := ‖g x₀‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.1 hg (min 1 (ε / (2 * (C + 1))))
    (lt_min one_pos (by positivity))
  obtain ⟨δ2, hδ2, h2⟩ := hF (ε / (2 * A)) (by positivity)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun x hx k => ?_⟩
  have hg1 := h1 (hx.trans_le (min_le_left _ _))
  have hF2 := h2 x (hx.trans_le (min_le_right _ _)) k
  rw [dist_eq_norm] at hg1 hF2 ⊢
  have hgx : ‖g x‖ ≤ A := by
    have := norm_le_norm_add_norm_sub' (g x) (g x₀)
    have h' : ‖g x - g x₀‖ < 1 := hg1.trans_le (min_le_left _ _)
    rw [hA]; linarith [norm_sub_rev (g x) (g x₀)]
  have hgd : ‖g x₀ - g x‖ < ε / (2 * (C + 1)) := by
    rw [norm_sub_rev]; exact hg1.trans_le (min_le_right _ _)
  have heq : g x₀ * F k x₀ - g x * F k x = (g x₀ - g x) * F k x₀ + g x * (F k x₀ - F k x) := by
    ring
  rw [heq]
  calc ‖(g x₀ - g x) * F k x₀ + g x * (F k x₀ - F k x)‖
      ≤ ‖g x₀ - g x‖ * ‖F k x₀‖ + ‖g x‖ * ‖F k x₀ - F k x‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul]
    _ ≤ ε / (2 * (C + 1)) * C + A * (ε / (2 * A)) := by
        exact add_le_add (mul_le_mul hgd.le (hb k) (norm_nonneg _) (by positivity))
          (mul_le_mul hgx hF2.le (norm_nonneg _) hA0.le)
    _ < ε := by
        have e1 : A * (ε / (2 * A)) = ε / 2 := by field_simp
        have e2 : ε / (2 * (C + 1)) * C < ε / 2 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith

end Equicontinuity

/-! ### Sup bound and equicontinuity of Cauchy transforms -/

/-- **Sup bound for the Cauchy transform** of bounded data supported in `closedBall c R`. -/
theorem norm_cauchyTransform_le {f : ℂ → ℂ} {c z : ℂ} {R M K : ℝ}
    (hK : ∀ w, ‖f w‖ ≤ K) (hsupp : support f ⊆ closedBall c R) (hR : 0 ≤ R)
    (hz : ‖z - c‖ ≤ M) : ‖TauCeti.cauchyTransform f z‖ ≤ 2 * K * (M + R + 1) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hz
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  set b : ℝ := M + R + 1 with hb
  have hb0 : 0 ≤ b := by positivity
  set φ : ℝ → ℝ := (Iio b).indicator fun r => r⁻¹ with hφ
  obtain ⟨hval, hint⟩ := piece_small_eq b hb0
  have hφi : Integrable fun w : ℂ => φ ‖w - z‖ := radial_integrable_complex φ z hint
  have hφv : ∫ w : ℂ, φ ‖w - z‖ = 2 * Real.pi * b := by
    rw [radial_integral_complex, hval]
  have hpt : ∀ w : ℂ, ‖(z - w)⁻¹ • f w‖ ≤ K * φ ‖w - z‖ := by
    intro w
    by_cases hw : f w = 0
    · rw [hw, smul_zero, norm_zero]
      refine mul_nonneg hK0 ?_
      by_cases hm : ‖w - z‖ ∈ Iio b
      · rw [hφ, indicator_of_mem hm]; exact inv_nonneg.2 (norm_nonneg _)
      · rw [hφ, indicator_of_notMem hm]
    · have hwc : w ∈ closedBall c R := hsupp hw
      have hwc' : ‖w - c‖ ≤ R := by simpa [mem_closedBall, dist_eq_norm] using hwc
      have hlt : ‖w - z‖ < b := by
        calc ‖w - z‖ = ‖(w - c) - (z - c)‖ := by congr 1; ring
          _ ≤ ‖w - c‖ + ‖z - c‖ := norm_sub_le _ _
          _ < b := by rw [hb]; linarith
      rw [hφ, indicator_of_mem (show ‖w - z‖ ∈ Iio b from hlt), norm_smul, norm_inv,
        norm_sub_rev, mul_comm]
      exact mul_le_mul_of_nonneg_right (hK w) (inv_nonneg.2 (norm_nonneg _))
  rw [TauCeti.cauchyTransform_apply, TauCeti.norm_pi_inv_smul]
  have hI : ‖∫ w, (z - w)⁻¹ • f w‖ ≤ K * (2 * Real.pi * b) := by
    refine (norm_integral_le_of_norm_le (hφi.const_mul K) (ae_of_all _ hpt)).trans (le_of_eq ?_)
    rw [integral_const_mul, hφv]
  calc Real.pi⁻¹ * ‖∫ w, (z - w)⁻¹ • f w‖ ≤ Real.pi⁻¹ * (K * (2 * Real.pi * b)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = 2 * K * b := by field_simp

/-- Sup bound for the conjugate Cauchy transform. -/
theorem norm_cauchyTransformConj_le {f : ℂ → ℂ} {c z : ℂ} {R M K : ℝ}
    (hK : ∀ w, ‖f w‖ ≤ K) (hsupp : support f ⊆ closedBall c R) (hR : 0 ≤ R)
    (hz : ‖z - c‖ ≤ M) : ‖cauchyTransformConj f z‖ ≤ 2 * K * (M + R + 1) := by
  rw [cauchyTransformConj, Complex.norm_conj]
  refine norm_cauchyTransform_le (fun w => by simpa using hK w) ?_ hR hz
  intro w hw
  exact hsupp fun h => hw (by simp [h])

/-- **Equicontinuity** of the Cauchy transforms of a family of data in `cauchyFamily c R K`. -/
theorem equicontinuous_cauchyTransform {κ : Type*} {a : κ → ℂ → ℂ} {c : ℂ} {R K : ℝ}
    (hR : 0 < R) (ha : ∀ k, a k ∈ cauchyFamily c R K) :
    Equicontinuous fun k => TauCeti.cauchyTransform (a k) :=
  (cauchyFamily_equicontinuous c (K := K) hR).comp fun k => ⟨a k, ha k⟩

theorem conj_mem_cauchyFamily {f : ℂ → ℂ} {c : ℂ} {R K : ℝ} (hf : f ∈ cauchyFamily c R K) :
    (fun z => conj (f z)) ∈ cauchyFamily c R K := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨Complex.continuous_conj.comp_aestronglyMeasurable h1, fun w => by simpa using h2 w, ?_⟩
  intro w hw
  exact h3 fun h => hw (by simp [h])

/-- Equicontinuity of the conjugate Cauchy transforms. -/
theorem equicontinuous_cauchyTransformConj {κ : Type*} {a : κ → ℂ → ℂ} {c : ℂ} {R K : ℝ}
    (hR : 0 < R) (ha : ∀ k, a k ∈ cauchyFamily c R K) :
    Equicontinuous fun k => cauchyTransformConj (a k) := fun x =>
  equicontinuousAt_conj
    ((equicontinuous_cauchyTransform (a := fun k z => conj (a k z)) hR
      fun k => conj_mem_cauchyFamily (ha k)) x)

/-- Continuity of the Cauchy transform of bounded data supported in a ball. -/
theorem continuous_cauchyTransform_of_mem {f : ℂ → ℂ} {c : ℂ} {R K : ℝ} (hR : 0 < R)
    (hf : f ∈ cauchyFamily c R K) : Continuous (TauCeti.cauchyTransform f) :=
  (equicontinuous_cauchyTransform (a := fun _ : Unit => f) hR fun _ => hf).continuous ()

theorem continuous_cauchyTransformConj_of_mem {f : ℂ → ℂ} {c : ℂ} {R K : ℝ} (hR : 0 < R)
    (hf : f ∈ cauchyFamily c R K) : Continuous (cauchyTransformConj f) :=
  (equicontinuous_cauchyTransformConj (a := fun _ : Unit => f) hR fun _ => hf).continuous ()

end PLaplaceGenus

#print axioms PLaplaceGenus.equicontinuousAt_mul
#print axioms PLaplaceGenus.equicontinuousAt_finsetSum
#print axioms PLaplaceGenus.norm_cauchyTransform_le
#print axioms PLaplaceGenus.norm_cauchyTransformConj_le
#print axioms PLaplaceGenus.equicontinuous_cauchyTransform
#print axioms PLaplaceGenus.equicontinuous_cauchyTransformConj
