import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Lemma 12 ("Integral error at a degenerate phase"): total boundedness and the conclusion

Abstract assembly of the proof of Lemma 12, with norms given by an arbitrary `ℝ≥0∞`-valued
function `nrm` satisfying the triangle inequality on a class `P` of admissible elements (e.g. the
chartwise norm `HolChartFamily.lpNormOn X (3/2)` on measurable families).

* `DegeneratePhase.IsNet`, `DegeneratePhase.FinNets` : finite `ε`-nets (total boundedness).
* `DegeneratePhase.finNets_image_of_compact` : continuity in `k` on a compact parameter set gives
  finite nets ("bounded parameter annuli have compact image").
* `DegeneratePhase.scaling_identity` : `δ^{-2} t^{-1} (R^{7/3-D} + R^{2-D}) = δ^{1/3} A^{7/3-D} +
  A^{2-D}` for `δ = t^{-1/D}`, `R = Aδ`.
* `DegeneratePhase.finNets_of_degenerate_split` : **(precompact)**: inner part with finite nets for
  each fixed `A`, outer part `≤ C (δ^{1/3} A^{7/3-D} + A^{2-D})`, and finite nets on bounded annuli
  give finite nets for `{δ^{-2} T(E_k f) : |k| ≥ t₀}`.
* `DegeneratePhase.totallyBounded_of_finNets` : the normed-space reading.
* `DegeneratePhase.tendsto_remainder_div_sq` : **conclusion** `‖r_k‖ = o(δ²)` from the fixed point
  equation `r_k = K_k (a + r_k)`, `‖K_k‖ ≤ 1/2`, `K_k a = S(E_k⁻¹ T(E_k f))`, uniform decay of
  `S ∘ E_k⁻¹` on compact sets (Lemma 5) and `δ^{-2} T(E_k f)` eventually in a compact set.
-/

open Set Filter Function Metric
open scoped Topology ENNReal

noncomputable section

namespace PLaplaceGenus

namespace DegeneratePhase

/-! ### Finite nets -/

section Nets

variable {V : Type*} [AddCommGroup V] (nrm : V → ℝ≥0∞) (P : V → Prop)

/-- A finite `ε`-net of `S` made of admissible elements. -/
def IsNet (S : Set V) (ε : ℝ) : Prop :=
  ∃ N : Finset V, (∀ g ∈ N, P g) ∧ ∀ x ∈ S, ∃ g ∈ N, nrm (x - g) ≤ ENNReal.ofReal ε

/-- `S` has finite `ε`-nets for every `ε > 0` (total boundedness). -/
def FinNets (S : Set V) : Prop := ∀ ε : ℝ, 0 < ε → IsNet nrm P S ε

variable {nrm P}

theorem IsNet.mono {S T : Set V} {ε ε' : ℝ} (h : IsNet nrm P S ε) (hT : T ⊆ S) (hε : ε ≤ ε') :
    IsNet nrm P T ε' := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N, hN, fun x hx => ?_⟩
  obtain ⟨g, hg, hx⟩ := h x (hT hx)
  exact ⟨g, hg, hx.trans (ENNReal.ofReal_le_ofReal hε)⟩

theorem IsNet.union {S T : Set V} {ε : ℝ} (hS : IsNet nrm P S ε) (hT : IsNet nrm P T ε) :
    IsNet nrm P (S ∪ T) ε := by
  classical
  obtain ⟨N₁, hN₁, h₁⟩ := hS
  obtain ⟨N₂, hN₂, h₂⟩ := hT
  refine ⟨N₁ ∪ N₂, fun g hg => ?_, fun x hx => ?_⟩
  · rcases Finset.mem_union.1 hg with hg | hg
    · exact hN₁ g hg
    · exact hN₂ g hg
  · rcases hx with hx | hx
    · obtain ⟨g, hg, h⟩ := h₁ x hx
      exact ⟨g, Finset.mem_union_left _ hg, h⟩
    · obtain ⟨g, hg, h⟩ := h₂ x hx
      exact ⟨g, Finset.mem_union_right _ hg, h⟩

/-- **Small perturbation of a net.** If `a(s)` has an `ε`-net and `‖b k‖ ≤ ε'` on `s`, then
`(a + b)(s)` has an `(ε + ε')`-net. -/
theorem IsNet.add_small {κ : Type*} {a b : κ → V} {s : Set κ} {ε ε' : ℝ} (hε : 0 ≤ ε)
    (hε' : 0 ≤ ε') (htri : ∀ x y, P x → P y → nrm (x + y) ≤ nrm x + nrm y)
    (hPsub : ∀ x y, P x → P y → P (x - y)) (ha : IsNet nrm P (a '' s) ε)
    (hb : ∀ k ∈ s, P (a k) ∧ P (b k) ∧ nrm (b k) ≤ ENNReal.ofReal ε') :
    IsNet nrm P ((fun k => a k + b k) '' s) (ε + ε') := by
  obtain ⟨N, hN, h⟩ := ha
  refine ⟨N, hN, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨g, hg, hag⟩ := h (a k) ⟨k, hk, rfl⟩
  obtain ⟨hPa, hPb, hbk⟩ := hb k hk
  refine ⟨g, hg, ?_⟩
  have he : a k + b k - g = (a k - g) + b k := by abel
  rw [he, ENNReal.ofReal_add hε hε']
  exact (htri _ _ (hPsub _ _ hPa (hN g hg)) hPb).trans (add_le_add hag hbk)

/-- **Continuity on a compact parameter set gives finite nets.** -/
theorem finNets_image_of_compact {X : Type*} [TopologicalSpace X] {u : X → V} {K : Set X}
    (hK : IsCompact K) (hP : ∀ k ∈ K, P (u k))
    (hc : ∀ k ∈ K, ∀ ε : ℝ, 0 < ε → ∀ᶠ k' in 𝓝[K] k, nrm (u k' - u k) ≤ ENNReal.ofReal ε) :
    FinNets nrm P (u '' K) := by
  classical
  intro ε hε
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhdsWithin_subcover
    (fun k => {k' | nrm (u k' - u k) ≤ ENNReal.ofReal ε}) (fun k hk => hc k hk ε hε)
  refine ⟨t.image u, fun g hg => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hg
    exact hP k (htK k hk)
  · rintro _ ⟨k', hk', rfl⟩
    obtain ⟨k, hk, hk'k⟩ := mem_iUnion₂.1 (hKt hk')
    exact ⟨u k, Finset.mem_image_of_mem u hk, hk'k⟩

end Nets

/-! ### The scaling of the outer estimate -/

/-- With `δ = t^{-1/D}` and `R = Aδ`:
`δ^{-2} t^{-1} (R^{7/3-D} + R^{2-D}) = δ^{1/3} A^{7/3-D} + A^{2-D}`. -/
theorem scaling_identity {t A D : ℝ} (ht : 0 < t) (hA : 0 < A) (hD : D ≠ 0) :
    (t ^ (-1 / D)) ^ (-2 : ℝ) * t⁻¹ *
        ((A * t ^ (-1 / D)) ^ (7 / 3 - D) + (A * t ^ (-1 / D)) ^ (2 - D)) =
      (t ^ (-1 / D)) ^ (1 / 3 : ℝ) * A ^ (7 / 3 - D) + A ^ (2 - D) := by
  set δ := t ^ (-1 / D) with hδ
  have hδpos : 0 < δ := Real.rpow_pos_of_pos ht _
  have htinv : t⁻¹ = δ ^ D := by
    rw [hδ, ← Real.rpow_mul ht.le, show -1 / D * D = -1 by field_simp, Real.rpow_neg_one]
  rw [htinv, Real.mul_rpow hA.le hδpos.le, Real.mul_rpow hA.le hδpos.le]
  have e1 : δ ^ (-2 : ℝ) * δ ^ D * (A ^ (7 / 3 - D) * δ ^ (7 / 3 - D)) =
      δ ^ (1 / 3 : ℝ) * A ^ (7 / 3 - D) := by
    rw [mul_comm (A ^ _), ← mul_assoc, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
    ring_nf
  have e2 : δ ^ (-2 : ℝ) * δ ^ D * (A ^ (2 - D) * δ ^ (2 - D)) = A ^ (2 - D) := by
    rw [mul_comm (A ^ _), ← mul_assoc, ← Real.rpow_add hδpos, ← Real.rpow_add hδpos]
    ring_nf
    simp
  rw [mul_add, e1, e2]

/-- **The outer estimate, scaled.** With `δ = t^{-1/D}`, `R = Aδ`: if (left estimate and
`T : L¹ → L^{3/2}`) the outer part is bounded by `δ^{-2} (C_L (‖v‖_{3/2} + ‖v‖_1) + C_T ‖∂v‖_1)`,
`‖v‖_1 ≤ C_μ ‖v‖_{3/2}` (finite area) and the polar bounds `‖v‖_{3/2} ≤ K₁ t⁻¹ R^{7/3-D}`,
`‖∂v‖_1 ≤ K₂ t⁻¹ R^{2-D}` hold, then the outer part is at most
`(C_L (1 + C_μ) K₁ + C_T K₂) (δ^{1/3} A^{7/3-D} + A^{2-D})`. -/
theorem outer_bound_scaled {t A D n32 n1 nd CL CT Cμ K₁ K₂ : ℝ} (ht : 0 < t) (hA : 0 < A)
    (hD : D ≠ 0) (hCL : 0 ≤ CL) (hCT : 0 ≤ CT) (hCμ : 0 ≤ Cμ) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂)
    (h1 : n1 ≤ Cμ * n32)
    (h32 : n32 ≤ K₁ * t⁻¹ * (A * t ^ (-1 / D)) ^ (7 / 3 - D))
    (hd : nd ≤ K₂ * t⁻¹ * (A * t ^ (-1 / D)) ^ (2 - D)) :
    (t ^ (-1 / D)) ^ (-2 : ℝ) * (CL * (n32 + n1) + CT * nd) ≤
      (CL * (1 + Cμ) * K₁ + CT * K₂) *
        ((t ^ (-1 / D)) ^ (1 / 3 : ℝ) * A ^ (7 / 3 - D) + A ^ (2 - D)) := by
  rw [← scaling_identity ht hA hD]
  set δ := t ^ (-1 / D)
  have hδ : 0 < δ := Real.rpow_pos_of_pos ht _
  set R₁ := (A * δ) ^ (7 / 3 - D)
  set R₂ := (A * δ) ^ (2 - D)
  have hR₁ : 0 ≤ R₁ := Real.rpow_nonneg (by positivity) _
  have hR₂ : 0 ≤ R₂ := Real.rpow_nonneg (by positivity) _
  have hti : 0 ≤ t⁻¹ := inv_nonneg.2 ht.le
  have hδ2 : 0 ≤ δ ^ (-2 : ℝ) := Real.rpow_nonneg hδ.le _
  have e1 : CL * (n32 + n1) ≤ CL * (1 + Cμ) * K₁ * (t⁻¹ * R₁) := by
    have : n32 + n1 ≤ (1 + Cμ) * (K₁ * t⁻¹ * R₁) := by nlinarith
    calc CL * (n32 + n1) ≤ CL * ((1 + Cμ) * (K₁ * t⁻¹ * R₁)) := mul_le_mul_of_nonneg_left this hCL
      _ = _ := by ring
  have e2 : CT * nd ≤ CT * K₂ * (t⁻¹ * R₂) := by
    calc CT * nd ≤ CT * (K₂ * t⁻¹ * R₂) := mul_le_mul_of_nonneg_left hd hCT
      _ = _ := by ring
  have hX : 0 ≤ CL * (1 + Cμ) * K₁ := by positivity
  have hY : 0 ≤ CT * K₂ := by positivity
  have hP : 0 ≤ t⁻¹ * R₁ := mul_nonneg hti hR₁
  have hQ : 0 ≤ t⁻¹ * R₂ := mul_nonneg hti hR₂
  calc δ ^ (-2 : ℝ) * (CL * (n32 + n1) + CT * nd)
      ≤ δ ^ (-2 : ℝ) * (CL * (1 + Cμ) * K₁ * (t⁻¹ * R₁) + CT * K₂ * (t⁻¹ * R₂)) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) hδ2
    _ ≤ δ ^ (-2 : ℝ) * ((CL * (1 + Cμ) * K₁ + CT * K₂) * (t⁻¹ * R₁ + t⁻¹ * R₂)) := by
        refine mul_le_mul_of_nonneg_left ?_ hδ2
        nlinarith [mul_nonneg hX hQ, mul_nonneg hY hP]
    _ = (CL * (1 + Cμ) * K₁ + CT * K₂) * (δ ^ (-2 : ℝ) * t⁻¹ * (R₁ + R₂)) := by ring

/-! ### Total boundedness of `{δ^{-2} T(E_k f) : |k| ≥ t₀}` -/

section Precompact

variable {V : Type*} [AddCommGroup V] {nrm : V → ℝ≥0∞} {P : V → Prop}

theorem exists_rpow_small {e : ℝ} (he : e < 0) {C η : ℝ} (hη : 0 < η) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ t → C * t ^ e ≤ η := by
  have h := tendsto_rpow_neg_atTop (y := -e) (by linarith)
  rw [neg_neg] at h
  have h2 : Tendsto (fun t : ℝ => C * t ^ e) atTop (𝓝 0) := by
    simpa using h.const_mul C
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((h2.eventually (gt_mem_nhds hη)))
  exact ⟨max T 1, by positivity, fun t ht => (hT t ((le_max_left _ _).trans ht)).le⟩

/-- **The precompactness statement (precompact) of Lemma 12, abstractly.** Let `u k` stand for
`δ^{-2} T(E_k f)`, `δ = |k|^{-1/D}`, `D > 2`. Suppose that for every `A ≥ 1` and all large `|k|`,
`u k = a k + b k` where the inner parts `a k` (images under `T` of an `L¹`-bounded set) have finite
nets and the outer parts satisfy `‖b k‖ ≤ C (δ^{1/3} A^{7/3-D} + A^{2-D})`; and that `u` has finite
nets on every bounded annulus `t₀ ≤ |k| ≤ t₁`. Then `{u k : |k| ≥ t₀}` has finite nets. -/
theorem finNets_of_degenerate_split (htri : ∀ x y, P x → P y → nrm (x + y) ≤ nrm x + nrm y)
    (hPsub : ∀ x y, P x → P y → P (x - y)) {u : ℂ → V} {C D t₀ : ℝ} (hD : 2 < D)
    (hsplit : ∀ A : ℝ, 1 ≤ A → ∃ tA : ℝ, ∃ a b : ℂ → V,
      (∀ k : ℂ, max tA t₀ ≤ ‖k‖ → u k = a k + b k ∧ P (a k) ∧ P (b k) ∧
        nrm (b k) ≤ ENNReal.ofReal
          (C * ((‖k‖ ^ (-1 / D)) ^ (1 / 3 : ℝ) * A ^ (7 / 3 - D) + A ^ (2 - D)))) ∧
      FinNets nrm P (a '' {k | max tA t₀ ≤ ‖k‖}))
    (hcont : ∀ t₁ : ℝ, FinNets nrm P (u '' {k | t₀ ≤ ‖k‖ ∧ ‖k‖ ≤ t₁})) :
    FinNets nrm P (u '' {k | t₀ ≤ ‖k‖}) := by
  intro ε hε
  -- first choose `A` large
  obtain ⟨A₀, -, hA₀⟩ := exists_rpow_small (e := 2 - D) (by linarith) (C := C)
    (show 0 < ε / 4 by positivity)
  set A := max A₀ 1 with hA
  have hA1 : 1 ≤ A := le_max_right _ _
  have hAε : C * A ^ (2 - D) ≤ ε / 4 := hA₀ A (le_max_left _ _)
  obtain ⟨tA, a, b, hab, hnet⟩ := hsplit A hA1
  -- then `t` large
  have hD0 : 0 < D := by linarith
  obtain ⟨T₁, hT₁, hT₁'⟩ := exists_rpow_small (e := -1 / D * (1 / 3))
    (by have : 0 < 1 / D := by positivity
        have e : -1 / D * (1 / 3) = -(1 / D) / 3 := by ring
        linarith) (C := C * A ^ (7 / 3 - D)) (show 0 < ε / 4 by positivity)
  set T := max T₁ (max tA t₀) with hT
  have hfar : IsNet nrm P (u '' {k | T ≤ ‖k‖}) ε := by
    have hfarT : {k : ℂ | T ≤ ‖k‖} ⊆ {k | max tA t₀ ≤ ‖k‖} := fun k (hk : T ≤ ‖k‖) =>
      show max tA t₀ ≤ ‖k‖ from (le_max_right _ _).trans hk
    have himg : u '' {k | T ≤ ‖k‖} = (fun k => a k + b k) '' {k | T ≤ ‖k‖} :=
      image_congr fun k hk => (hab k (hfarT hk)).1
    rw [himg]
    have := IsNet.add_small (s := {k : ℂ | T ≤ ‖k‖}) (a := a) (b := b) (ε := ε / 2) (ε' := ε / 2)
      (by positivity) (by positivity) htri hPsub
      ((hnet (ε / 2) (by positivity)).mono (image_mono hfarT) le_rfl) (fun k hk => ?_)
    · simpa using this
    · obtain ⟨-, hPa, hPb, hbk⟩ := hab k (hfarT hk)
      refine ⟨hPa, hPb, hbk.trans (ENNReal.ofReal_le_ofReal ?_)⟩
      have hk0 : 0 ≤ ‖k‖ := norm_nonneg _
      have h1 : C * A ^ (7 / 3 - D) * ‖k‖ ^ (-1 / D * (1 / 3)) ≤ ε / 4 :=
        hT₁' ‖k‖ ((le_max_left _ _).trans hk)
      rw [Real.rpow_mul hk0] at h1
      nlinarith
  have hnear := hcont T ε hε
  refine (hnear.union hfar).mono (fun x hx => ?_) le_rfl
  obtain ⟨k, hk, rfl⟩ := hx
  by_cases h : ‖k‖ ≤ T
  · exact Or.inl ⟨k, ⟨hk, h⟩, rfl⟩
  · exact Or.inr ⟨k, le_of_lt (not_le.1 h), rfl⟩

end Precompact

/-! ### The normed-space reading and the conclusion -/

section Conclusion

theorem totallyBounded_of_finNets {E : Type*} [SeminormedAddCommGroup E] {P : E → Prop}
    {S : Set E} (h : FinNets (fun x => ENNReal.ofReal ‖x‖) P S) : TotallyBounded S := by
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨N, -, hN⟩ := h (ε / 2) (by positivity)
  refine ⟨N, N.finite_toSet, fun x hx => ?_⟩
  obtain ⟨g, hg, hxg⟩ := hN x hx
  refine mem_iUnion₂.2 ⟨g, hg, ?_⟩
  rw [mem_ball, dist_eq_norm]
  have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hxg
  linarith

/-- In a complete space, finite nets give a compact closure. -/
theorem isCompact_closure_of_finNets {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {P : E → Prop} {S : Set E} (h : FinNets (fun x => ENNReal.ofReal ‖x‖) P S) :
    IsCompact (closure S) :=
  (totallyBounded_of_finNets h).closure.isCompact_of_isClosed isClosed_closure

variable {κ : Type*} {l : Filter κ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- **The normalized first iterate tends to zero**: if `R k = S ∘ E_k⁻¹` tends to zero uniformly
on compact sets (Lemma 5) and `δ_k^{-2} w_k` (`w_k = T(E_k f)`) eventually lies in a compact set,
then `δ_k^{-2} ‖R k (w k)‖ → 0`. -/
theorem tendsto_firstIterate (R : κ → E₁ →L[ℂ] E₂)
    (hR : ∀ K : Set E₁, IsCompact K → ∀ ε > 0, ∀ᶠ k in l, ∀ y ∈ K, ‖R k y‖ ≤ ε)
    (δ : κ → ℝ) (w : κ → E₁) {K : Set E₁} (hK : IsCompact K)
    (hw : ∀ᶠ k in l, (δ k ^ 2)⁻¹ • w k ∈ K) :
    Tendsto (fun k => ‖R k (w k)‖ / δ k ^ 2) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hR K hK (ε / 2) (half_pos hε), hw] with k hk hwk
  have h := hk _ hwk
  rw [(R k).map_smul_of_tower, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by positivity))] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_eq_inv_mul]
  linarith

/-- **Conclusion of Lemma 12 (interior part)**: from the fixed point equation
`r_k = K_k (a_k + r_k)` with `‖K_k‖ ≤ 1/2` and `K_k a_k = S(E_k⁻¹ T(E_k f))`, the remainder
satisfies `‖r_k‖ = o(δ_k²)`. -/
theorem tendsto_remainder_div_sq (R : κ → E₁ →L[ℂ] E₂)
    (hR : ∀ K : Set E₁, IsCompact K → ∀ ε > 0, ∀ᶠ k in l, ∀ y ∈ K, ‖R k y‖ ≤ ε)
    (δ : κ → ℝ) (hδ : ∀ k, 0 < δ k) (w : κ → E₁) {K : Set E₁} (hK : IsCompact K)
    (hw : ∀ᶠ k in l, (δ k ^ 2)⁻¹ • w k ∈ K) (Kop : κ → E₂ →L[ℂ] E₂)
    (hKop : ∀ᶠ k in l, ‖Kop k‖ ≤ 1 / 2) (a r : κ → E₂) (hKa : ∀ k, Kop k (a k) = R k (w k))
    (hfix : ∀ k, r k = Kop k (a k + r k)) :
    Tendsto (fun k => ‖r k‖ / δ k ^ 2) l (𝓝 0) := by
  have h1 := tendsto_firstIterate R hR δ w hK hw
  have h2 : Tendsto (fun k => 2 * (‖R k (w k)‖ / δ k ^ 2)) l (𝓝 0) := by
    simpa using h1.const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h2
  filter_upwards [hKop] with k hk
  have hle : ‖r k‖ ≤ 2 * ‖R k (w k)‖ := by
    have e := hfix k
    rw [map_add, hKa] at e
    have : ‖r k‖ ≤ ‖R k (w k)‖ + 1 / 2 * ‖r k‖ := by
      calc ‖r k‖ = ‖R k (w k) + Kop k (r k)‖ := by rw [← e]
        _ ≤ ‖R k (w k)‖ + ‖Kop k (r k)‖ := norm_add_le _ _
        _ ≤ ‖R k (w k)‖ + 1 / 2 * ‖r k‖ := by
            gcongr
            exact ((Kop k).le_opNorm _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
    linarith
  have hδ2 : 0 < δ k ^ 2 := by have := hδ k; positivity
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hδ2]
  exact hle

end Conclusion

end DegeneratePhase

end PLaplaceGenus

#print axioms PLaplaceGenus.DegeneratePhase.IsNet.add_small
#print axioms PLaplaceGenus.DegeneratePhase.finNets_image_of_compact
#print axioms PLaplaceGenus.DegeneratePhase.scaling_identity
#print axioms PLaplaceGenus.DegeneratePhase.outer_bound_scaled
#print axioms PLaplaceGenus.DegeneratePhase.finNets_of_degenerate_split
#print axioms PLaplaceGenus.DegeneratePhase.totallyBounded_of_finNets
#print axioms PLaplaceGenus.DegeneratePhase.isCompact_closure_of_finNets
#print axioms PLaplaceGenus.DegeneratePhase.tendsto_firstIterate
#print axioms PLaplaceGenus.DegeneratePhase.tendsto_remainder_div_sq
