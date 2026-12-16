import GNIntegratePeriodMap

/-!
# Lasso loops, I: line functionals and localized bumps

* `lineFun c w`: for a continuous curve `c` in a compact space `K` and a continuous weight `w`,
  the continuous real linear functional `f ↦ ∫₀¹ f (c t) w t dt` on `C(K, ℂ)`.
* `exists_bump_lineFun_ne_zero`: at a parameter `t₀ ∈ (0,1)` with `w t₀ ≠ 0` whose point `c t₀`
  is visited only at `t₀` on `[0,1]`, every neighborhood `V` of `c t₀` carries a continuous
  bump `0 ≤ φ ≤ 1`, vanishing off `V`, with `φ (c t₀) = 1` and `∫₀¹ φ (c t) w t dt ≠ 0`.
-/

noncomputable section
open Set Function Filter Topology MeasureTheory

namespace PLaplaceGenus.GNIntegrate

section LineFun

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The line functional `f ↦ ∫₀¹ f (c t) w t dt` on `C(K, ℂ)`. -/
def lineFun (c : ℝ → K) (hc : Continuous c) (w : ℝ → ℂ) (hw : Continuous w) :
    C(K, ℂ) →L[ℝ] ℂ :=
  have hint (f : C(K, ℂ)) : Continuous fun t => f (c t) * w t := (f.continuous.comp hc).mul hw
  LinearMap.mkContinuous
    { toFun := fun f => ∫ t in (0 : ℝ)..1, f (c t) * w t
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact intervalIntegral.integral_add ((hint f).intervalIntegrable 0 1)
          ((hint g).intervalIntegrable 0 1)
      map_smul' := fun r f => by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_mul_assoc]
        exact intervalIntegral.integral_smul r _ }
    (∫ t in (0 : ℝ)..1, ‖w t‖) fun f => by
      change ‖∫ t in (0 : ℝ)..1, f (c t) * w t‖ ≤ _
      calc ‖∫ t in (0 : ℝ)..1, f (c t) * w t‖
          ≤ ∫ t in (0 : ℝ)..1, ‖f (c t) * w t‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, ‖f‖ * ‖w t‖ := by
            apply intervalIntegral.integral_mono_on zero_le_one
            · exact ((hint f).norm).intervalIntegrable 0 1
            · exact (continuous_const.mul hw.norm).intervalIntegrable 0 1
            · intro t _
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
        _ = (∫ t in (0 : ℝ)..1, ‖w t‖) * ‖f‖ := by
            rw [intervalIntegral.integral_const_mul, mul_comm]

theorem lineFun_apply (c : ℝ → K) (hc : Continuous c) (w : ℝ → ℂ) (hw : Continuous w)
    (f : C(K, ℂ)) : lineFun c hc w hw f = ∫ t in (0 : ℝ)..1, f (c t) * w t :=
  rfl

end LineFun

section Bump

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- A nonnegative continuous function on `[0,1]`, positive at an interior point, has positive
integral. -/
theorem integral_pos_of_nonneg_of_pos {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hpos : 0 < g t₀) :
    0 < ∫ t in (0 : ℝ)..1, g t := by
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ (hg.intervalIntegrable 0 1)]
  · refine ⟨zero_lt_one, ?_⟩
    have hU : IsOpen (support g ∩ Ioo 0 1) :=
      hg.isOpen_support.inter isOpen_Ioo
    have hsub : support g ∩ Ioo 0 1 ⊆ support g ∩ Ioc 0 1 :=
      inter_subset_inter_right _ Ioo_subset_Ioc_self
    · refine lt_of_lt_of_le (hU.measure_pos volume ⟨t₀, hpos.ne', ht₀⟩) (measure_mono hsub)
  · rw [uIoc_of_le zero_le_one]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    exact h0 t ⟨ht.1.le, ht.2⟩

/-- **Localized bump.** At a parameter `t₀ ∈ (0,1)` with `w t₀ ≠ 0` whose point is visited only
at `t₀` on `[0,1]`, every neighborhood of `c t₀` carries a continuous bump `0 ≤ φ ≤ 1`, vanishing
off the neighborhood, with `φ (c t₀) = 1` and nonzero line integral `∫₀¹ φ (c t) w t dt`. -/
theorem exists_bump_lineFun_ne_zero {c : ℝ → K} (hc : Continuous c) {w : ℝ → ℂ}
    (hw : Continuous w) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hw₀ : w t₀ ≠ 0)
    (honce : ∀ t ∈ Icc (0 : ℝ) 1, c t = c t₀ → t = t₀) {V : Set K} (hV : V ∈ 𝓝 (c t₀)) :
    ∃ φ : C(K, ℝ), (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, x ∉ V → φ x = 0) ∧ φ (c t₀) = 1 ∧
      (∫ t in (0 : ℝ)..1, (φ (c t) : ℂ) * w t) ≠ 0 := by
  set a := (starRingEnd ℂ) (w t₀)
  have hre : Continuous fun t => (a * w t).re := Complex.continuous_re.comp (continuous_const.mul hw)
  have hA : {t | 0 < (a * w t).re} ∩ Ioo 0 1 ∈ 𝓝 t₀ := by
    refine inter_mem ((isOpen_lt continuous_const hre).mem_nhds ?_)
      (isOpen_Ioo.mem_nhds ht₀)
    change 0 < (a * w t₀).re
    rw [show a * w t₀ = ((Complex.normSq (w t₀) : ℝ) : ℂ) by
      rw [Complex.normSq_eq_conj_mul_self]]
    simpa using Complex.normSq_pos.mpr hw₀
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hA
  set C := c '' (Icc (0 : ℝ) 1 \ Metric.ball t₀ δ)
  have hCc : IsClosed C :=
    ((isCompact_Icc.diff Metric.isOpen_ball).image hc).isClosed
  have hpC : c t₀ ∉ C := by
    rintro ⟨t, ⟨ht, htb⟩, he⟩
    exact htb (by rw [honce t ht he]; exact Metric.mem_ball_self hδ)
  set V' := interior V ∩ Cᶜ
  have hV'o : IsOpen V' := isOpen_interior.inter hCc.isOpen_compl
  have hpV' : c t₀ ∈ V' := ⟨mem_interior_iff_mem_nhds.mpr hV, hpC⟩
  obtain ⟨φ, hφ0, hφ1, hφI⟩ := exists_continuous_zero_one_of_isClosed hV'o.isClosed_compl
    isClosed_singleton (disjoint_singleton_right.mpr (fun h => h hpV'))
  have hφV (x : K) (hx : x ∉ V) : φ x = 0 :=
    hφ0 (fun h => hx (interior_subset h.1))
  have hφp : φ (c t₀) = 1 := hφ1 rfl
  refine ⟨φ, hφI, hφV, hφp, fun hzero => ?_⟩
  set g : ℝ → ℝ := fun t => φ (c t) * (a * w t).re
  have hg : Continuous g := (φ.continuous.comp hc).mul hre
  have hgpos : 0 < ∫ t in (0 : ℝ)..1, g t := by
    refine integral_pos_of_nonneg_of_pos hg (fun t ht => ?_) ht₀ ?_
    · by_cases htb : t ∈ Metric.ball t₀ δ
      · exact mul_nonneg (hφI _).1 (hball htb).1.le
      · have : φ (c t) = 0 := hφ0 (fun h => h.2 ⟨t, ⟨ht, htb⟩, rfl⟩)
        simp [g, this]
    · simp only [g, hφp, one_mul]
      exact (hball (Metric.mem_ball_self hδ)).1
  have hint : IntervalIntegrable (fun t => (φ (c t) : ℂ) * w t) volume 0 1 :=
    ((Complex.continuous_ofReal.comp (φ.continuous.comp hc)).mul hw).intervalIntegrable 0 1
  have key : (∫ t in (0 : ℝ)..1, g t) =
      (a * ∫ t in (0 : ℝ)..1, (φ (c t) : ℂ) * w t).re := by
    rw [← intervalIntegral.integral_const_mul]
    have := (Complex.reCLM.intervalIntegral_comp_comm (hint.const_mul a))
    simp only [Complex.reCLM_apply] at this
    rw [← this]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [g]
    rw [show a * ((φ (c t) : ℂ) * w t) = (φ (c t) : ℂ) * (a * w t) by ring, Complex.re_ofReal_mul]
  rw [key, hzero, mul_zero, Complex.zero_re] at hgpos
  exact lt_irrefl _ hgpos

end Bump

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.lineFun_apply
#print axioms PLaplaceGenus.GNIntegrate.integral_pos_of_nonneg_of_pos
#print axioms PLaplaceGenus.GNIntegrate.exists_bump_lineFun_ne_zero
