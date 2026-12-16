import SubquadraticCutoffDual
import IntegralMaskExhaustion
import FiniteBregmanSupport

open Filter Matrix MeasureTheory Set
open scoped ENNReal Topology

noncomputable section

namespace PLaplaceGenus

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

local instance : MeasurableSpace Plane := borel Plane
local instance : BorelSpace Plane := ⟨rfl⟩

private def flatConductivityEnergy (p : ℝ) (z : Plane × Plane) : ℝ :=
  WithLp.ofLp z.2 ⬝ᵥ conductivity p 1 (WithLp.ofLp z.1) *ᵥ WithLp.ofLp z.2

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem continuousOn_flatConductivityEnergy (p : ℝ) :
    ContinuousOn (flatConductivityEnergy p) {z | z.1 ≠ 0} := by
  let e : Plane ≃L[ℝ] Covector := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let S : Set (Plane × Plane) := {z | z.1 ≠ 0}
  have ha : Continuous (fun z : Plane × Plane => e z.1) := e.continuous.comp continuous_fst
  have hb : Continuous (fun z : Plane × Plane => e z.2) := e.continuous.comp continuous_snd
  have hc : ContinuousOn (fun z : Plane × Plane => conductivity p 1 (e z.1)) S :=
    continuousOn_conductivity_comp p continuous_const.continuousOn ha.continuousOn
      (fun _ _ => Matrix.PosDef.one) (fun z hz h => hz (e.injective (by simpa using h)))
  have hmul : Continuous (fun z : Mat₂ × Covector => z.1 *ᵥ z.2) :=
    continuous_fst.matrix_mulVec continuous_snd
  have harg : ContinuousOn (fun z : Plane × Plane => (conductivity p 1 (e z.1), e z.2)) S :=
    hc.prodMk hb.continuousOn
  have hd : ContinuousOn (fun z : Plane × Plane => conductivity p 1 (e z.1) *ᵥ e z.2) S := by
    change ContinuousOn ((fun y : Mat₂ × Covector => y.1 *ᵥ y.2) ∘
      (fun z : Plane × Plane => (conductivity p 1 (e z.1), e z.2))) S
    exact hmul.comp_continuousOn harg
  have hdot : Continuous (fun z : Covector × Covector => z.1 ⬝ᵥ z.2) :=
    continuous_fst.dotProduct continuous_snd
  have harg' : ContinuousOn (fun z : Plane × Plane => (e z.2, conductivity p 1 (e z.1) *ᵥ e z.2)) S :=
    hb.continuousOn.prodMk hd
  change ContinuousOn ((fun y : Covector × Covector => y.1 ⬝ᵥ y.2) ∘
    (fun z : Plane × Plane => (e z.2, conductivity p 1 (e z.1) *ᵥ e z.2))) S
  exact hdot.comp_continuousOn harg'

private theorem measurable_flatConductivityEnergy (p : ℝ) (hp : p < 2) :
    Measurable (flatConductivityEnergy p) := by
  classical
  let S : Set (Plane × Plane) := {z | z.1 ≠ 0}
  have hS : MeasurableSet S :=
    (isClosed_eq (continuous_fst (X := Plane) (Y := Plane)) continuous_const).isOpen_compl.measurableSet
  have heq : flatConductivityEnergy p = S.piecewise (flatConductivityEnergy p) (fun _ => 0) := by
    funext z
    by_cases hz : z.1 = 0
    · have h : z ∉ S := fun h => h hz
      rw [piecewise_eq_of_notMem S _ _ h]
      simp [flatConductivityEnergy, hz, conductivity, lengthSq,
        Real.zero_rpow (by linarith : p - 2 ≠ 0)]
    · rw [piecewise_eq_of_mem S _ _ hz]
  rw [heq]
  exact ContinuousOn.measurable_piecewise
    (continuousOn_flatConductivityEnergy p) continuous_zero.continuousOn hS

private theorem flatConductivityEnergy_nonneg {p : ℝ} (h₁ : 1 < p) (h₂ : p < 2)
    (z : Plane × Plane) : 0 ≤ flatConductivityEnergy p z := by
  by_cases hz : z.1 = 0
  · simp [flatConductivityEnergy, hz, conductivity, lengthSq,
      Real.zero_rpow (by linarith : p - 2 ≠ 0)]
  · have hn : WithLp.ofLp z.1 ≠ 0 := fun h => hz (WithLp.ofLp_injective 2 h)
    exact (conductivity_posDef h₁ Matrix.PosDef.one hn).posSemidef.dotProduct_mulVec_nonneg _

private def annularMask (δ R : ℝ) : Set (Plane × Plane) :=
  ({a | δ ≤ ‖a‖} ∩ Metric.closedBall 0 R) ×ˢ Metric.closedBall 0 R

private theorem annularMask_iff {δ R : ℝ} {z : Plane × Plane} :
    z ∈ annularMask δ R ↔ δ ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ R ∧ ‖z.2‖ ≤ R := by
  simp only [annularMask, mem_prod, mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall,
    dist_zero_right, and_assoc]

private theorem annularMask_compact (δ R : ℝ) : IsCompact (annularMask δ R) :=
  ((isCompact_closedBall (0 : Plane) R).inter_left (isClosed_le continuous_const continuous_norm)).prod
    (isCompact_closedBall (0 : Plane) R)

private theorem integrableOn_flatConductivityEnergy
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (g : X → Plane × Plane) (hg : Measurable g)
    {p : ℝ} (hp : p < 2) {δ R : ℝ} (hδ : 0 < δ) :
    IntegrableOn (flatConductivityEnergy p ∘ g) (g ⁻¹' annularMask δ R) μ := by
  have hs : annularMask δ R ⊆ {z : Plane × Plane | z.1 ≠ 0} := by
    intro z hz h
    have hh := (annularMask_iff.mp hz).1
    rw [h, norm_zero] at hh
    exact (not_le_of_gt hδ) hh
  obtain ⟨C, hC⟩ := (annularMask_compact δ R).bddAbove_image
    ((continuousOn_flatConductivityEnergy p).mono hs).norm
  refine (integrable_const C).mono' ((measurable_flatConductivityEnergy p hp).comp hg).aestronglyMeasurable ?_
  have hm := hg (annularMask_compact δ R).isClosed.measurableSet
  filter_upwards [ae_restrict_mem hm] with x hx
  exact hC ⟨g x, hx, rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- On a finite measure space, an upper bound for the moving remainders gives
integrability of the weak limit's conductivity energy and the full lower bound. -/
theorem subquadratic_weak_lower_bound
    {X I : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {l : Filter I} [NeBot l]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2)
    (a b₀ : Lp Plane p μ) (b : I → Lp Plane p μ) (t : I → ℝ)
    (ht : Tendsto t l (𝓝[≠] 0))
    (hb : Tendsto (toWeakSpace ℝ (Lp Plane p μ) ∘ b) l (𝓝 (toWeakSpace ℝ (Lp Plane p μ) b₀)))
    {C M : ℝ} (hC : ∀ᶠ i in l, ‖b i‖ ≤ C)
    (hM : ∀ᶠ i in l, (∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x))
      (WithLp.ofLp (b i x)) (t i) ∂μ) ≤ M) :
    let Q : X → ℝ := fun x => WithLp.ofLp (b₀ x) ⬝ᵥ conductivity p.toReal 1
      (WithLp.ofLp (a x)) *ᵥ WithLp.ofLp (b₀ x)
    Integrable Q μ ∧ (∫ x, Q x ∂μ) ≤ M ∧
      ∀ d < ∫ x, Q x ∂μ, ∀ᶠ i in l,
        d < ∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x)) (WithLp.ofLp (b i x)) (t i) ∂μ := by
  intro Q
  have hpTop : p ≠ ⊤ := ne_top_of_lt (hp₂.trans (ENNReal.ofNat_lt_top (n := 2)))
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  have hp₂R : p.toReal < 2 := by
    simpa only [ENNReal.toReal_ofNat] using ENNReal.toReal_strict_mono (by simp : (2 : ℝ≥0∞) ≠ ⊤) hp₂
  let g : X → Plane × Plane := fun x => (a x, b₀ x)
  have hg : Measurable g :=
    (Lp.stronglyMeasurable a).measurable.prodMk (Lp.stronglyMeasurable b₀).measurable
  let r (n : ℕ) : ℝ := n + 1
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let S (n : ℕ) := g ⁻¹' annularMask (r n)⁻¹ (r n)
  have hS (n : ℕ) : MeasurableSet (S n) := hg (annularMask_compact _ _).isClosed.measurableSet
  have hmono : Monotone S := by
    intro m n hmn x hx
    have hrmn : r m ≤ r n := add_le_add_left (Nat.cast_le.mpr hmn) 1
    have h := annularMask_iff.mp hx
    exact annularMask_iff.mpr ⟨(inv_anti₀ (hr m) hrmn).trans h.1,
      h.2.1.trans hrmn, h.2.2.trans hrmn⟩
  have hcover (x : X) (hx : Q x ≠ 0) : ∃ n, x ∈ S n := by
    have ha : a x ≠ 0 := by
      intro h
      apply hx
      simp [Q, h, conductivity, lengthSq, Real.zero_rpow (by linarith : p.toReal - 2 ≠ 0)]
    have han : 0 < ‖a x‖ := norm_pos_iff.mpr ha
    obtain ⟨n, hn⟩ := exists_nat_gt (max (‖a x‖⁻¹) (max ‖a x‖ ‖b₀ x‖))
    have hn' : max (‖a x‖⁻¹) (max ‖a x‖ ‖b₀ x‖) ≤ r n := by dsimp [r]; linarith
    have hinv : (r n)⁻¹ ≤ ‖a x‖ := by
      have hipos : 0 < (‖a x‖)⁻¹ := inv_pos.mpr han
      simpa only [inv_inv] using inv_anti₀ hipos ((le_max_left _ _).trans hn')
    exact ⟨n, annularMask_iff.mpr
      ⟨hinv, (le_max_left _ _).trans ((le_max_right _ _).trans hn'),
        (le_max_right _ _).trans ((le_max_right _ _).trans hn')⟩⟩
  have hInt (n : ℕ) : IntegrableOn Q (S n) μ :=
    integrableOn_flatConductivityEnergy g hg hp₂R (inv_pos.mpr (hr n))
  have hlocal (n : ℕ) {d : ℝ} (hd : d < ∫ x in S n, Q x ∂μ) :
      ∀ᶠ i in l, d < ∫ x, scaledBregman p.toReal 1 (WithLp.ofLp (a x))
        (WithLp.ofLp (b i x)) (t i) ∂μ := by
    have heq : S n = {x | (r n)⁻¹ ≤ ‖a x‖ ∧ ‖a x‖ ≤ r n ∧ ‖b₀ x‖ ≤ r n} := by
      ext x
      exact annularMask_iff
    rw [heq] at hd
    exact eventually_lt_of_subquadratic_cutoff_support hp hp₂ a b₀ b t ht hb hC
      (inv_pos.mpr (hr n)) hd
  have hbound (n : ℕ) : (∫ x in S n, Q x ∂μ) ≤ M := by
    by_contra! h
    obtain ⟨i, hi₁, hi₂⟩ := (hM.and (hlocal n h)).exists
    exact (not_lt_of_ge hi₁) hi₂
  have hQm : AEStronglyMeasurable Q μ :=
    ((measurable_flatConductivityEnergy p.toReal hp₂R).comp hg).aestronglyMeasurable
  have hQ₀ : ∀ᵐ x ∂μ, 0 ≤ Q x :=
    Eventually.of_forall fun x => flatConductivityEnergy_nonneg hpR hp₂R (g x)
  have hIa := integrable_of_bounded_integral_mask_exhaustion hQm hQ₀ hS hmono
    (Eventually.of_forall hcover) hInt hbound
  refine ⟨hIa.1, hIa.2, fun d hd => ?_⟩
  have heq : (∫ x in ⋃ n, S n, Q x ∂μ) = ∫ x, Q x ∂μ := by
    rw [← integral_indicator (MeasurableSet.iUnion hS)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : Q x = 0
    · simp [hx]
    · obtain ⟨n, hn⟩ := hcover x hx
      exact indicator_of_mem (mem_iUnion.mpr ⟨n, hn⟩) _
  have hlim := tendsto_setIntegral_of_monotone hS hmono hIa.1.integrableOn
  rw [heq] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds hd)).exists
  exact hlocal n hn

end PLaplaceGenus

#print axioms PLaplaceGenus.subquadratic_weak_lower_bound

namespace PLaplaceGenus

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A bounded weakly convergent family of flat chart gradients has the finite
sum conductivity lower bound and integrable chart energies. -/
theorem finite_subquadratic_weak_lower_bound
    {ι X I : Type*} [Fintype ι] [MeasurableSpace X] (μ : ι → Measure X)
    [∀ j, IsFiniteMeasure (μ j)] {l : Filter I} [NeBot l]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp₂ : p < 2)
    (a b₀ : ∀ j, Lp Plane p (μ j)) (b : I → ∀ j, Lp Plane p (μ j)) (t : I → ℝ)
    (ht : Tendsto t l (𝓝[≠] 0))
    (hb : ∀ j, Tendsto (toWeakSpace ℝ (Lp Plane p (μ j)) ∘ fun i => b i j) l
      (𝓝 (toWeakSpace ℝ (Lp Plane p (μ j)) (b₀ j))))
    {C M : ℝ} (hC : ∀ᶠ i in l, ∀ j, ‖b i j‖ ≤ C)
    (hM : ∀ᶠ i in l, finiteScaledBregman μ a (b i) (t i) ≤ M) :
    let Q (j : ι) (x : X) : ℝ := WithLp.ofLp (b₀ j x) ⬝ᵥ conductivity p.toReal 1
      (WithLp.ofLp (a j x)) *ᵥ WithLp.ofLp (b₀ j x)
    (∀ j, Integrable (Q j) (μ j)) ∧ (∑ j, ∫ x, Q j x ∂μ j) ≤ M ∧
      ∀ d < ∑ j, ∫ x, Q j x ∂μ j, ∀ᶠ i in l, d < finiteScaledBregman μ a (b i) (t i) := by
  classical
  intro Q
  have hpTop : p ≠ ⊤ := ne_top_of_lt (hp₂.trans (ENNReal.ofNat_lt_top (n := 2)))
  have hpR : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hpTop hp
  let F (i : I) (j : ι) : ℝ := ∫ x, scaledBregman p.toReal 1
    (WithLp.ofLp (a j x)) (WithLp.ofLp (b i j x)) (t i) ∂μ j
  have hti : ∀ᶠ i in l, t i ≠ 0 := ht.eventually self_mem_nhdsWithin
  have hle (j : ι) : ∀ᶠ i in l, F i j ≤ M := by
    filter_upwards [hti, hM] with i hi hMi
    refine (Finset.single_le_sum (f := F i) (fun k _ => ?_) (Finset.mem_univ j)).trans hMi
    apply integral_nonneg
    intro x
    have H := scaledBregman_support hpR hi Matrix.PosDef.one
      (WithLp.ofLp (a k x)) (WithLp.ofLp (b i k x)) 0
    simpa [scaledBregman, fluxPair] using H
  have hchart (j : ι) := subquadratic_weak_lower_bound hp hp₂ (a j) (b₀ j)
    (fun i => b i j) t ht (hb j) (hC.mono fun _ hi => hi j) (hle j)
  have hfull : ∀ d < ∑ j, ∫ x, Q j x ∂μ j,
      ∀ᶠ i in l, d < finiteScaledBregman μ a (b i) (t i) := by
    intro d hd
    let q (j : ι) := ∫ x, Q j x ∂μ j
    let N : ℝ := Fintype.card ι
    let ε : ℝ := ((∑ j, q j) - d) / (N + 1)
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hε : 0 < ε := div_pos (sub_pos.mpr hd) (by positivity)
    have h₁ (j : ι) : ∀ᶠ i in l, q j - ε < F i j :=
      (hchart j).2.2 (q j - ε) (sub_lt_self _ hε)
    have hall : ∀ᶠ i in l, ∀ j, q j - ε < F i j := eventually_all.mpr h₁
    filter_upwards [hall] with i hi
    have heq : ∑ j, (q j - ε) = (∑ j, q j) - N * ε := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hmul : (N + 1) * ε = (∑ j, q j) - d := by
      dsimp [ε]
      field_simp
    have hlt : d < (∑ j, q j) - N * ε := by linarith
    exact hlt.trans_le (heq ▸ Finset.sum_le_sum (fun j _ => (hi j).le))
  have hsum : (∑ j, ∫ x, Q j x ∂μ j) ≤ M := by
    by_contra! h
    obtain ⟨i, hi₁, hi₂⟩ := (hM.and (hfull M h)).exists
    exact (not_lt_of_ge hi₁) hi₂
  exact ⟨fun j => (hchart j).1, hsum, hfull⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.finite_subquadratic_weak_lower_bound
