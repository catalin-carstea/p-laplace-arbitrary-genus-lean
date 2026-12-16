module

public import SmoothBeltramiHomeomorph
public import BeltramiNormalizedModulus
import MeasurableBeltramiNormalizedMap
import BeltramiLpStability
import CauchyContinuousRepUniform
import PlanarHomeomorphLimit
import BeurlingNearTwo
import TauCeti.MeasureTheory.Function.Lp.Norm

public section

open Filter Set Function MeasureTheory TopologicalSpace TauCeti Metric Complex
open scoped NNReal ENNReal Topology ContDiff ComplexConjugate

noncomputable section

namespace PLaplaceGenus

local notation "CMeasure" => (volume : Measure ℂ)
local notation "Whole" => (⊤ : Opens ℂ)

set_option maxHeartbeats 10000000 in
/-- A strictly elliptic, compactly supported, essentially bounded
measurable coefficient has a normalized planar homeomorphism solving the
actual weak Beltrami equation. The approximating (C^1) diffeomorphisms
and their inverses converge locally uniformly. The holomorphic parts
converge strongly after subtracting the identity contribution. -/
theorem exists_measurable_normalized_Beltrami_homeomorph
    (m : Lp ℂ ∞ CMeasure) (K : ℝ≥0) (hK : K < 1) (hm : ‖m‖ ≤ K)
    (r : ℝ≥0) (hms : ∀ᵐ z ∂CMeasure, z ∉ closedBall (0 : ℂ) r → m z = 0) :
    ∃ p : ℝ≥0∞, 2 < p ∧ p ≠ (∞ : ℝ≥0∞) ∧
    ∃ (E : ℂ ≃ₜ ℂ) (e : ℕ → ℂ ≃ₜ ℂ) (μ A : ℕ → ℂ → ℂ) (a b : ℂ → ℂ),
      Tendsto (fun z => E z - z) (Bornology.cobounded ℂ) (𝓝 0) ∧
      HasWeakFDerivOn CMeasure Whole E (fun z => wirtingerPartsCLM (a z) (b z)) ∧
      MemLp (fun z => a z - 1) p CMeasure ∧ MemLp b p CMeasure ∧
      (∀ᵐ z ∂CMeasure, b z = m z * a z) ∧
      (∀ n, ContDiff ℝ 1 (e n) ∧ ContDiff ℝ 1 (e n).symm ∧ Continuous (A n) ∧ Measurable (μ n) ∧
        ∀ z, A n z ≠ 0 ∧ ‖μ n z‖ ≤ (K : ℝ) ∧
          HasFDerivAt (e n) (wirtingerPartsCLM (A n z) (μ n z * A n z)) z) ∧
      (∀ᵐ z ∂CMeasure, Tendsto (fun n => μ n z) atTop (𝓝 (m z))) ∧
      (∀ R : ℝ, TendstoUniformlyOn (fun n => (e n : ℂ → ℂ)) E atTop (closedBall 0 R) ∧
        TendstoUniformlyOn (fun n => ((e n).symm : ℂ → ℂ)) E.symm atTop (closedBall 0 R)) ∧
      (∀ n, MemLp (fun z => A n z - 1) p CMeasure) ∧
      Tendsto (fun n => eLpNorm (fun z => A n z - a z) p CMeasure) atTop (𝓝 0) := by
  obtain ⟨p, hp, hpt, hnorm⟩ := exists_beurlingLp_norm_lt_for_ellipticity K hK
  have hp1 : 1 < p := (show (1 : ℝ≥0∞) < 2 by norm_num).trans hp
  let _ : Fact (1 ≤ p) := ⟨hp1.le⟩
  let Be := beurlingLp (F := ℂ) p hp1 hpt
  let R : ℝ≥0 := r + 1
  have hRR : (R : ℝ) = (r : ℝ) + 1 := by simp [R]
  have hmsR : ∀ᵐ z ∂CMeasure, z ∉ closedBall (0 : ℂ) R → m z = 0 :=
    hms.mono fun _ hz h => hz (fun H => h (closedBall_subset_closedBall (by rw [hRR]; linarith) H))
  obtain ⟨χ, a, b, hχ, hχInf, hχD, ha, hb, hbs, hab⟩ :=
    exists_normalized_weakBeltrami_map_at_exponent hp hpt m
      ((mul_le_mul_of_nonneg_right hm (norm_nonneg _)).trans_lt hnorm) hmsR
  obtain ⟨μ, hμC, hμK, hμs, hμt⟩ := exists_contDiff_Beltrami_coeff_approx m hm hms
  have hμsR (n : ℕ) : support (μ n) ⊆ closedBall (0 : ℂ) R := by
    rw [hRR]
    exact hμs n
  choose e A P ν heC heInvC hA hP hν hA0 hP0 heInf heInvInf heD heInvD hνNorm hνs using
    fun n => exists_smooth_normalized_Beltrami_homeomorph ((hμC n).of_le (by norm_num))
      hK (hμK n) (hμsR n)
  let B := fun n z => μ n z * A n z
  have hBc (n : ℕ) : Continuous (B n) := (hμC n).continuous.mul (hA n)
  have hBs (n : ℕ) : support (B n) ⊆ closedBall (0 : ℂ) R := by
    intro z hz
    exact hμsR n (fun h => hz (by simp [B, h]))
  have hBp (n : ℕ) : MemLp (B n) p CMeasure :=
    (hBc n).memLp_of_hasCompactSupport ((isCompact_closedBall (0 : ℂ) R).of_isClosed_subset
      isClosed_closure (closure_minimal (hBs n) isClosed_closedBall))
  have hWeak (n : ℕ) : HasWeakFDerivOn CMeasure Whole (e n) (fun z => wirtingerPartsCLM (A n z) (B n z)) :=
    hasWeakFDerivOn_of_classical_Wirtinger_parts (heC n) (heD n)
  let d := (closedBall (0 : ℂ) R).indicator (fun z => m z)
  have hdae : (fun z => m z) =ᵐ[CMeasure] d := by
    filter_upwards [hmsR] with z hz
    by_cases hin : z ∈ closedBall (0 : ℂ) R
    · exact (indicator_of_mem hin _).symm
    · exact (hz hin).trans (indicator_of_notMem hin _).symm
  have hdK : ∀ᵐ z ∂CMeasure, ‖d z‖ ≤ (K : ℝ) := by
    filter_upwards [hdae, Lp.ae_norm_le_norm_top m] with z hz hzn
    rw [← hz]
    exact hzn.trans hm
  have hds : ∀ᵐ z ∂CMeasure, z ∉ closedBall (0 : ℂ) R → d z = 0 :=
    Eventually.of_forall fun _ h => indicator_of_notMem h _
  have hμz (n : ℕ) : ∀ᵐ z ∂CMeasure, z ∉ closedBall (0 : ℂ) R → μ n z = 0 :=
    Eventually.of_forall fun z hz => Function.notMem_support.1 (fun h => hz (hμsR n h))
  obtain ⟨_, _, hLp⟩ := exists_disk_Lp_bound (0 : ℂ) (R : ℝ) K p
  choose hμp _ using fun n => hLp (hμC n).continuous.aestronglyMeasurable
    (Eventually.of_forall (hμK n)) (hμz n)
  obtain ⟨hdp, _⟩ := hLp ((Lp.aestronglyMeasurable m).congr hdae) hdK hds
  have hμTop (n : ℕ) : MemLp (μ n) (∞ : ℝ≥0∞) CMeasure :=
    memLp_top_of_bound (hμC n).continuous.aestronglyMeasurable K (Eventually.of_forall (hμK n))
  let mN := fun n => (hμTop n).toLp (μ n)
  have hmN (n : ℕ) : ‖mN n‖ ≤ (K : ℝ) := norm_continuous_Linfty_class_le K (hμTop n) (hμK n)
  have hμconv : ∀ᵐ z ∂CMeasure, Tendsto (fun n => μ n z) atTop (𝓝 (d z)) := by
    filter_upwards [hμt, hdae] with z ht hz
    rwa [hz] at ht
  have hmconv : ∀ᵐ z ∂CMeasure, Tendsto (fun n => mN n z) atTop (𝓝 (m z)) := by
    filter_upwards [hμt, ae_all_iff.2 fun n => (hμTop n).coeFn_toLp] with z hz hzn
    exact hz.congr (fun _ => (hzn _).symm)
  have hdConv := tendsto_toLp_of_ae_disk_bounded hpt hμp hdp
    (fun n => Eventually.of_forall (hμK n)) hdK hμz hds hμconv
  let g := fun n => (hBp n).toLp (B n)
  let g₀ := hb.toLp b
  have hgEq (n : ℕ) : g n - mN n • Be (g n) = (hμp n).toLp (μ n) := by
    refine normalized_weakBeltrami_source_equation (e n).continuous (heInf n) (hWeak n)
      hp hpt (hBp n) (hBs n) (mN n) (hμp n) (hμTop n).coeFn_toLp ?_
    filter_upwards [(hμTop n).coeFn_toLp] with z hz
    rw [show mN n z = μ n z from hz]
  have hgEq₀ : g₀ - m • Be g₀ = hdp.toLp d :=
    normalized_weakBeltrami_source_equation hχ hχInf hχD hp hpt hb hbs m hdp hdae hab
  have hgConv : Tendsto g atTop (𝓝 g₀) := tendsto_Beurling_source_of_ae_coeff hp1 hpt hnorm hmN hm hmconv
    hdConv hgEq hgEq₀
  have hRep (n : ℕ) := normalized_weakWirtinger_eq_cauchy_and_beurling
    (e n).continuous (heInf n) (hWeak n) hp hpt (hBp n) (hBs n)
  have hRep₀ := normalized_weakWirtinger_eq_cauchy_and_beurling hχ hχInf hχD hp hpt hb hbs
  let S := fun n z => e n z - z
  let S₀ := fun z => χ z - z
  have hS (R' : ℝ) : TendstoUniformlyOn S S₀ atTop (closedBall 0 R') :=
    tendstoUniformlyOn_Cauchy_representatives_of_tendsto_Lp hp hBp hb hBs hbs
      (fun n => (e n).continuous.sub continuous_id) (hχ.sub continuous_id)
      (fun n => (hRep n).1.symm) hRep₀.1.symm hgConv R'
  have hE (R' : ℝ) :
      TendstoUniformlyOn (fun n => (e n : ℂ → ℂ)) χ atTop (closedBall 0 R') := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hS R') ε hε] with n hn z hz
    simpa only [dist_eq_norm, S, S₀, sub_sub_sub_cancel_right] using hn z hz
  obtain ⟨L, hL⟩ := (isCompact_closedBall (0 : ℂ) (R : ℝ)).exists_bound_of_continuousOn hχ.continuousOn
  have hνsupp : ∀ᶠ n in atTop, support (ν n) ⊆ closedBall (0 : ℂ) (L + 1) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hE (R : ℝ)) 1 (by norm_num)] with n hn
    refine (hνs n).trans (image_subset_iff.2 fun z hz => ?_)
    have hz' := hn z hz
    rw [dist_comm, dist_eq_norm] at hz'
    have htri := norm_sub_le (e n z - χ z) (-χ z)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
    change e n z ∈ closedBall (0 : ℂ) (L + 1)
    rw [mem_closedBall, dist_zero_right]
    linarith [hL z hz]
  obtain ⟨modulus, hω, hω0, hmod⟩ := exists_normalized_Beltrami_modulus_of_disk hp hpt K hnorm
    (0 : ℂ) (L + 1)
  have hInvMod : ∀ᶠ n in atTop, ∀ z w, dist ((e n).symm z) ((e n).symm w) ≤ modulus (dist z w) := by
    filter_upwards [hνsupp] with n hn
    exact hmod (hν n) (hP n) (heInvC n)
      (fun z => (hνNorm n z).trans_le (hμK n _)) hn (heInvInf n) (heInvD n)
  obtain ⟨E, hEeq, hEInv⟩ := exists_homeomorph_of_locally_uniform_limit_with_inverse_modulus
    (isProperMap_of_tendsto_sub_id hχ hχInf) hE hω hω0 hInvMod
  have hAt (n : ℕ) : MemLp (fun z => A n z - 1) p CMeasure :=
    (Lp.memLp (Be (g n))).ae_eq (hRep n).2.symm
  have hdiff := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' (fun n => Be (g n)) (Be g₀)).1
    (Be.continuous.continuousAt.tendsto.comp hgConv)
  have hgrad : Tendsto (fun n => eLpNorm (fun z => A n z - a z) p CMeasure) atTop (𝓝 0) := by
    refine hdiff.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hRep n).2, hRep₀.2] with z hz hz₀
    rw [Pi.sub_apply, ← show A n z - 1 = Be (g n) z from hz, ← show a z - 1 = Be g₀ z from hz₀,
      sub_sub_sub_cancel_right]
  refine ⟨p, hp, hpt, E, e, μ, A, a, b, ?_, ?_, ha, hb, hab, ?_, hμt, ?_, hAt, hgrad⟩
  · simpa only [hEeq] using hχInf
  · simpa only [hEeq] using hχD
  · intro n
    exact ⟨heC n, heInvC n, hA n, (hμC n).continuous.measurable, fun z => ⟨hA0 n z, hμK n z, heD n z⟩⟩
  · intro R'
    exact ⟨by simpa only [hEeq] using hE R', hEInv R'⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_measurable_normalized_Beltrami_homeomorph
