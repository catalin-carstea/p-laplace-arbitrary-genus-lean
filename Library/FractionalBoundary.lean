import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace PLaplaceGenus

/-- The positive-increment form of the powered boundary difference seminorm. -/
noncomputable def boundaryDifferenceIntegral (p : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, (ENNReal.ofReal (|f (y+t)-f y| / t)) ^ p

/-- The fractional difference integral is lower semicontinuous under
almost-everywhere convergence of measurable representatives. -/
theorem boundaryDifferenceIntegral_le_liminf (f : ℝ → ℝ) (fs : ℕ → ℝ → ℝ) (p : ℝ)
    (hf : Measurable f) (hfs : ∀ n, Measurable (fs n))
    (hc : ∀ᵐ y : ℝ, Tendsto (fun n => fs n y) atTop (𝓝 (f y))) :
    boundaryDifferenceIntegral p f ≤ liminf (fun n => boundaryDifferenceIntegral p (fs n)) atTop := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F : (ℝ → ℝ) → ℝ × ℝ → ℝ≥0∞ := fun g z => (ENNReal.ofReal (|g (z.2+z.1)-g z.2| / z.1)) ^ p
  have hm (g : ℝ → ℝ) (hg : Measurable g) : Measurable (F g) := by
    apply ENNReal.continuous_rpow_const.measurable.comp
    have hdiff : Measurable (fun z : ℝ × ℝ => g (z.2 + z.1) - g z.2) :=
      (hg.comp (measurable_snd.add measurable_fst)).sub (hg.comp measurable_snd)
    have habs : Measurable (fun t : ℝ => |t|) := continuous_abs.measurable
    exact ((habs.comp hdiff).div measurable_fst).ennreal_ofReal
  have hconv : ∀ᵐ z ∂μ.prod volume, Tendsto (fun n => F (fs n) z) atTop (𝓝 (F f z)) := by
    have hbase : ∀ᵐ z ∂μ.prod volume, Tendsto (fun n => fs n (z.2+z.1)) atTop (𝓝 (f (z.2+z.1))) := by
      apply (Measure.ae_prod_iff_ae_ae ?_).2
      · exact Filter.Eventually.of_forall fun t => (measurePreserving_add_right volume t).quasiMeasurePreserving.tendsto_ae hc
      · exact measurableSet_tendsto_fun (fun n => (hfs n).comp (measurable_snd.add measurable_fst)) (hf.comp (measurable_snd.add measurable_fst))
    have hbase2 : ∀ᵐ z ∂μ.prod volume, Tendsto (fun n => fs n z.2) atTop (𝓝 (f z.2)) := by
      apply (Measure.ae_prod_iff_ae_ae ?_).2
      · exact Filter.Eventually.of_forall fun _ => hc
      · exact measurableSet_tendsto_fun (fun n => (hfs n).comp measurable_snd) (hf.comp measurable_snd)
    filter_upwards [hbase, hbase2] with z h1 h2
    exact (ENNReal.continuous_rpow_const.tendsto _).comp ((ENNReal.continuous_ofReal.tendsto _).comp (((h1.sub h2).abs).div_const z.1))
  calc
    boundaryDifferenceIntegral p f = ∫⁻ z, F f z ∂μ.prod volume := (lintegral_prod _ (hm f hf).aemeasurable).symm
    _ = ∫⁻ z, liminf (fun n => F (fs n) z) atTop ∂μ.prod volume := lintegral_congr_ae (hconv.mono fun z hz => hz.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ z, F (fs n) z ∂μ.prod volume) atTop := lintegral_liminf_le (fun n => hm (fs n) (hfs n))
    _ = liminf (fun n => boundaryDifferenceIntegral p (fs n)) atTop := by
      congr 1
      funext n
      exact lintegral_prod _ (hm _ (hfs n)).aemeasurable

set_option maxHeartbeats 450000 in
theorem boundaryDifferenceIntegral_congr_ae (p : ℝ) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume] g) :
    boundaryDifferenceIntegral p f = boundaryDifferenceIntegral p g := by
  unfold boundaryDifferenceIntegral
  apply lintegral_congr
  intro t
  apply lintegral_congr_ae
  have hmp : MeasurePreserving (fun y : ℝ => y + t) (volume : Measure ℝ) volume :=
    measurePreserving_add_right volume t
  have ht : ∀ᵐ y ∂(volume : Measure ℝ), f (y + t) = g (y + t) :=
    hmp.quasiMeasurePreserving.ae (p := fun y => f y = g y) h
  filter_upwards [h, ht] with y hy hyt
  rw [hy, hyt]

set_option maxHeartbeats 1200000 in
/-- The full Gagliardo integral of a measurable boundary function is
twice the positive-increment integral. -/
theorem full_boundaryDifferenceIntegral_eq (p : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫⁻ y : ℝ, ∫⁻ z : ℝ, ENNReal.ofReal (|f z - f y| / |z - y|) ^ p) =
      2 * boundaryDifferenceIntegral p f := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun t y => ENNReal.ofReal (|f (y + t) - f y| / |t|) ^ p
  have habs : Measurable (fun t : ℝ => |t|) := continuous_abs.measurable
  have hF : Measurable (Function.uncurry F) := by
    have hdiff : Measurable (fun z : ℝ × ℝ => f (z.2 + z.1) - f z.2) :=
      (hf.comp (measurable_snd.add measurable_fst)).sub (hf.comp measurable_snd)
    exact ENNReal.continuous_rpow_const.measurable.comp
      (((habs.comp hdiff).div (habs.comp measurable_fst)).ennreal_ofReal)
  have hswap : Measurable (Function.uncurry (fun y t => F t y)) := by
    change Measurable ((Function.uncurry F) ∘ (Prod.swap : ℝ × ℝ → ℝ × ℝ))
    exact hF.comp measurable_swap
  let G := fun t => ∫⁻ y : ℝ, F t y
  have hG : Measurable G := hF.lintegral_prod_right
  have htrans (y : ℝ) : (∫⁻ z : ℝ, ENNReal.ofReal (|f z - f y| / |z - y|) ^ p) =
      ∫⁻ t : ℝ, F t y := by
    let J := fun z : ℝ => ENNReal.ofReal (|f z - f y| / |z - y|) ^ p
    have hJ : Measurable J := ENNReal.continuous_rpow_const.measurable.comp
      (((habs.comp (hf.sub measurable_const)).div (habs.comp (measurable_id.sub measurable_const))).ennreal_ofReal)
    calc
      _ = ∫⁻ t : ℝ, J (t + y) := ((measurePreserving_add_right volume y).lintegral_comp hJ).symm
      _ = _ := lintegral_congr fun t => by
        have hsub : y + t - y = t := by ring
        simp only [J, F, add_comm t y, hsub]
  have heven (t : ℝ) : G (-t) = G t := by
    calc
      _ = ∫⁻ y : ℝ, F (-t) (y + t) :=
        ((measurePreserving_add_right volume t).lintegral_comp
          (hF.comp (measurable_const.prodMk measurable_id))).symm
      _ = _ := lintegral_congr fun y => by simp only [F, add_neg_cancel_right, abs_neg, abs_sub_comm]
  have hneg : (∫⁻ t in Iio (0 : ℝ), G t) = ∫⁻ t in Ioi (0 : ℝ), G t := by
    have hpre : (fun t : ℝ => -t) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by ext x; simp
    have hmp : MeasurePreserving (fun t : ℝ => -t) (volume : Measure ℝ) volume := by
      refine ⟨measurable_id.neg, ?_⟩
      simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, ENNReal.ofReal_one, one_smul]
        using Real.map_volume_mul_left (by norm_num : (-1 : ℝ) ≠ 0)
    calc
      _ = ∫⁻ t in (fun x : ℝ => -x) ⁻¹' Iio 0, G (-t) :=
        (hmp.setLIntegral_comp_preimage measurableSet_Iio hG).symm
      _ = _ := by simp only [hpre, heven]
  have hsplit_ae : ((Iio (0 : ℝ) ∪ Ioi 0) : Set ℝ) =ᵐ[(volume : Measure ℝ)] univ := by
    refine (measure_eq_zero_iff_ae_notMem.1 (measure_singleton (0 : ℝ) (μ := volume))).mono ?_
    intro t ht
    have ht' : t ≠ 0 := ht
    have hmem : t ∈ Iio (0 : ℝ) ∪ Ioi 0 := lt_or_gt_of_ne ht'
    have hiff : (t ∈ Iio (0 : ℝ) ∪ Ioi 0) ↔ t ∈ (univ : Set ℝ) :=
      ⟨fun _ => Set.mem_univ t, fun _ => hmem⟩
    solve_by_elim only [propext hiff, hiff]
  calc
    _ = ∫⁻ y : ℝ, ∫⁻ t : ℝ, F t y := lintegral_congr htrans
    _ = ∫⁻ t : ℝ, G t := lintegral_lintegral_swap hswap.aemeasurable
    _ = ∫⁻ t in Iio (0 : ℝ) ∪ Ioi 0, G t := by
      rw [Measure.restrict_congr_set hsplit_ae, Measure.restrict_univ]
    _ = (∫⁻ t in Ioi (0 : ℝ), G t) + ∫⁻ t in Ioi (0 : ℝ), G t := by
      have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
        disjoint_left.2 fun t hx hy => lt_asymm (show t < 0 from hx) (show 0 < t from hy)
      rw [lintegral_union measurableSet_Ioi hdisj, hneg]
    _ = _ := by
      rw [two_mul]
      have hpos : (∫⁻ t in Ioi (0 : ℝ), G t) = boundaryDifferenceIntegral p f := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
        exact lintegral_congr fun y => by simp only [F, abs_of_pos (show 0 < t from ht)]
      rw [hpos]

end PLaplaceGenus
