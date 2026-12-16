import FractionalBoundary
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Set
open scoped ENNReal NNReal

namespace PLaplaceGenus

/-- The powered Gagliardo seminorm on a line with a specified measure. -/
noncomputable def boundaryDoubleIntegral (μ : Measure ℝ) (p : ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ q : ℝ × ℝ, ENNReal.ofReal (|f q.2 - f q.1| / |q.2 - q.1|) ^ p ∂μ.prod μ

private theorem measurable_boundaryDoubleKernel (p : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (fun q : ℝ × ℝ => ENNReal.ofReal (|f q.2 - f q.1| / |q.2 - q.1|) ^ p) := by
  have habs : Measurable (fun x : ℝ => |x|) := continuous_abs.measurable
  exact ENNReal.continuous_rpow_const.measurable.comp
    (((habs.comp ((hf.comp measurable_snd).sub (hf.comp measurable_fst))).div
      (habs.comp (measurable_snd.sub measurable_fst))).ennreal_ofReal)

theorem boundaryDoubleIntegral_volume_eq (p : ℝ) {f : ℝ → ℝ} (hf : Measurable f) :
    boundaryDoubleIntegral volume p f = 2 * boundaryDifferenceIntegral p f := by
  unfold boundaryDoubleIntegral
  rw [lintegral_prod _ (measurable_boundaryDoubleKernel p hf).aemeasurable]
  exact full_boundaryDifferenceIntegral_eq p hf

/-- A Lipschitz boundary coordinate change with bounded measure distortion
pulls back the fractional difference seminorm continuously. -/
theorem boundaryDoubleIntegral_comp_le_of_ae {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {p : ℝ}
    (hp : 0 ≤ p) {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ᵐ q ∂μ.prod μ, |g q.2 - g q.1| ≤ L * |q.2 - q.1|)
    {B : ℝ≥0∞} (hmap : Measure.map g μ ≤ B • ν) :
    boundaryDoubleIntegral μ p (f ∘ g) ≤
      ENNReal.ofReal L ^ p * (B * B) * boundaryDoubleIntegral ν p f := by
  let F : ℝ × ℝ → ℝ≥0∞ :=
    fun q => ENNReal.ofReal (|f q.2 - f q.1| / |q.2 - q.1|) ^ p
  have hF : Measurable F := measurable_boundaryDoubleKernel p hf
  have hbound (q : ℝ × ℝ) (hqLip : |g q.2 - g q.1| ≤ L * |q.2 - q.1|) :
      ENNReal.ofReal (|f (g q.2) - f (g q.1)| / |q.2 - q.1|) ≤
        ENNReal.ofReal L * ENNReal.ofReal (|f (g q.2) - f (g q.1)| / |g q.2 - g q.1|) := by
    rw [← ENNReal.ofReal_mul hL]
    apply ENNReal.ofReal_le_ofReal
    by_cases hq : g q.2 = g q.1
    · simp [hq]
    · have hang : 0 < |g q.2 - g q.1| := abs_pos.2 (sub_ne_zero.2 hq)
      have han : 0 < |q.2 - q.1| := abs_pos.2 (sub_ne_zero.2 (fun h => hq (congrArg g h)))
      rw [← mul_div_assoc]
      exact (div_le_div_iff₀ han hang).2 (by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          mul_le_mul_of_nonneg_left hqLip (abs_nonneg (f (g q.2) - f (g q.1))))
  have hP : (Measure.map g μ).prod (Measure.map g μ) ≤ (B * B) • (ν.prod ν) := by
    calc
      _ ≤ (B • ν).prod (B • ν) := Measure.prod_mono hmap hmap
      _ = _ := by rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal L ^ p * F (Prod.map g g q) ∂μ.prod μ := by
      apply lintegral_mono_ae
      filter_upwards [hLip] with q hqLip
      dsimp only [F, Prod.map, Function.comp_apply]
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hp]
      exact ENNReal.rpow_le_rpow (hbound q hqLip) hp
    _ = ENNReal.ofReal L ^ p * (∫⁻ q, F q ∂(Measure.map g μ).prod (Measure.map g μ)) := by
      have hm : Measurable (fun q => F (Prod.map g g q)) := hF.comp (hg.prodMap hg)
      rw [lintegral_const_mul _ hm, Measure.map_prod_map _ _ hg hg, lintegral_map hF (hg.prodMap hg)]
    _ ≤ _ := by
      rw [mul_assoc]
      have h := lintegral_mono' hP (le_refl F)
      rw [lintegral_smul_measure, smul_eq_mul] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)

theorem boundaryDoubleIntegral_comp_le {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {p : ℝ}
    (hp : 0 ≤ p) {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, |g y - g x| ≤ L * |y - x|)
    {B : ℝ≥0∞} (hmap : Measure.map g μ ≤ B • ν) :
    boundaryDoubleIntegral μ p (f ∘ g) ≤
      ENNReal.ofReal L ^ p * (B * B) * boundaryDoubleIntegral ν p f :=
  boundaryDoubleIntegral_comp_le_of_ae hp hg hf hL
    (Filter.Eventually.of_forall fun q => hLip q.1 q.2) hmap

/-- A Lipschitz left inverse bounds the measure distortion of the
coordinate map on its source. -/
theorem map_restrict_le_of_lipschitz_leftInverse {g h : ℝ → ℝ} {s t : Set ℝ}
    {K : NNReal} (hg : Measurable g) (hgt : MapsTo g s t)
    (hinv : LeftInvOn h g s) (hlip : LipschitzOnWith K h t) :
    Measure.map g (volume.restrict s) ≤ (K : ℝ≥0∞) • volume.restrict t := by
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply hg hA, Measure.restrict_apply (hg hA),
      smul_apply, Measure.restrict_apply hA]
  have hsub : g ⁻¹' A ∩ s ⊆ h '' (A ∩ t) := by
    intro x hx
    refine ⟨g x, ⟨hx.1, hgt hx.2⟩, hinv hx.2⟩
  calc
    volume (g ⁻¹' A ∩ s) ≤ volume (h '' (A ∩ t)) := measure_mono hsub
    _ ≤ (K : ℝ≥0∞) * volume (A ∩ t) := by
      have hh := (hlip.mono (show A ∩ t ⊆ t from inter_subset_right)).hausdorffMeasure_image_le
        (d := 1) (by norm_num)
      simpa only [hausdorffMeasure_real, ENNReal.rpow_one] using hh
    _ = (K : ℝ≥0∞) • volume (A ∩ t) := rfl

/-- The fractional pullback estimate on specified domains only requires
Lipschitz bounds there and continuity of the chart on its source. -/
theorem boundaryDoubleIntegral_restrict_comp_le {p : ℝ} (hp : 0 ≤ p)
    {f g h : ℝ → ℝ} {s t : Set ℝ} (hs : MeasurableSet s)
    (hf : Measurable f) (hg : ContinuousOn g s) (hgt : MapsTo g s t) (hinv : LeftInvOn h g s)
    {L K : ℝ≥0} (hLip : LipschitzOnWith L g s) (hinvLip : LipschitzOnWith K h t) :
    boundaryDoubleIntegral (volume.restrict s) p (f ∘ g) ≤
      (L : ℝ≥0∞) ^ p * ((K : ℝ≥0∞) * K) * boundaryDoubleIntegral (volume.restrict t) p f := by
  classical
  let g₀ := s.piecewise g (fun _ => 0)
  have heq : EqOn g₀ g s := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hm : Measurable g₀ := hg.measurable_piecewise continuousOn_const hs
  have hgt₀ : MapsTo g₀ s t := fun x hx => (heq hx).symm ▸ hgt hx
  have hinv₀ : LeftInvOn h g₀ s := fun x hx => by
    rw [heq hx]
    exact hinv hx
  have hae : ∀ᵐ q ∂(volume.restrict s).prod (volume.restrict s), q.1 ∈ s ∧ q.2 ∈ s := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hs.prod hs)
  have hLip₀ : ∀ᵐ q ∂(volume.restrict s).prod (volume.restrict s),
      |g₀ q.2 - g₀ q.1| ≤ (L : ℝ) * |q.2 - q.1| := by
    filter_upwards [hae] with q hq
    rw [heq hq.1, heq hq.2]
    simpa only [Real.dist_eq] using hLip.dist_le_mul q.2 hq.2 q.1 hq.1
  have hcongr : boundaryDoubleIntegral (volume.restrict s) p (f ∘ g) =
      boundaryDoubleIntegral (volume.restrict s) p (f ∘ g₀) := by
    unfold boundaryDoubleIntegral
    apply lintegral_congr_ae
    filter_upwards [hae] with q hq
    simp only [Function.comp_apply, heq hq.1, heq hq.2]
  rw [hcongr]
  have h := boundaryDoubleIntegral_comp_le_of_ae hp hm hf L.coe_nonneg hLip₀
    (map_restrict_le_of_lipschitz_leftInverse hm hgt₀ hinv₀ hinvLip)
  rwa [ENNReal.ofReal_coe_nnreal] at h

/-- Pullback of the ordinary Lp boundary values is continuous on the
same domains and has the expected almost-everywhere representative. -/
theorem exists_boundaryPullbackL_restrict {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {g h : ℝ → ℝ} {s t : Set ℝ} (hs : MeasurableSet s) (hg : ContinuousOn g s)
    (hgt : MapsTo g s t) (hinv : LeftInvOn h g s)
    {K : ℝ≥0} (hinvLip : LipschitzOnWith K h t) :
    ∃ P : Lp ℝ p (volume.restrict t) →L[ℝ] Lp ℝ p (volume.restrict s),
      ∀ f, (P f : ℝ → ℝ) =ᵐ[volume.restrict s] f ∘ g := by
  classical
  let g₀ := s.piecewise g (fun _ => 0)
  let μ : Measure ℝ := volume.restrict s
  let ν : Measure ℝ := volume.restrict t
  have heq : EqOn g₀ g s := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hm : Measurable g₀ := hg.measurable_piecewise continuousOn_const hs
  have hgt₀ : MapsTo g₀ s t := fun x hx => (heq hx).symm ▸ hgt hx
  have hinv₀ : LeftInvOn h g₀ s := fun x hx => by
    rw [heq hx]
    exact hinv hx
  have hmap : Measure.map g₀ μ ≤ (K : ℝ≥0∞) • ν :=
    map_restrict_le_of_lipschitz_leftInverse hm hgt₀ hinv₀ hinvLip
  let R : Lp ℝ p ν →L[ℝ] Lp ℝ p (Measure.map g₀ μ) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hmap
  let E : Lp ℝ p (Measure.map g₀ μ) →ₗᵢ[ℝ] Lp ℝ p μ :=
    Lp.compMeasurePreservingₗᵢ ℝ g₀ (hm.measurePreserving μ)
  refine ⟨E.toContinuousLinearMap.comp R, fun f => ?_⟩
  have hR : (R f : ℝ → ℝ) =ᵐ[Measure.map g₀ μ] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.coe_ne_top hmap f
  have hE : (E (R f) : ℝ → ℝ) =ᵐ[μ] (R f : ℝ → ℝ) ∘ g₀ :=
    Lp.coeFn_compMeasurePreserving (R f) (hm.measurePreserving μ)
  change (E (R f) : ℝ → ℝ) =ᵐ[μ] f ∘ g
  refine hE.trans ((hm.measurePreserving μ).quasiMeasurePreserving.ae hR) |>.trans ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) hs] with x hx
  simp only [Function.comp_apply, heq hx]

/-- Boundary pullback preserves almost-everywhere agreement on the
target patch. -/
theorem ae_eq_boundaryPullback_restrict {g h f f' : ℝ → ℝ} {s t : Set ℝ}
    (hs : MeasurableSet s) (hg : ContinuousOn g s) (hgt : MapsTo g s t)
    (hinv : LeftInvOn h g s) {K : ℝ≥0} (hinvLip : LipschitzOnWith K h t)
    (hf : f =ᵐ[volume.restrict t] f') :
    f ∘ g =ᵐ[volume.restrict s] f' ∘ g := by
  classical
  let g₀ := s.piecewise g (fun _ => 0)
  have heq : EqOn g₀ g s := fun _ hx => piecewise_eq_of_mem _ _ _ hx
  have hm : Measurable g₀ := hg.measurable_piecewise continuousOn_const hs
  have hgt₀ : MapsTo g₀ s t := fun x hx => (heq hx).symm ▸ hgt hx
  have hinv₀ : LeftInvOn h g₀ s := fun x hx => by
    rw [heq hx]
    exact hinv hx
  have habs : Measure.map g₀ (volume.restrict s) ≪ volume.restrict t :=
    Measure.absolutelyContinuous_of_le_smul
      (map_restrict_le_of_lipschitz_leftInverse hm hgt₀ hinv₀ hinvLip)
  have hcomp : (fun x => f (g₀ x)) =ᵐ[volume.restrict s] fun x => f' (g₀ x) :=
    ae_of_ae_map hm.aemeasurable (habs.ae_eq hf)
  filter_upwards [hcomp, ae_restrict_mem (μ := volume) hs] with x hx hxs
  simpa only [Function.comp_apply, heq hxs] using hx

end PLaplaceGenus
