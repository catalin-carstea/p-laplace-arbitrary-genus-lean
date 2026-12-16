import FractionalExtensionEstimate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Function MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal Topology

namespace PLaplaceGenus

/-- The difference quotient of a boundary function in positive-increment coordinates. -/
noncomputable def boundaryIncrement (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f (z.2 + z.1) - f z.2) / z.1

noncomputable def boundaryIncrementMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioi (0 : ℝ))).prod volume

theorem quasiMeasurePreserving_boundary_translate :
    QuasiMeasurePreserving (fun z : ℝ × ℝ => z.2 + z.1) boundaryIncrementMeasure volume := by
  unfold boundaryIncrementMeasure
  have h := quasiMeasurePreserving_add (volume.restrict (Ioi (0 : ℝ))) (volume : Measure ℝ)
  rw [show (fun z : ℝ × ℝ => z.2 + z.1) = (fun z : ℝ × ℝ => z.1 + z.2) from
    funext (fun _ => add_comm _ _)]
  exact h

theorem boundaryIncrement_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) :
    boundaryIncrement f =ᵐ[boundaryIncrementMeasure] boundaryIncrement g := by
  have hs : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) boundaryIncrementMeasure volume :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [quasiMeasurePreserving_boundary_translate.ae h, hs.ae h] with z h₁ h₂
  simp only [boundaryIncrement, h₁, h₂]

theorem boundaryIncrement_add (f g : ℝ → ℝ) (z : ℝ × ℝ) :
    boundaryIncrement (f + g) z = boundaryIncrement f z + boundaryIncrement g z := by
  simp only [boundaryIncrement, Pi.add_apply, div_eq_mul_inv]
  ring

theorem boundaryIncrement_smul (c : ℝ) (f : ℝ → ℝ) (z : ℝ × ℝ) :
    boundaryIncrement (c • f) z = c * boundaryIncrement f z := by
  simp only [boundaryIncrement, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The fractional trace space as a graph in the product of the boundary
and difference-quotient Lp spaces. Its inherited norm is the maximum of
the two component norms. -/
noncomputable def fractionalTraceGraph (p : ℝ≥0∞) :
    Submodule ℝ (Lp ℝ p (volume : Measure ℝ) × Lp ℝ p boundaryIncrementMeasure) where
  carrier := {v | (v.2 : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure]
    boundaryIncrement (v.1 : ℝ → ℝ)}
  zero_mem' := by
    change ((0 : Lp ℝ p boundaryIncrementMeasure) : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure]
      boundaryIncrement ((0 : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ)
    have h₁ := boundaryIncrement_congr_ae (Lp.coeFn_zero ℝ p (volume : Measure ℝ))
    have h₂ := Lp.coeFn_zero ℝ p boundaryIncrementMeasure
    filter_upwards [h₁, h₂] with z hz₁ hz₂
    rw [hz₁, hz₂]
    simp [boundaryIncrement]
  add_mem' := by
    intro v w hv hw
    change (v.2 : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure] boundaryIncrement v.1 at hv
    change (w.2 : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure] boundaryIncrement w.1 at hw
    change ((v.2 + w.2 : Lp ℝ p boundaryIncrementMeasure) : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure]
      boundaryIncrement (v.1 + w.1 : Lp ℝ p volume)
    have h₁ := boundaryIncrement_congr_ae (Lp.coeFn_add v.1 w.1)
    have h₂ := Lp.coeFn_add v.2 w.2
    filter_upwards [h₁, h₂, hv, hw] with z hz₁ hz₂ hz₃ hz₄
    rw [hz₁, hz₂, boundaryIncrement_add, Pi.add_apply, hz₃, hz₄]
  smul_mem' := by
    intro c v hv
    change (v.2 : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure] boundaryIncrement v.1 at hv
    change ((c • v.2 : Lp ℝ p boundaryIncrementMeasure) : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure]
      boundaryIncrement (c • v.1 : Lp ℝ p volume)
    have h₁ := boundaryIncrement_congr_ae (Lp.coeFn_smul c v.1)
    have h₂ := Lp.coeFn_smul c v.2
    filter_upwards [h₁, h₂, hv] with z hz₁ hz₂ hz₃
    rw [hz₁, hz₂, boundaryIncrement_smul, Pi.smul_apply, smul_eq_mul, hz₃]

theorem fractionalTraceGraph_boundaryDifferenceIntegral_lt_top {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hpTop : p ≠ ∞) (v : fractionalTraceGraph p) :
    boundaryDifferenceIntegral p.toReal (v.1.1 : ℝ → ℝ) < ∞ := by
  have hv : (v.1.2 : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure] boundaryIncrement v.1.1 := v.2
  exact (boundaryDifferenceIntegral_lt_top_iff_memLp p _ (Lp.stronglyMeasurable v.1.1).measurable
    hp₀ hpTop).2 ((memLp_congr_ae hv).1 (Lp.memLp v.1.2))

private theorem boundaryIncrement_ae_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {u : ℕ → ℝ × ℝ → ℝ} {v : ℝ × ℝ → ℝ}
    (hf : ∀ᵐ y ∂volume, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hu : ∀ᵐ z ∂boundaryIncrementMeasure, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (he : ∀ n, u n =ᵐ[boundaryIncrementMeasure] boundaryIncrement (f n)) :
    v =ᵐ[boundaryIncrementMeasure] boundaryIncrement g := by
  have hsecond : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) boundaryIncrementMeasure volume :=
    Measure.quasiMeasurePreserving_snd
  have hs := hsecond.ae hf
  have ha := quasiMeasurePreserving_boundary_translate.ae hf
  have he' : ∀ᵐ z ∂boundaryIncrementMeasure, ∀ n, u n z = boundaryIncrement (f n) z :=
    ae_all_iff.mpr he
  filter_upwards [hs, ha, hu, he'] with z hs ha hu he
  apply tendsto_nhds_unique hu
  have hd : Tendsto (fun n => (f n (z.2 + z.1) - f n z.2) / z.1) atTop
      (𝓝 ((g (z.2 + z.1) - g z.2) / z.1)) := (ha.sub hs).div_const _
  exact hd.congr' (Filter.Eventually.of_forall fun n => (he n).symm)

/-- A convergent pair of boundary values and difference quotients still
belongs to the graph. -/
theorem isClosed_fractionalTraceGraph (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (↑(fractionalTraceGraph p) : Set (Lp ℝ p (volume : Measure ℝ) × Lp ℝ p boundaryIncrementMeasure)) := by
  apply IsSeqClosed.isClosed
  intro w v hw hv
  have hf : Tendsto (fun n => (w n).1) atTop (𝓝 v.1) := continuous_fst.tendsto v |>.comp hv
  have hg : Tendsto (fun n => (w n).2) atTop (𝓝 v.2) := continuous_snd.tendsto v |>.comp hv
  obtain ⟨a, ha, hfa⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  have hg' : Tendsto (fun n => (w (a n)).2) atTop (𝓝 v.2) := hg.comp ha.tendsto_atTop
  obtain ⟨b, hb, hgb⟩ := (tendstoInMeasure_of_tendsto_Lp hg').exists_seq_tendsto_ae
  apply boundaryIncrement_ae_limit (u := fun n => (w (a (b n))).2)
  · filter_upwards [hfa] with y hy
    exact hy.comp hb.tendsto_atTop
  · exact hgb
  · intro n
    exact hw (a (b n))

noncomputable instance {p : ℝ≥0∞} [Fact (1 ≤ p)] : CompleteSpace (fractionalTraceGraph p) :=
  completeSpace_coe_iff_isComplete.mpr (isClosed_fractionalTraceGraph p).isComplete

/-- The boundary value determines its difference quotient in the graph. -/
theorem fractionalTraceGraph_ext_first {p : ℝ≥0∞} {v w : fractionalTraceGraph p}
    (h : v.1.1 = w.1.1) : v = w := by
  have hv : (v.1.2 : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure] boundaryIncrement v.1.1 := v.2
  have hw : (w.1.2 : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure] boundaryIncrement w.1.1 := w.2
  have h₂ : v.1.2 = w.1.2 := Lp.ext (hv.trans (h ▸ hw).symm)
  exact Subtype.ext (Prod.ext h h₂)

/-- An Lp boundary value with finite fractional seminorm gives a graph element. -/
noncomputable def fractionalTraceGraphOfLp {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure ℝ))
    (hf : boundaryDifferenceIntegral p.toReal f < ∞) : fractionalTraceGraph p := by
  have hmem : MemLp (boundaryIncrement f) p boundaryIncrementMeasure :=
    (boundaryDifferenceIntegral_lt_top_iff_memLp p f (Lp.stronglyMeasurable f).measurable hp₀ hpTop).1 hf
  exact ⟨(f, hmem.toLp _), hmem.coeFn_toLp⟩

@[simp] theorem fractionalTraceGraphOfLp_first {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ∞)
    (f : Lp ℝ p (volume : Measure ℝ)) (hf : boundaryDifferenceIntegral p.toReal f < ∞) :
    (fractionalTraceGraphOfLp hp₀ hpTop f hf).1.1 = f := rfl

/-- The second graph coordinate has exactly the positive-increment seminorm. -/
theorem fractionalTraceGraph_seminorm_eq {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤)
    (v : fractionalTraceGraph p) :
    boundaryDifferenceIntegral p.toReal (v.1.1 : ℝ → ℝ) ^ (1 / p.toReal) =
      ‖v.1.2‖ₑ := by
  have hm : Measurable (v.1.1 : ℝ → ℝ) := (Lp.stronglyMeasurable v.1.1).measurable
  have hd : (v.1.2 : ℝ × ℝ → ℝ) =ᵐ[boundaryIncrementMeasure] boundaryIncrement v.1.1 := v.2
  have hi : (∫⁻ z, ‖boundaryIncrement v.1.1 z‖ₑ ^ p.toReal ∂boundaryIncrementMeasure) =
      ∫⁻ z, ‖v.1.2 z‖ₑ ^ p.toReal ∂boundaryIncrementMeasure :=
    lintegral_congr_ae (hd.symm.mono fun z hz => congrArg (fun s : ℝ => ‖s‖ₑ ^ p.toReal) hz)
  rw [boundaryDifferenceIntegral_eq_lintegral_eNorm p.toReal hm]
  change (∫⁻ z, ‖boundaryIncrement v.1.1 z‖ₑ ^ p.toReal ∂boundaryIncrementMeasure) ^
    (1 / p.toReal) = ‖v.1.2‖ₑ
  rw [hi, Lp.eNorm_def]
  have hs := Lp.aestronglyMeasurable v.1.2
  simp_all only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hpTop]

end PLaplaceGenus
