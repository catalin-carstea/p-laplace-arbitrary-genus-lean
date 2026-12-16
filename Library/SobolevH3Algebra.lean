module

import DenseLinearMultiplierExtension
public import TauCeti.Analysis.Sobolev.Wkp.Basic
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

public section

noncomputable section
set_option maxHeartbeats 1200000
open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal NNReal ContDiff Topology

namespace PLaplaceGenus

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {Ω : Opens E}

local notation "V" => Wkp volume Ω 2 3
local notation "μ₀" => Measure.restrict (volume : Measure E) Ω
local notation "val" => Wkp.value (mu := volume) (Omega := Ω) (p := 2) 3

private theorem eq_of_value_ae {u v : V} (h : (val u : E → ℝ) =ᵐ[μ₀] val v) :
    u = v := Wkp.ext 3 (Lp.ext h)

private def smoothH3 : Submodule ℝ V where
  carrier := {u | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (val u : E → ℝ) =ᵐ[μ₀] f}
  zero_mem' := by
    refine ⟨0, contDiff_const, ?_⟩
    rw [← Wkp.valueL_apply, map_zero]
    exact Lp.coeFn_zero _ _ _
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨f + g, hf.add hg, ?_⟩
    rw [Wkp.value_add]
    filter_upwards [Lp.coeFn_add (val u) (val v), hu, hv] with x h h₁ h₂
    simp only [h, Pi.add_apply, h₁, h₂]
  smul_mem' := by
    rintro a u ⟨f, hf, hu⟩
    refine ⟨a • f, hf.const_smul a, ?_⟩
    rw [Wkp.value_smul]
    filter_upwards [Lp.coeFn_smul a (val u), hu] with x h h₁
    simp only [h, Pi.smul_apply, h₁]

private def smoothH3Act (hcompact : IsCompact (closure (Ω : Set E))) (u : smoothH3 (Ω := Ω)) :
    V →L[ℝ] V :=
  Wkp.contDiffOnSMulL (mu := volume) (Omega := Ω) (p := 2) isOpen_univ hcompact (subset_univ _) 3 u.property.choose_spec.1.contDiffOn

private theorem value_smoothH3Act_ae (hcompact : IsCompact (closure (Ω : Set E)))
    (u : smoothH3 (Ω := Ω)) (v : V) :
    (val (smoothH3Act hcompact u v) : E → ℝ) =ᵐ[μ₀] fun x => val u x * val v x := by
  filter_upwards [Wkp.value_contDiffOnSMulL_ae isOpen_univ hcompact (subset_univ _) 3
    u.property.choose_spec.1.contDiffOn v, u.property.choose_spec.2] with x h hu
  exact h.trans (congrArg (· * val v x) hu.symm)

private def smoothH3Mul (hcompact : IsCompact (closure (Ω : Set E))) :
    smoothH3 (Ω := Ω) →ₗ[ℝ] (V →L[ℝ] V) where
  toFun := smoothH3Act hcompact
  map_add' u w := by
    ext1 v
    apply eq_of_value_ae
    rw [add_apply, Wkp.value_add]
    filter_upwards [value_smoothH3Act_ae hcompact (u + w) v, value_smoothH3Act_ae hcompact u v,
      value_smoothH3Act_ae hcompact w v, Lp.coeFn_add (val ↑u) (val ↑w),
      Lp.coeFn_add (val (smoothH3Act hcompact u v)) (val (smoothH3Act hcompact w v))]
      with x ha hu hw hsum hsum'
    rw [ha, hsum', Pi.add_apply, hu, hw, Submodule.coe_add, Wkp.value_add, hsum,
      Pi.add_apply, add_mul]
  map_smul' a u := by
    ext1 v
    apply eq_of_value_ae
    rw [RingHom.id_apply, smul_apply, Wkp.value_smul]
    filter_upwards [value_smoothH3Act_ae hcompact (a • u) v, value_smoothH3Act_ae hcompact u v,
      Lp.coeFn_smul a (val ↑u), Lp.coeFn_smul a (val (smoothH3Act hcompact u v))]
      with x ha hu hs hs'
    rw [ha, hs', Pi.smul_apply, hu, Submodule.coe_smul, Wkp.value_smul, hs,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]

/-- Bounded pointwise multiplication in the canonical Sobolev H³ graph space. -/
@[expose] def HasH3Mul (Ω : Opens E) : Prop :=
  let U := Wkp volume Ω 2 3
  ∃ (C : ℝ) (B : U →L[ℝ] U →L[ℝ] U), 0 ≤ C ∧
    (∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖) ∧ ∀ u v,
      (Wkp.value 3 (B u v) : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω]
        fun x => Wkp.value 3 u x * Wkp.value 3 v x

/-- A bounded product estimate on smooth Sobolev elements extends to a continuous
bilinear multiplication with the same bound and the almost-everywhere product value. -/
theorem HasH3Mul.of_smooth_bound (hcompact : IsCompact (closure (Ω : Set E)))
    (hd : Dense {u : V | ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (val u : E → ℝ) =ᵐ[μ₀] f})
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : V) (f g : E → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (val u : E → ℝ) =ᵐ[μ₀] f → (val v : E → ℝ) =ᵐ[μ₀] g →
      ∃ w : V, (val w : E → ℝ) =ᵐ[μ₀] (fun x => f x * g x) ∧ ‖w‖ ≤ C * ‖u‖ * ‖v‖) :
    HasH3Mul Ω := by
  obtain ⟨C, hC, hbound⟩ := hbound
  let J := (smoothH3 (Ω := Ω)).subtype
  let F := smoothH3Mul hcompact
  have hJ : DenseRange J := by
    change Dense (Set.range J)
    convert hd using 1
    ext u
    constructor
    · rintro ⟨s, rfl⟩
      exact s.property
    · intro hu
      exact ⟨⟨u, hu⟩, rfl⟩
  have hF (u : smoothH3 (Ω := Ω)) : ‖F u‖ ≤ C * ‖J u‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg _))
    let S : Set V := {v | ‖F u v‖ ≤ C * ‖J u‖ * ‖v‖}
    have hclosed : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
    have hsubset : (smoothH3 (Ω := Ω) : Set V) ⊆ S := by
      intro v hv
      obtain ⟨f, hf, hu⟩ := u.property
      obtain ⟨g, hg, hv⟩ := hv
      obtain ⟨w, hw, hn⟩ := hbound u v f g hf hg hu hv
      have he : w = F u v := by
        apply eq_of_value_ae
        filter_upwards [hw, hu, hv, value_smoothH3Act_ae hcompact u v] with x hw hu hv ha
        change val w x = val (smoothH3Act hcompact u v) x
        rw [hw, ha, hu, hv]
      change ‖F u v‖ ≤ C * ‖J u‖ * ‖v‖
      rw [← he]
      exact hn
    intro v
    exact hclosed.closure_subset (closure_mono hsubset (hd v))
  let B := denseMultiplierExtension J F
  refine ⟨C, B, hC, denseMultiplierExtension_bound J F hJ C hF, ?_⟩
  intro u v
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.1 (hJ u)
  choose s hs using ha
  let L := Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 3
  have hL (w : V) : L w = val w := Wkp.valueL_apply 3 w
  have hin := L.continuous.tendsto u |>.comp hlim
  have hout : Tendsto (fun j => L (B (a j) v)) atTop (nhds (L (B u v))) :=
    (L.continuous.comp (ContinuousLinearMap.apply ℝ V v |>.continuous.comp B.continuous) |>.tendsto u).comp hlim
  obtain ⟨ns, hns, hin⟩ := (tendstoInMeasure_of_tendsto_Lp hin).exists_seq_tendsto_ae
  obtain ⟨ms, hms, hout⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hout.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have hterm : ∀ᵐ x ∂μ₀, ∀ j, L (B (a j) v) x = L (a j) x * L v x := by
    rw [ae_all_iff]
    intro j
    rw [← hs j]
    simp only [hL]
    rw [denseMultiplierExtension_apply J F hJ C hF]
    exact value_smoothH3Act_ae hcompact (s j) v
  filter_upwards [hin, hout, hterm] with x hx hy ht
  have hp := (hx.comp hms.tendsto_atTop).mul (tendsto_const_nhds (x := L v x))
  simp only [hL] at hy hp ht
  exact tendsto_nhds_unique hy (by simpa only [Function.comp_def, hL, ht] using hp)

#print axioms HasH3Mul.of_smooth_bound
end PLaplaceGenus
