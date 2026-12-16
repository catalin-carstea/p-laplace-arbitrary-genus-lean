import BoundaryCoordinateChange
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Multiplication
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables
import TauCeti.Analysis.Sobolev.W1p.Localization

open Function MeasureTheory Set Filter Topology TopologicalSpace TauCeti
open scoped ContDiff Distributions Gradient ENNReal NNReal

namespace PLaplaceGenus

private abbrev Plane := WithLp 2 (ℝ × ℝ)
private abbrev H := normalHalfSpace (E := ℝ) 0
private noncomputable abbrev νH : Measure Plane := volume.restrict H

private theorem continuousOn_cutoff_comp {Φ : Plane → Plane} {χ f : Plane → ℝ}
    {O : Opens Plane} (hΦ : ContinuousOn Φ ({x | 0 ≤ x.fst} ∩ O))
    (hχ : Continuous χ) (hsupp : tsupport χ ⊆ O) (hf : Continuous f) :
    ContinuousOn (fun x => χ x * f (Φ x)) {x : Plane | 0 ≤ x.fst} := by
  intro x hx
  by_cases hO : x ∈ O
  · rw [← continuousWithinAt_inter (O.isOpen.mem_nhds hO)]
    exact (hχ.continuousWithinAt).mul ((hf.comp_continuousOn hΦ) x ⟨hx, hO⟩)
  · apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem _ hx
    have hs : (tsupport χ)ᶜ ∈ 𝓝 x := (isClosed_tsupport χ).isOpen_compl.mem_nhds
      (fun hx' => hO (hsupp hx'))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hs] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]

private theorem exists_boundaryLp_mul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure ℝ} {b : ℝ → ℝ} {B : ℝ} (hb : Measurable b) (hB : ∀ y, ‖b y‖ ≤ B) :
    ∃ M : Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
      ∀ f : Lp ℝ p μ, (M f : ℝ → ℝ) =ᵐ[μ] fun y => b y * f y := by
  have hbm : MemLp b ∞ μ := memLp_top_of_bound hb.aestronglyMeasurable B (Eventually.of_forall hB)
  let bLp := hbm.toLp b
  let M : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ p p bLp
  refine ⟨M, fun f => ?_⟩
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := p) bLp f, hbm.coeFn_toLp]
    with y hy hby
  simpa only [M, ContinuousLinearMap.holderL_apply_apply, bLp, hby,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hy

set_option maxHeartbeats 1500000 in
/-- Localizing a Sobolev pullback at a boundary-preserving transition and
taking its trace gives the boundary pullback multiplied by the cutoff. -/
theorem halfSpaceTrace_localize_compL_ae {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {U O : Opens Plane} (hU : U ≤ H)
    (Φ : Plane → Plane) (hΦ : DifferentiableOn ℝ Φ U)
    (hinj : InjOn Φ U) (hmaps : MapsTo Φ U H)
    {D c : ℝ} (hD : ∀ x ∈ U, ‖fderiv ℝ Φ x‖ ≤ D) (hc : 0 < c)
    (hdet : ∀ x ∈ U, c ≤ |(fderiv ℝ Φ x).det|)
    (hΦclosed : ContinuousOn Φ ({x | 0 ≤ x.fst} ∩ O))
    {χ : Plane → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχO : tsupport χ ⊆ O)
    (hχU : (H : Set Plane) ∩ tsupport χ ⊆ U)
    {B : ℝ} (hB : 0 ≤ B) (hχB : ∀ x, |χ x| ≤ B) (hgradB : ∀ x, ‖∇ χ x‖ ≤ B)
    {s t : Set ℝ} (hs : MeasurableSet s)
    {g h : ℝ → ℝ} (hg : ContinuousOn g s) (hgt : MapsTo g s t)
    (hback : LeftInvOn h g s) {K : ℝ≥0} (hK : LipschitzOnWith K h t)
    (hΦg : ∀ y ∈ s, Φ (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (0, g y))
    (u : W1p (volume : Measure Plane) H p) :
    let P : W1p (volume : Measure Plane) H p →L[ℝ] W1p (volume : Measure Plane) U p :=
      W1p.compL Φ hp hΦ hinj hmaps hD hc hdet
    let L : W1p (volume : Measure Plane) U p →L[ℝ] W1p (volume : Measure Plane) H p :=
      W1p.localizeL hU χ hχ hB (fun x _ => hχB x) (fun x _ => hgradB x) hχU
    ∀ᵐ y ∂(volume.restrict s), W1p.halfSpaceTrace hp 0 (L (P u)) y =
      χ (WithLp.toLp 2 (0, y)) * W1p.halfSpaceTrace hp 0 u (g y) := by
  let P : W1p (volume : Measure Plane) H p →L[ℝ] W1p (volume : Measure Plane) U p :=
    W1p.compL Φ hp hΦ hinj hmaps hD hc hdet
  let L : W1p (volume : Measure Plane) U p →L[ℝ] W1p (volume : Measure Plane) H p :=
    W1p.localizeL hU χ hχ hB (fun x _ => hχB x) (fun x _ => hgradB x) hχU
  let T := W1p.halfSpaceTrace (E := ℝ) hp 0
  let Rs : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume.restrict s) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by
      simpa only [one_smul] using
        (Measure.restrict_le_self : (volume : Measure ℝ).restrict s ≤ volume))
  let Rt : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume.restrict t) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top (by
      simpa only [one_smul] using
        (Measure.restrict_le_self : (volume : Measure ℝ).restrict t ≤ volume))
  have hRs (f : Lp ℝ p (volume : Measure ℝ)) :
      (Rs f : ℝ → ℝ) =ᵐ[volume.restrict s] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ f
  have hRt (f : Lp ℝ p (volume : Measure ℝ)) :
      (Rt f : ℝ → ℝ) =ᵐ[volume.restrict t] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ f
  obtain ⟨Q, hQ⟩ := exists_boundaryPullbackL_restrict (p := p) hs hg hgt hback hK
  let b : ℝ → ℝ := fun y => χ (WithLp.toLp 2 (0, y))
  have hbc : Continuous b := hχ.continuous.comp (by fun_prop)
  obtain ⟨M, hM⟩ := exists_boundaryLp_mul (p := p) (μ := volume.restrict s)
    hbc.measurable (fun y => by simpa only [Real.norm_eq_abs] using hχB (WithLp.toLp 2 (0, y)))
  have hQ' (v : W1p (volume : Measure Plane) H p) :
      (Q (Rt (T v)) : ℝ → ℝ) =ᵐ[volume.restrict s] (T v : ℝ → ℝ) ∘ g :=
    (hQ _).trans (ae_eq_boundaryPullback_restrict hs hg hgt hback hK (hRt _))
  have hM' (v : W1p (volume : Measure Plane) H p) :
      (M (Q (Rt (T v))) : ℝ → ℝ) =ᵐ[volume.restrict s] fun y => b y * T v (g y) := by
    refine (hM _).trans ?_
    filter_upwards [hQ' v] with y hy
    exact congrArg (b y * ·) hy
  have hAEΦ {a a' : Plane → ℝ} (ha : a =ᵐ[νH] a') :
      a ∘ Φ =ᵐ[volume.restrict (U : Set Plane)] a' ∘ Φ :=
    ae_comp_of_map_absolutelyContinuous (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
      (Measure.absolutelyContinuous_of_le_smul
        (map_restrict_le_smul_restrict_of_differentiableOn volume U.isOpen hΦ hinj hmaps hc hdet)) ha
  let R : W1p (volume : Measure Plane) ⊤ p →L[ℝ] W1p (volume : Measure Plane) H p :=
    W1p.restrictL le_top
  let J := W1p.ofTestFunctionₗ (volume : Measure Plane) ⊤ p
  have hR : Surjective R := fun v => ⟨W1p.extendByReflectionL 0 v, W1p.restrictL_extendByReflectionL 0 v⟩
  have hdense : DenseRange (R ∘ J) :=
    hR.denseRange.comp (W1p.denseRange_ofTestFunctionₗ_top (mu := (volume : Measure Plane)) hp) R.continuous
  have heq : Rs (T (L (P u))) = M (Q (Rt (T u))) := by
    refine hdense.induction_on u (isClosed_eq ?_ ?_) ?_
    · exact Rs.continuous.comp (T.continuous.comp (L.continuous.comp P.continuous))
    · exact M.continuous.comp (Q.continuous.comp (Rt.continuous.comp T.continuous))
    · intro φ
      let v := R (J φ)
      let f : Plane → ℝ := φ
      have hv : W1p.value v =ᵐ[νH] f :=
        (W1p.value_restrictL_ae le_top (J φ)).trans
          (ae_restrict_of_ae (W1p.value_ofTestFunctionₗ_top_ae (mu := (volume : Measure Plane)) (p := p) φ))
      have hPv : W1p.value (P v) =ᵐ[volume.restrict (U : Set Plane)] f ∘ Φ :=
        (W1p.value_compL_ae Φ hp hΦ hinj hmaps hD hc hdet v).trans (hAEΦ hv)
      have hLv : W1p.value (L (P v)) =ᵐ[νH] fun x => χ x * f (Φ x) := by
        refine (W1p.value_localizeL_ae hU hχ hB _ _ hχU (P v)).trans ?_
        have hPv' : ∀ᵐ x ∂(volume : Measure Plane), x ∈ U → W1p.value (P v) x = f (Φ x) :=
          (ae_restrict_iff' U.isOpen.measurableSet).1 hPv
        filter_upwards [ae_restrict_of_ae (s := (H : Set Plane)) hPv',
          ae_restrict_mem H.isOpen.measurableSet] with x hx hxH
        by_cases hxU : x ∈ U
        · rw [indicator_of_mem hxU, hx hxU, smul_eq_mul]
        · rw [indicator_of_notMem hxU, image_eq_zero_of_notMem_tsupport
            (fun hxs => hxU (hχU ⟨hxH, hxs⟩)), zero_mul]
      have hleft := W1p.halfSpaceTrace_apply_ae_of_continuousOn hp 0
        (continuousOn_cutoff_comp hΦclosed hχ.continuous hχO φ.contDiff.continuous) hLv
      have hright := W1p.halfSpaceTrace_apply_ae_of_continuousOn hp 0
        φ.contDiff.continuous.continuousOn hv
      have hright' : (T v : ℝ → ℝ) ∘ g =ᵐ[volume.restrict s]
          (fun y => f (WithLp.toLp 2 (0, y))) ∘ g :=
        ae_eq_boundaryPullback_restrict hs hg hgt hback hK (ae_restrict_of_ae hright)
      apply Lp.ext
      filter_upwards [hRs (T (L (P v))), ae_restrict_of_ae (s := s) hleft,
        hM' v, hright', ae_restrict_mem (μ := (volume : Measure ℝ)) hs] with y h₁ h₂ h₃ h₄ hy
      change Rs (T (L (P v))) y = M (Q (Rt (T v))) y
      rw [h₁, h₂, h₃, hΦg y hy]
      exact congrArg (b y * ·) h₄.symm
  have h₁ := (hRs (T (L (P u)))).symm
  rw [heq] at h₁
  exact h₁.trans (hM' u)

#print axioms PLaplaceGenus.halfSpaceTrace_localize_compL_ae

end PLaplaceGenus
