import WolffFiniteL2Cover
import WolffAffineWkpNorm
import TauCeti.Analysis.Sobolev.Wkp.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.Local

noncomputable section

set_option maxHeartbeats 6800000
set_option synthInstance.maxHeartbeats 195000
set_option backward.isDefEq.respectTransparency false

open Set Filter Function MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem exists_finiteCover_ae_compatible {X F ι : Type*} [MeasurableSpace X] [Zero F]
    [Fintype ι] {μ : Measure X} {U : ι → Set X} (hU : ∀ i, MeasurableSet (U i))
    (u : ι → X → F) (hu : ∀ i j, u i =ᵐ[μ.restrict (U i ∩ U j)] u j) :
    ∃ f : X → F, ∀ i, f =ᵐ[μ.restrict (U i)] u i := by
  classical
  refine ⟨fun x => if hx : ∃ i, x ∈ U i then u hx.choose x else 0, fun i => ?_⟩
  have hAll : ∀ᵐ x ∂μ.restrict (U i), ∀ j, x ∈ U j → u j x = u i x := ae_all_iff.2 fun j => by
    have h := (ae_restrict_iff' ((hU j).inter (hU i))).mp (hu j i)
    filter_upwards [h.filter_mono (ae_mono Measure.restrict_le_self), ae_restrict_mem (hU i)]
      with x hx hxi hxj
    exact hx ⟨hxj, hxi⟩
  filter_upwards [hAll, ae_restrict_mem (hU i)] with x hx hxi
  have h : ∃ j, x ∈ U j := ⟨i, hxi⟩
  rw [dite_eq_left h]
  exact hx h.choose h.choose_spec

private theorem exists_W1p_of_finiteCover {ι : Type*} [Fintype ι]
    {Ω : Opens E} (U : ι → Opens E) (hSup : (⨆ i, U i) = Ω)
    (u : ∀ i, W1p (volume : Measure E) (U i) 2) {f : E → ℝ}
    (hu : ∀ i, (W1p.value (u i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] f) :
    ∃ v : W1p (volume : Measure E) Ω 2,
      (W1p.value v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f ∧
      ‖W1p.value v‖ ^ 2 ≤ ∑ i, ‖W1p.value (u i)‖ ^ 2 ∧
      ‖W1p.gradient v‖ ^ 2 ≤ ∑ i, ‖W1p.gradient (u i)‖ ^ 2 := by
  have hCover : (Ω : Set E) ⊆ ⋃ i, (U i : Set E) := by rw [← hSup, Opens.coe_iSup]
  let Z (i : ι) := W1p.gradient (u i)
  have hComp (i j : ι) : (Z i : E → E) =ᵐ[(volume : Measure E).restrict (U i ⊓ U j : Opens E)] Z j := by
    let W := U i ⊓ U j
    let I : Wkp volume W 2 1 := Wkp.restrictL (inf_le_left : W ≤ U i) 1 (u i)
    let J : Wkp volume W 2 1 := Wkp.restrictL (inf_le_right : W ≤ U j) 1 (u j)
    have hi : (Wkp.value 1 I : E → ℝ) =ᵐ[(volume : Measure E).restrict W] f := by
      refine (Wkp.value_restrictL_ae (inf_le_left : W ≤ U i) 1 (u i)).trans ?_
      exact (hu i).filter_mono (ae_mono (Measure.restrict_mono_set _ (inf_le_left : W ≤ U i)))
    have hj : (Wkp.value 1 J : E → ℝ) =ᵐ[(volume : Measure E).restrict W] f := by
      refine (Wkp.value_restrictL_ae (inf_le_right : W ≤ U j) 1 (u j)).trans ?_
      exact (hu j).filter_mono (ae_mono (Measure.restrict_mono_set _ (inf_le_right : W ≤ U j)))
    have hEq : I = J := Wkp.ext 1 (Lp.ext (hi.trans hj.symm))
    have hi' := Wkp.iteratedGradient_restrictL_ae (inf_le_left : W ≤ U i) 0 (u i)
    have hj' := Wkp.iteratedGradient_restrictL_ae (inf_le_right : W ≤ U j) 0 (u j)
    change (Wkp.iteratedGradient 0 I : E → E) =ᵐ[(volume : Measure E).restrict W] Z i at hi'
    change (Wkp.iteratedGradient 0 J : E → E) =ᵐ[(volume : Measure E).restrict W] Z j at hj'
    rw [hEq] at hi'
    exact hi'.symm.trans hj'
  obtain ⟨g, hg⟩ := exists_finiteCover_ae_compatible (μ := (volume : Measure E))
    (fun i => (U i).isOpen.measurableSet) (fun i => (Z i : E → E)) hComp
  obtain ⟨F, hF, hFNorm⟩ := exists_L2_ae_eq_sq_le_sum_of_subset_iUnion hCover
    (fun i => W1p.value (u i)) hu
  obtain ⟨G, hG, hGNorm⟩ := exists_L2_ae_eq_sq_le_sum_of_subset_iUnion hCover Z
    (fun i => (hg i).symm)
  have hWeak : HasWeakFDerivOn volume Ω f (fun x => innerSL ℝ (g x)) := by
    rw [← hSup, hasWeakFDerivOn_iSup_iff U]
    intro i
    have hd := ((Wkp.hasWeakFDerivOn_value (u i)).congr_ae (hu i))
    exact hd.congr_ae_deriv ((hg i).symm.mono fun x hx =>
      congrArg (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) hx)
  have hFG : HasWeakFDerivOn volume Ω F (fun x => innerSL ℝ (G x)) :=
    (hWeak.congr_ae hF.symm).congr_ae_deriv (hG.symm.mono fun x hx =>
      congrArg (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) hx)
  let v := W1p.mk F G hFG
  exact ⟨v, by simpa [v] using hF, by simpa [v] using hFNorm, by simpa [v] using hGNorm⟩

/-- Compatible local representatives on a finite open cover glue to a
global Sobolev section, with the squared semiclassical norm bounded by
the sum of the squared local semiclassical norms. -/
theorem exists_Wkp_of_finiteCover_semiclassical
    {ι : Type*} [Fintype ι] {Ω : Opens E} (U : ι → Opens E) (hSup : (⨆ i, U i) = Ω)
    (h : ℝ) (k : ℕ) (u : ∀ i, AffineSobolevSpace (U i) k) {f : E → ℝ}
    (hu : ∀ i, (Wkp.value k (u i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] f) :
    ∃ v : AffineSobolevSpace Ω k,
      (Wkp.value k v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f ∧
      semiclassicalWkpNormSq h k v ≤ ∑ i, semiclassicalWkpNormSq h k (u i) := by
  have hCover : (Ω : Set E) ⊆ ⋃ i, (U i : Set E) := by rw [← hSup, Opens.coe_iSup]
  have hSub (i : ι) : U i ≤ Ω := hSup ▸ le_iSup U i
  induction k with
  | zero =>
    obtain ⟨v, hv, hNorm⟩ := exists_L2_ae_eq_sq_le_sum_of_subset_iUnion hCover
      (fun i => Wkp.value 0 (u i)) hu
    refine ⟨v, ?_, ?_⟩
    · simpa only [Wkp.value_zero] using hv
    · simpa only [semiclassicalWkpNormSq, Wkp.value_zero] using hNorm
  | succ k ih =>
    cases k with
    | zero =>
      have hu' (i : ι) : (W1p.value (u i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] f := by
        have hi := hu i
        change (Wkp.value 1 (u i) : E → ℝ) =ᵐ[(volume : Measure E).restrict (U i)] f at hi
        rw [Wkp.value_one] at hi
        exact hi
      obtain ⟨v, hv, hV, hG⟩ := exists_W1p_of_finiteCover U hSup u hu'
      refine ⟨v, ?_, ?_⟩
      · change (Wkp.value 1 v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f
        rw [Wkp.value_one]
        exact hv
      · simp only [semiclassicalWkpNormSq, Wkp.lowerOrder_zero, Wkp.iteratedGradient_zero,
          Wkp.value_zero, Nat.zero_add, pow_one, mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
        exact add_le_add hV (mul_le_mul_of_nonneg_left hG (sq_nonneg h))
    | succ k =>
      obtain ⟨v₀, hv₀, hPrev⟩ := ih (fun i => Wkp.lowerOrder (k + 1) (u i))
        (fun i => by simpa only [Wkp.value_succ] using hu i)
      let w (x : E) := Wkp.iteratedGradient k v₀ x
      let Z (i : ι) := Wkp.iteratedGradient (k + 1) (u i)
      have hDeriv (i : ι) : HasWeakFDerivOn volume (U i) w (Z i) := by
        have hr := Wkp.restrictL_eq_of_value_ae_eq_restrict (hSub i) (k + 1) hv₀
          (show (Wkp.value (k + 1) (Wkp.lowerOrder (k + 1) (u i)) : E → ℝ)
            =ᵐ[(volume : Measure E).restrict (U i)] f by simpa only [Wkp.value_succ] using hu i)
        have he := Wkp.iteratedGradient_restrictL_ae (hSub i) k v₀
        rw [hr] at he
        exact (Wkp.hasWeakFDerivOn_iteratedGradient k (u i)).congr_ae he
      obtain ⟨D, hD, hDread⟩ := exists_hasWeakFDerivOn_iSup U
        (fun i => (Z i : E → IteratedGradient E (k + 1))) hDeriv
      obtain ⟨G, hG, hGNorm⟩ := exists_L2_ae_eq_sq_le_sum_of_subset_iUnion hCover Z
        (fun i => (hDread i).symm)
      rw [hSup] at hD
      have hGrad : HasWeakFDerivOn volume Ω (Wkp.iteratedGradient k v₀) G :=
        hD.congr_ae_deriv hG.symm
      let v := Wkp.mk k v₀ G hGrad
      have hv : (Wkp.value (k + 2) v : E → ℝ) =ᵐ[(volume : Measure E).restrict Ω] f := by
        simpa only [v, Wkp.value_mk] using hv₀
      refine ⟨v, hv, ?_⟩
      change semiclassicalWkpNormSq h (k + 1) (Wkp.lowerOrder (k + 1) v) +
          (h ^ (k + 2) * ‖Wkp.iteratedGradient (k + 1) v‖) ^ 2 ≤
        ∑ i, (semiclassicalWkpNormSq h (k + 1) (Wkp.lowerOrder (k + 1) (u i)) +
          (h ^ (k + 2) * ‖Wkp.iteratedGradient (k + 1) (u i)‖) ^ 2)
      simp only [v, Wkp.lowerOrder_mk, Wkp.iteratedGradient_mk,
        mul_pow, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add hPrev (mul_le_mul_of_nonneg_left hGNorm (sq_nonneg _))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_Wkp_of_finiteCover_semiclassical
