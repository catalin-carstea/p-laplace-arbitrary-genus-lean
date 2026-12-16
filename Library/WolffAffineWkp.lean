import WolffAffineWeakDeriv
import WolffPlanarSobolev

noncomputable section

set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 210000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ContDiff ENNReal InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
abbrev AffineSobolevSpace (O : Opens E) (k : ℕ) := ChartH O k

/-- Exact recursive readout of every weak derivative after an affine
pullback. The first-order index is one. -/
def AffineWkpRead (T : E → E) (h : ℝ) {U V : Opens E} :
    (k : ℕ) → AffineSobolevSpace V k → AffineSobolevSpace U k → Prop
  | 0, u, v =>
    (Wkp.value 0 v : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
      fun x => Wkp.value 0 u (T x)
  | k + 1, u, v =>
    ((Wkp.iteratedGradient k v : E → IteratedGradient E k) =ᵐ[(volume : Measure E).restrict U]
      fun x => h ^ (k + 1) • Wkp.iteratedGradient k u (T x)) ∧
    AffineWkpRead T h k (Wkp.lowerOrder k u) (Wkp.lowerOrder k v)

theorem AffineWkpRead.value
    {T : E → E} {h : ℝ} {U V : Opens E} {k : ℕ} {u : AffineSobolevSpace V k} {v : AffineSobolevSpace U k}
    (hRead : AffineWkpRead T h k u v) :
    (Wkp.value k v : E → ℝ) =ᵐ[(volume : Measure E).restrict U]
      fun x => Wkp.value k u (T x) := by
  induction k with
  | zero => exact hRead
  | succ k ih =>
    rw [Wkp.value_succ, Wkp.value_succ]
    exact ih hRead.2

/-- Every Sobolev function has an exact affine pullback through all its
weak derivative orders. This applies in particular through order four. -/
theorem exists_affineWkpRead
    {U V : Opens E} (x₀ : E) (h : ℝ) (hh : h ≠ 0)
    (hImage : affineDilation x₀ h '' (U : Set E) = (V : Set E))
    (k : ℕ) (u : AffineSobolevSpace V k) :
    ∃ v : AffineSobolevSpace U k, AffineWkpRead (affineDilation x₀ h) h k u v := by
  let T := affineDilation x₀ h
  let ν := (volume : Measure E).restrict U
  have hMap : MapsTo T U V := fun x hx => hImage ▸ mem_image_of_mem T hx
  induction k with
  | zero =>
    let f (x : E) := Wkp.value 0 u (T x)
    have hf : MemLp f 2 ν := memLp_affineDilation_vector x₀ h hh hImage (Lp.memLp (Wkp.value 0 u))
    refine ⟨hf.toLp f, ?_⟩
    change (Wkp.value 0 (hf.toLp f) : E → ℝ) =ᵐ[ν] f
    rw [Wkp.value_zero]
    exact hf.coeFn_toLp
  | succ k ih =>
    cases k with
    | zero =>
      let f (x : E) := Wkp.value 1 u (T x)
      let q (x : E) := h • Wkp.iteratedGradient 0 u (T x)
      have hf : MemLp f 2 ν :=
        memLp_affineDilation_vector x₀ h hh hImage (Lp.memLp (Wkp.value 1 u))
      have hq : MemLp q 2 ν :=
        (memLp_affineDilation_vector x₀ h hh hImage (Lp.memLp (Wkp.iteratedGradient 0 u))).const_smul h
      have hD₀ := hasWeakFDerivOn_comp_affineDilation x₀ h hh hMap (Wkp.hasWeakFDerivOn_value u)
      have hD : HasWeakFDerivOn volume U f (fun x => innerSL ℝ (q x)) := by
        apply hD₀.congr_ae_deriv
        exact Eventually.of_forall fun x => (map_smul (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) h _).symm
      have hD' : HasWeakFDerivOn volume U (hf.toLp f) (fun x => innerSL ℝ ((hq.toLp q) x)) :=
        (hD.congr_ae hf.coeFn_toLp.symm).congr_ae_deriv
          (hq.coeFn_toLp.symm.mono fun x hx => congrArg (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) hx)
      let v := W1p.mk (hf.toLp f) (hq.toLp q) hD'
      refine ⟨v, ?_, ?_⟩
      · change (Wkp.iteratedGradient 0 v : E → E) =ᵐ[ν]
          fun x => h ^ 1 • Wkp.iteratedGradient 0 u (T x)
        rw [Wkp.iteratedGradient_zero, W1p.gradient_mk]
        simpa only [pow_one] using hq.coeFn_toLp
      · change (Wkp.value 0 (Wkp.lowerOrder 0 v) : E → ℝ) =ᵐ[ν]
          fun x => Wkp.value 0 (Wkp.lowerOrder 0 u) (T x)
        simp only [Wkp.value_zero, Wkp.lowerOrder_zero, v, W1p.value_mk]
        simpa only [f, Wkp.value_one] using hf.coeFn_toLp
    | succ k =>
      obtain ⟨v₀, hv₀⟩ := ih (Wkp.lowerOrder (k + 1) u)
      let q (x : E) := h ^ (k + 2) • Wkp.iteratedGradient (k + 1) u (T x)
      have hq : MemLp q 2 ν := by
        change MemLp ((h ^ (k + 2)) •
          ((Wkp.iteratedGradient (k + 1) u : E → IteratedGradient E (k + 1)) ∘ T)) 2 ν
        exact (memLp_affineDilation_vector x₀ h hh hImage
          (Lp.memLp (Wkp.iteratedGradient (k + 1) u))).const_smul (h ^ (k + 2))
      have hD₀ := hasWeakFDerivOn_comp_affineDilation x₀ h hh hMap
        (Wkp.hasWeakFDerivOn_iteratedGradient k u)
      have hD₁ := hD₀.const_smul (h ^ (k + 1))
      have hFactor : (h ^ (k + 1)) • (fun x => h • Wkp.iteratedGradient (k + 1) u (T x)) = q := by
        funext x
        change h ^ (k + 1) • (h • Wkp.iteratedGradient (k + 1) u (T x)) =
          h ^ (k + 2) • Wkp.iteratedGradient (k + 1) u (T x)
        rw [smul_smul, ← pow_succ]
      have hBase := hD₁.congr_ae hv₀.1.symm
      have hAdjoin : HasWeakFDerivOn volume U (Wkp.iteratedGradient k v₀) (hq.toLp q) := by
        rw [hFactor] at hBase
        exact hBase.congr_ae_deriv hq.coeFn_toLp.symm
      let v := Wkp.mk k v₀ (hq.toLp q) hAdjoin
      refine ⟨v, ?_, ?_⟩
      · change (Wkp.iteratedGradient (k + 1) v : E → IteratedGradient E (k + 1)) =ᵐ[ν] q
        dsimp only [v]
        rw [Wkp.iteratedGradient_mk]
        exact hq.coeFn_toLp
      · change AffineWkpRead T h (k + 1) (Wkp.lowerOrder (k + 1) u) (Wkp.lowerOrder (k + 1) v)
        dsimp only [v]
        rw [Wkp.lowerOrder_mk]
        exact hv₀

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_affineWkpRead
