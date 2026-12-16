import HolderCompactComposition

open Set Function Metric
open scoped NNReal ContDiff

noncomputable section

namespace PLaplaceGenus

/-- Composition preserves a Hölder first derivative on a compact window
when the outer map is C² near the entire compact range. -/
theorem exists_holderOnWith_fderiv_comp_of_contDiffOn_compact
    {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {K W : Set X} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W)
    {U : Set E} (hU : IsOpen U) {f : X → E} {g : E → F}
    (hf : ContDiffOn ℝ 1 f W) (hg : ContDiffOn ℝ 2 g U) (hMaps : MapsTo f K U)
    {α k : ℝ≥0} (hα : 0 < α) (hα₁ : α ≤ 1)
    (hDf : HolderOnWith k α (fderiv ℝ f) K) :
    ∃ C : ℝ≥0, HolderOnWith C α (fderiv ℝ (g ∘ f)) K := by
  obtain ⟨L, hF⟩ := exists_holderOnWith_of_contDiffOn_compact hα₁ hK hW hKW hf
  have hImage : IsCompact (f '' K) := hK.image_of_continuousOn (hf.continuousOn.mono hKW)
  have hImageU : f '' K ⊆ U := by rintro y ⟨x, hx, rfl⟩; exact hMaps hx
  have hDg : ContDiffOn ℝ 1 (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨M, hDgF⟩ := exists_holderOnWith_comp_contDiffOn_compact hImage hU hImageU
    hF (show MapsTo f K (f '' K) from fun x hx => ⟨x,hx,rfl⟩) hDg
  let Z := fun x => (fderiv ℝ g (f x), fderiv ℝ f x)
  let read : (E →L[ℝ] F) × (X →L[ℝ] E) → (X →L[ℝ] F) :=
    fun z => (ContinuousLinearMap.compL ℝ X E F) z.1 z.2
  have hRead : ContDiff ℝ 1 read := ((ContinuousLinearMap.compL ℝ X E F).contDiff.comp
    contDiff_fst).clm_apply contDiff_snd
  have hZ := holderOnWith_prodMk_of_sameExponent hDgF hDf
  obtain ⟨C, hCZ⟩ := exists_holderOnWith_comp_contDiffOn_compact
    (hK.image_of_continuousOn (hZ.continuousOn hα)) isOpen_univ (subset_univ _)
    hZ (show MapsTo Z K (Z '' K) from fun x hx => ⟨x,hx,rfl⟩) hRead.contDiffOn
  refine ⟨C, holderOnWith_congr_eqOn hCZ fun x hx => ?_⟩
  have hgD := ((hg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hMaps hx))).hasFDerivAt
  have hfD := ((hf.differentiableOn one_ne_zero).differentiableAt (hW.mem_nhds (hKW hx))).hasFDerivAt
  exact (hgD.comp x hfD).fderiv

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_holderOnWith_fderiv_comp_of_contDiffOn_compact
