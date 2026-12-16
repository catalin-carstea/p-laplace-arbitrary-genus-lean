import Proof.WolffSmoothTaylorFactor

open Set Function
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem iteratedFDeriv_freeze_wavelength {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × X → F)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (k : ℕ) (h : ℝ) (x : X) :
    let L := (0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)
    iteratedFDeriv ℝ k (fun y => g (h,y)) x =
      (iteratedFDeriv ℝ k g (h,x)).compContinuousLinearMap (fun _ => L) := by
  let L := (0 : X →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ X)
  let G (z : ℝ × X) := g ((h,0) + z)
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := hg.comp (contDiff_const.add contDiff_id)
  have he := L.iteratedFDeriv_comp_right hG x (i := k) (WithTop.coe_le_coe.mpr le_top)
  dsimp only [G] at he
  rw [iteratedFDeriv_comp_add_left] at he
  simpa only [Function.comp_def, L, ContinuousLinearMap.prod_apply, zero_apply,
    ContinuousLinearMap.id_apply, Prod.mk_add_mk, add_zero, zero_add] using he

/-- On a compact set of slow parameters, a smooth periodic family
has one uniform norm bound for each prescribed slow and phase derivative. -/
theorem exists_uniform_periodic_partial_jet_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ × (P × ℝ) → F) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {K : Set P} (hK : IsCompact K) {b T : ℝ} (hT : 0 < T)
    (hgper : ∀ h q, Periodic (fun s => g (h,q,s)) T) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 b, ∀ q ∈ K, ∀ s : ℝ,
      ‖iteratedFDeriv ℝ k (fun x => g (h,x)) (q,s)‖ ≤ C := by
  let L := (0 : (P × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (P × ℝ))
  let H := iteratedFDeriv ℝ k g
  have hk : (k : ℕ∞ω) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hH : Continuous H := (hg.iteratedFDeriv_right (i := k) (m := 0)
    (by simpa only [zero_add] using hk)).continuous
  obtain ⟨M,hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := b)).prod
    (hK.prod (isCompact_Icc (a := (0 : ℝ)) (b := T)))).bddAbove_image hH.norm.continuousOn
  let C := max M 0 * ‖L‖ ^ k
  refine ⟨C, mul_nonneg (le_max_right ..) (pow_nonneg (norm_nonneg _) _), ?_⟩
  intro h hh q hq s
  let t : ℝ × (P × ℝ) := (0,0,T)
  have ht : (fun z : ℝ × (P × ℝ) => g (z+t)) = g := by
    funext z
    obtain ⟨u,v,w⟩ := z
    change g ((u,v,w) + (0,0,T)) = g (u,v,w)
    rw [Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero]
    exact hgper u v w
  have hperH : Periodic (fun s => H (h,q,s)) T := by
    intro s
    have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) k t (h,q,s)
    rw [ht] at he
    have hadd : (h,q,s) + t = (h,q,s+T) := by simp [t, Prod.mk_add_mk]
    rw [hadd] at he
    exact he.symm
  obtain ⟨s₀,hs₀,hsame⟩ := hperH.exists_mem_Ico₀ hT s
  have hnorm : ‖H (h,q,s)‖ ≤ max M 0 := by
    change H (h,q,s) = H (h,q,s₀) at hsame
    rw [hsame]
    have hx : (h,q,s₀) ∈ Icc (0 : ℝ) b ×ˢ (K ×ˢ Icc (0 : ℝ) T) :=
      ⟨hh,hq,Ico_subset_Icc_self hs₀⟩
    have hm := hM (mem_image_of_mem (fun z => ‖H z‖) hx)
    exact hm.trans (le_max_left ..)
  rw [iteratedFDeriv_freeze_wavelength g hg]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, C] using
    mul_le_mul_of_nonneg_right hnorm (pow_nonneg (norm_nonneg L) k)

/-- A smooth periodic factor preserves the wavelength order in every
fixed slow and phase derivative, uniformly on compact slow parameters. -/
theorem exists_uniform_periodic_partialTaylor_bound (f : ℝ × (P × ℝ) → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {K : Set P} (hK : IsCompact K) {b T : ℝ} (hT : 0 < T)
    (hper : ∀ h q, Periodic (fun s => f (h,q,s)) T) (N k : ℕ)
    (hzero : ∀ x, ∀ i ≤ N, iteratedDeriv i (fun h => f (h,x)) 0 = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Icc 0 b, ∀ q ∈ K, ∀ s : ℝ,
      ‖iteratedFDeriv ℝ k (fun x => f (h,x)) (q,s)‖ ≤ C * h ^ (N+1) := by
  obtain ⟨g,hg,hgper,hgval⟩ := exists_smooth_periodic_wavelength_pow_factor f hf hper N hzero
  obtain ⟨C,hC,hCnorm⟩ := exists_uniform_periodic_partial_jet_bound g hg hK (b := b) hT hgper k
  refine ⟨C,hC,fun h hh q hq s => ?_⟩
  have he : (fun x => f (h,x)) = fun x => h ^ (N+1) • g (h,x) := funext (hgval h)
  have hgs : ContDiffAt ℝ k (fun x => g (h,x)) (q,s) :=
    ((hg.comp (contDiff_const.prodMk contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  rw [he, iteratedFDeriv_const_smul_apply' hgs,
    norm_smul, Real.norm_of_nonneg (pow_nonneg hh.1 _), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hCnorm h hh q hq s) (pow_nonneg hh.1 _)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_periodic_partialTaylor_bound

#print axioms PLaplaceGenus.Wolff.exists_uniform_periodic_partial_jet_bound
