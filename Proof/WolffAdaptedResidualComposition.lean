import Proof.WolffFiniteFastResidual
import Proof.WolffScaledResidualTransfer

noncomputable section

open Function Set
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The normalized residual inherits the vanishing order along all the
adapted chart reads, with a common bound through two scaled derivatives. -/
theorem exists_adaptedResidual_scaledJetBound
    (f : ι → ℝ × (E × ℝ) → ℝ) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (Y : ι → E →L[ℝ] ℝ) (U K : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hK : ∀ i, IsCompact (K i)) (hKU : ∀ i, K i ⊆ U i)
    {T : ℝ} (hT : 0 < T) (hper : ∀ i h q, Periodic (fun s => f i (h,q,s)) T)
    (N : ℕ) (hzero : ∀ i q, q ∈ U i → ∀ s d,
      d ≤ N → iteratedDeriv d (fun h => f i (h,q,s)) 0 = 0)
    (β : ℝ → ι → E → E) (S : ℝ → ι → Set E)
    {ε A : ℝ} (hε : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, IsOpen (S h i))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiffOn ℝ 3 (β h i) (S h i) ∧
      MapsTo (β h i) (S h i) (K i) ∧ ∀ x ∈ S h i,
        ‖iteratedFDeriv ℝ 1 (β h i) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h i) x‖ ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      let g := ((fun q => f i (h,q)) ∘ fastPhaseGraph (Y i) h) ∘ β h i
      ContDiffOn ℝ 2 g (S h i) ∧ ∀ n ≤ 2, ∀ x ∈ S h i,
        h^n * ‖iteratedFDeriv ℝ n g x‖ ≤ B * h^(N+1) := by
  obtain ⟨C,hC,hBound⟩ := exists_finite_fastResidual_scaledJetBound f hf Y U K hU hK hKU
    hT hper N 2 hzero
  refine ⟨C*(A+A^2),mul_nonneg hC (add_nonneg (zero_le_one.trans hA) (sq_nonneg _)),?_⟩
  intro h hh i
  let r := (fun q => f i (h,q)) ∘ fastPhaseGraph (Y i) h
  have hr : ContDiff ℝ 3 r :=
    (((hf i).comp (contDiff_const.prodMk contDiff_id)).comp
      (fastPhaseGraph (Y i) h).contDiff).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hs,hmap,hjet⟩ := hβ h hh i
  have hsU : MapsTo (β h i) (S h i) (U i) := hmap.mono_right (hKU i)
  refine ⟨(hr.contDiffOn.comp hs hsU).of_le (by norm_num),fun n hn x hx => ?_⟩
  have he := scaled_jet_comp_inverseChart_le hs hr.contDiffOn (hS h hh i) (hU i)
    hsU hx hh.1 hA (mul_nonneg hC (pow_nonneg hh.1.le _))
    (hjet x hx).1 (hjet x hx).2
    (fun j hj => hBound h ⟨hh.1,hh.2.trans hε⟩ i j hj _ (hmap hx)) n hn
  convert he using 1
  ring

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_adaptedResidual_scaledJetBound
