import Proof.WolffUniformFastCoefficient
import Proof.WolffScaledThirdJetTransfer

noncomputable section
open Function Set
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- A finite family of smooth periodic coefficient reads has bounded
scaled jets through order three in the actual adapted coordinates. -/
theorem exists_adaptedFastCoefficient_threeJetBound
    (f : ι → ℝ × (E × ℝ) → F) (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i))
    (Y : ι → E →L[ℝ] ℝ) (K : ι → Set E) (hK : ∀ i, IsCompact (K i))
    {T : ℝ} (hT : 0 < T) (hper : ∀ i h q, Periodic (fun s => f i (h,q,s)) T)
    (β : ℝ → ι → E → E) (S : ℝ → ι → Set E)
    {ε A : ℝ} (hε : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, IsOpen (S h i))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiffOn ℝ 3 (β h i) (S h i) ∧
      MapsTo (β h i) (S h i) (K i) ∧ ∀ x ∈ S h i,
        ‖iteratedFDeriv ℝ 1 (β h i) x‖ ≤ A ∧
        h * ‖iteratedFDeriv ℝ 2 (β h i) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h i) x‖ ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i,
      let g := ((fun q => f i (h,q)) ∘ fastPhaseGraph (Y i) h) ∘ β h i
      ContDiffOn ℝ 3 g (S h i) ∧ ∀ n ≤ 3, ∀ x ∈ S h i,
        h^n * ‖iteratedFDeriv ℝ n g x‖ ≤ B := by
  obtain ⟨C,hC,hBound⟩ := exists_uniform_fastCoefficient_scaledJetBound f hf Y K hK hT hper 3
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  refine ⟨C*(A+3*A^2+A^3),by positivity,?_⟩
  intro h hh i
  let r := (fun q => f i (h,q)) ∘ fastPhaseGraph (Y i) h
  have hr : ContDiff ℝ 3 r :=
    (((hf i).comp (contDiff_const.prodMk contDiff_id)).comp
      (fastPhaseGraph (Y i) h).contDiff).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hs,hmap,hjet⟩ := hβ h hh i
  have hmaps : MapsTo (β h i) (S h i) univ := fun _ _ => mem_univ _
  refine ⟨hr.contDiffOn.comp hs hmaps,fun n hn x hx => ?_⟩
  exact scaled_threeJet_comp_inverseChart_le hs hr.contDiffOn (hS h hh i) isOpen_univ
    hmaps hx hh.1 hA hC (hjet x hx).1 (hjet x hx).2.1 (hjet x hx).2.2
    (fun j hj => hBound h ⟨hh.1,hh.2.trans hε⟩ i j hj _ (hmap hx)) hn

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_adaptedFastCoefficient_threeJetBound
