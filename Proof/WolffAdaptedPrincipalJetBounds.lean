import Proof.WolffUniformFastCoefficient
import Proof.WolffScaledResidualTransfer

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- A periodic principal error with a smooth factor of the wavelength
retains that factor through the scaled derivatives in adapted coordinates. -/
theorem exists_adaptedPrincipalError_scaledJetBound
    (C : ι → ℝ × (E × ℝ) → ℝ) (hC : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (C i))
    (Y : ι → E →L[ℝ] ℝ) {K : Set E} (hK : IsCompact K) {T : ℝ}
    (hT : 0 < T) (hper : ∀ i h q, Periodic (fun s => C i (h,q,s)) T)
    (β : ℝ → E → E) (S : ℝ → Set E)
    {ε : ℝ} (hε : ε ≤ 1)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    {A : ℝ} (hA : 1 ≤ A)
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ContDiffOn ℝ 3 (β h) (S h) ∧
      MapsTo (β h) (S h) K ∧ ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A)
    (B : ℝ → ι → E → ℝ) (B₀ : ι → ℝ)
    (hread : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i x, x ∈ S h →
      B h i x - B₀ i = h * C i (h, fastPhaseGraph (Y i) h (β h x))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i x, x ∈ S h →
      ∀ n ≤ 2, h^n * ‖iteratedFDeriv ℝ n (fun y => B h i y - B₀ i) x‖ ≤ D * h := by
  obtain ⟨D,hD,hbound⟩ := exists_uniform_fastCoefficient_scaledJetBound C hC Y
    (fun _ => K) (fun _ => hK) hT hper 2
  let D' := D * (A + A^2)
  have hD' : 0 ≤ D' := mul_nonneg hD (add_nonneg (zero_le_one.trans hA) (sq_nonneg _))
  refine ⟨D',hD',fun h hh i x hx n hn => ?_⟩
  let c : E → ℝ := (fun y => C i (h,y)) ∘ fastPhaseGraph (Y i) h
  have hc : ContDiff ℝ 3 c :=
    (((hC i).comp (contDiff_const.prodMk contDiff_id)).comp
      (fastPhaseGraph (Y i) h).contDiff).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨hβdiff,hβmap,hβbound⟩ := hβ h hh
  have hh₁ : h ∈ Ioc (0 : ℝ) 1 := ⟨hh.1,hh.2.trans hε⟩
  have hcomp := scaled_jet_comp_inverseChart_le hβdiff hc.contDiffOn (hS h hh)
    isOpen_univ (fun _ _ => mem_univ _) hx hh.1 hA hD
    (hβbound x hx).1 (hβbound x hx).2 (fun k hk => hbound h hh₁ i k hk _ (hβmap hx)) n hn
  have he : (fun y => B h i y - B₀ i) =ᶠ[𝓝 x] fun y => h • (c ∘ β h) y := by
    filter_upwards [(hS h hh).mem_nhds hx] with y hy
    exact hread h hh i y hy
  have hd : ContDiffAt ℝ n (c ∘ β h) x :=
    (hc.contDiffAt.comp x (hβdiff.contDiffAt ((hS h hh).mem_nhds hx))).of_le
      (by exact_mod_cast hn.trans (by decide : 2 ≤ 3))
  rw [(he.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_const_smul_apply' hd, norm_smul,
    Real.norm_of_nonneg hh.1.le]
  calc
    _ = h * (h^n * ‖iteratedFDeriv ℝ n (c ∘ β h) x‖) := by ring
    _ ≤ h * D' := mul_le_mul_of_nonneg_left hcomp hh.1.le
    _ = _ := mul_comm ..

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_adaptedPrincipalError_scaledJetBound
