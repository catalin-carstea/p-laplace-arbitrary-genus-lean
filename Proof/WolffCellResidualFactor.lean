import Proof.WolffCellModeProjection
import Proof.WolffProjectedMomentExpansion

noncomputable section

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

private theorem contDiff_cellPair_family {p : ℝ} (hp : 1 < p)
    (U : ℝ × ℝ → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (u : ℝ → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    ContDiff ℝ (⊤ : ℕ∞) (fun h => cellPair hp (fun s => U (h,s)) u) := by
  simpa only [shiftedCellPair, cellPair, add_zero] using
    contDiff_shiftedCellMoment hp (fun _ : ℝ => 0) U u contDiff_const hU hu

private theorem contDiff_normalized_family {p : ℝ} (hp : 1 < p)
    (U : ℝ × ℝ → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ => normalized hp (fun s => U (z.1,s)) z.2) := by
  have h₀ := contDiff_cellPair_family hp U hU _ ((profile_smooth hp).of_le le_top)
  have h₁ := contDiff_cellPair_family hp U hU _ ((velocity_smooth hp).of_le le_top)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun h => projectionA hp (fun s => U (h,s))) :=
    ((h₀.mul contDiff_const).sub (h₁.mul contDiff_const)).div_const _
  have hB : ContDiff ℝ (⊤ : ℕ∞) (fun h => projectionB hp (fun s => U (h,s))) :=
    ((h₁.mul contDiff_const).sub (h₀.mul contDiff_const)).div_const _
  exact (hU.sub ((hA.comp contDiff_fst).mul
    (((profile_smooth hp).of_le le_top).comp contDiff_snd))).sub
    ((hB.comp contDiff_fst).mul (((velocity_smooth hp).of_le le_top).comp contDiff_snd))

private theorem exists_scalar_wavelength_factor (m : ℝ → ℝ)
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (N : ℕ)
    (hz : ∀ n ≤ N, iteratedDeriv n m 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ h, m h = h^(N+1) * g h := by
  let M (z : ℝ × ℝ) := m z.1
  obtain ⟨G,hG,he⟩ := exists_smooth_wavelength_pow_factor M (hm.comp contDiff_fst) N
    (fun _ n hn => hz n hn)
  exact ⟨fun h => G (h,0), hG.comp (contDiff_id.prodMk contDiff_const), fun h => he h 0⟩

/-- In the fixed phase coordinate, the finite frozen Taylor polynomial
is in the two-mode span. Cancellation of the diagonal moments then
forces a smooth factor of the first omitted wavelength order in the
entire diagonal residual. -/
theorem exists_full_cellResidual_factor {p : ℝ} (hp : 1 < p)
    (F : ℝ × (ℝ × ℝ) → ℝ) (hF : ContDiff ℝ (⊤ : ℕ∞) F) (N : ℕ)
    (hTaylor : ∀ᶠ t : ℝ in 𝓝 0, IsCellMode hp
      (fun s => jointWavelengthTaylor F N (t,t,s)))
    (h₀ : ∀ n ≤ N,
      iteratedDeriv n (fun h => cellPair hp (fun s => F (h,h,s)) (profile hp)) 0 = 0)
    (h₁ : ∀ n ≤ N,
      iteratedDeriv n (fun h => cellPair hp (fun s => F (h,h,s)) (velocity hp)) 0 = 0) :
    ∃ R : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) R ∧
      ∀ᶠ h : ℝ in 𝓝 0, ∀ s, F (h,h,s) = h^(N+1) * R (h,s) := by
  let diag (z : ℝ × ℝ) := (z.1,z.1,z.2)
  have hdiag : ContDiff ℝ (⊤ : ℕ∞) diag :=
    contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd)
  obtain ⟨G,hG,he⟩ := exists_joint_wavelength_taylor_expansion F hF N
  let H := F ∘ diag
  let V := G ∘ diag
  have hH := hF.comp hdiag
  have hV := hG.comp hdiag
  have h0smooth := contDiff_cellPair_family hp H hH _ ((profile_smooth hp).of_le le_top)
  have h1smooth := contDiff_cellPair_family hp H hH _ ((velocity_smooth hp).of_le le_top)
  obtain ⟨m₀,hm₀,hval₀⟩ := exists_scalar_wavelength_factor _ h0smooth N h₀
  obtain ⟨m₁,hm₁,hval₁⟩ := exists_scalar_wavelength_factor _ h1smooth N h₁
  let A (h : ℝ) := (m₀ h * cellPair hp (velocity hp) (velocity hp) -
    m₁ h * cellPair hp (profile hp) (velocity hp)) / gramDet hp
  let B (h : ℝ) := (m₁ h * cellPair hp (profile hp) (profile hp) -
    m₀ h * cellPair hp (profile hp) (velocity hp)) / gramDet hp
  have hA : ContDiff ℝ (⊤ : ℕ∞) A := ((hm₀.mul contDiff_const).sub (hm₁.mul contDiff_const)).div_const _
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := ((hm₁.mul contDiff_const).sub (hm₀.mul contDiff_const)).div_const _
  let R (z : ℝ × ℝ) := normalized hp (fun s => V (z.1,s)) z.2 +
    A z.1 * profile hp z.2 + B z.1 * velocity hp z.2
  have hR : ContDiff ℝ (⊤ : ℕ∞) R :=
    ((contDiff_normalized_family hp V hV).add ((hA.comp contDiff_fst).mul
      (((profile_smooth hp).of_le le_top).comp contDiff_snd))).add
    ((hB.comp contDiff_fst).mul (((velocity_smooth hp).of_le le_top).comp contDiff_snd))
  refine ⟨R,hR,?_⟩
  filter_upwards [hTaylor] with h ht
  let T (s : ℝ) := jointWavelengthTaylor F N (h,h,s)
  have heq : (fun s => H (h,s)) = fun s => T s + h^(N+1) * V (h,s) :=
    funext fun s => he h (h,s)
  have hv : Continuous (fun s => V (h,s)) := hV.continuous.comp (continuous_const.prodMk continuous_id)
  have hnorm : normalized hp (fun s => H (h,s)) =
      fun s => h^(N+1) * normalized hp (fun s => V (h,s)) s := by
    rw [heq]
    exact normalized_add_mode_mul hp T _ _ ht hv
  have ha : projectionA hp (fun s => H (h,s)) = h^(N+1) * A h := by
    unfold projectionA A
    rw [hval₀ h, hval₁ h]
    ring
  have hb : projectionB hp (fun s => H (h,s)) = h^(N+1) * B h := by
    unfold projectionB B
    rw [hval₀ h, hval₁ h]
    ring
  intro s
  have hs := congrFun hnorm s
  change H (h,s) - projectionA hp (fun t => H (h,t)) * profile hp s -
    projectionB hp (fun t => H (h,t)) * velocity hp s =
      h^(N+1) * normalized hp (fun t => V (h,t)) s at hs
  rw [ha,hb] at hs
  change H (h,s) = _
  dsimp only [R]
  linear_combination hs

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_full_cellResidual_factor
