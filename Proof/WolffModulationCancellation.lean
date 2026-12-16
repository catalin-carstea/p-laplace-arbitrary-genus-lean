import Proof.WolffParametricProjectedResidual
import Proof.WolffUniformModulationLimit

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem contDiff_parametricComplementaryMoment {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (b θ : ℝ × P → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (N : ℕ) (i : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (parametricComplementaryMoment hp J ℓ Y b θ N i) := by
  let d := profileProductDirections Y
  have hd := profileProductDirections_smooth Y hY
  have hdper := profileProductDirections_periodic Y (period p)
  let V := parametricComplementaryProfile hp J ℓ d b θ N
  have hV := (parametricComplementaryProfile_regular hp J hJ ℓ hℓ d hd hdper b θ hb hθ N).1
  exact contDiff_parametricProjectedResidual hp b θ _ i hb hθ
    (contDiff_parametricProfileResidual p J hJ ℓ hℓ d hd V hV)

set_option maxHeartbeats 2400000 in
set_option linter.deprecated false in
/-- Iterating the coupled transport solves the diagonal projected
cancellation through any finite order for the actual recursive profile.
The solver is used only on the protected slow-coordinate set. -/
theorem exists_modulations_cancel_projected_residual {p : ℝ} (hp : 1 < p)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    {K : Set P}
    (hsolve : ∀ f g : P → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → ContDiff ℝ (⊤ : ℕ∞) g →
      ∃ b θ : P → ℝ, ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
        (∃ C : ℝ, ∀ q, |b q| ≤ C) ∧
        ∀ q ∈ K, modulationTransport Y b θ q = (f q,g q))
    (N S : ℕ) :
    ∃ (J : E → E) (b θ : ℝ × P → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) J ∧ ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧
      (∀ᶠ t : ℝ in 𝓝 0, ∀ q s,
        J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p) ∧
      ∀ q ∈ K, ∀ i : Fin 2, ∀ n ≤ S+1,
        iteratedDeriv n (fun h => parametricComplementaryMoment hp J ℓ Y b θ N i (h,h,q)) 0 = 0 := by
  let G₀ (q : P) := -(modulationC p * ℓ q 0)
  let G₁ (q : P) := -(modulationS p * ℓ q 1)
  have hcoord (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (fun q => ℓ q i) :=
    contDiff_pi.mp hℓ i
  have hG₀ : ContDiff ℝ (⊤ : ℕ∞) G₀ := (contDiff_const.mul (hcoord 0)).neg
  have hG₁ : ContDiff ℝ (⊤ : ℕ∞) G₁ := (contDiff_const.mul (hcoord 1)).neg
  obtain ⟨b₀,θ₀,hb₀,hθ₀,⟨C,hC⟩,hbase⟩ := hsolve G₀ G₁ hG₀ hG₁
  have hLower (q : P) : -C ≤ b₀ q := (abs_le.mp (hC q)).1
  obtain ⟨J,hJ,hAgree⟩ := exists_smooth_flux_for_uniformModulationLimit hp b₀ (-C) hLower
  let Claim (S : ℕ) := ∃ b θ : ℝ × P → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) b ∧ ContDiff ℝ (⊤ : ℕ∞) θ ∧ UniformModulationLimit b b₀ ∧
    ∀ q ∈ K, ∀ i : Fin 2, ∀ n ≤ S+1,
      iteratedDeriv n (fun h => parametricComplementaryMoment hp J ℓ Y b θ N i (h,h,q)) 0 = 0
  have hClaim : Claim S := by
    induction S with
    | zero =>
      let b : ℝ × P → ℝ := b₀ ∘ Prod.snd
      let θ : ℝ × P → ℝ := θ₀ ∘ Prod.snd
      have hbU : UniformModulationLimit b b₀ := fun ε hε =>
        Filter.Eventually.of_forall fun t q => by simpa [b] using hε.le
      have hnear : ∀ q s,
          J =ᶠ[𝓝 (Real.exp (b₀ q) • fastProfileVector hp (s+θ₀ q))] radialPFlux p :=
        (hAgree b θ hbU).self_of_nhds
      refine ⟨b,θ,hb₀.comp contDiff_snd,hθ₀.comp contDiff_snd,hbU,?_⟩
      intro q hq i n hn
      obtain ⟨hz,hd₀,hd₁⟩ := complementaryProfile_moment_zero_and_deriv hp J hJ ℓ hℓ Y hY
        b₀ θ₀ hb₀ hθ₀ hnear N q
      have h0 : parametricComplementaryMoment hp J ℓ Y b θ N i (0,0,q) = 0 := hz i
      have hD₀ :
          deriv (fun h => parametricComplementaryMoment hp J ℓ Y b θ N 0 (h,h,q)) 0 = 0 := by
        have he := congrArg Prod.fst (hbase q hq)
        have hd := hd₀.deriv
        change (modulationTransport Y b₀ θ₀ q).1 = G₀ q at he
        change deriv (fun h => parametricComplementaryMoment hp J ℓ Y b θ N 0 (h,h,q)) 0 =
          (modulationTransport Y b₀ θ₀ q).1 + modulationC p * ℓ q 0 at hd
        rw [hd,he]
        simp [G₀]
      have hD₁ :
          deriv (fun h => parametricComplementaryMoment hp J ℓ Y b θ N 1 (h,h,q)) 0 = 0 := by
        have he := congrArg Prod.snd (hbase q hq)
        have hd := hd₁.deriv
        change (modulationTransport Y b₀ θ₀ q).2 = G₁ q at he
        change deriv (fun h => parametricComplementaryMoment hp J ℓ Y b θ N 1 (h,h,q)) 0 =
          (modulationTransport Y b₀ θ₀ q).2 + modulationS p * ℓ q 1 at hd
        rw [hd,he]
        simp [G₁]
      have hn' : n = 0 ∨ n = 1 := by omega
      rcases hn' with rfl | rfl
      · simpa only [iteratedDeriv_zero] using h0
      · rw [iteratedDeriv_one]
        fin_cases i <;> assumption
    | succ S ih =>
      obtain ⟨b,θ,hb,hθ,hbU,hvan⟩ := ih
      let j := S+1
      have hj : 0 < j := Nat.zero_lt_succ S
      let M (i : Fin 2) (z : ℝ × P) := parametricComplementaryMoment hp J ℓ Y b θ N i (z.1,z.1,z.2)
      have hM (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (M i) :=
        (contDiff_parametricComplementaryMoment hp J hJ ℓ hℓ Y hY b θ hb hθ N i).comp
          (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd))
      let errMode (i : Fin 2) (q : P) := iteratedDeriv (j+1) (fun h => M i (h,q)) 0 / ((j+1).factorial : ℝ)
      have hE (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (errMode i) := by
        have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun q : P => ((0 : ℝ),q)) :=
          contDiff_const.prodMk contDiff_id
        exact (((contDiff_joint_wavelength_deriv _ (hM i) (j+1)).comp hpair)).div_const _
      obtain ⟨u,v,hu,hv,⟨C',hC'⟩,hsolve'⟩ :=
        hsolve (-errMode 0) (-errMode 1) (hE 0).neg (hE 1).neg
      let b' (z : ℝ × P) := b z + z.1^j*u z.2
      let θ' (z : ℝ × P) := θ z + z.1^j*v z.2
      have hb' := hb.add ((contDiff_fst.pow j).mul (hu.comp contDiff_snd))
      have hθ' := hθ.add ((contDiff_fst.pow j).mul (hv.comp contDiff_snd))
      have hbU' : UniformModulationLimit b' b₀ := hbU.add_wavelengthPower hj hC'
      refine ⟨b',θ',hb',hθ',hbU',fun q hq i n hn => ?_⟩
      have hn' : n ≤ j+1 := hn
      have ht := iteratedDeriv_parametricComplementaryMoment_of_perturbation hp J hJ ℓ hℓ Y hY
        b θ (u ∘ Prod.snd) (v ∘ Prod.snd) hb hθ (hu.comp contDiff_snd) (hv.comp contDiff_snd)
        N hj hn' q i (hAgree b θ hbU) (hAgree b' θ' hbU') u v
        (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)
      change iteratedDeriv n (fun h => parametricComplementaryMoment hp J ℓ Y b' θ' N i (h,h,q)) 0 =
        iteratedDeriv n (fun h => M i (h,q)) 0 +
          if n = j+1 then ((j+1).factorial : ℝ) * pickMode i (modulationTransport Y u v q)
          else 0 at ht
      rw [ht]
      by_cases hnEq : n = j+1
      · subst n
        rw [if_pos rfl,hsolve' q hq]
        have hSelect : pickMode i ((-errMode 0) q,(-errMode 1) q) = -errMode i q := by
          fin_cases i <;> rfl
        rw [hSelect]
        dsimp [errMode]
        field_simp
        ring
      · rw [if_neg hnEq, add_zero]
        exact hvan q hq i n (by omega)
  obtain ⟨b,θ,hb,hθ,hbU,h⟩ := hClaim
  exact ⟨J,b,θ,hJ,hb,hθ,hAgree b θ hbU,h⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_modulations_cancel_projected_residual
