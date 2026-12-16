import Proof.WolffCellResidualFactor
import Proof.WolffModulationCancellation

noncomputable section

open Filter Function Set
open scoped ContDiff BigOperators Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem isCellMode_sum {p : ℝ} (hp : 1 < p) (s : Finset ℕ)
    (F : ℕ → ℝ → ℝ) (hF : ∀ n ∈ s, IsCellMode hp (F n)) :
    IsCellMode hp (fun x => ∑ n ∈ s, F n x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact IsCellMode.zero hp
  | insert k s hk ih =>
    have ha := hF k (Finset.mem_insert_self _ _)
    have hb := ih (fun n hn => hF n (Finset.mem_insert_of_mem hn))
    simpa only [Finset.sum_insert hk, Pi.add_def] using ha.add hb

private theorem iteratedDeriv_mul_of_vanishing (f g : ℝ → ℝ)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (n : ℕ) (hz : ∀ i ≤ n, iteratedDeriv i g 0 = 0) :
    iteratedDeriv n (fun t => f t * g t) 0 = 0 := by
  have hn : (n : ℕ∞ω) ≤ (⊤ : ℕ∞) := WithTop.coe_le_coe.mpr le_top
  rw [iteratedDeriv_fun_mul (hf.of_le hn).contDiffAt (hg.of_le hn).contDiffAt]
  apply Finset.sum_eq_zero
  intro i _
  rw [hz _ (Nat.sub_le _ _), mul_zero]

set_option linter.deprecated false in
/-- Cancellation of the two normalized moments of the actual complementary
recursion yields the full pointwise wavelength jet in the physical phase. -/
theorem iteratedDeriv_parametricResidual_diagonal_eq_zero {p : ℝ} (hp : 1 < p)
    (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (b θ : ℝ × P → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (N : ℕ) (q : P)
    (hNear : ∀ᶠ t : ℝ in 𝓝 0, ∀ q s,
      J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p)
    (hM : ∀ i : Fin 2, ∀ n ≤ N, iteratedDeriv n
      (fun h => parametricComplementaryMoment hp J ℓ Y b θ N i (h,h,q)) 0 = 0) :
    let d := profileProductDirections Y
    let V := parametricComplementaryProfile hp J ℓ d b θ N
    let F := parametricProfileResidual p J ℓ d V
    ∀ s n, n ≤ N → iteratedDeriv n (fun h => F (h,h,q,s)) 0 = 0 := by
  intro d V F
  have hd := profileProductDirections_smooth Y hY
  have hdper := profileProductDirections_periodic Y (period p)
  have hphase := congrFun (profileProductDirections_fast Y)
  obtain ⟨hV,hVp⟩ := parametricComplementaryProfile_regular hp J hJ ℓ hℓ d hd hdper b θ hb hθ N
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    contDiff_parametricProfileResidual p J hJ ℓ hℓ d hd V hV
  have hP (t h : ℝ) : Periodic (fun s => F (t,h,q,s)) (period p) :=
    jointProfileResidual_periodic p (period p) J ℓ d hdper (V.curry t) (hVp t) h q
  let Q (t : ℝ) : ℝ × P := (t,q)
  let U (z : ℝ × (ℝ × ℝ)) := F (z.2.1,z.1,q,z.2.2-θ (Q z.2.1))
  have hQ : ContDiff ℝ (⊤ : ℕ∞) Q := contDiff_id.prodMk contDiff_const
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := by
    have ht : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (ℝ × ℝ) => z.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × (ℝ × ℝ) => z.2.2-θ (Q z.2.1)) :=
      (contDiff_snd.comp contDiff_snd).sub (hθ.comp (hQ.comp ht))
    exact hF.comp (ht.prodMk (contDiff_fst.prodMk (contDiff_const.prodMk hs)))
  have hTaylor : ∀ᶠ t : ℝ in 𝓝 0, IsCellMode hp
      (fun s => jointWavelengthTaylor U N (t,t,s)) := by
    filter_upwards [hNear] with t ht
    let bₜ := b.curry t
    let θₜ := θ.curry t
    let Vₜ := V.curry t
    let Fₜ := F.curry t
    have hbₜ : ContDiff ℝ (⊤ : ℕ∞) bₜ := hb.comp (contDiff_const.prodMk contDiff_id)
    have hθₜ : ContDiff ℝ (⊤ : ℕ∞) θₜ := hθ.comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨_,_,hv₀,hspan,_⟩ := complementaryProfileRecursion_specification
      hp J hJ ℓ hℓ d hd hphase hdper bₜ θₜ hbₜ hθₜ ht N
    unfold jointWavelengthTaylor
    apply isCellMode_sum hp
    intro n hn
    have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hterm : IsCellMode hp (fun s => wavelengthCoefficient Fₜ n (q,s-θₜ q)) := by
      by_cases hz : n = 0
      · subst n
        have hzero (s : ℝ) : wavelengthCoefficient Fₜ 0 (q,s-θₜ q) = 0 :=
          wavelengthCoefficient_zero_of_leading hp J (hJ.differentiable (by simp)) ℓ d
            hphase hbₜ hθₜ Vₜ hv₀ q _ (ht q)
        rw [show (fun s => wavelengthCoefficient Fₜ 0 (q,s-θₜ q)) = 0 from funext hzero]
        exact IsCellMode.zero hp
      · obtain ⟨a,c,he⟩ := hspan n (Nat.pos_of_ne_zero hz) hnN
        refine ⟨a q,c q,fun s => ?_⟩
        change wavelengthCoefficient Fₜ n (q,s-θₜ q) = _
        change wavelengthCoefficient (jointProfileResidual p J ℓ d
          (complementaryProfileRecursion hp J ℓ d bₜ θₜ N)) n (q,s-θₜ q) = _
        rw [he q (s-θₜ q), sub_add_cancel]
    exact hterm.const_mul (t^n)
  let K (h : ℝ) := Real.pi * p * Real.exp (b (Q h)) ^ (p-1)
  have hK : ContDiff ℝ (⊤ : ℕ∞) K := contDiff_const.mul
    ((Real.contDiff_exp.comp (hb.comp hQ)).rpow_const_of_ne (fun _ => (Real.exp_pos _).ne'))
  have hKne (h : ℝ) : K h ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero (lt_trans zero_lt_one hp).ne')
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  let M (i : Fin 2) (h : ℝ) := parametricComplementaryMoment hp J ℓ Y b θ N i (h,h,q)
  have hMd (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (M i) :=
    (contDiff_parametricComplementaryMoment hp J hJ ℓ hℓ Y hY b θ hb hθ N i).comp
      (contDiff_id.prodMk (contDiff_id.prodMk contDiff_const))
  have hread (u : ℝ → ℝ) (hu : Periodic u (period p)) (h : ℝ) :
      shiftedCellPair hp (θ (Q h)) (fun s => F (h,h,q,s)) (fun s => u (s+θ (Q h))) =
        cellPair hp (fun s => U (h,h,s)) u := by
    have hper : Periodic (fun s => U (h,h,s)) (period p) := by
      intro s
      change F (h,h,q,s+period p-θ (Q h)) = F (h,h,q,s-θ (Q h))
      rw [add_sub_right_comm]
      exact hP h h _
    have he : (fun s => U (h,h,s+θ (Q h))) = fun s => F (h,h,q,s) := by
      funext s
      simp only [U, add_sub_cancel_right]
    simpa only [he] using shiftedCellPair_translate hp (θ (Q h)) _ u hper hu
  have h₀ : (fun h => cellPair hp (fun s => U (h,h,s)) (profile hp)) = fun h => K h * M 0 h := by
    funext h
    rw [← hread _ (profile_periodic hp)]
    have he : M 0 h =
        shiftedCellPair hp (θ (Q h)) (fun s => F (h,h,q,s)) (fun s => profile hp (s+θ (Q h))) / K h := by
      unfold M parametricComplementaryMoment parametricProjectedResidual normalizedCellMoment
      rfl
    rw [he]
    field_simp [hKne h]
  have h₁ : (fun h => cellPair hp (fun s => U (h,h,s)) (velocity hp)) = fun h => K h * M 1 h := by
    funext h
    rw [← hread _ (velocity_periodic hp)]
    have he : M 1 h =
        shiftedCellPair hp (θ (Q h)) (fun s => F (h,h,q,s)) (fun s => velocity hp (s+θ (Q h))) / K h := by
      unfold M parametricComplementaryMoment parametricProjectedResidual normalizedCellMoment
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [if_neg h10]
      rfl
    rw [he]
    field_simp [hKne h]
  have hz₀ : ∀ n ≤ N, iteratedDeriv n
      (fun h => cellPair hp (fun s => U (h,h,s)) (profile hp)) 0 = 0 := by
    intro n hn
    rw [h₀]
    exact iteratedDeriv_mul_of_vanishing K (M 0) hK (hMd 0) n
      (fun i hi => hM 0 i (le_trans hi hn))
  have hz₁ : ∀ n ≤ N, iteratedDeriv n
      (fun h => cellPair hp (fun s => U (h,h,s)) (velocity hp)) 0 = 0 := by
    intro n hn
    rw [h₁]
    exact iteratedDeriv_mul_of_vanishing K (M 1) hK (hMd 1) n
      (fun i hi => hM 1 i (le_trans hi hn))
  obtain ⟨R,hR,he⟩ := exists_full_cellResidual_factor hp U hU N hTaylor hz₀ hz₁
  intro s n hn
  let G (h : ℝ) := R (h,s+θ (Q h))
  have hG : ContDiff ℝ (⊤ : ℕ∞) G :=
    hR.comp (contDiff_id.prodMk (contDiff_const.add (hθ.comp hQ)))
  have heq : (fun h => F (h,h,q,s)) =ᶠ[𝓝 0] fun h => G h * h^(N+1) := by
    filter_upwards [he] with h hh
    simpa only [U, add_sub_cancel_right, G, mul_comm (h^(N+1))] using hh (s+θ (Q h))
  rw [heq.iteratedDeriv_eq n]
  apply iteratedDeriv_mul_of_vanishing G _ hG (contDiff_id.pow _)
  intro i hi
  change iteratedDeriv i (fun h : ℝ => h^(N+1)) 0 = 0
  rw [iteratedDeriv_fun_pow_zero, if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le (hi.trans hn)))]
  exact Nat.cast_zero

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.iteratedDeriv_parametricResidual_diagonal_eq_zero
