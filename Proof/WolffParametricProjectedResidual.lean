import Proof.WolffParametricRecursionDifference
import Proof.WolffComplementaryMomentReadout
import Proof.WolffParametricMoment
import Proof.WolffDiagonalTaylor
import Proof.WolffTransportCoframePerturbation

noncomputable section

open Filter Function
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => (ℝ × (ℝ × P))
local notation "X" => (ℝ × (ℝ × (P × ℝ)))

/-- The normalized cell moment with independent wavelength and
auxiliary parameters. -/
def parametricProjectedResidual {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × P → ℝ) (F : X → ℝ) (i : Fin 2) (z : Q) : ℝ :=
  normalizedCellMoment hp (b (z.1,z.2.2)) (θ (z.1,z.2.2))
    (fun s => F (z.1,z.2.1,z.2.2,s)) i

private def parameterSlow (z : Q) : ℝ × P := (z.1,z.2.2)

private def parameterPhase (z : Q × ℝ) : X :=
  (z.1.1,z.1.2.1,z.1.2.2,z.2)

private theorem contDiff_parameterSlow : ContDiff ℝ (⊤ : ℕ∞) (parameterSlow : Q → ℝ × P) :=
  contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)

private theorem contDiff_parameterPhase : ContDiff ℝ (⊤ : ℕ∞) (parameterPhase : Q × ℝ → X) :=
  (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).prodMk
      ((contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd))

theorem contDiff_parametricProjectedResidual {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × P → ℝ) (F : X → ℝ) (i : Fin 2)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) :
    ContDiff ℝ (⊤ : ℕ∞) (parametricProjectedResidual hp b θ F i) := by
  let φ := if i = 0 then profile hp else velocity hp
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    dsimp only [φ]
    split_ifs
    · exact (profile_smooth hp).of_le le_top
    · exact (velocity_smooth hp).of_le le_top
  have hZ : ContDiff ℝ (⊤ : ℕ∞) (fun z : Q =>
      Real.pi * p * Real.exp (b (parameterSlow z)) ^ (p-1)) :=
    contDiff_const.mul
      ((Real.contDiff_exp.comp (hb.comp contDiff_parameterSlow)).rpow_const_of_ne
        (fun z => (Real.exp_pos (b (parameterSlow z))).ne'))
  have hz (z : Q) : Real.pi * p * Real.exp (b (parameterSlow z)) ^ (p-1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero (lt_trans zero_lt_one hp).ne')
      (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne'
  exact (contDiff_shiftedCellMoment hp (θ ∘ parameterSlow) (F ∘ parameterPhase) φ
    (hθ.comp contDiff_parameterSlow) (hF.comp contDiff_parameterPhase) hφ).div hZ hz

/-- The simultaneous changes to the residual, phase and log amplitude
preserve divisibility by the auxiliary power in both cell moments. -/
theorem exists_parametricProjectedResidual_difference {p : ℝ} (hp : 1 < p)
    (F G A : X → ℝ) (b θ u v : ℝ × P → ℝ) (i : Fin 2)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hG : ContDiff ℝ (⊤ : ℕ∞) G)
    (hA : ContDiff ℝ (⊤ : ℕ∞) A)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    {j : ℕ} (hj : 0 < j) (he : ∀ z, F z - G z = z.1^j * A z) :
    let b' (q : ℝ × P) := b q + q.1^j * u q
    let θ' (q : ℝ × P) := θ q + q.1^j * v q
    ∃ W : Q → ℝ, ContDiff ℝ (⊤ : ℕ∞) W ∧ ∀ z,
      parametricProjectedResidual hp b' θ' F i z -
        parametricProjectedResidual hp b θ G i z = z.1^j * W z := by
  intro b' θ'
  let φ := if i = 0 then profile hp else velocity hp
  have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
    dsimp only [φ]
    split_ifs
    · exact (profile_smooth hp).of_le le_top
    · exact (velocity_smooth hp).of_le le_top
  exact exists_normalizedShiftedCellMoment_parametric_difference hp
    (F ∘ parameterPhase) (G ∘ parameterPhase) (A ∘ parameterPhase)
    (b ∘ parameterSlow) (θ ∘ parameterSlow) (u ∘ parameterSlow) (v ∘ parameterSlow) φ
    (hF.comp contDiff_parameterPhase) (hG.comp contDiff_parameterPhase) (hA.comp contDiff_parameterPhase)
    (hb.comp contDiff_parameterSlow) (hθ.comp contDiff_parameterSlow)
    (hu.comp contDiff_parameterSlow) (hv.comp contDiff_parameterSlow) hφ hj
    (fun z => he (parameterPhase z))


/-- The projections of the actual finite complementary profile on each
auxiliary slice. -/
def parametricComplementaryMoment {p : ℝ} (hp : 1 < p)
    (J : E → E) (ℓ : P → Fin 2 → ℝ) (Y : Fin 2 → P → P)
    (b θ : ℝ × P → ℝ) (n : ℕ) (i : Fin 2) : Q → ℝ :=
  let d := profileProductDirections Y
  parametricProjectedResidual hp b θ
    (parametricProfileResidual p J ℓ d (parametricComplementaryProfile hp J ℓ d b θ n)) i

def pickMode (i : Fin 2) (v : ℝ × ℝ) : ℝ := if i = 0 then v.1 else v.2

private theorem contDiff_slowSlice (a : ℝ × P → ℝ)
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) (t : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (a.curry t) :=
  ha.comp (contDiff_const.prodMk contDiff_id)

/-- Adding a slow modulation of auxiliary order (j) to the actual
finite recursion changes diagonal wavelength order (j+1) by precisely
the linear slow transport operator. Earlier coefficients are preserved. -/
theorem iteratedDeriv_parametricComplementaryMoment_of_perturbation
    {p : ℝ} (hp : 1 < p) (J : E → E) (hJ : ContDiff ℝ (⊤ : ℕ∞) J)
    (ℓ : P → Fin 2 → ℝ) (hℓ : ContDiff ℝ (⊤ : ℕ∞) ℓ)
    (Y : Fin 2 → P → P) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (b θ u v : ℝ × P → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (N : ℕ) {j n : ℕ} (hj : 0 < j) (hn : n ≤ j+1)
    (q : P) (i : Fin 2)
    (hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ q s,
      J =ᶠ[𝓝 (Real.exp (b (t,q)) • fastProfileVector hp (s+θ (t,q)))] radialPFlux p)
    (hnear' : ∀ᶠ t : ℝ in 𝓝 0, ∀ q s,
      J =ᶠ[𝓝 (Real.exp (b (t,q)+t^j*u (t,q)) •
        fastProfileVector hp (s+(θ (t,q)+t^j*v (t,q))))] radialPFlux p)
    (ξ phaseFix : P → ℝ)
    (hξ : ∀ᶠ t : ℝ in 𝓝 0, u.curry t = ξ)
    (hω : ∀ᶠ t : ℝ in 𝓝 0, v.curry t = phaseFix) :
    let b' (x : ℝ × P) := b x + x.1^j * u x
    let θ' (x : ℝ × P) := θ x + x.1^j * v x
    iteratedDeriv n (fun h => parametricComplementaryMoment hp J ℓ Y b' θ' N i (h,h,q)) 0 =
      iteratedDeriv n (fun h => parametricComplementaryMoment hp J ℓ Y b θ N i (h,h,q)) 0 +
        if n = j+1 then ((j+1).factorial : ℝ) * pickMode i (modulationTransport Y ξ phaseFix q) else 0 := by
  intro b' θ'
  let d := profileProductDirections Y
  have hd := profileProductDirections_smooth Y hY
  have hdper := profileProductDirections_periodic Y (period p)
  have hb' : ContDiff ℝ (⊤ : ℕ∞) b' := hb.add ((contDiff_fst.pow j).mul hu)
  have hθ' : ContDiff ℝ (⊤ : ℕ∞) θ' := hθ.add ((contDiff_fst.pow j).mul hv)
  let V := parametricComplementaryProfile hp J ℓ d b θ N
  let V' := parametricComplementaryProfile hp J ℓ d b' θ' N
  have hV := (parametricComplementaryProfile_regular hp J hJ ℓ hℓ d hd hdper b θ hb hθ N).1
  have hV' := (parametricComplementaryProfile_regular hp J hJ ℓ hℓ d hd hdper b' θ' hb' hθ' N).1
  obtain ⟨A,hA,heA⟩ := exists_parametricComplementaryProfile_difference hp J hJ ℓ hℓ d hd hdper
    b θ u v hb hθ hu hv N hj
  obtain ⟨D,hD,heD⟩ := exists_parametricProfileResidual_difference p J hJ ℓ hℓ d hd V V' A
    hV hA hj (fun z => by
      have he : V' z - V z = z.1^j * A z := heA z
      exact sub_eq_iff_eq_add'.mp he)
  let F := parametricProfileResidual p J ℓ d V
  let F' := parametricProfileResidual p J ℓ d V'
  have hF := contDiff_parametricProfileResidual p J hJ ℓ hℓ d hd V hV
  have hF' := contDiff_parametricProfileResidual p J hJ ℓ hℓ d hd V' hV'
  obtain ⟨W,hW,heW⟩ := exists_parametricProjectedResidual_difference hp F' F D b θ u v i
    hF' hF hD hb hθ hu hv hj heD
  let atQ (z : ℝ × ℝ) : Q := (z.1,z.2,q)
  have hAtQ : ContDiff ℝ (⊤ : ℕ∞) atQ := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  let B := parametricProjectedResidual hp b θ F i ∘ atQ
  let B' := parametricProjectedResidual hp b' θ' F' i ∘ atQ
  have hB := (contDiff_parametricProjectedResidual hp b θ F i hb hθ hF).comp hAtQ
  have hB' := (contDiff_parametricProjectedResidual hp b' θ' F' i hb' hθ' hF').comp hAtQ
  have hzero : ∀ᶠ t : ℝ in 𝓝 0, B' (t,0) = B (t,0) := by
    filter_upwards [hnear,hnear'] with t ht ht'
    have h₀ := (complementaryProfile_moment_zero_and_deriv hp J hJ ℓ hℓ Y hY
      (b.curry t) (θ.curry t) (contDiff_slowSlice b hb t) (contDiff_slowSlice θ hθ t) ht N q).1 i
    have h₀' := (complementaryProfile_moment_zero_and_deriv hp J hJ ℓ hℓ Y hY
      (b'.curry t) (θ'.curry t) (contDiff_slowSlice b' hb' t) (contDiff_slowSlice θ' hθ' t) ht' N q).1 i
    exact h₀'.trans h₀.symm
  have hfirst : ∀ᶠ t : ℝ in 𝓝 0,
      deriv (fun h => B' (t,h)) 0 - deriv (fun h => B (t,h)) 0 =
        t^j * pickMode i (modulationTransport Y ξ phaseFix q) := by
    filter_upwards [hnear,hnear',hξ,hω] with t ht ht' htu htv
    obtain ⟨_,d₀,d₁⟩ := complementaryProfile_moment_zero_and_deriv hp J hJ ℓ hℓ Y hY
      (b.curry t) (θ.curry t) (contDiff_slowSlice b hb t) (contDiff_slowSlice θ hθ t) ht N q
    obtain ⟨_,d₀',d₁'⟩ := complementaryProfile_moment_zero_and_deriv hp J hJ ℓ hℓ Y hY
      (b'.curry t) (θ'.curry t) (contDiff_slowSlice b' hb' t) (contDiff_slowSlice θ' hθ' t) ht' N q
    have htr := modulationTransport_add_mul Y (b.curry t) (θ.curry t) (u.curry t) (v.curry t) q
      ((contDiff_slowSlice b hb t).differentiable (by simp) _)
      ((contDiff_slowSlice θ hθ t).differentiable (by simp) _)
      ((contDiff_slowSlice u hu t).differentiable (by simp) _)
      ((contDiff_slowSlice v hv t).differentiable (by simp) _) (t^j)
    change modulationTransport Y (b'.curry t) (θ'.curry t) q -
      modulationTransport Y (b.curry t) (θ.curry t) q =
        t^j • modulationTransport Y (u.curry t) (v.curry t) q at htr
    rw [htu,htv] at htr
    fin_cases i
    · rw [show deriv (fun h => B' (t,h)) 0 = _ from d₀'.deriv,
          show deriv (fun h => B (t,h)) 0 = _ from d₀.deriv]
      have he : (modulationTransport Y (b'.curry t) (θ'.curry t) q).1 -
          (modulationTransport Y (b.curry t) (θ.curry t) q).1 =
            t^j * (modulationTransport Y ξ phaseFix q).1 := congrArg Prod.fst htr
      change _ - _ = t^j * (modulationTransport Y ξ phaseFix q).1
      unfold modulationTransport at he ⊢
      linarith
    · rw [show deriv (fun h => B' (t,h)) 0 = _ from d₁'.deriv,
          show deriv (fun h => B (t,h)) 0 = _ from d₁.deriv]
      have he : (modulationTransport Y (b'.curry t) (θ'.curry t) q).2 -
          (modulationTransport Y (b.curry t) (θ.curry t) q).2 =
            t^j * (modulationTransport Y ξ phaseFix q).2 := congrArg Prod.snd htr
      change _ - _ = t^j * (modulationTransport Y ξ phaseFix q).2
      unfold modulationTransport at he ⊢
      linarith
  exact iteratedDeriv_diagonal_difference B' B (W ∘ atQ) hB' hB (hW.comp hAtQ) hj hn _
    (fun t h => heW (t,h,q)) hzero hfirst

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.contDiff_parametricProjectedResidual
#print axioms PLaplaceGenus.Wolff.exists_parametricProjectedResidual_difference

#print axioms PLaplaceGenus.Wolff.iteratedDeriv_parametricComplementaryMoment_of_perturbation
