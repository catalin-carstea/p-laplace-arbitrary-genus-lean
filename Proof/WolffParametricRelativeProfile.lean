import Proof.WolffRelativeProfileAnnulus
import Proof.WolffProfileJetNaturality

noncomputable section
open Function Set
open scoped ContDiff

namespace PLaplaceGenus.Wolff

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Freezing the parameter in the enlarged slow space preserves the two
spatial jet directions and the fast direction. -/
theorem adaptedRelativeProfileCovector_enlarged_read {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (Y : Fin 2 → P → P)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (h : ℝ) (q : P) (s : ℝ) :
    let W (z : ℝ × ((ℝ × P) × ℝ)) := V (z.2.1.1,z.1,z.2.1.2,z.2.2)
    let X (i : Fin 2) (z : ℝ × P) := ((0 : ℝ), Y i z.2)
    adaptedRelativeProfileCovector hp b θ W X (h,(h,q),s) =
      adaptedRelativeProfileCovector hp (b.curry h) (θ.curry h) (V.curry h) Y (h,q,s) := by
  intro W X
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hV.comp
    (contDiff_snd.fst.fst.prodMk (contDiff_fst.prodMk
      (contDiff_snd.fst.snd.prodMk contDiff_snd.snd)))
  have hX (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (X i) :=
    contDiff_const.prodMk ((hY i).comp contDiff_snd)
  let d (z : P × ℝ) : (ℝ × P) × ℝ := ((h,z.1),z.2)
  let L : (P × ℝ) →L[ℝ] ((ℝ × P) × ℝ) :=
    ((0 : (P × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ P ℝ)).prod
      (ContinuousLinearMap.snd ℝ P ℝ)
  have hd (z : P × ℝ) : HasFDerivAt d L z :=
    ((hasFDerivAt_const h z).prodMk (ContinuousLinearMap.fst ℝ P ℝ).hasFDerivAt).prodMk
      (ContinuousLinearMap.snd ℝ P ℝ).hasFDerivAt
  have hD (i : Fin 3) (z : P × ℝ) (_ : z ∈ (univ : Set (P × ℝ))) :
      fderiv ℝ d z (profileProductDirections Y i z) = profileProductDirections X i (d z) := by
    rw [(hd z).fderiv]
    fin_cases i <;> simp [L,d,profileProductDirections,X]
  have hWs : ContDiff ℝ (⊤ : ℕ∞) (W.curry h) := hW.comp (contDiff_const.prodMk contDiff_id)
  have hRead := profileJetOf_comp_eqOn isOpen_univ
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    (profileProductDirections X) (profileProductDirections Y) hD
    (profileProductDirections_smooth X hX) hWs (mem_univ (q,s))
  unfold adaptedRelativeProfileCovector
  exact congrArg (fun jet =>
    ((Real.exp (b (h,q)) * amplitude hp (s + θ (h,q)))⁻¹ : ℝ) • profileJetCovector h jet)
    hRead.symm

/-- A smooth periodic read of the approximate covector for diagonal
wavelength-dependent modulation. -/
theorem exists_parametric_relativeProfileRead {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (Y : Fin 2 → P → P)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hV₀ : ∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t))
    (hVper : ∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p))
    {K : Set P} (hK : IsCompact K) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ A : ℝ × (P × ℝ) → E,
      ContDiff ℝ (⊤ : ℕ∞) A ∧
      (∀ h q, Periodic (fun s => A (h,q,s)) (period p)) ∧
      (∀ h q s, A (h,q,s) =
        adaptedRelativeProfileCovector hp (b.curry h) (θ.curry h) (V.curry h) Y (h,q,s)) ∧
      ∀ h ∈ Icc (0 : ℝ) ε, ∀ q ∈ K, ∀ s, (1/2 : ℝ) ≤ ‖A (h,q,s)‖ ∧ ‖A (h,q,s)‖ ≤ 3/2 := by
  let W (z : ℝ × ((ℝ × P) × ℝ)) := V (z.2.1.1,z.1,z.2.1.2,z.2.2)
  let X (i : Fin 2) (z : ℝ × P) := ((0 : ℝ), Y i z.2)
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hV.comp
    (contDiff_snd.fst.fst.prodMk (contDiff_fst.prodMk
      (contDiff_snd.fst.snd.prodMk contDiff_snd.snd)))
  have hX (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (X i) := contDiff_const.prodMk ((hY i).comp contDiff_snd)
  have hW₀ : W.curry 0 = modulatedLeadingProfile hp b θ := by
    funext z
    exact congrFun (hV₀ z.1.1) (z.1.2,z.2)
  have hWper (h : ℝ) (q : ℝ × P) : Periodic (fun s => W (h,q,s)) (period p) :=
    hVper q.1 h q.2
  obtain ⟨r,hr,hAnn⟩ := exists_relativeProfile_annulus hp b θ W X hb hθ hW hX hW₀ hWper
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK)
  let R := adaptedRelativeProfileCovector hp b θ W X
  let A (z : ℝ × (P × ℝ)) := R (z.1,(z.1,z.2.1),z.2.2)
  have hA : ContDiff ℝ (⊤ : ℕ∞) A :=
    (contDiff_adaptedRelativeProfileCovector hp b θ W X hb hθ hW hX).comp
      (contDiff_fst.prodMk ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd))
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right ..,A,hA,
    fun h q => periodic_adaptedRelativeProfileCovector hp b θ W X hWper h (h,q),?_,?_⟩
  · exact adaptedRelativeProfileCovector_enlarged_read hp b θ V Y hV hY
  · intro h hh q hq s
    exact hAnn h ⟨hh.1,hh.2.trans (min_le_left ..)⟩ (h,q)
      ⟨⟨hh.1,hh.2.trans (min_le_right ..)⟩,hq⟩ s

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametric_relativeProfileRead
