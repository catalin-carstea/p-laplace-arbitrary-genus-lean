import Proof.WolffAdaptedFastCoefficientJets
import Proof.WolffParametricPrincipalJets

noncomputable section

open Filter Function Matrix Set
open scoped ContDiff Matrix Topology

namespace PLaplaceGenus.Wolff

section Fast


variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- A periodic principal error with a smooth factor of the wavelength
retains that factor through order three in adapted coordinates. -/
theorem exists_adaptedPrincipalError_scaledThreeJetBound
    (C : ι → ℝ × (E × ℝ) → ℝ) (hC : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (C i))
    (Y : ι → E →L[ℝ] ℝ) {K : Set E} (hK : IsCompact K) {T : ℝ}
    (hT : 0 < T) (hper : ∀ i h q, Periodic (fun s => C i (h,q,s)) T)
    (β : ℝ → E → E) (S : ℝ → Set E)
    {ε : ℝ} (hε : ε ≤ 1)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    {A : ℝ} (hA : 1 ≤ A)
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ContDiffOn ℝ 3 (β h) (S h) ∧
      MapsTo (β h) (S h) K ∧ ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h) x‖ ≤ A)
    (B : ℝ → ι → E → ℝ) (B₀ : ι → ℝ)
    (hread : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i x, x ∈ S h →
      B h i x - B₀ i = h * C i (h, fastPhaseGraph (Y i) h (β h x))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i x, x ∈ S h →
      ∀ n ≤ 3, h^n * ‖iteratedFDeriv ℝ n (fun y => B h i y - B₀ i) x‖ ≤ D * h := by
  obtain ⟨D, hD, hbound⟩ := exists_adaptedFastCoefficient_threeJetBound C hC Y
    (fun _ => K) (fun _ => hK) hT hper (fun h _ => β h) (fun h _ => S h) hε hA
    (fun h hh _ => hS h hh) (fun h hh _ => hβ h hh)
  refine ⟨D, hD, fun h hh i x hx n hn => ?_⟩
  let c : E → ℝ := ((fun y => C i (h,y)) ∘ fastPhaseGraph (Y i) h) ∘ β h
  have hc := hbound h hh i
  have he : (fun y => B h i y - B₀ i) =ᶠ[𝓝 x] fun y => h • c y := by
    filter_upwards [(hS h hh).mem_nhds hx] with y hy
    exact hread h hh i y hy
  have hd : ContDiffAt ℝ n c x :=
    (hc.1.contDiffAt ((hS _ hh).mem_nhds hx)).of_le (by exact_mod_cast hn)
  rw [(he.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_const_smul_apply' hd, norm_smul,
    Real.norm_of_nonneg hh.1.le]
  calc
    _ = h * (h^n * ‖iteratedFDeriv ℝ n c x‖) := by ring
    _ ≤ h * D := mul_le_mul_of_nonneg_left (hc.2 n hn x hx) hh.1.le
    _ = _ := mul_comm ..

end Fast

local notation "E" => EuclideanSpace ℝ (Fin 2)


/-- The actual principal error in an adapted chart retains one power
of wavelength through derivative order three, uniformly when the slow
modulations themselves vary with wavelength. -/
theorem exists_parametricPrincipal_scaledThreeJetBound {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × E → ℝ) (V : ℝ × (ℝ × (E × ℝ)) → ℝ) (Y : Fin 2 → E → E)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V) (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hV₀ : ∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t))
    (hVper : ∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p))
    {K : Set E} (hK : IsCompact K)
    (β : ℝ → E → E) (S : ℝ → Set E)
    {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ContDiffOn ℝ 3 (β h) (S h) ∧
      MapsTo (β h) (S h) K ∧ ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h) x‖ ≤ A) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ h ∈ Ioc (0 : ℝ) η, ∀ i j x, x ∈ S h → ∀ n ≤ 3,
        h^n * ‖iteratedFDeriv ℝ n (fun y =>
          modulatedPrincipalCoefficient hp (b.curry h) (θ.curry h) (V.curry h) Y
            h (β h) y i j - (1 : Mat₂) i j) x‖ ≤ C*h := by
  let W (z : ℝ × ((ℝ × E) × ℝ)) := V (z.2.1.1,z.1,z.2.1.2,z.2.2)
  let X (i : Fin 2) (z : ℝ × E) := ((0 : ℝ), Y i z.2)
  let D := parametricSlowModulationJacobian b θ
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hV.comp
    (contDiff_snd.fst.fst.prodMk (contDiff_fst.prodMk
      (contDiff_snd.fst.snd.prodMk contDiff_snd.snd)))
  have hX (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞) (X i) :=
    contDiff_const.prodMk ((hY i).comp contDiff_snd)
  have hW₀ : W.curry 0 = modulatedLeadingProfile hp b θ := by
    funext z
    exact congrFun (hV₀ z.1.1) (z.1.2,z.2)
  have hWper (h : ℝ) (q : ℝ × E) : Periodic (fun s => W (h,q,s)) (period p) :=
    hVper q.1 h q.2
  obtain ⟨ζ,hζ,c,hc,hper,hread⟩ :=
    exists_modulatedPrincipal_expansion hp b θ W X D hb hθ hW hX
      (contDiff_parametricSlowModulationJacobian b θ hb hθ) hW₀ hWper
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK)
  let η := min ε ζ
  have hηε : η ≤ ε := min_le_left _ _
  have hηζ : η ≤ ζ := min_le_right _ _
  have hdom (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) η) : h ∈ Ioc (0 : ℝ) ε :=
    ⟨hh.1,hh.2.trans hηε⟩
  let d (z : ℝ × (E × ℝ)) : ℝ × ((ℝ × E) × ℝ) := (z.1,(z.1,z.2.1),z.2.2)
  have hd : ContDiff ℝ (⊤ : ℕ∞) d :=
    contDiff_fst.prodMk ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)
  let C (ij : Fin 2 × Fin 2) (z : ℝ × (E × ℝ)) := c (d z) ij.1 ij.2
  let B (h : ℝ) (ij : Fin 2 × Fin 2) (x : E) :=
    modulatedPrincipalCoefficient hp (b.curry h) (θ.curry h) (V.curry h) Y
      h (β h) x ij.1 ij.2
  let y := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hPhase (h : ℝ) (q : E) : fastPhaseGraph y h q = (q,q 1/h) := by
    change (q,h⁻¹ * q 1) = _
    rw [div_eq_mul_inv, mul_comm (q 1)]
  obtain ⟨C₀,hC₀,hBound⟩ := exists_adaptedPrincipalError_scaledThreeJetBound C
    (fun ij => (hc ij.1 ij.2).comp hd) (fun _ => y) hK (period_pos hp)
    (fun ij h q s => congrArg (fun M : Mat₂ => M ij.1 ij.2) (hper h (h,q) s))
    β S (hηε.trans hε₁) (fun h hh => hS h (hdom h hh)) hA
    (fun h hh => hβ h (hdom h hh)) B (fun ij => (1 : Mat₂) ij.1 ij.2) (by
      intro h hh ij x hx
      let q := β h x
      have hq : q ∈ K := (hβ h (hdom h hh)).2.1 hx
      obtain ⟨_,_,_,he⟩ := hread h ⟨hh.1,hh.2.trans hηζ⟩ (h,q)
        ⟨⟨hh.1.le,(hh.2.trans hηε).trans hε₁⟩,hq⟩ (q 1/h)
      let Q := modulatedAdaptedJointJacobian hp θ D (h,(h,q),q 1/h)
      have hQ : Q = modulatedAdaptedJointJacobian hp (θ.curry h)
          (slowModulationJacobian (b.curry h) (θ.curry h)) (h,q,q 1/h) := rfl
      have hCov := adaptedRelativeProfileCovector_enlarged_read hp b θ V Y hV hY h q (q 1/h)
      let A' := euclideanJacobian (fderiv ℝ (radialPFlux p)
        (adaptedRelativeProfileCovector hp b θ W X (h,(h,q),q 1/h)))
      change (Real.sqrt (p-1) * Q.det)⁻¹ • (Q * A' * Qᵀ) - 1 =
        h • c (h,(h,q),q 1/h) at he
      dsimp only [A'] at he
      rw [hCov,hQ] at he
      have hentry := congrArg (fun M : Mat₂ => M ij.1 ij.2) he
      simpa only [B,C,d,modulatedPrincipalCoefficient,hPhase,Matrix.sub_apply,
        Matrix.smul_apply,smul_eq_mul,q,y] using hentry)
  exact ⟨η,lt_min hε hζ,hηε,C₀,hC₀,
    fun h hh i j x hx n hn => hBound h hh (i,j) x hx n hn⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_adaptedPrincipalError_scaledThreeJetBound
#print axioms PLaplaceGenus.Wolff.exists_parametricPrincipal_scaledThreeJetBound
