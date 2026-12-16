import Proof.WolffInverseChartThirdDerivative
import Proof.WolffParametricAdaptedJacobian
import Proof.WolffParametricModulatedHomeomorph

noncomputable section
open Filter Function Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
local notation "matrixOperator" => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)

/-- The inverse of the extended modulated map has uniform scaled jets
through order three over a fixed relatively compact slow window. -/
theorem exists_bounded_parametricModulatedAdaptedHomeomorph {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × E → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    {L : Set E} (hL : IsCompact L)
    (hsupp : ∀ h ∈ Icc (0 : ℝ) 1, ∀ q ∉ L, b (h,q) = 0 ∧ θ (h,q) = 0)
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : U ⊆ K) :
    ∃ ε C : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 1 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) ε,
      ∃ F : E ≃ₜ E,
        (F : E → E) = euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h) ∧
        ContDiff ℝ (⊤ : ℕ∞) (F : E → E) ∧ ContDiff ℝ (⊤ : ℕ∞) (F.symm : E → E) ∧
        ∀ x ∈ F '' U,
          ‖iteratedFDeriv ℝ 1 (F.symm : E → E) x‖ ≤ C ∧
          h * ‖iteratedFDeriv ℝ 2 (F.symm : E → E) x‖ ≤ C ∧
          h^2 * ‖iteratedFDeriv ℝ 3 (F.symm : E → E) x‖ ≤ C := by
  classical
  obtain ⟨r,hr,hr₁,hF⟩ := exists_parametricModulatedAdaptation_homeomorph hp b θ hb hθ hL hsupp
  let F (h : ℝ) : E ≃ₜ E := if hh : h ∈ Ioc (0 : ℝ) r then (hF h hh).choose else Homeomorph.refl E
  have hRead (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) r) :
      (F h : E → E) = euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h) ∧
        ContDiff ℝ (⊤ : ℕ∞) (F h : E → E) ∧ ContDiff ℝ (⊤ : ℕ∞) ((F h).symm : E → E) := by
    have hChosen : F h = (hF h hh).choose := by
      dsimp only [F]
      split
      · rfl
      · rename_i hn
        exact (hn hh).elim
    rw [hChosen]
    exact ⟨funext (hF h hh).choose_spec.1,(hF h hh).choose_spec.2⟩
  let β (h : ℝ) : E → E := (F h).symm
  let S (h : ℝ) := F h '' U
  have hOpen (h : ℝ) : IsOpen (S h) := (F h).isOpenMap _ hU
  have hInv (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) r) :
      EqOn (β h ∘ euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h)) id univ ∧
      EqOn (euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h) ∘ β h) id (S h) := by
    rw [← (hRead h hh).1]
    exact ⟨fun x _ => (F h).symm_apply_apply x,fun x _ => (F h).apply_symm_apply x⟩
  have hMap (h : ℝ) : MapsTo (β h) (S h) (univ ∩ K) := by
    rintro x ⟨y,hy,rfl⟩
    change (F h).symm (F h y) ∈ univ ∩ K
    rw [(F h).symm_apply_apply]
    exact ⟨mem_univ _,hKU hy⟩
  have hSmooth (n : ℕ) (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) r) :
      ContDiffOn ℝ n (euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h)) univ ∧ ContDiffOn ℝ n (β h) (S h) := by
    obtain ⟨he,hf,hi⟩ := hRead h hh
    rw [← he]
    exact ⟨(hf.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn,
      (hi.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn⟩
  obtain ⟨η,d,hη,_,hd,hgap⟩ := exists_det_gap_parametricAdaptedJacobian hp b θ hb hθ hK
  let ε := min r η
  have hε : 0 < ε := lt_min hr hη
  have hε₁ : ε ≤ 1 := (min_le_left ..).trans hr₁
  have hIn (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) : h ∈ Ioc (0 : ℝ) r :=
    ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  let P (z : ℝ × (E × ℝ)) := matrixOperator (parametricAdaptedJacobian hp b θ z)
  have hP : ContDiff ℝ (⊤ : ℕ∞) P :=
    contDiff_matrixOperator (contDiff_parametricAdaptedJacobian hp b θ hb hθ)
  have hper (h : ℝ) (q : E) : Periodic (fun s => P (h,q,s)) (period p) :=
    fun s => congrArg (fun A : Mat₂ => matrixOperator A)
      (periodic_parametricAdaptedJacobian hp b θ h q s)
  have hs (h : ℝ) (q : E) : fastPhaseGraph Y h q = (q,q 1/h) := by
    change (q,h⁻¹ * q 1) = _
    rw [div_eq_mul_inv, mul_comm (q 1)]
  have hread (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) ε) (q : E) :
      fderiv ℝ (euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h)) q =
        P (h,fastPhaseGraph Y h q) := by
    rw [hs]
    exact (hasFDerivAt_parametricAdaptedJacobian hp hh.1.ne' b θ hb hθ q).fderiv
  obtain ⟨A,hA,h₂⟩ := exists_uniform_inverseAdaptedChartJets P hP Y (period_pos hp) hper
    hd hK hε₁ (fun h => euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h)) β
    (fun _ => univ) S (fun h _ => ⟨isOpen_univ,hOpen h⟩)
    (fun h hh => hSmooth 2 h (hIn h hh)) (fun h hh => hInv h (hIn h hh))
    (fun h _ => hMap h) (fun h hh q _ => hread h hh q) (by
      intro h hh q hq
      rw [hs, show P (h,q,q 1/h) = matrixOperator (parametricAdaptedJacobian hp b θ (h,q,q 1/h)) from rfl,
        euclideanJacobian_matrixOperator]
      exact (hgap h ⟨hh.1,hh.2.trans (min_le_right ..)⟩ q hq.2 _).trans (le_abs_self _))
  obtain ⟨M,hM,hjet⟩ := exists_uniform_fastCoefficient_scaledJetBound (ι := Unit)
    (fun _ => P) (fun _ => hP) (fun _ => Y) (fun _ => K) (fun _ => hK)
    (period_pos hp) (fun _ => hper) 2
  let C := max A (M * (3*A^3 + A^4))
  refine ⟨ε,C,hε,hε₁,hA.trans (le_max_left ..),fun h hh =>
    ⟨F h,(hRead h (hIn h hh)).1,(hRead h (hIn h hh)).2.1,(hRead h (hIn h hh)).2.2,
      fun x hx => ?_⟩⟩
  let G := euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h)
  let q := β h x
  have hq := hMap h hx
  have hPread : fderiv ℝ G =ᶠ[𝓝 q] (fun z => P (h,z)) ∘ fastPhaseGraph Y h :=
    Filter.Eventually.of_forall (hread h hh)
  have hG₂ : h * ‖iteratedFDeriv ℝ 2 G q‖ ≤ M := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), (hPread.iteratedFDeriv ℝ 1).self_of_nhds]
    simpa only [pow_one] using hjet h ⟨hh.1,hh.2.trans hε₁⟩ () 1 (by decide) q hq.2
  have h₃ : h^2 * ‖iteratedFDeriv ℝ 3 G q‖ ≤ M := by
    rw [← norm_iteratedFDeriv_fderiv (n := 2), (hPread.iteratedFDeriv ℝ 2).self_of_nhds]
    exact hjet h ⟨hh.1,hh.2.trans hε₁⟩ () 2 le_rfl q hq.2
  obtain ⟨h₁,h₂'⟩ := h₂ h hh x hx
  have h₁' : ‖fderiv ℝ (β h) x‖ ≤ A := by simpa only [norm_iteratedFDeriv_one] using h₁
  have h₃' := inverseChart_scaledJet_three_le isOpen_univ (hOpen h)
    (hSmooth 4 h (hIn h hh)).1 (hSmooth 3 h (hIn h hh)).2
    (hInv h (hIn h hh)).1 (hInv h (hIn h hh)).2 ((hMap h).mono_right inter_subset_left) hx hh.1
    (zero_le_one.trans hA) hM h₁' h₂' hG₂ h₃
  exact ⟨h₁.trans (le_max_left ..),h₂'.trans (le_max_left ..),h₃'.trans (le_max_right ..)⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_bounded_parametricModulatedAdaptedHomeomorph
