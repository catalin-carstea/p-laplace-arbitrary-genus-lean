import GNIntegrateRunge
import GNPrivateLoops

/-!
# Gunning–Narasimhan E5: the line-integral period map of smooth-piece loops

* `exists_lineFunctional`: along a smooth curve in a compact `K`, `f ↦ ∫_c f θ` is a continuous
  real linear functional on `C(K, ℂ)`, equal to the line integral of `g θ` when `f = g|K`.
* `exists_periodMap_of_smoothPieces`: for a holomorphic `1`-form `θ` and based loops which are
  concatenations of smooth pieces inside `K`, a continuous real linear
  `P : C(K, ℂ) → ℂ^ι` computes the periods of `e^h θ` from `e^h|K`, for holomorphic `h`
  (`pathClassIntegral_concat_smoothPieces`). This discharges the period-identification
  hypothesis of `GNChain.P5Reduced`.
* `GNChain.P5LineSeed` / `GNChain.p5Reduced_of_p5LineSeed` / `GNChain.immersion_of_P3_P5LineSeed`:
  premise P5 reduced to smooth-piece generating loops in a compact `K`, the Runge premise
  `RungeOn` on `K` (P5') and an exponential seed for the line-integral period map.
-/

noncomputable section
open Set Function Filter Topology TauCeti MeasureTheory
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

/-- The line integral `f ↦ ∫_c f θ` along a smooth curve `c` with values in a compact `K` is a
continuous real linear functional on `C(K, ℂ)`. -/
theorem exists_lineFunctional {θ : RoughForm I₂ X ℂ 1} (hθ : IsSmoothForm I₂ ∞ θ) {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ) I₂ ∞ c) (K : Set X) [CompactSpace K] (hcK : ∀ t, c t ∈ K) :
    ∃ Λ : C(K, ℂ) →L[ℝ] ℂ, ∀ (g : X → ℂ) (f : C(K, ℂ)), (∀ k : K, f k = g k) →
      Λ f = pathIntegral (fun q => g q • θ q) c 0 1 := by
  set w : ℝ → ℂ := fun t => θ (c t) fun _ => Manifold.curveVelocity I₂ c t
  have hw : Continuous w :=
    (hθ.of_le (by simp)).continuous_apply_curveVelocity (hc.of_le (by simp))
  have hcc : Continuous fun t => (⟨c t, hcK t⟩ : K) := hc.continuous.subtype_mk _
  have hint (f : C(K, ℂ)) : Continuous fun t => f ⟨c t, hcK t⟩ * w t :=
    (f.continuous.comp hcc).mul hw
  let Λ₀ : C(K, ℂ) →ₗ[ℝ] ℂ :=
    { toFun := fun f => ∫ t in (0 : ℝ)..1, f ⟨c t, hcK t⟩ * w t
      map_add' := fun f g => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact intervalIntegral.integral_add ((hint f).intervalIntegrable 0 1)
          ((hint g).intervalIntegrable 0 1)
      map_smul' := fun r f => by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_mul_assoc]
        exact intervalIntegral.integral_smul r _ }
  let Λ := Λ₀.mkContinuous (∫ t in (0 : ℝ)..1, ‖w t‖) fun f => by
    change ‖∫ t in (0 : ℝ)..1, f ⟨c t, hcK t⟩ * w t‖ ≤ _
    calc ‖∫ t in (0 : ℝ)..1, f ⟨c t, hcK t⟩ * w t‖
        ≤ ∫ t in (0 : ℝ)..1, ‖f ⟨c t, hcK t⟩ * w t‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, ‖f‖ * ‖w t‖ := by
          apply intervalIntegral.integral_mono_on zero_le_one
          · exact ((hint f).norm).intervalIntegrable 0 1
          · exact (continuous_const.mul hw.norm).intervalIntegrable 0 1
          · intro t _
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
      _ = (∫ t in (0 : ℝ)..1, ‖w t‖) * ‖f‖ := by
          rw [intervalIntegral.integral_const_mul, mul_comm]
  refine ⟨Λ, fun g f hfg => ?_⟩
  change ∫ t in (0 : ℝ)..1, f ⟨c t, hcK t⟩ * w t = _
  rw [pathIntegral_def]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hfg]
  rfl

omit [ChartedSpace EM X] [IsManifold I₂ ∞ X] in
/-- Each piece of a concatenation lies in the range of the concatenation. -/
theorem range_subset_range_concat {n : ℕ} (z : Fin (n + 1) → X)
    (Q : (k : Fin n) → Path (z k.castSucc) (z k.succ)) (k : Fin n) :
    range (Q k) ⊆ range (Path.concat z Q) := by
  induction n with
  | zero => exact k.elim0
  | succ n ih =>
    have h : range (Path.concat z Q) = range ((Path.concat (z ∘ Fin.castSucc)
        fun k => Q k.castSucc).trans (Q (Fin.last n))) := by
      rw [Path.concat_succ]
      rfl
    rw [h, Path.trans_range]
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · exact (ih (z ∘ Fin.castSucc) (fun k => Q k.castSucc) j).trans subset_union_left
    · exact subset_union_right

omit [ChartedSpace EM X] [IsManifold I₂ ∞ X] in
theorem extend_mem_range {a b : X} (p : Path a b) (t : ℝ) : p.extend t ∈ range p :=
  ⟨projIcc 0 1 zero_le_one t, rfl⟩

/-- **The line-integral period map** of smooth-piece loops. For a holomorphic `1`-form `θ`
(with `J² = -1`) and based loops `γ_i` that are concatenations of smooth pieces inside a
compact `K`, there is a continuous real linear `P : C(K, ℂ) → ℂ^ι` computing, from `e^h|K`,
the periods of `e^h θ` on the `γ_i` for every holomorphic `h`. -/
theorem exists_periodMap_of_smoothPieces [T2Space X] {Jf : X → EM →L[ℝ] EM}
    (hJ : ∀ q v, Jf q (Jf q v) = -v) {θ : RoughForm I₂ X ℂ 1}
    (hθ : IsHolomorphicOneForm Jf θ) {ι : Type*} [Fintype ι] {o : X} (γ : ι → Path o o)
    (hγ : ∀ i, PeriodTopology.IsConcatSmoothPieces EM (γ i)) (K : Set X) [CompactSpace K]
    (hK : ∀ i, range (γ i) ⊆ K) :
    ∃ P : C(K, ℂ) →L[ℝ] (ι → ℂ), ∀ (h : X → ℂ) (f : C(K, ℂ)), IsHolomorphicFun Jf h →
      (∀ k : K, f k = Complex.exp (h k)) →
        ∀ i, P f i = pathClassIntegral (expMul h θ) ⟦γ i⟧ := by
  classical
  choose n z h₀ h₁ Q hQ hγeq using hγ
  have hrange (i : ι) (k : Fin (n i)) (t : ℝ) : (Q i k).extend t ∈ K := by
    apply hK i
    have hr : range (γ i) = range (Path.concat (z i) (Q i)) := by
      rw [hγeq i]
      rfl
    rw [hr]
    exact range_subset_range_concat (z i) (Q i) k (extend_mem_range _ t)
  choose Λ hΛ using fun i k => exists_lineFunctional hθ.1 (hQ i k) K (hrange i k)
  refine ⟨ContinuousLinearMap.pi fun i => ∑ k, Λ i k, fun h f hh hf i => ?_⟩
  have hφ := isHolomorphicOneForm_expMul hJ hh hθ
  rw [ContinuousLinearMap.pi_apply, sum_apply]
  simp only [hΛ i _ (fun q => Complex.exp (h q)) f hf]
  have hc := pathClassIntegral_concat_smoothPieces (expMul h θ) (hφ.1.of_le (by simp)) hφ.2.1
    (n i) (z i) (Q i) (fun k => (hQ i k).of_le (by simp))
  have e : pathClassIntegral (expMul h θ) ⟦γ i⟧ =
      pathClassIntegral (expMul h θ) ⟦Path.concat (z i) (Q i)⟧ :=
    pathClassIntegral_mk_eq_of_apply_eq _ _ (fun t => by rw [hγeq i]; rfl)
  rw [e, hc]
  rfl

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **Premise P5, reduced to Runge and a line-integral seed.** For each nowhere-vanishing
holomorphic `θ`: based loops `γ` generating `π₁(S)` which are concatenations of smooth pieces
(as the checked `exists_private_generating_loops_of_puncturedDouble` provides), a compact `K`
containing them on which the **Runge premise P5'** `RungeOn` holds, and, for the line-integral
period map `P : C(K, ℂ) → ℂ^ι` of `γ` (characterized by its values on exponentials of
holomorphic functions), an exponential seed `e^{L₀}` with zero periods and correction
directions `F₀` with invertible linearization. -/
def P5LineSeed (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) : Prop :=
  ∀ θ : RoughForm I₂ (Punctured d b) ℂ 1,
    IsHolomorphicOneForm (doubleJ b J) θ → IsNowhereVanishing θ →
    ∃ (o : Punctured d b) (ι : Type v) (_ : Fintype ι) (γ : ι → Path o o),
      (∀ i, PeriodTopology.IsConcatSmoothPieces EM (γ i)) ∧
      Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ ∧
      ∃ (K : Set (Punctured d b)) (_ : CompactSpace K),
        (∀ i, range (γ i) ⊆ K) ∧ RungeOn (doubleJ b J) K ∧
        ∀ P : C(K, ℂ) →L[ℝ] (ι → ℂ),
          (∀ (h : Punctured d b → ℂ) (f : C(K, ℂ)), IsHolomorphicFun (doubleJ b J) h →
            (∀ k : K, f k = Complex.exp (h k)) →
              ∀ i, P f i = pathClassIntegral (expMul h θ) ⟦γ i⟧) →
          ∃ (L₀ : C(K, ℂ)) (F₀ : (ι → ℂ) →L[ℝ] C(K, ℂ)) (Lq : (ι → ℂ) ≃L[ℝ] (ι → ℂ)),
            P (NormedSpace.exp L₀) = 0 ∧ ∀ v, P (NormedSpace.exp L₀ * F₀ v) = Lq v

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- The line-integral period map exists, so `P5LineSeed` gives `P5Reduced`. -/
theorem p5Reduced_of_p5LineSeed (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h : P5LineSeed d b J) : P5Reduced d b J := by
  intro θ hθ hnv
  obtain ⟨o, ι, _, γ, hγ, hGen, K, _, hK, hRunge, hseed⟩ := h θ hθ hnv
  have hJ' : ∀ q v, doubleJ b J q (doubleJ b J q v) = -v := fun q v => hJ q.val v
  obtain ⟨P, hP⟩ := exists_periodMap_of_smoothPieces hJ' hθ γ hγ K hK
  exact ⟨o, ι, inferInstance, γ, hGen, K, inferInstance, P, hP, hseed P hP, hRunge⟩

/-- **The chain E3 + (Runge + line seed) ⟹ E6.** `P3` and `P5LineSeed` give the holomorphic
immersion of the punctured double (the body of `GNReadout.GNImmersionPremise d b J`). -/
theorem immersion_of_P3_P5LineSeed (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h3 : P3 d b J) (h5 : P5LineSeed d b J) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  immersion_of_P3_P5Reduced d b J hJ h3 (p5Reduced_of_p5LineSeed d b J hJ h5)

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.exists_lineFunctional
#print axioms PLaplaceGenus.GNIntegrate.range_subset_range_concat
#print axioms PLaplaceGenus.GNIntegrate.exists_periodMap_of_smoothPieces
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5Reduced_of_p5LineSeed
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_P3_P5LineSeed
