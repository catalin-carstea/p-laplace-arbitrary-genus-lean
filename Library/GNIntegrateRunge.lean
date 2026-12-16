import GNIntegrateChain
import Proof.ParametricExponentialPeriodCorrection

/-!
# Gunning–Narasimhan E5: reduction of period killing to a Runge premise

* `exists_mem_exp_period_eq_zero` (abstract E5 assembly): for a continuous real linear period
  map `P : A → V` on a commutative Banach algebra, a seed `a₀ = exp L₀` with `P a₀ = 0` and
  correction directions `F₀` with invertible linearization `v ↦ P (a₀ F₀ v)`, every dense real
  subspace `W ⊆ A` contains `w` with `P (exp w) = 0`. This is
  `exists_exponential_period_correction_parametric` combined with density.
* `holRestrict Jf K`: restrictions to a compact `K` of holomorphic functions, a real subspace of
  `C(K, ℂ)`; `RungeOn Jf K` (**premise P5'**): it is dense (Runge–Mergelyan on `K`).
* `exists_holomorphic_expPeriods_eq_zero_of_runge`: on any surface, a period map on `C(K, ℂ)`
  that computes the periods of `e^h θ` for holomorphic `h`, a seed for it and `RungeOn Jf K`
  give a holomorphic `h` killing all periods of `e^h θ`.
* `GNChain.P5Reduced d b J` and `GNChain.p5_of_p5Reduced`: premise P5 on the punctured double
  follows from, for each nowhere-vanishing holomorphic `θ`, a generating family of loops in a
  compact `K`, a period map for it with a seed, and the Runge premise `RungeOn` on `K`.
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

section Abstract

variable {A V : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]

/-- **Abstract E5 assembly.** Let `P : A → V` be a continuous real linear period map on a
commutative Banach algebra, with an exponential seed `a₀ = exp L₀`, `P a₀ = 0`, and correction
directions `F₀` whose linearization `v ↦ P (a₀ F₀ v)` is invertible. Then every dense real
subspace `W ⊆ A` contains `w` with `P (exp w) = 0`. -/
theorem exists_mem_exp_period_eq_zero (P : A →L[ℝ] V) (W : Submodule ℝ A)
    (hW : Dense (W : Set A)) (L₀ : A) (F₀ : V →L[ℝ] A) (hP : P (NormedSpace.exp L₀) = 0)
    (Lq : V ≃L[ℝ] V) (hL : ∀ v, P (NormedSpace.exp L₀ * F₀ v) = Lq v) :
    ∃ w ∈ W, P (NormedSpace.exp w) = 0 := by
  classical
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hev := exists_exponential_period_correction_parametric P (NormedSpace.exp L₀) F₀ hP Lq hL
  set b := Module.finBasis ℝ V
  set n := Module.finrank ℝ V
  let c : Fin n → V →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let Φ : (Fin n → A) → V →L[ℝ] A := fun u =>
    ∑ i, ContinuousLinearMap.smulRightL ℝ V A (c i) (u i)
  have hΦc : Continuous Φ :=
    continuous_finsetSum _ fun i _ =>
      (ContinuousLinearMap.smulRightL ℝ V A (c i)).continuous.comp (continuous_apply i)
  have hΦv (u : Fin n → A) (v : V) : Φ u v = ∑ i, b.coord i v • u i := by
    simp [Φ, c, sum_apply]
  have hΦ0 : Φ (fun i => F₀ (b i)) = F₀ := by
    ext v
    rw [hΦv]
    nth_rewrite 2 [← b.sum_repr v]
    rw [map_sum]
    simp only [map_smul, Module.Basis.coord_apply]
  let g : A × (Fin n → A) → (A × (V →L[ℝ] A)) × V := fun p =>
    ((NormedSpace.exp p.1, Φ p.2), 0)
  have hgc : Continuous g :=
    ((NormedSpace.exp_continuous.comp continuous_fst).prodMk (hΦc.comp continuous_snd)).prodMk
      continuous_const
  have hg0 : g (L₀, fun i => F₀ (b i)) = ((NormedSpace.exp L₀, F₀), 0) := by
    simp only [g, hΦ0]
  have hN : g ⁻¹' {z | ∃ v : V, P (z.1.1 * NormedSpace.exp (z.1.2 v)) = z.2} ∈
      𝓝 (L₀, fun i => F₀ (b i)) :=
    hgc.continuousAt.preimage_mem_nhds (by rw [hg0]; exact hev)
  have hD : Dense ((W : Set A) ×ˢ (univ.pi fun _ : Fin n => (W : Set A))) :=
    hW.prod (dense_pi _ fun _ _ => hW)
  obtain ⟨p, hpD, hpN⟩ := hD.inter_nhds_nonempty hN
  obtain ⟨v, hv⟩ := hpN
  have hv' : P (NormedSpace.exp p.1 * NormedSpace.exp (Φ p.2 v)) = 0 := hv
  refine ⟨p.1 + Φ p.2 v, W.add_mem hpD.1 ?_, ?_⟩
  · rw [hΦv]
    exact W.sum_mem fun i _ => W.smul_mem _ (hpD.2 i (mem_univ i))
  · rw [NormedSpace.exp_add]
    exact hv'

end Abstract

/-! ### Holomorphic functions form a real subspace -/

section HolSubspace

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  {Jf : X → EM →L[ℝ] EM}

omit [IsManifold I₂ ∞ X] in
theorem IsHolomorphicFun.add {h₁ h₂ : X → ℂ} (h₁h : IsHolomorphicFun Jf h₁)
    (h₂h : IsHolomorphicFun Jf h₂) : IsHolomorphicFun Jf (h₁ + h₂) := by
  refine ⟨h₁h.1.add h₂h.1, fun q v => ?_⟩
  have e (w : EM) : cDeriv (I := I₂) (h₁ + h₂) q w =
      cDeriv (I := I₂) h₁ q w + cDeriv (I := I₂) h₂ q w := by
    rw [cDeriv, mfderiv_add ((h₁h.1 q).mdifferentiableAt (by simp))
      ((h₂h.1 q).mdifferentiableAt (by simp))]
    rfl
  rw [e, e, h₁h.2, h₂h.2]
  ring

omit [IsManifold I₂ ∞ X] in
theorem IsHolomorphicFun.const_smul {h : X → ℂ} (hh : IsHolomorphicFun Jf h) (r : ℝ) :
    IsHolomorphicFun Jf (r • h) := by
  refine ⟨(contDiff_const_smul (𝕜 := ℝ) (F := ℂ) r).comp_contMDiff hh.1, fun q v => ?_⟩
  have e (w : EM) : cDeriv (I := I₂) (r • h) q w = (r : ℂ) * cDeriv (I := I₂) h q w := by
    rw [cDeriv, const_smul_mfderiv ((hh.1 q).mdifferentiableAt (by simp))]
    change r • cDeriv (I := I₂) h q w = _
    rw [Complex.real_smul]
  rw [e, e, hh.2]
  ring

omit [IsManifold I₂ ∞ X] in
theorem isHolomorphicFun_zero : IsHolomorphicFun Jf (0 : X → ℂ) := by
  refine ⟨contMDiff_const, fun q v => ?_⟩
  have e (w : EM) : cDeriv (I := I₂) (0 : X → ℂ) q w = 0 := by
    rw [cDeriv, show (0 : X → ℂ) = fun _ => 0 from rfl, mfderiv_const]
    rfl
  rw [e, e, mul_zero]

variable (Jf)

/-- Restrictions to a compact set `K` of holomorphic functions, a real subspace of `C(K, ℂ)`. -/
def holRestrict (K : Set X) [CompactSpace K] : Submodule ℝ C(K, ℂ) where
  carrier := {f | ∃ h : X → ℂ, IsHolomorphicFun Jf h ∧ ∀ k : K, f k = h k}
  add_mem' := by
    rintro f g ⟨h₁, hh₁, hf⟩ ⟨h₂, hh₂, hg⟩
    exact ⟨h₁ + h₂, hh₁.add hh₂, fun k => by simp [hf, hg]⟩
  zero_mem' := ⟨0, isHolomorphicFun_zero, fun k => rfl⟩
  smul_mem' := by
    rintro r f ⟨h, hh, hf⟩
    exact ⟨r • h, hh.const_smul r, fun k => by simp [hf]⟩

/-- **Premise P5' (Runge–Mergelyan on `K`).** Every continuous function on the compact set `K`
is a uniform limit of restrictions of holomorphic functions on the surface. -/
def RungeOn (K : Set X) [CompactSpace K] : Prop :=
  Dense (holRestrict Jf K : Set C(K, ℂ))

variable {Jf}

omit [ChartedSpace EM X] [IsManifold I₂ ∞ X] in
/-- The Banach-algebra exponential of `C(K, ℂ)` is the pointwise exponential. -/
theorem exp_continuousMap_apply {K : Set X} [CompactSpace K] (f : C(K, ℂ)) (k : K) :
    NormedSpace.exp f k = Complex.exp (f k) := by
  let _ : NormedAlgebra ℚ C(K, ℂ) := NormedAlgebra.restrictScalars ℚ ℝ C(K, ℂ)
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℂ k)
    (continuous_eval_const k) f
  rw [Complex.exp_eq_exp_ℂ]
  exact h

/-- **E5 reduced to Runge.** Let `γ` be based loops, `K` a compact set and
`P : C(K, ℂ) → ℂ^ι` a continuous real linear map computing the periods of `e^h θ` on `γ` from
`e^h|K` for holomorphic `h`. A seed for `P` and the Runge premise `RungeOn Jf K` give a
holomorphic `h` with all periods of `e^h θ` on `γ` equal to zero. -/
theorem exists_holomorphic_expPeriods_eq_zero_of_runge [T2Space X] {θ : RoughForm I₂ X ℂ 1}
    {ι : Type*} [Fintype ι] {o : X} (γ : ι → Path o o) (K : Set X) [CompactSpace K]
    (P : C(K, ℂ) →L[ℝ] (ι → ℂ))
    (hP : ∀ (h : X → ℂ) (f : C(K, ℂ)), IsHolomorphicFun Jf h →
      (∀ k : K, f k = Complex.exp (h k)) → ∀ i, P f i = pathClassIntegral (expMul h θ) ⟦γ i⟧)
    (L₀ : C(K, ℂ)) (F₀ : (ι → ℂ) →L[ℝ] C(K, ℂ)) (hseed : P (NormedSpace.exp L₀) = 0)
    (Lq : (ι → ℂ) ≃L[ℝ] (ι → ℂ)) (hL : ∀ v, P (NormedSpace.exp L₀ * F₀ v) = Lq v)
    (hRunge : RungeOn Jf K) :
    ∃ h : X → ℂ, IsHolomorphicFun Jf h ∧ ∀ i, pathClassIntegral (expMul h θ) ⟦γ i⟧ = 0 := by
  obtain ⟨w, ⟨h, hh, hw⟩, hPw⟩ :=
    exists_mem_exp_period_eq_zero P (holRestrict Jf K) hRunge L₀ F₀ hseed Lq hL
  refine ⟨h, hh, fun i => ?_⟩
  rw [← hP h (NormedSpace.exp w) hh (fun k => by rw [exp_continuousMap_apply, hw]), hPw]
  rfl

end HolSubspace

end PLaplaceGenus.GNIntegrate

/-! ### P5 on the punctured double from the Runge premise -/

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **Premise P5, reduced.** For each nowhere-vanishing holomorphic `θ`: based loops `γ`
generating `π₁(S)` inside a compact `K`, a continuous real linear period map
`P : C(K, ℂ) → ℂ^ι` computing the periods of `e^h θ` on `γ` from `e^h|K` for holomorphic `h`,
an exponential seed `e^{L₀}` for `P` with invertible correction directions, and the Runge
premise P5' `RungeOn` on `K`.

The intended instances: `γ = ρ` the private loops of
`PeriodTopology.exists_exponential_periodSeed_of_puncturedDouble`, `K` their union, `P` the
smooth-piece line integrals `a ↦ (∫_{ρ_j} a θ)_j` (`pathClassIntegral_concat_smoothPieces`).
Only P5' is a Runge statement; the seed is not yet the checked one: the checked seed integrates
point weights `F_j` against the parameter measure of `ρ_j`, while on the spike `σ ⬝ σ⁻¹` of
`ρ_j` the line integrals of `a θ` cancel, so a line-integral seed needs its private points on
the smooth pieces of `γ_j` (where `θ(γ_j') ≠ 0`). -/
def P5Reduced (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) : Prop :=
  ∀ θ : RoughForm I₂ (Punctured d b) ℂ 1,
    IsHolomorphicOneForm (doubleJ b J) θ → IsNowhereVanishing θ →
    ∃ (o : Punctured d b) (ι : Type u) (_ : Fintype ι) (γ : ι → Path o o),
      Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ ∧
      ∃ (K : Set (Punctured d b)) (_ : CompactSpace K) (P : C(K, ℂ) →L[ℝ] (ι → ℂ)),
        (∀ (h : Punctured d b → ℂ) (f : C(K, ℂ)), IsHolomorphicFun (doubleJ b J) h →
          (∀ k : K, f k = Complex.exp (h k)) →
            ∀ i, P f i = pathClassIntegral (expMul h θ) ⟦γ i⟧) ∧
        (∃ (L₀ : C(K, ℂ)) (F₀ : (ι → ℂ) →L[ℝ] C(K, ℂ)) (Lq : (ι → ℂ) ≃L[ℝ] (ι → ℂ)),
          P (NormedSpace.exp L₀) = 0 ∧ ∀ v, P (NormedSpace.exp L₀ * F₀ v) = Lq v) ∧
        RungeOn (doubleJ b J) K

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **P5 from the reduced premise** (`exists_exponential_period_correction_parametric` plus
density). -/
theorem p5_of_p5Reduced (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (h : P5Reduced d b J) : P5 d b J := by
  intro θ hθ hnv
  obtain ⟨o, ι, _, γ, hGen, K, _, P, hP, ⟨L₀, F₀, Lq, hseed, hL⟩, hRunge⟩ := h θ hθ hnv
  exact ⟨o, ι, γ, hGen,
    exists_holomorphic_expPeriods_eq_zero_of_runge γ K P hP L₀ F₀ hseed Lq hL hRunge⟩

/-- **The chain with P5 reduced to Runge.** `P3` and `P5Reduced` give the holomorphic
immersion of the punctured double (the body of `GNReadout.GNImmersionPremise d b J`). -/
theorem immersion_of_P3_P5Reduced (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h3 : P3 d b J) (h5 : P5Reduced d b J) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  immersion_of_P3_P5 d b J hJ h3 (p5_of_p5Reduced d b J h5)

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.exists_mem_exp_period_eq_zero
#print axioms PLaplaceGenus.GNIntegrate.exp_continuousMap_apply
#print axioms PLaplaceGenus.GNIntegrate.exists_holomorphic_expPeriods_eq_zero_of_runge
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_p5Reduced
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_P3_P5Reduced
