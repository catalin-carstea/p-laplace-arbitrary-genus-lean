import GNIntegrateRunge

/-!
# Gunning–Narasimhan E5 on the compact double: plan, and the approximation actually used

## Plan (chosen reduction and why)

The goal is `GNChain.P5 d b J`: for every nowhere-vanishing holomorphic `θ` on
`S = X̂ ∖ {p}`, some loops generating `π₁(S)` and a holomorphic `h` with
`∫_{γ_j} e^h θ = 0`. Evaluation of the suggested shortcuts:

1. **Linear independence of the period functionals is not enough.** Even if
   `δ ↦ (∫_{γ_j} δ e^h θ)_j` were onto for *every* `h` (a submersion everywhere), the period map
   `Φ(h) = (∫_{γ_j} e^h θ)_j` need not vanish anywhere: `t ↦ exp t` on `ℂ` has invertible
   derivative everywhere and no zero (`exp_submersion_without_zero` below). The image of `Φ` is an
   open cone invariant under `Φ(h + c) = e^c Φ(h)`, which never forces `0` into it. Every proof
   of P5 needs a **seed**: some `L₀` (possibly only a uniform limit of holomorphic functions on
   the loops) with `Φ(L₀) = 0` exactly. Linear independence then supplies the correction
   directions, and the parametric implicit-function step
   (`exists_exponential_period_correction_parametric`) moves the seed to an honest holomorphic
   `h`. The seed is found among continuous functions with bumps at private points
   (`GNLassoLoopsSeed`); transporting it to holomorphic functions is the only approximation
   used.
2. **What approximation is used.** The existing route asks for `RungeOn K` (density of all
   holomorphic restrictions in `C(K, ℂ)`, i.e. Mergelyan on curves). The proof only needs the
   seed `L₀` in the uniform closure `B` of the holomorphic restrictions and the linearisation
   `u ↦ P (e^{L₀} u)` onto on `B`. This file proves that sharper reduction
   (`GNChain.p5_of_p5ClosureSeed`) and that the old premise implies it
   (`GNChain.p5ClosureSeed_of_p5Reduced`). Riemann–Roch on `X̂` does not remove the
   approximation: `A = {meromorphic, poles only at p}` contains no nonconstant nowhere-vanishing
   function (each nonconstant `a ∈ A` is onto `ℂ`), and `df` for `f ∈ A` of pole order `n` has
   `2g - 1 + n` zeros on `S`. So for genus `g ≥ 1` an immersion is necessarily transcendental
   (essential singularity at `p`), and the seed must come from analysis.
3. **What the compact double does give cheaply: holes.** `GNP5Preimage` takes the finite part
   `F` of a meromorphic function on `X̂` with its only pole at the puncture (Tau Ceti
   Riemann–Roch). `F : S → ℂ` is holomorphic, open (Tau Ceti open mapping theorem) and proper.
   For every compact `L ⊆ ℂ` with no holes and empty interior, `F⁻¹ L` is compact, has no holes
   and has empty interior (`noHoles_preimage_of_isOpenMap`). So the hypotheses of the Runge
   theorem come for free on `F⁻¹ L`, and the topological premise of P5 loses its
   `NoHoles`/dual-face-chain part: loops only need to lie over a hole-free planar set
   (`GNChain.P5LoopTopologyOver`, `GNChain.p5_of_loopTopologyOver`). The natural choice is a
   planar tree `L` through the critical values of `F`. Then `S ∖ F⁻¹ L` is a connected unbranched
   cover of `ℂ ∖ L`, a punctured disc, so the graph `F⁻¹ L` carries `π₁(S)`. Fundamental cycles of
   a spanning tree give each generator a private edge.

Files: `GNP5Closure` (this file, item 2), `GNP5Preimage` (item 3), `GNP5Over` (P5 from two
premises about one proper holomorphic `F`, and the immersion from I1 and these premises),
`GNP5Star` (planar stars `⋃ c ∈ s, [c₀, c]` satisfy the planar hypotheses). Open after them:

* `GNChain.RungeOverPreimages`: Runge–Mergelyan on `F⁻¹ L`, or only the closure seed of item 2.
* `GNChain.P5LoopsOver`: generation of `π₁(S)` by loops in `F⁻¹ L`, a covering-space argument,
  with private edges.

## Main results

* `exists_mem_exp_period_eq_zero_of_closure`: the abstract E5 step with the seed and the
  directions only in the closure of `W`.
* `exists_mem_exp_period_eq_zero_of_surjective`: directions from surjectivity of
  `u ↦ P (e^{L₀} u)` on `closure W` (the "linear independence" input).
* `GNChain.P5ClosureSeed`, `GNChain.p5_of_p5ClosureSeed`, `GNChain.p5ClosureSeed_of_p5Reduced`.
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

/-- **Submersion without zero.** The complex exponential has nonzero derivative everywhere and
never vanishes. A period map that is a submersion everywhere therefore need not have a zero,
so linear independence of the period functionals alone cannot prove P5. -/
theorem exp_submersion_without_zero (t : ℂ) : deriv Complex.exp t ≠ 0 ∧ Complex.exp t ≠ 0 := by
  rw [Complex.deriv_exp]
  exact ⟨Complex.exp_ne_zero t, Complex.exp_ne_zero t⟩

section Abstract

variable {A V : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]

/-- **Abstract E5 step with the seed in the closure.** Let `P : A → V` be a continuous real
linear period map on a commutative Banach algebra and `W ⊆ A` a real subspace. If the seed
`L₀` and the values of the correction directions `F₀` lie in the closure of `W`, with
`P (exp L₀) = 0` and `v ↦ P (exp L₀ * F₀ v)` invertible, then some `w ∈ W` has
`P (exp w) = 0`. Density of `W` (`exists_mem_exp_period_eq_zero`) is the special case
`closure W = A`. -/
theorem exists_mem_exp_period_eq_zero_of_closure (P : A →L[ℝ] V) (W : Submodule ℝ A)
    (L₀ : A) (hL₀ : L₀ ∈ closure (W : Set A)) (F₀ : V →L[ℝ] A)
    (hF₀ : ∀ v, F₀ v ∈ closure (W : Set A)) (hP : P (NormedSpace.exp L₀) = 0)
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
  have hcl : (L₀, fun i => F₀ (b i)) ∈
      closure ((W : Set A) ×ˢ (univ.pi fun _ : Fin n => (W : Set A))) := by
    rw [closure_prod_eq, closure_pi_set]
    exact ⟨hL₀, fun i _ => hF₀ (b i)⟩
  obtain ⟨p, hpN, hpD⟩ := mem_closure_iff_nhds.1 hcl _ hN
  obtain ⟨v, hv⟩ := hpN
  have hv' : P (NormedSpace.exp p.1 * NormedSpace.exp (Φ p.2 v)) = 0 := hv
  refine ⟨p.1 + Φ p.2 v, W.add_mem hpD.1 ?_, ?_⟩
  · rw [hΦv]
    exact W.sum_mem fun i _ => W.smul_mem _ (hpD.2 i (mem_univ i))
  · rw [NormedSpace.exp_add]
    exact hv'

omit [CompleteSpace A] [CompleteSpace V] in
/-- **Directions from linear independence.** If `u ↦ P (exp L₀ * u)` maps `closure W` onto `V`
(the period functionals at the seed are linearly independent on `closure W`), it already maps
`W` onto `V`: the image of `W` is a finite-dimensional, hence closed, subspace. -/
theorem surjective_on_of_surjective_on_closure (P : A →L[ℝ] V) (W : Submodule ℝ A) (a : A)
    (hsurj : ∀ v, ∃ u ∈ closure (W : Set A), P (a * u) = v) :
    ∀ v, ∃ u ∈ W, P (a * u) = v := by
  let T : A →L[ℝ] V := P.comp (ContinuousLinearMap.mul ℝ A a)
  have hT (u : A) : T u = P (a * u) := rfl
  have hclosed : IsClosed ((W.map (T : A →ₗ[ℝ] V) : Submodule ℝ V) : Set V) :=
    Submodule.isClosed_of_finiteDimensional _
  intro v
  obtain ⟨u, hu, huv⟩ := hsurj v
  have hmem : T u ∈ closure (T '' (W : Set A)) :=
    image_closure_subset_closure_image T.continuous ⟨u, hu, rfl⟩
  have himg : T '' (W : Set A) = ((W.map (T : A →ₗ[ℝ] V) : Submodule ℝ V) : Set V) := by
    rw [Submodule.map_coe]
    rfl
  rw [himg, hclosed.closure_eq] at hmem
  obtain ⟨w, hw, hwv⟩ := hmem
  exact ⟨w, hw, by rw [← hT]; rw [← huv, ← hT]; exact hwv⟩

/-- **Abstract E5 step from a closure seed and surjectivity.** A seed `L₀ ∈ closure W` with
`P (exp L₀) = 0`, at which `u ↦ P (exp L₀ * u)` maps `closure W` onto `V`, gives `w ∈ W` with
`P (exp w) = 0`. -/
theorem exists_mem_exp_period_eq_zero_of_surjective (P : A →L[ℝ] V) (W : Submodule ℝ A)
    (L₀ : A) (hL₀ : L₀ ∈ closure (W : Set A)) (hP : P (NormedSpace.exp L₀) = 0)
    (hsurj : ∀ v, ∃ u ∈ closure (W : Set A), P (NormedSpace.exp L₀ * u) = v) :
    ∃ w ∈ W, P (NormedSpace.exp w) = 0 := by
  classical
  have hs := surjective_on_of_surjective_on_closure P W _ hsurj
  choose u hu huv using hs
  set b := Module.finBasis ℝ V
  set n := Module.finrank ℝ V
  let c : Fin n → V →L[ℝ] ℝ := fun i => LinearMap.toContinuousLinearMap (b.coord i)
  let F₀ : V →L[ℝ] A := ∑ i, ContinuousLinearMap.smulRightL ℝ V A (c i) (u (b i))
  have hF₀v (v : V) : F₀ v = ∑ i, b.coord i v • u (b i) := by
    simp [F₀, c]
  have hF₀W (v : V) : F₀ v ∈ W := by
    rw [hF₀v]
    exact W.sum_mem fun i _ => W.smul_mem _ (hu _)
  refine exists_mem_exp_period_eq_zero_of_closure P W L₀ hL₀ F₀
    (fun v => subset_closure (hF₀W v)) hP (ContinuousLinearEquiv.refl ℝ V) fun v => ?_
  rw [hF₀v, Finset.mul_sum, map_sum]
  simp only [mul_smul_comm, map_smul, huv, ContinuousLinearEquiv.refl_apply]
  exact b.sum_repr v

end Abstract

end PLaplaceGenus.GNIntegrate

/-! ### P5 on the punctured double from a closure seed -/

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **Premise P5 with the approximation actually used.** For each nowhere-vanishing
holomorphic `θ`: based loops `γ` generating `π₁(S)`, a compact `K`, a continuous real linear
period map `P : C(K, ℂ) → ℂ^ι` computing the periods of `e^h θ` on `γ` from `e^h|K`, and a
**closure seed**. This is some `L₀` in the uniform closure of the holomorphic restrictions to
`K`, with `P (exp L₀) = 0`, such that `u ↦ P (exp L₀ * u)` maps that closure onto `ℂ^ι`.
Under `RungeOn K` the closure is all of `C(K, ℂ)` (`p5ClosureSeed_of_p5Reduced`). -/
def P5ClosureSeed (d : Data M) (b : Boundary M)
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
        ∃ L₀ ∈ closure (holRestrict (doubleJ b J) K : Set C(K, ℂ)),
          P (NormedSpace.exp L₀) = 0 ∧
          ∀ v, ∃ u ∈ closure (holRestrict (doubleJ b J) K : Set C(K, ℂ)),
            P (NormedSpace.exp L₀ * u) = v

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- **P5 from a closure seed.** -/
theorem p5_of_p5ClosureSeed (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (h : P5ClosureSeed d b J) : P5 d b J := by
  intro θ hθ hnv
  obtain ⟨o, ι, _, γ, hGen, K, _, P, hP, L₀, hL₀, hseed, hsurj⟩ := h θ hθ hnv
  refine ⟨o, ι, γ, hGen, ?_⟩
  obtain ⟨w, ⟨h, hh, hw⟩, hPw⟩ :=
    exists_mem_exp_period_eq_zero_of_surjective P (holRestrict (doubleJ b J) K) L₀ hL₀ hseed
      hsurj
  refine ⟨h, hh, fun i => ?_⟩
  rw [← hP h (NormedSpace.exp w) hh (fun k => by rw [exp_continuousMap_apply, hw]), hPw]
  rfl

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- The earlier reduced premise (seed in `C(K, ℂ)` plus the Runge premise on `K`) implies the
closure-seed premise. -/
theorem p5ClosureSeed_of_p5Reduced (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (h : P5Reduced d b J) : P5ClosureSeed d b J := by
  intro θ hθ hnv
  obtain ⟨o, ι, hι, γ, hGen, K, hK, P, hP, ⟨L₀, F₀, Lq, hseed, hL⟩, hRunge⟩ := h θ hθ hnv
  have hcl : ∀ f : C(K, ℂ), f ∈ closure (holRestrict (doubleJ b J) K : Set C(K, ℂ)) :=
    fun f => hRunge.closure_eq ▸ mem_univ f
  refine ⟨o, ι, hι, γ, hGen, K, hK, P, hP, L₀, hcl L₀, hseed, fun v => ?_⟩
  refine ⟨F₀ (Lq.symm v), hcl _, ?_⟩
  rw [hL, ContinuousLinearEquiv.apply_symm_apply]

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.exp_submersion_without_zero
#print axioms PLaplaceGenus.GNIntegrate.exists_mem_exp_period_eq_zero_of_closure
#print axioms PLaplaceGenus.GNIntegrate.surjective_on_of_surjective_on_closure
#print axioms PLaplaceGenus.GNIntegrate.exists_mem_exp_period_eq_zero_of_surjective
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_p5ClosureSeed
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5ClosureSeed_of_p5Reduced
