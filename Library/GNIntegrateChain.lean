import GNIntegrate

/-!
# Gunning–Narasimhan: the E3 → E5 → E6 chain as typed premises

On the punctured double `S = Punctured d b` with a smooth `J` (`J² = -1`) of the double:

* `P3 d b J` (stage E3): there is a nowhere-vanishing holomorphic `1`-form `θ` on `S`;
* `ExpPeriodKilling d b J θ` / `P5 d b J` (stage E5): for such `θ` there are a based family of
  loops generating `π₁(S)` and a holomorphic `h` on `S` such that all periods of `e^h θ` on
  that family vanish.

`immersion_of_P3_P5` proves, from `P3` and `P5`, the body of
`PLaplaceGenus.ComplexAtlas.GNReadout.GNImmersionPremise d b J` (with `planeD` for the
identical `planeDeriv`): `κ = (Re F, Im F)` for the primitive `F` of `e^h θ` given by E6.
-/

noncomputable section
open Set Function Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- The rotation `J` of the double, read on the punctured double. -/
def doubleJ {d : Data M} (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) :
    Punctured d b → EM →L[ℝ] EM :=
  fun q => J q.val

/-- **Premise P3 (stage E3).** The punctured double carries a nowhere-vanishing holomorphic
`1`-form for `J`. -/
def P3 (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) : Prop :=
  ∃ θ : RoughForm I₂ (Punctured d b) ℂ 1,
    IsHolomorphicOneForm (doubleJ b J) θ ∧ IsNowhereVanishing θ

/-- **Period killing for one form (stage E5 for `θ`).** Some based family of loops generating
`π₁(S)` and some holomorphic `h` on `S` make all periods of `e^h θ` on that family vanish.

This is the weakest form used by the chain: the base point, the generating family (any index
type in the universe of `M`) and `h` are all existential. The later proof is intended to take
the private loops `ρ` of `PeriodTopology.exists_exponential_periodSeed_of_puncturedDouble`
(which generate `π₁(S)`) as the family; see `P5` for the remaining analytic sub-premise. -/
def ExpPeriodKilling (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (θ : RoughForm I₂ (Punctured d b) ℂ 1) : Prop :=
  ∃ (o : Punctured d b) (ι : Type u) (γ : ι → Path o o),
    Subgroup.closure (range (fun i => FundamentalGroup.fromPath ⟦γ i⟧)) = ⊤ ∧
    ∃ h : Punctured d b → ℂ, IsHolomorphicFun (doubleJ b J) h ∧
      ∀ i, pathClassIntegral (expMul h θ) ⟦γ i⟧ = 0

/-- **Premise P5 (stage E5).** Every nowhere-vanishing holomorphic `1`-form `θ` on the
punctured double has a holomorphic `h` killing the periods of `e^h θ` on a generating family
of based loops (`ExpPeriodKilling`).

*Remaining sub-premise.* Take generating loops `γ_j` made of smooth pieces (as
`PeriodTopology.exists_private_generating_loops_of_puncturedDouble` provides) inside a compact
`K`, e.g. their union. The line-integral period map `P : C(K, ℂ) → ℂ^ι`,
`P a = (∫_{γ_j} a θ)_j`, is continuous and real linear and computes the periods of `e^h θ` from
`e^h|K` (`GNIntegratePeriodMap.exists_periodMap_of_smoothPieces`). Given an exponential seed
`a₀ = e^{L₀}` with `P a₀ = 0` and directions `F₀ : ℂ^ι → C(K, ℂ)` with `v ↦ P (a₀ F₀ v)`
invertible, `exists_exponential_period_correction_parametric` (with `A = C(K, ℂ)`,
`V = ℂ^ι`) solves the exact period equations near `(a₀, F₀)`
(`GNIntegrateRunge.exists_mem_exp_period_eq_zero`). What remains is then exactly the **Runge
(Mergelyan) premise P5'** on `K` (`GNIntegrateRunge.RungeOn`):

  every continuous `f : K → ℂ` is a uniform limit on `K` of restrictions of holomorphic
  functions on `S`,

applied to `L₀` (giving `e^{h₀}` near `a₀`) and to the finitely many values of `F₀` on a basis
(giving holomorphic `g_k`), so that `h = h₀ + Σ v_k g_k` is holomorphic and
`P (e^h|K) = 0`. This is `GNChain.p5_of_p5Reduced` and `GNChain.p5Reduced_of_p5LineSeed`,
proved, which leave P5' and the seed for `P`. P5' holds for loop sets whose complement has no
relatively compact component (Bishop–Mergelyan on open Riemann surfaces).

The seed is not yet the checked one. `PeriodTopology.exists_exponential_periodSeed_of_puncturedDouble`
prescribes `∫ e^L F_j` against the parameter measure of the spiked loops
`ρ_j = σ_j ⬝ σ_j⁻¹ ⬝ γ_j`, with point weights `F_j` and private points on the spikes `σ_j`. In
a line integral of `a θ` the two traversals of the spike cancel, so those private points do not
enter `P`. A line-integral seed needs private points on the smooth pieces of the `γ_j`, where
`θ(γ_j') ≠ 0` because `θ` is nowhere vanishing. -/
def P5 (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) : Prop :=
  ∀ θ : RoughForm I₂ (Punctured d b) ℂ 1,
    IsHolomorphicOneForm (doubleJ b J) θ → IsNowhereVanishing θ → ExpPeriodKilling d b J θ

/-- **E6 on the punctured double.** A nowhere-vanishing holomorphic `1`-form `θ` whose
exponential periods can be killed gives the holomorphic immersion: the body of
`GNReadout.GNImmersionPremise d b J`. -/
theorem immersion_of_expPeriodKilling (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (θ : RoughForm I₂ (Punctured d b) ℂ 1)
    (hθ : IsHolomorphicOneForm (doubleJ b J) θ) (hnv : IsNowhereVanishing θ)
    (hkill : ExpPeriodKilling d b J θ) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 := by
  obtain ⟨o, ι, γ, hGen, h, hh, hPer⟩ := hkill
  have : LocallyPathConnectedSpace (Punctured d b) :=
    ChartedSpace.locallyPathConnectedSpace EM (Punctured d b)
  have : PathConnectedSpace (Punctured d b) :=
    pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hJ' : ∀ q v, doubleJ b J q (doubleJ b J q v) = -v := fun q v => hJ q.val v
  exact exists_crImmersion_of_generatorPeriods (Jf := doubleJ b J)
    (isHolomorphicOneForm_expMul hJ' hh hθ) (isNowhereVanishing_expMul h hnv) o γ hGen hPer

/-- **The chain E3 + E5 ⟹ E6.** From premises `P3` and `P5`, the punctured double carries a
holomorphic immersion: the body of `GNReadout.GNImmersionPremise d b J`. -/
theorem immersion_of_P3_P5 (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h3 : P3 d b J) (h5 : P5 d b J) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 := by
  obtain ⟨θ, hθ, hnv⟩ := h3
  exact immersion_of_expPeriodKilling d b J hJ θ hθ hnv (h5 θ hθ hnv)

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_expPeriodKilling
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_P3_P5
