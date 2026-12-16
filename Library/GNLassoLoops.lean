import GNLassoLoopsSeed

/-!
# Lasso loops: what the line-integral seed needs, and why lassos cannot provide it

Stage E6 showed that spikes `σ ⬝ σ⁻¹` are invisible to line integrals. The proposed repair
replaces each spike by a *lasso* `σ ⬝ c ⬝ σ⁻¹` around a small circle `c` in a chart disk. This
file and its companions settle that route:

* `GNLassoLoopsObstruction.not_rungeOn_of_lasso` (**negative**): for a nowhere-vanishing
  holomorphic `θ`, a lasso whose circle is a null-homotopic smooth loop, regular at some
  parameter visited once, makes the Runge premise `RungeOn Jf K` **false** on every compact
  `K ⊇ range ρ`. (Runge would make `f ↦ ∫_c f θ` vanish on `C(K, ℂ)`, since it vanishes on
  holomorphic restrictions by Cauchy; a localized bump on the circle contradicts this.) So the
  lasso loop set can never discharge P5' and `P5LineSeed`'s Runge clause on it is refutable.
* `GNLassoLoopsSeed.exists_pieceSeed_of_privatePoints` (**positive**, item 2 of the plan): the
  line-integral seed in the exact form of `P5LineSeed`/`P5Reduced`
  (`P (exp L₀) = 0`, `P (exp L₀ * F₀ v) = Lq v`, here `Lq = id`) holds as soon as each loop owns
  two private regular points on its smooth pieces.
* `exists_holomorphic_expPeriods_eq_zero_of_privatePieces` (this file): for smooth-piece loops
  with two private regular points per loop and the Runge premise on a compact `K` containing the
  loops, a holomorphic `h` kills all periods of `e^h θ` (for every nowhere-vanishing holomorphic
  `θ`).
* `GNChain.P5PrivatePieces` / `GNChain.p5_of_p5PrivatePieces` /
  `GNChain.immersion_of_P3_P5PrivatePieces`: on the punctured double, P5 follows from one
  `θ`-independent premise: generating smooth-piece loops with two private regular points per
  loop on their pieces, and `RungeOn` on a compact `K` containing them.
-/

noncomputable section
open Set Function Filter Topology TauCeti MeasureTheory
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  {Jf : X → EM →L[ℝ] EM}

/-- **Period killing from private points on smooth pieces.** Let `γ_i` be based loops which are
concatenations of smooth pieces `Q i k` inside a compact `K`. Suppose each loop owns two
pairwise distinct private points `(Q i (κ (i,m))).extend (τ (i,m))`, `m = 0, 1`: interior
regular parameters which no other piece meets and their own piece meets only once on `[0,1]`.
Then for every nowhere-vanishing holomorphic `θ`, the Runge premise `RungeOn Jf K` gives a
holomorphic `h` killing all periods of `e^h θ` on the `γ_i`. -/
theorem exists_holomorphic_expPeriods_eq_zero_of_privatePieces [T2Space X]
    (hJ : ∀ q v, Jf q (Jf q v) = -v) {θ : RoughForm I₂ X ℂ 1}
    (hθ : IsHolomorphicOneForm Jf θ) (hnv : IsNowhereVanishing θ)
    {ι : Type*} [Fintype ι] {o : X} (n : ι → ℕ) (z : ∀ i, Fin (n i + 1) → X)
    (h₀ : ∀ i, z i 0 = o) (h₁ : ∀ i, z i (Fin.last (n i)) = o)
    (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ))
    (hQ : ∀ i k, ContMDiff 𝓘(ℝ) I₂ ∞ (Q i k).extend)
    (κ : ∀ a : ι × Fin 2, Fin (n a.1)) (τ : ι × Fin 2 → ℝ) (hτ : ∀ a, τ a ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ a, Manifold.curveVelocity I₂ (Q a.1 (κ a)).extend (τ a) ≠ 0)
    (honce : ∀ a j k, ∀ t ∈ Icc (0 : ℝ) 1,
      (Q j k).extend t = (Q a.1 (κ a)).extend (τ a) →
        (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨a.1, κ a⟩ ∧ t = τ a)
    (hinj : Injective fun a => (Q a.1 (κ a)).extend (τ a))
    (K : Set X) [CompactSpace K] (hK : ∀ i k, range (Q i k) ⊆ K) (hR : RungeOn Jf K) :
    ∃ h : X → ℂ, IsHolomorphicFun Jf h ∧ ∀ i,
      pathClassIntegral (expMul h θ) ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧
        = 0 := by
  classical
  let σ := Σ i, Fin (n i)
  let c (s : σ) : ℝ → K := curveIn K (Q s.1 s.2) (hK s.1 s.2)
  have hc (s : σ) : Continuous (c s) := continuous_curveIn K _ _
  let w (s : σ) : ℝ → ℂ := lineWeight θ (Q s.1 s.2).extend
  have hw (s : σ) : Continuous (w s) := continuous_lineWeight hθ.1 (hQ s.1 s.2)
  set P := pieceFun (fun s : σ => s.1) c hc w hw
  obtain ⟨L₀, F₀, hseed, hL⟩ := exists_pieceSeed_of_privatePoints (fun s : σ => s.1) c hc w hw
    (fun a => ⟨a.1, κ a⟩) (fun _ => rfl) τ hτ (fun a => lineWeight_ne_zero hnv (hreg a))
    (fun a s t ht he => honce a s.1 s.2 t ht (congrArg Subtype.val he))
    (fun a a' he => hinj (congrArg Subtype.val he))
  let γ (i : ι) : Path o o := (Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm
  have hP : ∀ (h : X → ℂ) (f : C(K, ℂ)), IsHolomorphicFun Jf h →
      (∀ k : K, f k = Complex.exp (h k)) → ∀ i, P f i = pathClassIntegral (expMul h θ) ⟦γ i⟧ := by
    intro h f hh hf i
    have hφ := isHolomorphicOneForm_expMul hJ hh hθ
    have e : pathClassIntegral (expMul h θ) ⟦γ i⟧ =
        pathClassIntegral (expMul h θ) ⟦Path.concat (z i) (Q i)⟧ :=
      pathClassIntegral_mk_eq_of_apply_eq _ _ (fun t => rfl)
    rw [e, pathClassIntegral_concat_smoothPieces (expMul h θ) (hφ.1.of_le (by simp)) hφ.2.1
      (n i) (z i) (Q i) (fun k => (hQ i k).of_le (by simp))]
    rw [pieceFun_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [↓reduceIte]
      rw [pathIntegral_def]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [c, w, curveIn, lineWeight, hf]
      rfl
    · intro i' _ hi'
      exact Finset.sum_eq_zero fun k _ => by simp [hi']
    · simp
  exact exists_holomorphic_expPeriods_eq_zero_of_runge γ K P hP L₀ F₀ hseed
    (ContinuousLinearEquiv.refl ℝ _) hL hR

end PLaplaceGenus.GNIntegrate

namespace PLaplaceGenus.GNIntegrate.GNChain

open SurfaceDouble SurfaceExtension

universe v

variable {M : Type v} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M] [Nonempty (Boundary M)]

/-- **Premise P5 from private pieces and Runge** (independent of `θ`). Based loops
`γ_i = Q i 0 ⬝ ⋯ ⬝ Q i (n i - 1)` of smooth pieces generating `π₁` of the punctured double; two
pairwise distinct private regular points per loop on its pieces (interior parameters met by no
other piece and only once by their own piece on `[0,1]`); and a compact `K` containing all
pieces on which the **Runge premise P5'** `RungeOn` holds. -/
def P5PrivatePieces (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)) : Prop :=
  ∃ (o : Punctured d b) (ι : Type v) (_ : Fintype ι) (n : ι → ℕ)
    (z : ∀ i, Fin (n i + 1) → Punctured d b) (h₀ : ∀ i, z i 0 = o)
    (h₁ : ∀ i, z i (Fin.last (n i)) = o)
    (Q : ∀ i (k : Fin (n i)), Path (z i k.castSucc) (z i k.succ)),
    (∀ i k, ContMDiff 𝓘(ℝ) I₂ ∞ (Q i k).extend) ∧
    Subgroup.closure (range (fun i => FundamentalGroup.fromPath
      ⟦(Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm⟧)) = ⊤ ∧
    ∃ (κ : ∀ a : ι × Fin 2, Fin (n a.1)) (τ : ι × Fin 2 → ℝ),
      (∀ a, τ a ∈ Ioo (0 : ℝ) 1) ∧
      (∀ a, Manifold.curveVelocity I₂ (Q a.1 (κ a)).extend (τ a) ≠ 0) ∧
      (∀ a j k, ∀ t ∈ Icc (0 : ℝ) 1,
        (Q j k).extend t = (Q a.1 (κ a)).extend (τ a) →
          (⟨j, k⟩ : Σ i, Fin (n i)) = ⟨a.1, κ a⟩ ∧ t = τ a) ∧
      Injective (fun a => (Q a.1 (κ a)).extend (τ a)) ∧
      ∃ (K : Set (Punctured d b)) (_ : CompactSpace K),
        (∀ i k, range (Q i k) ⊆ K) ∧ RungeOn (doubleJ b J) K

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- `P5PrivatePieces` gives premise P5. -/
theorem p5_of_p5PrivatePieces (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h : P5PrivatePieces d b J) : P5 d b J := by
  intro θ hθ hnv
  obtain ⟨o, ι, _, n, z, h₀, h₁, Q, hQ, hGen, κ, τ, hτ, hreg, honce, hinj, K, _, hK, hR⟩ := h
  have hJ' : ∀ q v, doubleJ b J q (doubleJ b J q v) = -v := fun q v => hJ q.val v
  exact ⟨o, ι, fun i => (Path.concat (z i) (Q i)).cast (h₀ i).symm (h₁ i).symm, hGen,
    exists_holomorphic_expPeriods_eq_zero_of_privatePieces hJ' hθ hnv n z h₀ h₁ Q hQ κ τ hτ
      hreg honce hinj K hK hR⟩

/-- **The chain E3 + (private pieces + Runge) ⟹ E6.** -/
theorem immersion_of_P3_P5PrivatePieces (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h3 : P3 d b J) (h5 : P5PrivatePieces d b J) :
    ∃ κ : Punctured d b → EM, ContMDiff I₂ I₂ ∞ κ ∧ (∀ q, Injective (mfderiv I₂ I₂ κ q)) ∧
      ∀ q v, planeD κ q (J q.val v) 0 = -(planeD κ q v 1) ∧
        planeD κ q (J q.val v) 1 = planeD κ q v 0 :=
  immersion_of_P3_P5 d b J hJ h3 (p5_of_p5PrivatePieces d b J hJ h5)

end PLaplaceGenus.GNIntegrate.GNChain

#print axioms PLaplaceGenus.GNIntegrate.exists_holomorphic_expPeriods_eq_zero_of_privatePieces
#print axioms PLaplaceGenus.GNIntegrate.GNChain.p5_of_p5PrivatePieces
#print axioms PLaplaceGenus.GNIntegrate.GNChain.immersion_of_P3_P5PrivatePieces
