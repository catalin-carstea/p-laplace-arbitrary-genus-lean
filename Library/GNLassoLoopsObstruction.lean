import GNLassoLoopsBump

/-!
# Lasso loops, II: a null-homotopic loop in `K` refutes the Runge premise on `K`

For a holomorphic `1`-form `θ` and a holomorphic function `g`, the form `g θ` is closed
(`mextDeriv_holMul`), so its integral along a null-homotopic smooth loop `c` vanishes. If the
Runge premise `RungeOn Jf K` holds on a compact `K ⊇ range c`, the continuous functional
`f ↦ ∫₀¹ f (c t) θ(c'(t)) dt` vanishes on the dense subspace of holomorphic restrictions, hence
on all of `C(K, ℂ)` (`lineFun_eq_zero_of_rungeOn`). A localized bump at a point of `c` visited
once, where `θ(c') ≠ 0`, contradicts this (`not_rungeOn_of_nullhomotopic_loop`).

Consequently the *lasso* modification `ρ = σ ⬝ c ⬝ σ⁻¹ ⬝ γ` of a generator, with `c` a small
regular circle in a chart disk (null-homotopic) traversed once, makes the Runge premise P5' on
any compact `K ⊇ range ρ` false (`not_rungeOn_of_lasso`): lasso private points cannot feed
`P5LineSeed`/`P5Reduced` through `RungeOn` on the loop set.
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

/-- The form `g η` for a complex function `g`. -/
def holMul (g : X → ℂ) (η : RoughForm I₂ X ℂ 1) : RoughForm I₂ X ℂ 1 :=
  fun q => g q • η q

theorem isSmoothForm_holMul {g : X → ℂ} (hg : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ g)
    {η : RoughForm I₂ X ℂ 1} (hη : IsSmoothForm I₂ ∞ η) : IsSmoothForm I₂ ∞ (holMul g η) := by
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply] at hη ⊢
  intro x v
  exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt
    ((hg x).prodMk_space (hη x v))

/-- `g η` is closed for a holomorphic function `g` and a holomorphic `1`-form `η`. -/
theorem mextDeriv_holMul (hJ : ∀ q v, Jf q (Jf q v) = -v) {g : X → ℂ}
    (hg : IsHolomorphicFun Jf g) {η : RoughForm I₂ X ℂ 1} (hη : IsHolomorphicOneForm Jf η) :
    mextDeriv (holMul g η) = 0 := by
  obtain ⟨hgs, hgcr⟩ := hg
  obtain ⟨hηs, hηc, hηcr⟩ := hη
  refine ev2_ext fun q v w => ?_
  have hd : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) g q := (hgs q).mdifferentiableAt (by simp)
  have hL := mextDeriv_fun_smul_apply (I := I₂) (φ := η) (c := g) (hηs.of_le (by simp)) hd v w
  have h0 : ev2 (mextDeriv η) q v w = 0 := by rw [hηc]; rfl
  have hcr := mul_sub_mul_eq_zero_of_cr (hJ q) (α := cDeriv (I := I₂) g q)
    (β := ev1Lin η q) (fun u => hgcr q u) (fun u => by simp only [ev1Lin_apply, hηcr]) v w
  simp only [ev1Lin_apply] at hcr
  change ev2 (mextDeriv (fun y => g y • η y)) q v w = 0
  rw [hL, h0, mul_zero, add_zero]
  exact hcr

/-- The weight `θ(c'(t))` of the line integral along `c`. -/
def lineWeight (θ : RoughForm I₂ X ℂ 1) (c : ℝ → X) (t : ℝ) : ℂ :=
  θ (c t) fun _ => Manifold.curveVelocity I₂ c t

theorem continuous_lineWeight {θ : RoughForm I₂ X ℂ 1} (hθ : IsSmoothForm I₂ ∞ θ) {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ) I₂ ∞ c) : Continuous (lineWeight θ c) :=
  (hθ.of_le (by simp)).continuous_apply_curveVelocity (hc.of_le (by simp))

omit [IsManifold I₂ ∞ X] in
/-- A nowhere-vanishing form has nonzero weight at a regular parameter. -/
theorem lineWeight_ne_zero {θ : RoughForm I₂ X ℂ 1} (hθ : IsNowhereVanishing θ) {c : ℝ → X}
    {t : ℝ} (hv : Manifold.curveVelocity I₂ c t ≠ 0) : lineWeight θ c t ≠ 0 := by
  have e : lineWeight θ c t = ev1 θ (c t) (Manifold.curveVelocity I₂ c t) := by
    simp only [lineWeight, ev1]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [e]
  exact hθ _ _ hv

/-- A path, as a curve into a set containing its range. -/
def curveIn (K : Set X) {x y : X} (c : Path x y) (hK : range c ⊆ K) : ℝ → K :=
  fun t => ⟨c.extend t, hK (extend_mem_range c t)⟩

omit [ChartedSpace EM X] [IsManifold I₂ ∞ X] in
theorem continuous_curveIn (K : Set X) {x y : X} (c : Path x y) (hK : range c ⊆ K) :
    Continuous (curveIn K c hK) :=
  c.continuous_extend.subtype_mk _

/-- **Runge kills line integrals along null-homotopic loops.** If the Runge premise holds on a
compact `K` containing a null-homotopic smooth loop `c`, the line functional
`f ↦ ∫₀¹ f (c t) θ(c'(t)) dt` vanishes on all of `C(K, ℂ)`. -/
theorem lineFun_eq_zero_of_rungeOn [T2Space X] (hJ : ∀ q v, Jf q (Jf q v) = -v)
    {θ : RoughForm I₂ X ℂ 1} (hθ : IsHolomorphicOneForm Jf θ) {x : X} (c : Path x x)
    (hc : ContMDiff 𝓘(ℝ) I₂ ∞ c.extend) (hnull : c.Homotopic (Path.refl x)) (K : Set X)
    [CompactSpace K] (hK : range c ⊆ K) (hR : RungeOn Jf K) :
    lineFun (curveIn K c hK) (continuous_curveIn K c hK) (lineWeight θ c.extend)
      (continuous_lineWeight hθ.1 hc) = 0 := by
  set Λ := lineFun (curveIn K c hK) (continuous_curveIn K c hK) (lineWeight θ c.extend)
    (continuous_lineWeight hθ.1 hc)
  have hzero : EqOn Λ (fun _ => 0) (holRestrict Jf K : Set C(K, ℂ)) := by
    rintro f ⟨g, hg, hfg⟩
    change lineFun _ _ _ _ f = 0
    rw [lineFun_apply]
    have e1 : (∫ t in (0 : ℝ)..1, f (curveIn K c hK t) * lineWeight θ c.extend t) =
        pathIntegral (holMul g θ) c.extend 0 1 := by
      rw [pathIntegral_def]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hfg, curveIn, lineWeight, holMul]
      rfl
    rw [e1, ← pathClassIntegral_mk_eq_pathIntegral
      ((isSmoothForm_holMul hg.1 hθ.1).of_le (by simp)) (mextDeriv_holMul hJ hg hθ)
      (hc.of_le (by simp)) (γ := c) (fun t => (c.extend_apply t.property).symm)]
    rw [show (Path.Homotopic.Quotient.mk c) = Path.Homotopic.Quotient.mk (Path.refl x) from
      Path.Homotopic.Quotient.eq.mpr hnull, Path.Homotopic.Quotient.mk_refl,
      pathClassIntegral_refl]
  have h := Continuous.ext_on hR Λ.continuous continuous_const hzero
  ext1 f
  exact congrFun h f

/-- **No Runge on a set containing a null-homotopic loop with a visible point.** If `c` is a
null-homotopic smooth loop in the compact `K`, with a parameter `t₀ ∈ (0,1)` visited only once on
`[0,1]` where `θ(c'(t₀)) ≠ 0`, then the Runge premise fails on `K`. -/
theorem not_rungeOn_of_nullhomotopic_loop [T2Space X] (hJ : ∀ q v, Jf q (Jf q v) = -v)
    {θ : RoughForm I₂ X ℂ 1} (hθ : IsHolomorphicOneForm Jf θ) {x : X} (c : Path x x)
    (hc : ContMDiff 𝓘(ℝ) I₂ ∞ c.extend) (hnull : c.Homotopic (Path.refl x)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hw : lineWeight θ c.extend t₀ ≠ 0)
    (honce : ∀ t ∈ Icc (0 : ℝ) 1, c.extend t = c.extend t₀ → t = t₀) (K : Set X)
    [CompactSpace K] (hK : range c ⊆ K) : ¬ RungeOn Jf K := by
  intro hR
  have h0 := lineFun_eq_zero_of_rungeOn hJ hθ c hc hnull K hK hR
  obtain ⟨φ, -, -, -, hne⟩ := exists_bump_lineFun_ne_zero (continuous_curveIn K c hK)
    (continuous_lineWeight hθ.1 hc) ht₀ hw
    (fun t ht he => honce t ht (congrArg Subtype.val he)) univ_mem
  apply hne
  let f : C(K, ℂ) := ⟨fun k => (φ k : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have := congrArg (fun Λ : C(K, ℂ) →L[ℝ] ℂ => Λ f) h0
  simpa [lineFun_apply, f] using this

/-- **The lasso route is blocked.** Let `ρ = σ ⬝ c ⬝ σ⁻¹ ⬝ γ` be a lasso loop whose circle `c`
is a null-homotopic smooth loop, regular at a parameter `t₀ ∈ (0,1)` visited only once. For a
nowhere-vanishing holomorphic `θ`, the Runge premise fails on every compact `K ⊇ range ρ`. -/
theorem not_rungeOn_of_lasso [T2Space X] (hJ : ∀ q v, Jf q (Jf q v) = -v)
    {θ : RoughForm I₂ X ℂ 1} (hθ : IsHolomorphicOneForm Jf θ) (hnv : IsNowhereVanishing θ)
    {o y : X} (σ : Path o y) (c : Path y y) (γ : Path o o)
    (hc : ContMDiff 𝓘(ℝ) I₂ ∞ c.extend) (hnull : c.Homotopic (Path.refl y)) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hreg : Manifold.curveVelocity I₂ c.extend t₀ ≠ 0)
    (honce : ∀ t ∈ Icc (0 : ℝ) 1, c.extend t = c.extend t₀ → t = t₀) (K : Set X)
    [CompactSpace K] (hK : range (((σ.trans c).trans σ.symm).trans γ) ⊆ K) :
    ¬ RungeOn Jf K := by
  have hcK : range c ⊆ K := by
    refine Subset.trans ?_ hK
    simp only [Path.trans_range]
    exact subset_union_right.trans (subset_union_left.trans subset_union_left)
  exact not_rungeOn_of_nullhomotopic_loop hJ hθ c hc hnull ht₀ (lineWeight_ne_zero hnv hreg)
    honce K hcK

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.isSmoothForm_holMul
#print axioms PLaplaceGenus.GNIntegrate.mextDeriv_holMul
#print axioms PLaplaceGenus.GNIntegrate.lineWeight_ne_zero
#print axioms PLaplaceGenus.GNIntegrate.lineFun_eq_zero_of_rungeOn
#print axioms PLaplaceGenus.GNIntegrate.not_rungeOn_of_nullhomotopic_loop
#print axioms PLaplaceGenus.GNIntegrate.not_rungeOn_of_lasso
