import Proof.FoundationSupplement.TauCeti.Analysis.PDE.Regularity.FlatBoundary
import TauCeti.Analysis.Sobolev.W1p.Localization
noncomputable section
open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace NNReal
namespace TauCeti.PDE
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega H U V : Opens (EuclideanSpace ℝ ι)}
  {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ} {K : ℝ≥0}
  {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : EuclideanSpace ℝ ι → ℝ}
set_option maxHeartbeats 800000 in
/-- Localization preserves the coefficients and principal forcing where
the cutoff is one on a neighborhood. -/
theorem UniformlyEllipticOn.exists_localized_weakSolution_of_flatBoundary_with_readings (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x))
      ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U) :
    ∃ (a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (K' : ℝ≥0)
      (w : W1p0 mu H 2) (g' : Lp ℝ 2 (mu.restrict H)),
      UniformlyEllipticOn H a' lam Lam ∧
      LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
      IsWeakSolutionDirichlet a' 0 0 g' w ∧
      (∀ᵐ x ∂mu.restrict (Omega ⊓ V), W1p.value (w : W1p mu H 2) x =
        W1p.value u x) ∧
      (∀ᵐ x ∂mu.restrict (Omega ⊓ V), W1p.gradient (w : W1p mu H 2) x =
        W1p.gradient u x) ∧
      EqOn a' a (Omega ⊓ V : Opens (EuclideanSpace ℝ ι)) ∧
      (∀ᵐ x ∂mu.restrict (Omega ⊓ V), g' x =
        f x - ⟪b x, W1p.gradient u x⟫_ℝ - c x * W1p.value u x) := by
  -- Near `closure V`, the field agrees with a Lipschitz field `a'` uniformly elliptic on `H`.
  obtain ⟨a', K', M, W, hVW, hWU, ha', hK', hM', haa'⟩ :=
    ha.exists_lipschitzWith_eqOn_inter (T := H) hK (hΩU ▸ subset_rfl) hV hVU
  set Ω₁ : Opens (EuclideanSpace ℝ ι) := Omega ⊓ W
  have hΩ₁ : Ω₁ ≤ Omega := inf_le_left
  have hWU' : (W : Set (EuclideanSpace ℝ ι)) ⊆ U := SetLike.coe_subset_coe.mpr hWU
  -- Near `U` the domain is the half-space, so `Ω ∩ W ⊆ H`.
  have hΩ₁H : Ω₁ ≤ H := fun x hx => by
    have hxU : x ∈ (Omega : Set (EuclideanSpace ℝ ι)) ∩ U := ⟨hx.1, hWU' hx.2⟩
    rw [hΩU] at hxU
    exact hxU.1
  -- On `Ω ∩ W`, the restriction of `u` solves the equation with the principal coefficient `a'`,
  -- and the lower-order terms move to the right-hand side.
  set u₁ := W1p.restrictL hΩ₁ u
  have hsub : (Ω₁ : Set (EuclideanSpace ℝ ι)) ⊆ Omega := hΩ₁
  have hle : mu.restrict Ω₁ ≤ mu.restrict Omega := Measure.restrict_mono_set _ hsub
  have hf₁ : MemLp f 2 (mu.restrict Ω₁) := (Lp.memLp f).mono_measure hle
  let f₁ := hf₁.toLp f
  have hEq (v : W1p0 mu Ω₁ 2) :
      energyFormH1 a' b c u₁ v.val = ∫ x in Ω₁, f₁ x * W1p.value v.val x ∂mu := by
    rw [energyFormH1_def, setIntegral_congr_fun Ω₁.isOpen.measurableSet
      (fun x hx => by rw [haa' ⟨⟨hx.1, hWU' hx.2⟩, hx.2⟩]), ← energyFormH1_def]
    rw [energyFormH1_restrictL_eq_setIntegral hΩ₁ hu v]
    apply integral_congr_ae
    filter_upwards [hf₁.coeFn_toLp] with x hx
    rw [hx]
  let G (x : EuclideanSpace ℝ ι) := f₁ x - ⟪b x, W1p.gradient u₁ x⟫_ℝ - c x * W1p.value u₁ x
  have hb₁ := hb.mono_measure hle
  have hc₁ := hc.mono_measure hle
  have hLb : MemLp (fun x => ⟪b x, W1p.gradient u₁ x⟫_ℝ) 2 (mu.restrict Ω₁) :=
    MemLp.of_bilin (inner ℝ) 1 hb₁ (Lp.memLp _) continuous_inner
      (.of_forall fun x => by simpa using nnNorm_inner_le_nnNorm (b x) (W1p.gradient u₁ x))
  have hG : MemLp G 2 (mu.restrict Ω₁) :=
    ((Lp.memLp f₁).sub hLb).sub (hc₁.fun_mul (Lp.memLp _))
  let g := hG.toLp G
  have hg (v : W1p0 mu Ω₁ 2) :
      energyFormH1 a' 0 0 u₁ v.val = ∫ x in Ω₁, g x * W1p.value v.val x ∂mu := by
    rw [energyFormH1_principal_eq_setIntegral_sub
      (memLp_energyIntegrand_of_continuous hM' hK'.continuous _) hb₁ hc₁ hEq v]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with x hx
    rw [show g x = G x from hx]
  -- A cutoff equal to one near `closure V` and supported in `W`.
  obtain ⟨ψ, N, hψ, -, hψ1, hψc, hψs, hN, hψN, hgradN⟩ :=
    hV.exists_contDiff_cutoff_with_bounds W.isOpen hVW
  have hψ_V : ∀ x ∈ closure (V : Set (EuclideanSpace ℝ ι)), ψ x = 1 ∧ ∇ ψ x = 0 := fun x hx => by
    have hev : ψ =ᶠ[nhds x] fun _ => (1 : ℝ) := mem_interior_iff_mem_nhds.1 (hψ1 hx)
    exact ⟨hev.eq_of_nhds, hev.gradient_eq.trans (gradient_fun_const x 1)⟩
  -- The zero boundary values of `u` give `ψ u ∈ H¹₀(Ω ∩ W)`.
  obtain ⟨v, hv⟩ := hu0 ψ hψ hψc (hψs.trans hWU')
  have hv0 : ∀ᵐ x ∂mu.restrict Omega, x ∉ tsupport ψ → W1p.value (v : W1p mu Omega 2) x = 0 := by
    filter_upwards [hv] with x hx hxψ
    rw [hx, image_eq_zero_of_notMem_tsupport hxψ, zero_mul]
  have hmem := W1p.restrictL_mem_w1p0Submodule_of_isCompact hψc hψs v.2 hv0
  have hψu : W1p.contDiffSMul ψ hψ hN (fun x _ => hψN x) (fun x _ => hgradN x) u₁ =
      W1p.restrictL hΩ₁ (v : W1p mu Omega 2) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_contDiffSMul_ae hψ hN (fun x _ => hψN x) (fun x _ => hgradN x) u₁,
      W1p.value_restrictL_ae hΩ₁ u, W1p.value_restrictL_ae hΩ₁ (v : W1p mu Omega 2),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩ₁) hv] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, smul_eq_mul]
  -- Extended by zero, `ψ u` solves an equation on all of `H`.
  have hts : tsupport ψ ∩ H ⊆ (Ω₁ : Set (EuclideanSpace ℝ ι)) := fun x hx => by
    have hxU : x ∈ (H : Set (EuclideanSpace ℝ ι)) ∩ U := ⟨hx.2, hWU' (hψs hx.1)⟩
    rw [← hΩU] at hxU
    exact ⟨hxU.1, hψs hx.1⟩
  obtain ⟨w, g', hw, hg', hwv, hwg⟩ := exists_isWeakSolutionDirichlet_extendByZeroL_contDiffSMul_of_mem
    hM' hK' hΩ₁H hg hψ hψc hts hN _ _ (hψu ▸ hmem)
  -- On `Ω ∩ V`, the gradient of `ψ u` is that of `u`.
  have hVW' : (V : Set (EuclideanSpace ℝ ι)) ⊆ W := subset_closure.trans hVW
  have hΩVΩ₁ : ((Omega ⊓ V : Opens (EuclideanSpace ℝ ι)) : Set (EuclideanSpace ℝ ι)) ⊆ Ω₁ :=
    fun x hx => ⟨hx.1, hVW' hx.2⟩
  have hΩV : Omega ⊓ V ≤ H := fun x hx => hΩ₁H (hΩVΩ₁ hx)
  have hgradV : ∀ᵐ x ∂mu.restrict (Omega ⊓ V), W1p.gradient (w : W1p mu H 2) x =
      W1p.gradient (W1p.restrictL (inf_le_left : Omega ⊓ V ≤ Omega) u) x := by
    filter_upwards [W1p.gradient_restrictL_ae (inf_le_left : Omega ⊓ V ≤ Omega) u,
      ae_restrict_of_ae_restrict_of_subset hΩVΩ₁ (W1p.gradient_restrictL_ae hΩ₁ u),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩV) hwg,
      ae_restrict_mem (Omega ⊓ V).isOpen.measurableSet] with x h1 h2 h3 hx
    have hxV := hψ_V x (subset_closure hx.2)
    rw [h1, h3, indicator_of_mem (hΩVΩ₁ hx), hxV.1, hxV.2, one_smul, smul_zero, add_zero, h2]
  refine ⟨a', K', w, g', ha', hK', hw, ?_, ?_, ?_, ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩVΩ₁
        (W1p.value_restrictL_ae hΩ₁ u),
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩV) hwv,
      ae_restrict_mem (Omega ⊓ V).isOpen.measurableSet] with x h1 h2 hx
    have hxV := hψ_V x (subset_closure hx.2)
    rw [h2, indicator_of_mem (hΩVΩ₁ hx), hxV.1, one_mul, h1]
  · filter_upwards [hgradV,
      W1p.gradient_restrictL_ae (inf_le_left : Omega ⊓ V ≤ Omega) u] with x h1 h2
    exact h1.trans h2

  · intro x hx
    exact haa' ⟨⟨hx.1, hWU' (hVW' hx.2)⟩, hVW' hx.2⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hΩV) hg',
      ae_restrict_of_ae_restrict_of_subset hΩVΩ₁ hG.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hΩVΩ₁ hf₁.coeFn_toLp,
      ae_restrict_of_ae_restrict_of_subset hΩVΩ₁ (W1p.value_restrictL_ae hΩ₁ u),
      ae_restrict_of_ae_restrict_of_subset hΩVΩ₁ (W1p.gradient_restrictL_ae hΩ₁ u),
      ae_restrict_mem (Omega ⊓ V).isOpen.measurableSet] with x hxg hxG hxf hxu hxgrad hx
    have hp : ψ =ᶠ[nhds x] fun _ => (1 : ℝ) :=
      mem_interior_iff_mem_nhds.1 (hψ1 (subset_closure hx.2))
    have hdiv : divMatrixGradient a' ψ x = 0 := by
      rw [divMatrixGradient_def]
      apply Finset.sum_eq_zero
      intro i _
      have hp₀ : (fun y => matrixBilinearForm (a' y) (EuclideanSpace.basisFun ι ℝ i) (∇ ψ y))
          =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [hp.gradient] with y hy
        rw [hy, gradient_fun_const, map_zero]
      rw [hp₀.lineDeriv_eq]
      simp [lineDeriv]
    rw [hxg, indicator_of_mem (hΩVΩ₁ hx), localizedForcing_def, (hψ_V x (subset_closure hx.2)).1,
      (hψ_V x (subset_closure hx.2)).2, hdiv]
    simp only [one_mul, map_zero, zero_apply, sub_zero, mul_zero]
    rw [show g x = G x from hxG]
    exact congrArg₂ (· - ·) (congrArg₂ (· - ·) hxf (congrArg (inner ℝ (b x)) hxgrad))
      (congrArg (c x * ·) hxu)

theorem UniformlyEllipticOn.exists_localized_weakSolution_of_flatBoundary (hΩU : (Omega : Set (EuclideanSpace ℝ ι)) ∩ U = (H : Set (EuclideanSpace ℝ ι)) ∩ U)
    (ha : UniformlyEllipticOn ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U) a lam Lam)
    (hK : LipschitzOnWith K (fun x => matrixBilinearForm (a x))
      ((Omega : Set (EuclideanSpace ℝ ι)) ∩ U))
    (hb : MemLp b ⊤ (mu.restrict Omega)) (hc : MemLp c ⊤ (mu.restrict Omega))
    {f : Lp ℝ 2 (mu.restrict Omega)} {u : W1p mu Omega 2}
    (hu : ∀ v : W1p0 mu Omega 2, energyFormH1 a b c u (v : W1p mu Omega 2) =
      ∫ x in Omega, f x * W1p.value (v : W1p mu Omega 2) x ∂mu)
    (hu0 : ∀ ψ : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U → ∃ v : W1p0 mu Omega 2,
        W1p.value (v : W1p mu Omega 2) =ᵐ[mu.restrict Omega] fun x => ψ x * W1p.value u x)
    (hV : IsCompact (closure (V : Set (EuclideanSpace ℝ ι))))
    (hVU : closure (V : Set (EuclideanSpace ℝ ι)) ⊆ U) :
    ∃ (a' : EuclideanSpace ℝ ι → Matrix ι ι ℝ) (K' : ℝ≥0)
      (w : W1p0 mu H 2) (g' : Lp ℝ 2 (mu.restrict H)),
      UniformlyEllipticOn H a' lam Lam ∧
      LipschitzWith K' (fun x => matrixBilinearForm (a' x)) ∧
      IsWeakSolutionDirichlet a' 0 0 g' w ∧
      (∀ᵐ x ∂mu.restrict (Omega ⊓ V), W1p.value (w : W1p mu H 2) x =
        W1p.value u x) ∧
      (∀ᵐ x ∂mu.restrict (Omega ⊓ V), W1p.gradient (w : W1p mu H 2) x =
        W1p.gradient u x) := by
  obtain ⟨a', K', w, g, ha', hK', hw, hv, hgrad, _, _⟩ :=
    ha.exists_localized_weakSolution_of_flatBoundary_with_readings hΩU hK hb hc hu hu0 hV hVU
  exact ⟨a', K', w, g, ha', hK', hw, hv, hgrad⟩

#print axioms UniformlyEllipticOn.exists_localized_weakSolution_of_flatBoundary_with_readings
#print axioms UniformlyEllipticOn.exists_localized_weakSolution_of_flatBoundary
end TauCeti.PDE
