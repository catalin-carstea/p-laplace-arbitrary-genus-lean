import GNLassoLoopsObstruction

/-!
# Lasso loops, III: the line-integral seed from private points on smooth pieces

`pieceFun owner c w` is the period map of a finite family of weighted curves `c s` in a compact
`K`, grouped into periods by `owner : σ → ι`:
`(pieceFun f) j = ∑_{owner s = j} ∫₀¹ f (c s t) w s t dt`. For line integrals of `a θ` along
smooth-piece loops, `w s t = θ(c_s'(t))`.

`exists_pieceSeed_of_privatePoints`: if every period `i` owns two *private points*
`c (π (i,m)) (τ (i,m))`, `m = 0, 1` — interior parameters visited by no other piece and only
once by their own piece on `[0,1]`, pairwise distinct, with nonzero weight — then there are
`L₀ ∈ C(K, ℂ)` and real linear `F₀ : ℂ^ι → C(K, ℂ)` with
`pieceFun (exp L₀) = 0` and `pieceFun (exp L₀ * F₀ v) = v` for all `v`: exactly the seed shape of
`GNChain.P5LineSeed`/`P5Reduced` with `Lq = id`.

The seed uses disjoint localized bumps `φ_a` (`exists_bump_lineFun_ne_zero`), the weight
`e^{L₀} = ∏_a (1 + z_a φ_a) = 1 + ∑_a z_a φ_a` with `Im z_a ≠ 0` (so `1 + z_a φ_a` has a continuous
principal logarithm), and two bumps per period so that the coefficients `z_{i,0}, z_{i,1}` with
nonzero imaginary parts can realize any period correction (`exists_im_ne_zero_sum_eq`).
-/

noncomputable section
open Set Function Filter Topology MeasureTheory

namespace PLaplaceGenus.GNIntegrate

/-- Two nonzero complex numbers `b₀, b₁` reach every target `T = z₀ b₀ + z₁ b₁` with
non-real coefficients. -/
theorem exists_im_ne_zero_sum_eq (b : Fin 2 → ℂ) (hb : ∀ m, b m ≠ 0) (T : ℂ) :
    ∃ z : Fin 2 → ℂ, (∀ m, (z m).im ≠ 0) ∧ ∑ m, z m * b m = T := by
  set q := b 0 / b 1
  set r := T / b 1
  have hq : q ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have key (x : ℂ) : ∑ m, ![x, r - x * q] m * b m = T := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, q, r]
    field_simp [hb 1]
    ring
  have hz (x : ℂ) (hx : x.im ≠ 0) (hy : (r - x * q).im ≠ 0) :
      ∀ m, (![x, r - x * q] m).im ≠ 0 := by
    intro m
    fin_cases m
    · exact hx
    · exact hy
  by_cases hA : (r - Complex.I * q).im ≠ 0
  · exact ⟨_, hz Complex.I (by simp) hA, key _⟩
  by_cases hB : (r - 2 * Complex.I * q).im ≠ 0
  · exact ⟨_, hz (2 * Complex.I) (by simp) hB, key _⟩
  simp only [ne_eq, not_not] at hA hB
  refine ⟨_, hz (1 + Complex.I) (by simp) ?_, key _⟩
  simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re] at hA hB ⊢
  norm_num at hA hB ⊢
  intro h
  apply hq
  apply Complex.ext <;> simp <;> linarith

section PieceSeed

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  {ι σ : Type*} [Fintype ι] [Fintype σ] [DecidableEq ι]

omit [T2Space K] in
theorem lineFun_complex_smul (c : ℝ → K) (hc : Continuous c) (w : ℝ → ℂ) (hw : Continuous w)
    (z : ℂ) (f : C(K, ℂ)) : lineFun c hc w hw (z • f) = z * lineFun c hc w hw f := by
  simp only [lineFun_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
  exact intervalIntegral.integral_const_mul z _

/-- The period map of weighted curves grouped by `owner`. -/
def pieceFun (owner : σ → ι) (c : σ → ℝ → K) (hc : ∀ s, Continuous (c s)) (w : σ → ℝ → ℂ)
    (hw : ∀ s, Continuous (w s)) : C(K, ℂ) →L[ℝ] (ι → ℂ) :=
  ContinuousLinearMap.pi fun j =>
    ∑ s, if owner s = j then lineFun (c s) (hc s) (w s) (hw s) else 0

omit [T2Space K] [Fintype ι] in
theorem pieceFun_apply (owner : σ → ι) (c : σ → ℝ → K) (hc : ∀ s, Continuous (c s))
    (w : σ → ℝ → ℂ) (hw : ∀ s, Continuous (w s)) (f : C(K, ℂ)) (j : ι) :
    pieceFun owner c hc w hw f j =
      ∑ s, if owner s = j then ∫ t in (0 : ℝ)..1, f (c s t) * w s t else 0 := by
  simp only [pieceFun, ContinuousLinearMap.pi_apply, sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · rfl
  · rfl

omit [T2Space K] [Fintype ι] in
theorem pieceFun_complex_smul (owner : σ → ι) (c : σ → ℝ → K) (hc : ∀ s, Continuous (c s))
    (w : σ → ℝ → ℂ) (hw : ∀ s, Continuous (w s)) (z : ℂ) (f : C(K, ℂ)) (j : ι) :
    pieceFun owner c hc w hw (z • f) j = z * pieceFun owner c hc w hw f j := by
  rw [pieceFun_apply, pieceFun_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs
  · exact lineFun_complex_smul (c s) (hc s) (w s) (hw s) z f
  · rw [mul_zero]

/-- The Banach-algebra exponential of `C(K, ℂ)` is the pointwise exponential. -/
theorem exp_continuousMap_apply' (f : C(K, ℂ)) (k : K) :
    NormedSpace.exp f k = Complex.exp (f k) := by
  let _ : NormedAlgebra ℚ C(K, ℂ) := NormedAlgebra.restrictScalars ℚ ℝ C(K, ℂ)
  have h := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℂ k)
    (continuous_eval_const k) f
  rw [Complex.exp_eq_exp_ℂ]
  exact h

/-- A real continuous function, as a complex one. -/
def cplx (φ : C(K, ℝ)) : C(K, ℂ) := ⟨fun x => (φ x : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩

/-- **Line-integral seed from private points.** If every period `i` owns two pairwise distinct
private points of nonzero weight, interior to their pieces and visited once on `[0,1]` by the
whole family, then `pieceFun` has an exponential seed with identity linearization. -/
theorem exists_pieceSeed_of_privatePoints (owner : σ → ι) (c : σ → ℝ → K)
    (hc : ∀ s, Continuous (c s)) (w : σ → ℝ → ℂ) (hw : ∀ s, Continuous (w s))
    (π : ι × Fin 2 → σ) (hπ : ∀ a, owner (π a) = a.1) (τ : ι × Fin 2 → ℝ)
    (hτ : ∀ a, τ a ∈ Ioo (0 : ℝ) 1) (hwτ : ∀ a, w (π a) (τ a) ≠ 0)
    (honce : ∀ a s, ∀ t ∈ Icc (0 : ℝ) 1, c s t = c (π a) (τ a) → s = π a ∧ t = τ a)
    (hinj : Injective fun a => c (π a) (τ a)) :
    ∃ (L₀ : C(K, ℂ)) (F₀ : (ι → ℂ) →L[ℝ] C(K, ℂ)),
      pieceFun owner c hc w hw (NormedSpace.exp L₀) = 0 ∧
      ∀ v, pieceFun owner c hc w hw (NormedSpace.exp L₀ * F₀ v) = v := by
  classical
  set P := pieceFun owner c hc w hw
  set p : ι × Fin 2 → K := fun a => c (π a) (τ a)
  obtain ⟨U, hU, hUd⟩ := Set.Finite.t2_separation (Set.finite_range p)
  have hdisj (a a' : ι × Fin 2) (h : a ≠ a') : Disjoint (U (p a)) (U (p a')) :=
    hUd (mem_range_self a) (mem_range_self a') (fun he => h (hinj he))
  let Bad (a : ι × Fin 2) : Set K := ⋃ s ∈ Finset.univ.erase (π a), c s '' Icc 0 1
  have hBad (a : ι × Fin 2) : IsClosed (Bad a) :=
    isClosed_biUnion_finset fun s _ => (isCompact_Icc.image (hc s)).isClosed
  have hpBad (a : ι × Fin 2) : p a ∉ Bad a := by
    intro h
    obtain ⟨s, hs, t, ht, he⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_erase.mp hs).1 (honce a s t ht he).1
  have hV (a : ι × Fin 2) : U (p a) ∩ (Bad a)ᶜ ∈ 𝓝 (p a) :=
    inter_mem ((hU _).2.mem_nhds (hU _).1) ((hBad a).isOpen_compl.mem_nhds (hpBad a))
  have hbump (a : ι × Fin 2) := exists_bump_lineFun_ne_zero (hc (π a)) (hw (π a)) (hτ a)
    (hwτ a) (fun t ht he => (honce a (π a) t ht he).2) (hV a)
  choose φ hφI hφV hφp hφne using hbump
  set b : ι × Fin 2 → ℂ := fun a => ∫ t in (0 : ℝ)..1, (φ a (c (π a) t) : ℂ) * w (π a) t
  have hb (a : ι × Fin 2) : b a ≠ 0 := hφne a
  let Φ (a : ι × Fin 2) : C(K, ℂ) := cplx (φ a)
  have hφU (a : ι × Fin 2) (x : K) (hx : φ a x ≠ 0) : x ∈ U (p a) := by
    by_contra h
    exact hx (hφV a x (fun hx' => h hx'.1))
  have hφs (a : ι × Fin 2) (s : σ) (hs : s ≠ π a) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      φ a (c s t) = 0 :=
    hφV a _ (fun hx => hx.2 (mem_iUnion₂.mpr
      ⟨s, Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩, t, ht, rfl⟩))
  have hPΦ (a : ι × Fin 2) (j : ι) : P (Φ a) j = if a.1 = j then b a else 0 := by
    rw [pieceFun_apply, Finset.sum_eq_single (π a)]
    · rw [hπ a]
      rfl
    · intro s _ hs
      split_ifs
      · rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ))]
        · simp
        · intro t ht
          rw [uIcc_of_le zero_le_one] at ht
          simp [Φ, cplx, hφs a s hs t ht]
      · rfl
    · simp
  -- the coefficients
  have hzex (i : ι) := exists_im_ne_zero_sum_eq (fun m => b (i, m)) (fun m => hb (i, m))
    (-(P 1 i))
  choose zz hzim hzsum using hzex
  let z (a : ι × Fin 2) : ℂ := zz a.1 a.2
  have hslit (a : ι × Fin 2) (x : K) : 1 + z a * (φ a x : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_cases h : φ a x = 0
    · left
      simp [h]
    · right
      simpa [Complex.mul_im, h] using hzim a.1 a.2
  let ℓ (a : ι × Fin 2) : C(K, ℂ) :=
    ⟨fun x => Complex.log (1 + z a * (φ a x : ℂ)),
      (continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (φ a).continuous))).clog (hslit a)⟩
  let L₀ : C(K, ℂ) := ∑ a, ℓ a
  have hexp : NormedSpace.exp L₀ = 1 + ∑ a, z a • Φ a := by
    ext x
    rw [exp_continuousMap_apply']
    simp only [L₀, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.add_apply,
      ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul]
    change Complex.exp (∑ a, Complex.log (1 + z a * (φ a x : ℂ))) =
      1 + ∑ a, z a * (φ a x : ℂ)
    by_cases h : ∃ a, φ a x ≠ 0
    · obtain ⟨a₀, ha₀⟩ := h
      have hz (a : ι × Fin 2) (ha : a ≠ a₀) : φ a x = 0 := by
        by_contra hne
        exact (hdisj a a₀ ha).ne_of_mem (hφU a x hne) (hφU a₀ x ha₀) rfl
      rw [Finset.sum_eq_single a₀ (fun a _ ha => by simp [hz a ha]) (by simp),
        Finset.sum_eq_single a₀ (fun a _ ha => by simp [hz a ha]) (by simp)]
      exact Complex.exp_log (Complex.slitPlane_ne_zero (hslit a₀ x))
    · simp only [not_exists, ne_eq, not_not] at h
      simp [h]
  let E' : C(K, ℂ) := ⟨fun x => Complex.exp (-(L₀ x)), Complex.continuous_exp.comp L₀.continuous.neg⟩
  have hE' : NormedSpace.exp L₀ * E' = 1 := by
    ext x
    simp only [ContinuousMap.mul_apply, exp_continuousMap_apply', ContinuousMap.one_apply]
    change Complex.exp (L₀ x) * Complex.exp (-(L₀ x)) = 1
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  let F₀lin : (ι → ℂ) →ₗ[ℝ] C(K, ℂ) :=
    { toFun := fun v => E' * ∑ i, (v i / b (i, 0)) • Φ (i, 0)
      map_add' := fun v v' => by
        simp only [Pi.add_apply, add_div, add_smul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_div_assoc, smul_assoc,
          ← Finset.smul_sum, mul_smul_comm] }
  let F₀ : (ι → ℂ) →L[ℝ] C(K, ℂ) := LinearMap.toContinuousLinearMap F₀lin
  have hF₀ (v : ι → ℂ) : NormedSpace.exp L₀ * F₀ v = ∑ i, (v i / b (i, 0)) • Φ (i, 0) := by
    change NormedSpace.exp L₀ * (E' * _) = _
    rw [← mul_assoc, hE', one_mul]
  refine ⟨L₀, F₀, ?_, fun v => ?_⟩
  · -- the seed has zero periods
    funext j
    rw [hexp, map_add, map_sum]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.zero_apply]
    simp only [show ∀ a : ι × Fin 2, P (z a • Φ a) j = z a * (if a.1 = j then b a else 0) from
      fun a => by rw [pieceFun_complex_smul, hPΦ]]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [z, ite_true]
      rw [hzsum j]
      ring
    · intro i _ hij
      simp [hij]
    · simp
  · -- the correction directions have identity linearization
    funext j
    rw [hF₀, map_sum]
    simp only [Finset.sum_apply]
    simp only [show ∀ i : ι, P ((v i / b (i, 0)) • Φ (i, 0)) j =
        v i / b (i, 0) * (if i = j then b (i, 0) else 0) from
      fun i => by rw [pieceFun_complex_smul, hPΦ]]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true]
      exact div_mul_cancel₀ _ (hb (j, 0))
    · intro i _ hij
      simp [hij]
    · simp

end PieceSeed

end PLaplaceGenus.GNIntegrate

#print axioms PLaplaceGenus.GNIntegrate.exists_im_ne_zero_sum_eq
#print axioms PLaplaceGenus.GNIntegrate.exists_pieceSeed_of_privatePoints
