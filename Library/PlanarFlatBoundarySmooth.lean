import ShiftedFlatWeakDirichletJet
import Proof.FoundationSupplement.Bridge66dd4d8.W1p  -- BRIDGE-IMPORT (A.1 names restored for 66dd4d8)

noncomputable section

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Set Metric TopologicalSpace MeasureTheory Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace Gradient Topology

namespace PLaplaceGenus

open DirichletHolder

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- An open set with compact closure strictly between a compact closure and an open set. -/
theorem planar_exists_opens_between {V U₀ : Opens E} (hV : IsCompact (closure (V : Set E)))
    (hVU : closure (V : Set E) ⊆ U₀) :
    ∃ V' : Opens E, closure (V : Set E) ⊆ V' ∧ closure (V' : Set E) ⊆ U₀ ∧
      IsCompact (closure (V' : Set E)) := by
  obtain ⟨S, hS, hVS, hSU, hSc⟩ := exists_open_between_and_isCompact_closure hV U₀.isOpen hVU
  exact ⟨⟨S, hS⟩, hVS, hSU, hSc⟩

/-- Flat boundary Sobolev regularity of every order for the homogeneous-trace
divergence-form problem.  A local weak solution on `Ω`, which agrees with a
zero-trace field on the coordinate half-space `H` and whose domain coincides
with `H` on the open patch `U₀`, has `W^{m+2,2}` regularity on `Ω ∩ V` for every
`V ⋐ U₀`, when the forcing is `W^{m,2}` and the coefficients are `C^{m+1}`. -/
theorem planar_flat_weak_sobolev_of_zeroTrace
    (j k : Fin 2) (hjk : j ≠ k) {H : Opens E} (hH : ∀ x, x ∈ H ↔ 0 < x k)
    {U : Set E} (hU : IsOpen U) {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (hAk : ∀ x ∈ U, a x k k ≠ 0) (m : ℕ) :
    ∀ {Ω U₀ : Opens E}, Ω ≤ H → (Ω : Set E) ∩ U₀ = (H : Set E) ∩ U₀ →
      IsCompact (closure (Ω : Set E)) → closure (Ω : Set E) ⊆ U →
      UniformlyEllipticOn ((Ω : Set E) ∩ U₀) a lam Lam →
      LipschitzOnWith K (fun x => matrixBilinearForm (a x)) ((Ω : Set E) ∩ U₀) →
      (∀ i l, ContDiffOn ℝ (m + 1 : ℕ) (fun x => a x i l) U) →
      ∀ (wH : W1p0 volume H 2) (u : W1p volume Ω 2),
      (W1p.value u : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (W1p.value wH.val : E → ℝ) →
      ∀ (F : Wkp volume Ω 2 m),
      (∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x, (φ : E → ℝ) x • Wkp.value m F x) →
      ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ U₀ →
      ∃ Z : Wkp volume (Ω ⊓ V) 2 (m + 2),
        Wkp.value (m + 2) Z = W1p.value (W1p.restrictL (inf_le_left : Ω ⊓ V ≤ Ω) u) := by
  let ν := b k
  have hν : ν ≠ 0 := by
    have h := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one k
    change ‖ν‖ = 1 at h
    intro hz
    simp [hz] at h
  have hHν (x : E) : x ∈ H ↔ 0 < ⟪x, ν⟫_ℝ := by
    rw [show ν = b k from rfl, EuclideanSpace.inner_basisFun_real]
    exact hH x
  have hflow (t : ℝ) : MapsTo (· + t • b j) H H :=
    TauCeti.mapsTo_add_smul_of_halfSpace hHν
      ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero hjk) t
  induction m with
  | zero =>
    intro Ω U₀ hΩH hgeom hΩ hΩU hEll hLip ha wH u huw F hu V hV hVU
    have haC (i l : Fin 2) : ContinuousOn (fun x => a x i l) (closure (Ω : Set E)) :=
      (ha i l).continuousOn.mono hΩU
    obtain ⟨D, _, _, _, _, hD, _, _, _, _⟩ :=
      planar_local_flat_H2_and_globalWitness hΩH hgeom hΩ hν hHν haC hEll hLip wH huw
        (Wkp.value 0 F) hu hV hVU
    refine ⟨D, ?_⟩
    rw [Wkp.value_succ, Wkp.value_one, hD]
  | succ m ih =>
    intro Ω U₀ hΩH hgeom hΩ hΩU hEll hLip ha wH u huw F hu V hV hVU
    have haC (i l : Fin 2) : ContinuousOn (fun x => a x i l) (closure (Ω : Set E)) :=
      (ha i l).continuousOn.mono hΩU
    have haLow (i l : Fin 2) : ContDiffOn ℝ (m + 1 : ℕ) (fun x => a x i l) U :=
      (ha i l).of_le (by exact_mod_cast Nat.le_succ (m + 1))
    obtain ⟨V', hVV', hV'U, hV'⟩ := planar_exists_opens_between hV hVU
    obtain ⟨V'', hVV'', hV''V', hV''⟩ := planar_exists_opens_between hV hVV'
    -- regularity of `u` one order lower on the first patch
    let F₀ := Wkp.lowerOrder m F
    have hu₀ (φ : 𝓓(Ω, ℝ)) : energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x, (φ : E → ℝ) x • Wkp.value m F₀ x := by
      simpa only [F₀, Wkp.value_succ] using hu φ
    obtain ⟨W, hW⟩ := ih hΩH hgeom hΩ hΩU hEll hLip haLow wH u huw F₀ hu₀ V' hV' hV'U
    -- a global half-space witness for `u` on the first patch
    obtain ⟨_, A₁, K₁, w₁, g₁, _, hEll₁, hLip₁, hw₁, hwv₁⟩ :=
      planar_local_flat_H2_and_globalWitness hΩH hgeom hΩ hν hHν haC hEll hLip wH huw
        (Wkp.value m F₀) hu₀ hV' hV'U
    let Ω₁ : Opens E := Ω ⊓ V'
    have h₁ : Ω₁ ≤ Ω := inf_le_left
    have h₁H : Ω₁ ≤ H := h₁.trans hΩH
    have h₁cl : closure (Ω₁ : Set E) ⊆ closure (Ω : Set E) := closure_mono h₁
    have hΩ₁ : IsCompact (closure (Ω₁ : Set E)) := hΩ.of_isClosed_subset isClosed_closure h₁cl
    have hΩ₁U : closure (Ω₁ : Set E) ⊆ U := h₁cl.trans hΩU
    have hgeom₁ : (Ω₁ : Set E) ∩ V' = (H : Set E) ∩ V' := by
      apply Subset.antisymm
      · exact fun _ hx => ⟨h₁H hx.1, hx.2⟩
      · intro x hx
        have hxU := subset_closure.trans hV'U hx.2
        have hxb : x ∈ (Ω : Set E) ∩ U₀ := hgeom ▸ ⟨hx.1, hxU⟩
        exact ⟨⟨hxb.1, hx.2⟩, hx.2⟩
    let u₁ := W1p.restrictL h₁ u
    let F₁ := Wkp.restrictL h₁ (m + 1) F
    have hu₁ := planar_weak_equation_testFunction_restrict h₁ hΩ haC u (m + 1) F hu
    have hwv₁' : (W1p.value w₁.val : E → ℝ) =ᵐ[volume.restrict (Ω₁ : Set E)]
        (W1p.value u₁ : E → ℝ) := hwv₁.trans (W1p.value_restrictL_ae h₁ u).symm
    -- the tangential derivative and its equation
    obtain ⟨dH, G, hd, hG⟩ := planar_local_tangential_differentiation h₁H hU hΩ₁ hΩ₁U hflow
      hEll₁ hLip₁.lipschitzOnWith hw₁ hwv₁' m ha W hW F₁ hu₁
    have hgeomSub : ((Ω₁ : Set E) ∩ V') ⊆ (Ω : Set E) ∩ U₀ :=
      fun _ hx => ⟨h₁ hx.1, subset_closure.trans hV'U hx.2⟩
    obtain ⟨T, hT⟩ := ih h₁H hgeom₁ hΩ₁ hΩ₁U (hEll.mono_set hgeomSub) (hLip.mono hgeomSub)
      haLow dH (W1p.restrictL h₁H dH.val) (W1p.value_restrictL_ae h₁H dH.val) G hG V'' hV''
      hV''V'
    -- recover one more normal derivative from the equation
    let Ω₂ : Opens E := Ω₁ ⊓ V''
    have h₂ : Ω₂ ≤ Ω₁ := inf_le_left
    have h₂cl : closure (Ω₂ : Set E) ⊆ closure (Ω₁ : Set E) := closure_mono h₂
    have hΩ₂ : IsCompact (closure (Ω₂ : Set E)) := hΩ₁.of_isClosed_subset isClosed_closure h₂cl
    have hΩ₂U : closure (Ω₂ : Set E) ⊆ U := h₂cl.trans hΩ₁U
    let u₂ := W1p.restrictL h₂ u₁
    let W₂ := Wkp.restrictL h₂ (m + 2) W
    have hW₂ : Wkp.value (m + 2) W₂ = W1p.value u₂ :=
      planar_wkp_restrict_value_eq_w1p h₂ (m + 2) u₁ W hW
    have hT₂ : HasWeakLineDerivOn volume Ω₂ (W1p.value u₂) (Wkp.value (m + 2) T) (b j) := by
      rw [hT]
      exact ((hd.mono h₂).congr_ae (W1p.value_restrictL_ae h₂ u₁).symm).congr_ae_deriv
        (W1p.value_restrictL_ae h₂ _).symm
    have hu₂ := planar_weak_equation_testFunction_restrict h₂ hΩ₁
      (fun i l => (haC i l).mono h₁cl) u₁ (m + 1) F₁ hu₁
    obtain ⟨Z, hZ⟩ := planar_exists_sobolev_order_of_weak_flux_and_tangent_nat
      hU hΩ₂ hΩ₂U (m + 1) ha j k hjk hAk u₂ W₂ hW₂ T hT₂ _ hu₂
    have hle : Ω ⊓ V ≤ Ω₂ := fun x hx =>
      ⟨⟨hx.1, hVV' (subset_closure hx.2)⟩, hVV'' (subset_closure hx.2)⟩
    refine ⟨Wkp.restrictL hle (m + 3) Z, ?_⟩
    apply Lp.ext
    have h₀ := Wkp.value_restrictL_ae hle (m + 3) Z
    rw [hZ] at h₀
    have hval : (W1p.value u₂ : E → ℝ) =ᵐ[volume.restrict (Ω₂ : Set E)] (W1p.value u : E → ℝ) :=
      (W1p.value_restrictL_ae h₂ u₁).trans
        (ae_restrict_of_ae_restrict_of_subset h₂ (W1p.value_restrictL_ae h₁ u))
    have hval' : (W1p.value u₂ : E → ℝ) =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)]
        (W1p.value u : E → ℝ) := ae_restrict_of_ae_restrict_of_subset hle hval
    exact h₀.trans (hval'.trans (W1p.value_restrictL_ae inf_le_left u).symm)

/-- A uniformly elliptic coefficient field has nonzero diagonal entries. -/
theorem planar_uniformlyEllipticOn_diag_ne_zero {S : Set E} {a : E → Matrix (Fin 2) (Fin 2) ℝ}
    {lam Lam : ℝ} (hEll : UniformlyEllipticOn S a lam Lam) (k : Fin 2) {x : E} (hx : x ∈ S) :
    a x k k ≠ 0 := by
  have h := (hEll.2.2 hx).1 (b k)
  rw [← matrixBilinearForm_self, matrixBilinearForm_apply,
    (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one k] at h
  have hv : (b k : E) ⬝ᵥ (a x *ᵥ (b k : E)) = a x k k := by
    simp [dotProduct, Matrix.mulVec, EuclideanSpace.basisFun_apply]
  rw [hv, one_pow, mul_one] at h
  exact (lt_of_lt_of_le hEll.1 h).ne'

/-- Entrywise `C¹` coefficients on a convex compact set have Lipschitz bilinear forms. -/
theorem exists_lipschitzOnWith_matrixBilinearForm_of_contDiffOn {S : Set E}
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} (ha : ∀ i l, ContDiffOn ℝ 1 (fun x => a x i l) S)
    (hS : Convex ℝ S) (hS' : IsCompact S) :
    ∃ K, LipschitzOnWith K (fun x => matrixBilinearForm (a x)) S := by
  have hsum (x : E) : matrixBilinearForm (a x) =
      ∑ i, ∑ l, a x i l • matrixBilinearForm (Matrix.single i l (1 : ℝ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (a x)]
    simp only [← matrixBilinearFormLinear_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [show Matrix.single i l (a x i l) = a x i l • Matrix.single i l (1 : ℝ) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
  have hC : ContDiffOn ℝ 1 (fun x => ∑ i, ∑ l, a x i l • matrixBilinearForm
      (Matrix.single i l (1 : ℝ))) S :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ =>
      ((ContinuousLinearMap.toSpanSingleton ℝ
        (matrixBilinearForm (Matrix.single i l (1 : ℝ)))).contDiff.comp_contDiffOn (ha i l)).congr
        fun x _ => rfl
  obtain ⟨K, hK⟩ := hC.exists_lipschitzOnWith one_ne_zero hS hS'
  exact ⟨K, by simpa only [← hsum] using hK⟩

/-- **Sobolev regularity of every order up to a flat boundary, smooth forcing.**  Let
`Ω = B(c,r) ∩ {x_k > 0}` and let `a` be a smooth uniformly elliptic coefficient field on an
open neighbourhood `U` of the closed ball. If `u ∈ H¹(Ω)` is a weak solution of
`-div (a ∇u) = f` in `Ω` (`f` smooth on `U`), agreeing on `Ω` with a field of `H¹₀` of the half-space `{x_k > 0}`
(zero trace on the flat face), then `u ∈ W^{m,2}(B(c,s) ∩ {x_k > 0})` for every `s < r` and
every `m`. -/
theorem planar_flatHalfBall_sobolev_of_zeroTrace_forcing
    (k : Fin 2) (c : E) {r : ℝ} {U : Set E} (hU : IsOpen U) (hBU : closedBall c r ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    (wH : W1p0 volume (coordinateHalfSpace k) 2)
    (u : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
    (huw : (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
      (W1p.value wH.val : E → ℝ))
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hu : ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) = ∫ x, (φ : E → ℝ) x • f x)
    {s : ℝ} (hs : s < r) (m : ℕ) :
    ∃ Z : Wkp volume ⟨shiftedFlatHalfBallOpen k c s, isOpen_shiftedFlatHalfBallOpen k c s⟩ 2 m,
      (Wkp.value m Z : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c s)]
        (W1p.value u : E → ℝ) := by
  let Ω : Opens E := ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩
  let H := coordinateHalfSpace k
  let U₀ : Opens E := ⟨ball c r, isOpen_ball⟩
  let s' := max s (r / 2 + s / 2)
  have hs'r : s' < r := max_lt hs (by linarith)
  let V : Opens E := ⟨ball c s', isOpen_ball⟩
  obtain ⟨j, hjk⟩ : ∃ j : Fin 2, j ≠ k := ⟨k + 1, by fin_cases k <;> decide⟩
  have hΩH : Ω ≤ H := fun _ hx => hx.2
  have hgeo : (Ω : Set E) ∩ U₀ = (H : Set E) ∩ U₀ := by
    change (ball c r ∩ {x | 0 < x k}) ∩ ball c r = {x | 0 < x k} ∩ ball c r
    ext x
    exact ⟨fun hx => ⟨hx.1.2, hx.2⟩, fun hx => ⟨⟨hx.2, hx.1⟩, hx.2⟩⟩
  have hΩcl : closure (Ω : Set E) ⊆ closedBall c r :=
    (closure_mono (show (Ω : Set E) ⊆ ball c r from inter_subset_left)).trans
      closure_ball_subset_closedBall
  have hΩ : IsCompact (closure (Ω : Set E)) :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure hΩcl
  have hVU : closure (V : Set E) ⊆ U₀ :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball hs'r)
  have hV : IsCompact (closure (V : Set E)) :=
    (isCompact_closedBall c s').of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hDom : (Ω : Set E) ∩ U₀ ⊆ U := fun _ hx => hBU (ball_subset_closedBall hx.2)
  have hC1 (i l : Fin 2) : ContDiffOn ℝ 1 (fun x => a x i l) (closedBall c r) :=
    ((ha i l).of_le (by exact_mod_cast le_top)).mono hBU
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_matrixBilinearForm_of_contDiffOn hC1
    (convex_closedBall c r) (isCompact_closedBall c r)
  have hLip : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) ((Ω : Set E) ∩ U₀) :=
    hK.mono fun _ hx => ball_subset_closedBall hx.2
  obtain ⟨F, hFf⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2)
    (Omega := Ω) m hU (hf.of_le (by exact_mod_cast le_top)) (isCompact_closedBall c r)
    (subset_closure.trans hΩcl) hBU
  have hF (φ : 𝓓(Ω, ℝ)) : energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value m F x := by
    rw [hu φ]
    conv_lhs => rw [← setIntegral_smul_eq_integral_smul φ]
    conv_rhs => rw [← setIntegral_smul_eq_integral_smul φ]
    apply integral_congr_ae
    filter_upwards [hFf] with x hx
    rw [hx]
  obtain ⟨Z, hZ⟩ := planar_flat_weak_sobolev_of_zeroTrace j k hjk (H := H) (fun _ => Iff.rfl) hU
    (fun x hx => planar_uniformlyEllipticOn_diag_ne_zero hEll k hx) m hΩH hgeo hΩ (hΩcl.trans hBU) (hEll.mono_set hDom) hLip
    (fun i l => (ha i l).of_le (by exact_mod_cast le_top)) wH u huw F hF V hV hVU
  let O : Opens E := ⟨shiftedFlatHalfBallOpen k c s, isOpen_shiftedFlatHalfBallOpen k c s⟩
  have hO : O ≤ Ω ⊓ V := fun x hx =>
    ⟨⟨ball_subset_ball hs.le hx.1, hx.2⟩, ball_subset_ball (le_max_left _ _) hx.1⟩
  refine ⟨Wkp.lowerOrder m (Wkp.lowerOrder (m + 1) (Wkp.restrictL hO (m + 2) Z)), ?_⟩
  rw [← Wkp.value_succ, ← Wkp.value_succ]
  have h₀ := Wkp.value_restrictL_ae hO (m + 2) Z
  rw [hZ] at h₀
  exact h₀.trans (ae_restrict_of_ae_restrict_of_subset hO (W1p.value_restrictL_ae inf_le_left u))

/-- Iterated classical coordinate partial derivatives:
`planarIteratedPartial n σ f = ∂_{σ 0} ∂_{σ 1} ⋯ ∂_{σ (n-1)} f`. -/
def planarIteratedPartial : (n : ℕ) → (Fin n → Fin 2) → (E → ℝ) → E → ℝ
  | 0, _, f => f
  | n + 1, σ, f => fun x => fderiv ℝ (planarIteratedPartial n (Fin.tail σ) f) x (b (σ 0))

theorem contDiffOn_planarIteratedPartial {O : Set E} (hO : IsOpen O) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) : ∀ n σ, ContDiffOn ℝ ∞ (planarIteratedPartial n σ f) O
  | 0, _ => hf
  | n + 1, σ => ((contDiffOn_planarIteratedPartial hO hf n (Fin.tail σ)).fderiv_of_isOpen hO
      (by simp)).clm_apply contDiffOn_const

/-- On an open set where `f` is smooth, iterated partials are the basis values of the iterated
Fréchet derivative. -/
theorem planarIteratedPartial_eq_iteratedFDeriv {O : Set E} (hO : IsOpen O) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f O) : ∀ (n : ℕ) (σ : Fin n → Fin 2) {x : E}, x ∈ O →
      planarIteratedPartial n σ f x = iteratedFDeriv ℝ n f x (fun t => b (σ t))
  | 0, _, _, _ => rfl
  | n + 1, σ, x, hx => by
    have hev : planarIteratedPartial n (Fin.tail σ) f =ᶠ[𝓝 x]
        fun y => iteratedFDeriv ℝ n f y (fun t => b (Fin.tail σ t)) :=
      Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy =>
        planarIteratedPartial_eq_iteratedFDeriv hO hf n (Fin.tail σ) hy
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      (hf.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top n))
    change fderiv ℝ (planarIteratedPartial n (Fin.tail σ) f) x (b (σ 0)) = _
    rw [hev.fderiv_eq, fderiv_continuousMultilinear_apply_const_apply hd,
      iteratedFDeriv_succ_apply_left]
    rfl

/-- The coordinate monomial multilinear form `m ↦ ∏ t, (m t) (σ t)`. -/
def planarCoordinateMonomial {n : ℕ} (σ : Fin n → Fin 2) : E [×n]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    fun t => EuclideanSpace.proj (σ t)

/-- A multilinear form on the plane is determined by its values on basis tuples. -/
theorem planar_multilinear_eq_sum {n : ℕ} (M : E [×n]→L[ℝ] ℝ) :
    M = ∑ σ : Fin n → Fin 2, M (fun t => b (σ t)) • planarCoordinateMonomial σ := by
  classical
  ext m
  have hm : m = fun t => ∑ j : Fin 2, m t j • b j := by
    funext t
    have hv := (b).sum_repr (m t)
    simp only [EuclideanSpace.basisFun_repr] at hv
    exact hv.symm
  conv_lhs => rw [hm, ContinuousMultilinearMap.map_sum]
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, _root_.smul_apply,
    planarCoordinateMonomial, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- Every classical partial derivative of a smooth function lying in all Sobolev spaces again
lies in all Sobolev spaces. -/
theorem planar_iteratedPartial_sobolev {O : Opens E} {v : E → ℝ} (hv : ContDiffOn ℝ ∞ v O)
    (h : ∀ m, ∃ Z : Wkp volume O 2 m, (Wkp.value m Z : E → ℝ) =ᵐ[volume.restrict (O : Set E)] v) :
    ∀ (n : ℕ) (σ : Fin n → Fin 2) (m : ℕ), ∃ D : Wkp volume O 2 m,
      (Wkp.value m D : E → ℝ) =ᵐ[volume.restrict (O : Set E)] planarIteratedPartial n σ v
  | 0, _, m => h m
  | n + 1, σ, m => by
    obtain ⟨D', hD'⟩ := planar_iteratedPartial_sobolev hv h n (Fin.tail σ) (m + 1)
    obtain ⟨D, hD⟩ := Wkp.exists_hasWeakLineDerivOn_value m D' (b (σ 0))
    have hC : ContDiffOn ℝ 1 (planarIteratedPartial n (Fin.tail σ) v) O :=
      (contDiffOn_planarIteratedPartial O.isOpen hv n _).of_le (by simp)
    have hcl : HasWeakLineDerivOn volume O (planarIteratedPartial n (Fin.tail σ) v)
        (planarIteratedPartial (n + 1) σ v) (b (σ 0)) :=
      (hC.hasWeakFDerivOn_fderiv (μ := volume)).hasWeakLineDerivOn (b (σ 0))
    exact ⟨D, (hD.congr_ae hD').ae_eq hcl⟩

/-- **Smoothness up to a flat boundary, partial-derivative form.**  Under the hypotheses of
`planar_flatHalfBall_sobolev_of_zeroTrace_forcing`, with the centre on the flat face, the solution agrees
almost everywhere on the smaller half-ball `B(c,s) ∩ {x_k > 0}` with a function `v` that is
`C^∞` there and all of whose classical partial derivatives of every order extend continuously to
the closed half-ball `closedBall c s ∩ {x_k ≥ 0}` (including the flat face). -/
theorem planar_flatHalfBall_smooth_up_to_boundary_forcing
    (k : Fin 2) (c : E) (hc : c k = 0) {r : ℝ} {U : Set E} (hU : IsOpen U)
    (hBU : closedBall c r ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    (wH : W1p0 volume (coordinateHalfSpace k) 2)
    (u : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
    (huw : (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
      (W1p.value wH.val : E → ℝ))
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hu : ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) = ∫ x, (φ : E → ℝ) x • f x)
    {s : ℝ} (hs0 : 0 < s) (hs : s < r) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v (shiftedFlatHalfBallOpen k c s) ∧
      (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c s)] v ∧
      ∀ (n : ℕ) (σ : Fin n → Fin 2), ∃ g : E → ℝ,
        ContinuousOn g (shiftedFlatHalfBallCore k c s) ∧
        EqOn (planarIteratedPartial n σ v) g (shiftedFlatHalfBallOpen k c s) := by
  let O : Opens E := ⟨shiftedFlatHalfBallOpen k c s, isOpen_shiftedFlatHalfBallOpen k c s⟩
  have hSob := fun m => planar_flatHalfBall_sobolev_of_zeroTrace_forcing k c hU hBU hEll ha wH u huw hf hu hs m
  obtain ⟨v, hv, huv⟩ := exists_contDiffOn_ae_eq_of_forall_wkp (Omega := O) hSob
  refine ⟨v, hv, huv, fun n σ => ?_⟩
  have hSob' : ∀ m, ∃ Z : Wkp volume O 2 m,
      (Wkp.value m Z : E → ℝ) =ᵐ[volume.restrict (O : Set E)] v :=
    fun m => (hSob m).imp fun _ hZ => hZ.trans huv
  obtain ⟨D, hD⟩ := planar_iteratedPartial_sobolev hv hSob' n σ 2
  obtain ⟨M, hM⟩ := exists_shiftedFlatHalfBall_sobolevMorreyL (α := 1 / 2) (by norm_num)
    (by norm_num) k c hc hs0
  let S := shiftedFlatHalfBallCore k c s
  have hS : (O : Set E) ⊆ S := shiftedFlatHalfBallOpen_subset_core k c s
  have hcont : ContinuousOn (domainRead S (M D)) S :=
    continuousOn_domainRead S (M D).toBoundedContinuousFunction
  refine ⟨domainRead S (M D), hcont, ?_⟩
  have hae : planarIteratedPartial n σ v =ᵐ[volume.restrict (O : Set E)] domainRead S (M D) := by
    filter_upwards [hM D, hD, ae_restrict_mem O.isOpen.measurableSet] with x hx hDx hxO
    rw [domainRead_of_mem _ _ (hS hxO), hx hxO, hDx]
  exact Measure.eqOn_open_of_ae_eq hae O.isOpen
    (contDiffOn_planarIteratedPartial O.isOpen hv n σ).continuousOn (hcont.mono hS)

/-- **Smoothness up to a flat boundary, smooth forcing.**  Under the hypotheses of
`planar_flatHalfBall_sobolev_of_zeroTrace_forcing`, with the centre on the flat face, the solution
agrees almost everywhere on `B(c,s) ∩ {x_k > 0}` with a function `v` that is `C^∞` there, and
every iterated Fréchet derivative `D^n v` extends continuously to the closed half-ball
`closedBall c s ∩ {x_k ≥ 0}`, flat face included. -/
theorem planar_flatHalfBall_contDiff_up_to_boundary_forcing
    (k : Fin 2) (c : E) (hc : c k = 0) {r : ℝ} {U : Set E} (hU : IsOpen U)
    (hBU : closedBall c r ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    (wH : W1p0 volume (coordinateHalfSpace k) 2)
    (u : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
    (huw : (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
      (W1p.value wH.val : E → ℝ))
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hu : ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) = ∫ x, (φ : E → ℝ) x • f x)
    {s : ℝ} (hs0 : 0 < s) (hs : s < r) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v (shiftedFlatHalfBallOpen k c s) ∧
      (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c s)] v ∧
      ∀ n : ℕ, ∃ g : E → E [×n]→L[ℝ] ℝ, ContinuousOn g (shiftedFlatHalfBallCore k c s) ∧
        EqOn (iteratedFDeriv ℝ n v) g (shiftedFlatHalfBallOpen k c s) := by
  obtain ⟨v, hv, huv, hext⟩ := planar_flatHalfBall_smooth_up_to_boundary_forcing k c hc hU hBU hEll
    ha wH u huw hf hu hs0 hs
  refine ⟨v, hv, huv, fun n => ?_⟩
  choose g hg hgv using hext n
  refine ⟨fun x => ∑ σ : Fin n → Fin 2, g σ x • planarCoordinateMonomial σ,
    continuousOn_finsetSum _ fun σ _ => (hg σ).smul continuousOn_const, fun x hx => ?_⟩
  rw [planar_multilinear_eq_sum (iteratedFDeriv ℝ n v x)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← hgv σ hx, planarIteratedPartial_eq_iteratedFDeriv
    (isOpen_shiftedFlatHalfBallOpen k c s) hv n σ hx]

theorem planar_integral_testFunction_smul_zero {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    ∫ x, (φ : E → ℝ) x • (0 : E → ℝ) x = 0 := by
  simp

/-- **Sobolev regularity of every order up to a flat boundary** (homogeneous equation).  Let
`Ω = B(c,r) ∩ {x_k > 0}` and let `a` be a smooth uniformly elliptic coefficient field on an
open neighbourhood `U` of the closed ball. If `u ∈ H¹(Ω)` is a weak solution of
`div (a ∇u) = 0` in `Ω` agreeing on `Ω` with a field of `H¹₀` of the half-space `{x_k > 0}`
(zero trace on the flat face), then `u ∈ W^{m,2}(B(c,s) ∩ {x_k > 0})` for every `s < r` and
every `m`. -/
theorem planar_flatHalfBall_sobolev_of_zeroTrace
    (k : Fin 2) (c : E) {r : ℝ} {U : Set E} (hU : IsOpen U) (hBU : closedBall c r ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    (wH : W1p0 volume (coordinateHalfSpace k) 2)
    (u : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
    (huw : (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
      (W1p.value wH.val : E → ℝ))
    (hu : ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) = 0)
    {s : ℝ} (hs : s < r) (m : ℕ) :
    ∃ Z : Wkp volume ⟨shiftedFlatHalfBallOpen k c s, isOpen_shiftedFlatHalfBallOpen k c s⟩ 2 m,
      (Wkp.value m Z : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c s)]
        (W1p.value u : E → ℝ) :=
  planar_flatHalfBall_sobolev_of_zeroTrace_forcing k c hU hBU hEll ha wH u huw
    (f := 0) contDiffOn_const
    (fun φ => (hu φ).trans (planar_integral_testFunction_smul_zero φ).symm) hs m

/-- **Smoothness up to a flat boundary** (homogeneous equation).  Under the hypotheses of
`planar_flatHalfBall_sobolev_of_zeroTrace`, with the centre on the flat face, the solution agrees
almost everywhere on `B(c,s) ∩ {x_k > 0}` with a function `v` that is `C^∞` there, and every
iterated Fréchet derivative `D^n v` extends continuously to the closed half-ball
`closedBall c s ∩ {x_k ≥ 0}`, flat face included. -/
theorem planar_flatHalfBall_contDiff_up_to_boundary
    (k : Fin 2) (c : E) (hc : c k = 0) {r : ℝ} {U : Set E} (hU : IsOpen U)
    (hBU : closedBall c r ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    (wH : W1p0 volume (coordinateHalfSpace k) 2)
    (u : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
    (huw : (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
      (W1p.value wH.val : E → ℝ))
    (hu : ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) = 0)
    {s : ℝ} (hs0 : 0 < s) (hs : s < r) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v (shiftedFlatHalfBallOpen k c s) ∧
      (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c s)] v ∧
      ∀ n : ℕ, ∃ g : E → E [×n]→L[ℝ] ℝ, ContinuousOn g (shiftedFlatHalfBallCore k c s) ∧
        EqOn (iteratedFDeriv ℝ n v) g (shiftedFlatHalfBallOpen k c s) :=
  planar_flatHalfBall_contDiff_up_to_boundary_forcing k c hc hU hBU hEll ha wH u huw
    (f := 0) contDiffOn_const
    (fun φ => (hu φ).trans (planar_integral_testFunction_smul_zero φ).symm) hs0 hs

/-- The smooth-data part of the Dirichlet reduction: a function smooth on a neighbourhood of a
compactly contained domain is an `H¹` field whose energy against test functions is integration
against the smooth forcing `-∑ᵢₗ ∂ᵢ (aᵢₗ ∂ₗ g)`. -/
theorem planar_smooth_energy_forcing {Ω : Opens E} {U : Set E} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Ω : Set E))) (hΩU : closure (Ω : Set E) ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U) :
    ∃ G : W1p volume Ω 2, (W1p.value G : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] g ∧
      ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 G (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        ∫ x, (φ : E → ℝ) x •
          (-∑ i, ∑ l, fderiv ℝ (fun y => a y i l * fderiv ℝ g y (b l)) x (b i)) := by
  have hsub : (Ω : Set E) ⊆ U := subset_closure.trans hΩU
  obtain ⟨G', hG'⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2)
    (Omega := Ω) 1 hU (hg.of_le (by exact_mod_cast le_top)) hΩ subset_closure hΩU
  let G := Wkp.firstOrder 0 G'
  have hGv : (W1p.value G : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] g := by
    rw [Wkp.value_firstOrder]
    exact hG'
  refine ⟨G, hGv, fun φ => ?_⟩
  have hgΩ : ContDiffOn ℝ ∞ g Ω := hg.mono hsub
  have hgrad (l : Fin 2) : (fun x => innerSL ℝ (W1p.gradient G x) (b l))
      =ᵐ[volume.restrict (Ω : Set E)] fun x => fderiv ℝ g x (b l) :=
    (((W1p.hasWeakFDerivOn G).hasWeakLineDerivOn (b l)).congr_ae hGv).ae_eq
      (((hgΩ.of_le (by simp)).hasWeakFDerivOn_fderiv (μ := volume)).hasWeakLineDerivOn (b l))
  have hψ (i l : Fin 2) : ContDiffOn ℝ ∞ (fun y => a y i l * fderiv ℝ g y (b l)) U :=
    (ha i l).mul ((hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)
  have hflux (i l : Fin 2) : HasWeakLineDerivOn volume Ω
      (fun x => a x i l • innerSL ℝ (W1p.gradient G x) (b l))
      (fun x => fderiv ℝ (fun y => a y i l * fderiv ℝ g y (b l)) x (b i)) (b i) := by
    refine ((((hψ i l).mono hsub).of_le (by simp)).hasWeakFDerivOn_fderiv
      (μ := volume)).hasWeakLineDerivOn (b i) |>.congr_ae ?_
    filter_upwards [hgrad l] with x hx
    simp only [smul_eq_mul, hx]
  rw [planar_energyFormH1_eq_neg_integral_flux (fun i l => (ha i l).continuousOn.mono hsub) G _
    hflux φ]
  simp only [smul_neg, integral_neg]

/-- **Reduction of smooth Dirichlet data.**  For `g` smooth on `U`, the field `d = u - g` is a weak
solution with the smooth forcing `f + ∑ᵢₗ ∂ᵢ (aᵢₗ ∂ₗ g)`. -/
theorem planar_flatHalfBall_dirichlet_reduction
    (k : Fin 2) (c : E) {r : ℝ} {U : Set E} (hU : IsOpen U) (hBU : closedBall c r ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (u : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hu : ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) = ∫ x, (φ : E → ℝ) x • f x) :
    ∃ (d : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
      (F : E → ℝ), ContDiffOn ℝ ∞ F U ∧
      (W1p.value d : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
        (fun x => W1p.value u x - g x) ∧
      ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
        energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume _ 2 φ) = ∫ x, (φ : E → ℝ) x • F x := by
  let Ω : Opens E := ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩
  have hΩcl : closure (Ω : Set E) ⊆ closedBall c r :=
    (closure_mono (show (Ω : Set E) ⊆ ball c r from inter_subset_left)).trans
      closure_ball_subset_closedBall
  have hΩ : IsCompact (closure (Ω : Set E)) :=
    (isCompact_closedBall c r).of_isClosed_subset isClosed_closure hΩcl
  have hsub : (Ω : Set E) ⊆ U := subset_closure.trans (hΩcl.trans hBU)
  obtain ⟨G, hGv, hGe⟩ := planar_smooth_energy_forcing hU hΩ (hΩcl.trans hBU) ha hg
  let S : E → ℝ := fun x => ∑ i, ∑ l, fderiv ℝ (fun y => a y i l * fderiv ℝ g y (b l)) x (b i)
  have hS : ContDiffOn ℝ ∞ S U :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun l _ =>
      ((((ha i l).mul ((hg.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const)).fderiv_of_isOpen
        hU (by simp)).clm_apply contDiffOn_const)
  have hcoeff : MemLp (fun x => energyIntegrand (a x) ((0 : E → E) x) ((0 : E → ℝ) x)) ⊤
      ((volume : Measure E).restrict (Ω : Set E)) :=
    memLp_energyIntegrand_of_continuousOn hΩ (continuousOn_pi.2 fun i => continuousOn_pi.2 fun l =>
      (ha i l).continuousOn.mono (hΩcl.trans hBU)) continuousOn_const continuousOn_const
  let d := u - G
  have hdv : (W1p.value d : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
      fun x => W1p.value u x - g x := by
    have h : W1p.value d = W1p.value u - W1p.value G := by
      simpa only [W1p.valueL_apply] using W1p.valueL.map_sub u G
    filter_upwards [Lp.coeFn_sub (W1p.value u) (W1p.value G), hGv] with x h1 h2
    rw [h, h1, Pi.sub_apply, h2]
  have hloc (h : E → ℝ) (hh : ContDiffOn ℝ ∞ h U) : LocallyIntegrableOn h Ω volume :=
    (hh.continuousOn.mono hsub).locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨d, f + S, hf.add hS, hdv, fun φ => ?_⟩
  rw [energyFormH1_sub_left hcoeff, hu φ, hGe φ, ← integral_sub
    (φ.integrable_smul (hloc f hf)) (φ.integrable_smul (hloc _ (hS.neg)))]
  congr 1
  funext x
  simp only [Pi.add_apply, smul_eq_mul, S]
  ring

/-- **Sobolev regularity of every order up to a flat boundary, smooth Dirichlet data.**  As
`planar_flatHalfBall_sobolev_of_zeroTrace_forcing`, but the boundary values on the flat face are
those of a function `g` smooth on `U`: `u - g` agrees on `Ω` with a field of `H¹₀` of the
half-space. -/
theorem planar_flatHalfBall_sobolev_of_dirichlet
    (k : Fin 2) (c : E) {r : ℝ} {U : Set E} (hU : IsOpen U) (hBU : closedBall c r ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (wH : W1p0 volume (coordinateHalfSpace k) 2)
    (u : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
    (hug : (fun x => W1p.value u x - g x) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
      (W1p.value wH.val : E → ℝ))
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hu : ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) = ∫ x, (φ : E → ℝ) x • f x)
    {s : ℝ} (hs : s < r) (m : ℕ) :
    ∃ Z : Wkp volume ⟨shiftedFlatHalfBallOpen k c s, isOpen_shiftedFlatHalfBallOpen k c s⟩ 2 m,
      (Wkp.value m Z : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c s)]
        (W1p.value u : E → ℝ) := by
  let O : Opens E := ⟨shiftedFlatHalfBallOpen k c s, isOpen_shiftedFlatHalfBallOpen k c s⟩
  have hOΩ : (O : Set E) ⊆ shiftedFlatHalfBallOpen k c r :=
    fun x hx => ⟨ball_subset_ball hs.le hx.1, hx.2⟩
  obtain ⟨d, F, hF, hdv, hd⟩ :=
    planar_flatHalfBall_dirichlet_reduction k c hU hBU ha hg u hf hu
  obtain ⟨Z, hZ⟩ := planar_flatHalfBall_sobolev_of_zeroTrace_forcing k c hU hBU hEll ha wH d
    (hdv.trans hug) hF hd hs m
  obtain ⟨Gm, hGm⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2)
    (Omega := O) m hU (hg.of_le (by exact_mod_cast le_top)) (isCompact_closedBall c r)
    (fun x hx => ball_subset_closedBall (ball_subset_ball hs.le hx.1)) hBU
  refine ⟨Z + Gm, ?_⟩
  have hdvO : (W1p.value d : E → ℝ) =ᵐ[volume.restrict (O : Set E)]
      fun x => W1p.value u x - g x := ae_restrict_of_ae_restrict_of_subset hOΩ hdv
  filter_upwards [Lp.coeFn_add (Wkp.value m Z) (Wkp.value m Gm), hZ, hGm, hdvO] with x h1 h2 h3 h4
  rw [Wkp.value_add, h1, Pi.add_apply, h2, h3, h4]
  ring

/-- **Smoothness up to a flat boundary, smooth Dirichlet data.**  As
`planar_flatHalfBall_contDiff_up_to_boundary_forcing`, with boundary values on the flat face given
by a function `g` smooth on `U`. -/
theorem planar_flatHalfBall_contDiff_up_to_boundary_of_dirichlet
    (k : Fin 2) (c : E) (hc : c k = 0) {r : ℝ} {U : Set E} (hU : IsOpen U) (hBU : closedBall c r ⊆ U)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i l, ContDiffOn ℝ ∞ (fun x => a x i l) U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (wH : W1p0 volume (coordinateHalfSpace k) 2)
    (u : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2)
    (hug : (fun x => W1p.value u x - g x) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)]
      (W1p.value wH.val : E → ℝ))
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U)
    (hu : ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume _ 2 φ) = ∫ x, (φ : E → ℝ) x • f x)
    {s : ℝ} (hs0 : 0 < s) (hs : s < r) :
    ∃ v : E → ℝ, ContDiffOn ℝ ∞ v (shiftedFlatHalfBallOpen k c s) ∧
      (W1p.value u : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c s)] v ∧
      ∀ n : ℕ, ∃ G : E → E [×n]→L[ℝ] ℝ, ContinuousOn G (shiftedFlatHalfBallCore k c s) ∧
        EqOn (iteratedFDeriv ℝ n v) G (shiftedFlatHalfBallOpen k c s) := by
  have hOΩ : shiftedFlatHalfBallOpen k c s ⊆ shiftedFlatHalfBallOpen k c r :=
    fun x hx => ⟨ball_subset_ball hs.le hx.1, hx.2⟩
  have hOU : shiftedFlatHalfBallOpen k c s ⊆ U :=
    fun x hx => hBU (ball_subset_closedBall (ball_subset_ball hs.le hx.1))
  have hCU : shiftedFlatHalfBallCore k c s ⊆ U :=
    fun x hx => hBU (closedBall_subset_closedBall hs.le hx.1)
  obtain ⟨d, F, hF, hdv, hd⟩ :=
    planar_flatHalfBall_dirichlet_reduction k c hU hBU ha hg u hf hu
  obtain ⟨w, hw, hdw, hext⟩ := planar_flatHalfBall_contDiff_up_to_boundary_forcing k c hc hU hBU
    hEll ha wH d (hdv.trans hug) hF hd hs0 hs
  refine ⟨w + g, hw.add (hg.mono hOU), ?_, fun n => ?_⟩
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset hOΩ hdv, hdw] with x h1 h2
    rw [Pi.add_apply, ← h2, h1]
    ring
  · obtain ⟨G, hG, hGw⟩ := hext n
    refine ⟨fun x => G x + iteratedFDeriv ℝ n g x,
      hG.add ((ContinuousOn.continuousOn_iteratedFDeriv hg hU (by exact_mod_cast le_top)).mono hCU),
      fun x hx => ?_⟩
    have hxO := (isOpen_shiftedFlatHalfBallOpen k c s).mem_nhds hx
    rw [iteratedFDeriv_add_apply ((hw.contDiffAt hxO).of_le (by exact_mod_cast le_top))
      ((hg.contDiffAt (hU.mem_nhds (hOU hx))).of_le (by exact_mod_cast le_top)), hGw hx]

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_flat_weak_sobolev_of_zeroTrace
#print axioms PLaplaceGenus.planar_flatHalfBall_sobolev_of_zeroTrace
#print axioms PLaplaceGenus.planar_flatHalfBall_sobolev_of_zeroTrace_forcing
#print axioms PLaplaceGenus.planar_flatHalfBall_smooth_up_to_boundary_forcing
#print axioms PLaplaceGenus.planar_flatHalfBall_contDiff_up_to_boundary_forcing
#print axioms PLaplaceGenus.planar_flatHalfBall_contDiff_up_to_boundary
#print axioms PLaplaceGenus.planar_flatHalfBall_sobolev_of_dirichlet
#print axioms PLaplaceGenus.planar_flatHalfBall_contDiff_up_to_boundary_of_dirichlet
