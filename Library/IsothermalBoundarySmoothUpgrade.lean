import IsothermalSmoothUpgrade
import SmoothIsothermalChart
import PlanarFlatBoundarySmooth
import ClosureSmoothness
import SurfaceBoundaryIsothermalChart
import Proof.FoundationSupplement.TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Boundary case of the smooth upgrade (B7) for Theorem A.1

A `C¹` map of a closed flat half ball that fixes the flat face and pushes a density `A₁` to a
density `A₂` with smooth isothermal coordinates `e₂` is smooth up to the flat face.  The real and
imaginary parts of `e₂ ∘ F` are a potential and its stream for `A₁`, hence weak solutions of
`div (A₁ ∇ ·) = 0` with smooth Dirichlet data `Re e₂`, `Im e₂` on the face; the flat-boundary
regularity theorem and `contDiffOn_closure_of_iteratedFDeriv_extend` make them smooth on the
closed half ball, and `F = e₂⁻¹ ∘ (e₂ ∘ F)`.
-/

noncomputable section

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Set Metric TopologicalSpace MeasureTheory Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace Gradient Topology

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- **Naturality of the stream rotation.** Pulling back a stream covector for the pushed density
`det J⁻¹ • J A Jᵀ` by `Jᵀ` gives the stream covector for `A` of the pulled-back covector. -/
theorem transpose_mulVec_streamCovector_push {J A : Mat₂} (hJ : J.det ≠ 0) (w : Covector) :
    Jᵀ *ᵥ streamCovector (J.det⁻¹ • (J * A * Jᵀ)) w = streamCovector A (Jᵀ *ᵥ w) := by
  rw [Matrix.det_fin_two] at hJ
  ext i
  fin_cases i <;>
    simp [streamCovector, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.det_fin_two] <;>
    field_simp <;> ring


/-- The covector of a composite is the transposed Jacobian applied to the covector. -/
theorem planarClassicalCovector_comp {g : E → ℝ} {F : E → E} {x : E}
    (hg : DifferentiableAt ℝ g (F x)) (hF : DifferentiableAt ℝ F x) :
    planarClassicalCovector (fun y => g (F y)) x =
      (euclideanJacobian (fderiv ℝ F x))ᵀ *ᵥ planarClassicalCovector g (F x) := by
  have hD : fderiv ℝ (fun y => g (F y)) x = (fderiv ℝ g (F x)).comp (fderiv ℝ F x) :=
    fderiv_comp x hg hF
  funext i
  have hv : fderiv ℝ F x (b i) = ∑ j, (fderiv ℝ F x (b i)) j • b j := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr (fderiv ℝ F x (b i))]
    simp
  simp only [planarClassicalCovector, hD, ContinuousLinearMap.comp_apply]
  rw [hv, map_sum]
  simp only [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    euclideanJacobian, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]

/-- **Isothermal coordinates are a potential and its stream** (classical form of step 2): the
imaginary part of an isothermal coordinate for `A` is a stream of its real part. -/
theorem planarClassicalCovector_im_eq_stream_of_isothermal {e : ℂ → ℂ} {A : E → Mat₂} {x : E}
    (he : DifferentiableAt ℝ e (chartComplexIso x))
    (hP : let P := complexRealJacobian (fderiv ℝ e (chartComplexIso x))
      0 < P.det ∧ P.det⁻¹ • (P * A x * Pᵀ) = 1) :
    planarClassicalCovector (fun y => (e (chartComplexIso y)).im) x =
      streamCovector (A x) (planarClassicalCovector (fun y => (e (chartComplexIso y)).re) x) := by
  obtain ⟨hP, hP'⟩ := hP
  rw [planarClassicalCovector_re_chartComplex he, planarClassicalCovector_im_chartComplex he]
  exact streamCovector_eq_of_push_normalizedDensity hP.ne' hP'

/-- **Isothermal coordinates are weak solutions** (step 2).  On an open `Ω` compactly contained
in an open `U` where the isothermal coordinate `e` of a positive determinant-one density `A` is
`C¹`, the real and imaginary parts of `e` are Sobolev fields solving `div (A ∇ ·) = 0` weakly. -/
theorem isothermal_re_im_weak_solution {Ω : Opens E} {U : Set E} (hU : IsOpen U)
    (hΩ : IsCompact (closure (Ω : Set E))) (hΩU : closure (Ω : Set E) ⊆ U)
    {A : E → Mat₂} (hA : ∀ i j, ContinuousOn (fun q => A q i j) U)
    (hPos : ∀ y ∈ U, (A y).PosDef) (hdet : ∀ y ∈ U, (A y).det = 1)
    {e : ℂ → ℂ} (he : ContDiffOn ℝ 1 (fun y => e (chartComplexIso y)) U)
    (he' : Differentiable ℝ e)
    (hP : ∀ y ∈ U, let P := complexRealJacobian (fderiv ℝ e (chartComplexIso y))
      0 < P.det ∧ P.det⁻¹ • (P * A y * Pᵀ) = 1) :
    ∃ X Y : W1p volume Ω 2,
      W1p.value X =ᵐ[volume.restrict (Ω : Set E)] (fun y => (e (chartComplexIso y)).re) ∧
      W1p.value Y =ᵐ[volume.restrict (Ω : Set E)] (fun y => (e (chartComplexIso y)).im) ∧
      ∀ φ : 𝓓(Ω, ℝ), energyFormH1 A 0 0 X (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 ∧
        energyFormH1 A 0 0 Y (W1p.ofTestFunctionₗ volume Ω 2 φ) = 0 := by
  have hsub : (Ω : Set E) ⊆ U := subset_closure.trans hΩU
  let u : E → ℝ := fun y => (e (chartComplexIso y)).re
  let v : E → ℝ := fun y => (e (chartComplexIso y)).im
  have hu : ContDiffOn ℝ 1 u U := Complex.reCLM.contDiff.comp_contDiffOn he
  have hv : ContDiffOn ℝ 1 v U := Complex.imCLM.contDiff.comp_contDiffOn he
  obtain ⟨X, hX, hX'⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) hU hu hΩ subset_closure hΩU
  obtain ⟨Y, hY, hY'⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) hU hv hΩ subset_closure hΩU
  obtain ⟨Z, -, hZ'⟩ := W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := Ω) (p := 2) hU hu.neg hΩ subset_closure hΩU
  have hcov {W : W1p volume Ω 2} {w : E → ℝ} (hW : W1p.gradient W =ᵐ[volume.restrict Ω] ∇ w) :
      ∀ᵐ q ∂volume.restrict (Ω : Set E), planarWeakCovector W q = planarClassicalCovector w q := by
    filter_upwards [hW] with q hq
    funext i
    simp only [planarWeakCovector, hq, innerSL_apply_apply, inner_gradient_left]
  have hs : ∀ y ∈ U, planarClassicalCovector v y = streamCovector (A y) (planarClassicalCovector u y) :=
    fun y hy => planarClassicalCovector_im_eq_stream_of_isothermal (he' _) (hP y hy)
  have hA' : ∀ i j, ContinuousOn (fun q => A q i j) Ω := fun i j => (hA i j).mono hsub
  refine ⟨X, Y, hX, hY, fun φ => ⟨?_, ?_⟩⟩
  · refine planar_energyFormH1_zero_of_weak_stream hA' X Y ?_ φ
    filter_upwards [hcov hX', hcov hY', ae_restrict_mem Ω.isOpen.measurableSet] with q h1 h2 hq
    rw [h1, h2, hs q (hsub hq)]
  · refine planar_energyFormH1_zero_of_weak_stream hA' Y Z ?_ φ
    filter_upwards [hcov hY', hcov hZ', ae_restrict_mem Ω.isOpen.measurableSet] with q h1 h2 hq
    rw [h1, h2, hs q (hsub hq), streamCovector_streamCovector (hPos q (hsub hq))
      (hdet q (hsub hq))]
    exact planarClassicalCovector_neg

/-- **Pullback of a stream pair** (classical form of step 3): if `v` is a stream of `u` for `A₂`
at `F x` and `F` pushes `A₁` to `A₂` at `x`, then `v ∘ F` is a stream of `u ∘ F` for `A₁`. -/
theorem planarClassicalCovector_comp_stream {u v : E → ℝ} {F : E → E} {A₁ A₂ : E → Mat₂} {x : E}
    (hu : DifferentiableAt ℝ u (F x)) (hv : DifferentiableAt ℝ v (F x))
    (hF : DifferentiableAt ℝ F x)
    (hpush : let J := euclideanJacobian (fderiv ℝ F x);
      0 < J.det ∧ A₂ (F x) = J.det⁻¹ • (J * A₁ x * Jᵀ))
    (hs : planarClassicalCovector v (F x) =
      streamCovector (A₂ (F x)) (planarClassicalCovector u (F x))) :
    planarClassicalCovector (fun y => v (F y)) x =
      streamCovector (A₁ x) (planarClassicalCovector (fun y => u (F y)) x) := by
  obtain ⟨hJ, hA⟩ := hpush
  rw [planarClassicalCovector_comp hu hF, planarClassicalCovector_comp hv hF, hs, hA,
    transpose_mulVec_streamCovector_push hJ.ne']


theorem convex_shiftedFlatHalfBallOpen (k : Fin 2) (c : E) (r : ℝ) :
    Convex ℝ (shiftedFlatHalfBallOpen k c r) :=
  (convex_ball c r).inter
    (convex_halfSpace_gt (f := fun x : E => x k) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0)

theorem isCompact_shiftedFlatHalfBallCore (k : Fin 2) (c : E) (r : ℝ) :
    IsCompact (shiftedFlatHalfBallCore k c r) :=
  (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (flatCoordinateL k).continuous)

theorem uniqueDiffOn_shiftedFlatHalfBallCore {k : Fin 2} {c : E} (hc : c k = 0) {r : ℝ}
    (hr : 0 < r) : UniqueDiffOn ℝ (shiftedFlatHalfBallCore k c r) := by
  rw [← closure_shiftedFlatHalfBallOpen hc hr]
  refine uniqueDiffOn_convex (convex_shiftedFlatHalfBallOpen k c r).closure ?_
  refine (Nonempty.mono (interior_mono subset_closure) ?_)
  rw [(isOpen_shiftedFlatHalfBallOpen k c r).interior_eq]
  have hne : (closure (shiftedFlatHalfBallOpen k c r)).Nonempty := by
    rw [closure_shiftedFlatHalfBallOpen hc hr]
    exact ⟨c, mem_closedBall_self hr.le, by simp [hc]⟩
  exact closure_nonempty_iff.mp hne

/-- A function `C¹` on the closed half ball is a Sobolev function on the open half ball, with
its classical gradient as weak gradient. -/
theorem exists_W1p_of_contDiffOn_shiftedFlatHalfBallCore {k : Fin 2} {c : E} (hc : c k = 0)
    {r : ℝ} (hr : 0 < r) {h : E → ℝ} (hh : ContDiffOn ℝ 1 h (shiftedFlatHalfBallCore k c r)) :
    ∃ U : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2,
      W1p.value U =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)] h ∧
        W1p.gradient U =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)] ∇ h := by
  let Ω : Opens E := ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩
  let K := shiftedFlatHalfBallCore k c r
  have hΩK : (Ω : Set E) ⊆ K := shiftedFlatHalfBallOpen_subset_core k c r
  have hK : IsCompact K := isCompact_shiftedFlatHalfBallCore k c r
  have hgK : ContinuousOn (fun y => (InnerProductSpace.toDual ℝ E).symm (fderivWithin ℝ h K y))
      K :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hh.continuousOn_fderivWithin (uniqueDiffOn_shiftedFlatHalfBallCore hc hr) le_rfl)
  have hgΩ : MemLp (∇ h) 2 (volume.restrict (Ω : Set E)) := by
    refine (hgK.memLp_restrict_of_subset_isCompact hK Ω.isOpen.measurableSet hΩK 2).ae_eq ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    rw [gradient, fderivWithin_of_mem_nhds (mem_of_superset (Ω.isOpen.mem_nhds hy) hΩK)]
  exact W1p.exists_value_gradient_ae_eq_of_contDiffOn (hh.mono hΩK)
    (hh.continuousOn.memLp_restrict_of_subset_isCompact hK Ω.isOpen.measurableSet hΩK 2) hgΩ

/-- **Zero trace on the flat face.**  A function `C¹` on the closed half ball and vanishing on
the flat face agrees, on every smaller half ball, with a field of `H¹₀` of the half-space. -/
theorem exists_W1p0_halfSpace_of_contDiffOn_core {k : Fin 2} {c : E} (hc : c k = 0)
    {r r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁r : r₁ < r) {h : E → ℝ}
    (hh : ContDiffOn ℝ 1 h (shiftedFlatHalfBallCore k c r))
    (h0 : ∀ x ∈ shiftedFlatHalfBallCore k c r, x k = 0 → h x = 0) :
    ∃ wH : W1p0 volume (coordinateHalfSpace k) 2,
      (W1p.value wH.val : E → ℝ) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r₁)] h := by
  have hr : 0 < r := hr₁.trans hr₁r
  let Ω : Opens E := ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩
  let χ : ContDiffBump c := ⟨r₁, r, hr₁, hr₁r⟩
  let h' : E → ℝ := fun x => χ x * h x
  have hh' : ContDiffOn ℝ 1 h' (shiftedFlatHalfBallCore k c r) :=
    (χ.contDiff.contDiffOn).mul hh
  obtain ⟨U, hU, -⟩ := exists_W1p_of_contDiffOn_shiftedFlatHalfBallCore hc hr hh'
  have hcl : closure (Ω : Set E) = shiftedFlatHalfBallCore k c r :=
    closure_shiftedFlatHalfBallOpen hc hr
  have hmem : U ∈ w1p0Submodule volume Ω 2 := by
    refine W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num)
      (isBounded_ball.subset inter_subset_left) (g := h') (by rw [hcl]; exact hh'.continuousOn)
      ?_ hU
    intro x hx
    rw [frontier, hcl, Ω.isOpen.interior_eq] at hx
    obtain ⟨⟨hxB, hxk⟩, hxΩ⟩ := hx
    by_cases hxb : x ∈ ball c r
    · have hk0 : x k = 0 := by
        by_contra hne
        exact hxΩ ⟨hxb, lt_of_le_of_ne hxk (Ne.symm hne)⟩
      simp [h', h0 x ⟨hxB, hxk⟩ hk0]
    · have : χ x = 0 := χ.zero_of_le_dist (by simpa [mem_ball] using hxb)
      simp [h', this]
  have hsub : Ω ≤ coordinateHalfSpace k := fun x hx => hx.2
  refine ⟨W1p0.extendByZeroL hsub ⟨U, hmem⟩, ?_⟩
  have hΩ₁ : shiftedFlatHalfBallOpen k c r₁ ⊆ (Ω : Set E) :=
    fun x hx => ⟨ball_subset_ball hr₁r.le hx.1, hx.2⟩
  have hΩ₁H : shiftedFlatHalfBallOpen k c r₁ ⊆ (coordinateHalfSpace k : Set E) :=
    fun x hx => hx.2
  rw [W1p0.value_extendByZeroL]
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hΩ₁H
      (coeFn_extendByZeroLpₗᵢ ℝ Ω.isOpen.measurableSet.nullMeasurableSet (SetLike.coe_subset_coe.mpr hsub)
        (W1p.value U)),
    ae_restrict_of_ae_restrict_of_subset hΩ₁ hU,
    ae_restrict_mem (isOpen_shiftedFlatHalfBallOpen k c r₁).measurableSet] with x h1 h2 hx
  rw [h1, indicator_of_mem (hΩ₁ hx), h2]
  simp [h', χ.one_of_mem_closedBall (ball_subset_closedBall hx.1)]


/-- **A classical potential with a stream is a weak solution** on the open half ball: if `u` and
`v` are `C¹` on the closed half ball and `v` is a stream of `u` for `a` on the open half ball, then
the Sobolev field of `u` solves `div (a ∇u) = 0` weakly there. -/
theorem exists_weak_solution_of_stream_core {k : Fin 2} {c : E} (hc : c k = 0) {r : ℝ}
    (hr : 0 < r) {a : E → Mat₂}
    (ha : ∀ i j, ContinuousOn (fun q => a q i j) (shiftedFlatHalfBallOpen k c r))
    {u v : E → ℝ} (hu : ContDiffOn ℝ 1 u (shiftedFlatHalfBallCore k c r))
    (hv : ContDiffOn ℝ 1 v (shiftedFlatHalfBallCore k c r))
    (hs : ∀ q ∈ shiftedFlatHalfBallOpen k c r,
      planarClassicalCovector v q = streamCovector (a q) (planarClassicalCovector u q)) :
    ∃ U : W1p volume ⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩ 2,
      W1p.value U =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r)] u ∧
      ∀ φ : 𝓓(⟨shiftedFlatHalfBallOpen k c r, isOpen_shiftedFlatHalfBallOpen k c r⟩, ℝ),
        energyFormH1 a 0 0 U (W1p.ofTestFunctionₗ volume _ 2 φ) = 0 := by
  obtain ⟨U, hU, hU'⟩ := exists_W1p_of_contDiffOn_shiftedFlatHalfBallCore hc hr hu
  obtain ⟨V, -, hV'⟩ := exists_W1p_of_contDiffOn_shiftedFlatHalfBallCore hc hr hv
  refine ⟨U, hU, fun φ => planar_energyFormH1_zero_of_weak_stream ha U V ?_ φ⟩
  filter_upwards [hU', hV', ae_restrict_mem (isOpen_shiftedFlatHalfBallOpen k c r).measurableSet]
    with q hqU hqV hq
  have hqU' : planarWeakCovector U q = planarClassicalCovector u q := by
    funext i
    simp only [planarWeakCovector, hqU, innerSL_apply_apply, inner_gradient_left]
  have hqV' : planarWeakCovector V q = planarClassicalCovector v q := by
    funext i
    simp only [planarWeakCovector, hqV, innerSL_apply_apply, inner_gradient_left]
  rw [hqU', hqV', hs q hq]

/-- **Smoothness up to the flat face of a classical potential with smooth boundary values.**
If `u`, `C¹` on the closed half ball, has a `C¹` stream `v` for a smooth uniformly elliptic `a`
and equals a smooth `g` on the flat face, then `u` is smooth on every smaller closed half ball. -/
theorem contDiffOn_core_of_stream_dirichlet {k : Fin 2} {c : E} (hc : c k = 0) {r : ℝ}
    {U : Set E} (hU : IsOpen U) (hBU : closedBall c r ⊆ U)
    {a : E → Mat₂} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) U)
    {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    {u v : E → ℝ} (hu : ContDiffOn ℝ 1 u (shiftedFlatHalfBallCore k c r))
    (hv : ContDiffOn ℝ 1 v (shiftedFlatHalfBallCore k c r))
    (hface : ∀ x ∈ shiftedFlatHalfBallCore k c r, x k = 0 → u x = g x)
    (hs : ∀ q ∈ shiftedFlatHalfBallOpen k c r,
      planarClassicalCovector v q = streamCovector (a q) (planarClassicalCovector u q))
    {s : ℝ} (hs0 : 0 < s) (hsr : s < r) :
    ContDiffOn ℝ ∞ u (shiftedFlatHalfBallCore k c s) := by
  set r₁ := (s + r) / 2 with hr₁
  have hsr₁ : s < r₁ := by rw [hr₁]; linarith
  have hr₁r : r₁ < r := by rw [hr₁]; linarith
  have hr₁0 : 0 < r₁ := hs0.trans hsr₁
  have hK₁ : shiftedFlatHalfBallCore k c r₁ ⊆ shiftedFlatHalfBallCore k c r :=
    fun x hx => ⟨closedBall_subset_closedBall hr₁r.le hx.1, hx.2⟩
  have hO₁ : shiftedFlatHalfBallOpen k c r₁ ⊆ shiftedFlatHalfBallOpen k c r :=
    fun x hx => ⟨ball_subset_ball hr₁r.le hx.1, hx.2⟩
  have hKU : shiftedFlatHalfBallCore k c r ⊆ U := fun x hx => hBU hx.1
  obtain ⟨W, hW, hWe⟩ := exists_weak_solution_of_stream_core hc hr₁0
    (fun i j => ((ha i j).continuousOn.mono ((shiftedFlatHalfBallOpen_subset_core k c r).trans
      hKU)).mono hO₁) (hu.mono hK₁) (hv.mono hK₁) (fun q hq => hs q (hO₁ hq))
  obtain ⟨wH, hwH⟩ := exists_W1p0_halfSpace_of_contDiffOn_core hc hr₁0 hr₁r
    (h := fun x => u x - g x) (hu.sub ((hg.mono hKU).of_le (by exact_mod_cast le_top)))
    (fun x hx hk => by simp [hface x hx hk])
  have hug : (fun x => W1p.value W x - g x) =ᵐ[volume.restrict (shiftedFlatHalfBallOpen k c r₁)]
      (W1p.value wH.val : E → ℝ) := by
    filter_upwards [hW, hwH] with x h1 h2
    rw [h1, h2]
  obtain ⟨w, hw, hWw, hext⟩ := planar_flatHalfBall_contDiff_up_to_boundary_of_dirichlet k c hc hU
    ((closedBall_subset_closedBall hr₁r.le).trans hBU) hEll ha hg wH W hug (f := 0)
    contDiffOn_const (fun φ => (hWe φ).trans (planar_integral_testFunction_smul_zero φ).symm)
    hs0 hsr₁
  have hOs : IsOpen (shiftedFlatHalfBallOpen k c s) := isOpen_shiftedFlatHalfBallOpen k c s
  have hOsr : shiftedFlatHalfBallOpen k c s ⊆ shiftedFlatHalfBallOpen k c r₁ :=
    fun x hx => ⟨ball_subset_ball hsr₁.le hx.1, hx.2⟩
  have hKs : shiftedFlatHalfBallCore k c s ⊆ shiftedFlatHalfBallCore k c r :=
    fun x hx => ⟨closedBall_subset_closedBall (hsr₁.trans hr₁r).le hx.1, hx.2⟩
  have heq : EqOn u w (shiftedFlatHalfBallOpen k c s) :=
    Measure.eqOn_open_of_ae_eq (EventuallyEq.trans (EventuallyEq.symm (ae_restrict_of_ae_restrict_of_subset hOsr hW)) hWw) hOs
      (hu.continuousOn.mono ((shiftedFlatHalfBallOpen_subset_core k c s).trans hKs))
      hw.continuousOn
  have hcl := closure_shiftedFlatHalfBallOpen hc hs0
  rw [← hcl]
  refine contDiffOn_closure_of_iteratedFDeriv_extend hOs (convex_shiftedFlatHalfBallOpen k c s)
    (by rw [hcl]; exact hu.continuousOn.mono hKs) (hw.congr heq) fun n => ?_
  obtain ⟨G, hG, hGw⟩ := hext n
  refine ⟨G, by rw [hcl]; exact hG, fun x hx => ?_⟩
  have hev : u =ᶠ[𝓝 x] w := Filter.eventually_of_mem (hOs.mem_nhds hx) heq
  rw [(hev.iteratedFDeriv ℝ n).eq_of_nhds, hGw hx]


/-- **Step B7, boundary case.**  Let `F` be `C¹` on the closed flat half ball
`closedBall c r ∩ {x_k ≥ 0}` (with `c` on the face), fix the flat face pointwise and push a
positive determinant-one density `A₁` to `A₂` on the open half ball.  Suppose `A₁` agrees on the
open half ball with a smooth uniformly elliptic `a` on an open `U ⊇ closedBall c r`, and `A₂` has
an isothermal coordinate `e₂`, smooth on an open `U₂` containing `closedBall c r` and the image
of the closed half ball, normalizing `A₂` at the image points.  Then
`F` is smooth on every smaller closed half ball, flat face included. -/
theorem contDiffOn_flatHalfBallCore_of_isothermal_push
    (k : Fin 2) (c : E) (hc : c k = 0) {r : ℝ}
    {F : E → E} (hF : ContDiffOn ℝ 1 F (shiftedFlatHalfBallCore k c r))
    (hface : ∀ x ∈ shiftedFlatHalfBallCore k c r, x k = 0 → F x = x)
    {A₁ A₂ : E → Mat₂}
    (hpush : ∀ y ∈ shiftedFlatHalfBallOpen k c r, let J := euclideanJacobian (fderiv ℝ F y);
      0 < J.det ∧ A₂ (F y) = J.det⁻¹ • (J * A₁ y * Jᵀ))
    (hA₁pos : ∀ y ∈ shiftedFlatHalfBallOpen k c r, (A₁ y).PosDef)
    (hA₁det : ∀ y ∈ shiftedFlatHalfBallOpen k c r, (A₁ y).det = 1)
    {U : Set E} (hU : IsOpen U) (hBU : closedBall c r ⊆ U)
    {a : E → Mat₂} {lam Lam : ℝ} (hEll : UniformlyEllipticOn U a lam Lam)
    (ha : ∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) U)
    (haA : EqOn a A₁ (shiftedFlatHalfBallOpen k c r))
    {e₂ : ℂ ≃ₜ ℂ} {U₂ : Set E} (hU₂ : IsOpen U₂) (hBU₂ : closedBall c r ⊆ U₂)
    (he₂ : ContDiffOn ℝ ∞ (fun y => e₂ (chartComplexIso y)) U₂)
    (he₂' : Differentiable ℝ e₂)
    (hFU : MapsTo F (shiftedFlatHalfBallCore k c r) U₂)
    (h₂ : ∀ y ∈ shiftedFlatHalfBallCore k c r,
      let P := complexRealJacobian (fderiv ℝ e₂ (chartComplexIso (F y)))
      0 < P.det ∧ P.det⁻¹ • (P * A₂ (F y) * Pᵀ) = 1)
    {s : ℝ} (hs0 : 0 < s) (hsr : s < r) :
    ContDiffOn ℝ ∞ F (shiftedFlatHalfBallCore k c s) := by
  let φ := chartComplexIso
  let gu : E → ℝ := fun y => (e₂ (φ y)).re
  let gv : E → ℝ := fun y => (e₂ (φ y)).im
  have hgu : ContDiffOn ℝ ∞ gu U₂ := Complex.reCLM.contDiff.comp_contDiffOn he₂
  have hgv : ContDiffOn ℝ ∞ gv U₂ := Complex.imCLM.contDiff.comp_contDiffOn he₂
  let u : E → ℝ := fun y => gu (F y)
  let v : E → ℝ := fun y => gv (F y)
  have hu : ContDiffOn ℝ 1 u (shiftedFlatHalfBallCore k c r) :=
    (hgu.of_le (by exact_mod_cast le_top)).comp hF hFU
  have hv : ContDiffOn ℝ 1 v (shiftedFlatHalfBallCore k c r) :=
    (hgv.of_le (by exact_mod_cast le_top)).comp hF hFU
  have hOK := shiftedFlatHalfBallOpen_subset_core k c r
  have hstream : ∀ q ∈ shiftedFlatHalfBallOpen k c r,
      planarClassicalCovector v q = streamCovector (a q) (planarClassicalCovector u q) := by
    intro q hq
    have hFq : DifferentiableAt ℝ F q :=
      (hF.differentiableOn one_ne_zero q (hOK hq)).differentiableAt
        (mem_of_superset ((isOpen_shiftedFlatHalfBallOpen k c r).mem_nhds hq) hOK)
    have hUq : U₂ ∈ 𝓝 (F q) := hU₂.mem_nhds (hFU (hOK hq))
    have hgud : DifferentiableAt ℝ gu (F q) :=
      (hgu.contDiffAt hUq).differentiableAt (by simp)
    have hgvd : DifferentiableAt ℝ gv (F q) :=
      (hgv.contDiffAt hUq).differentiableAt (by simp)
    have h2 := planarClassicalCovector_im_eq_stream_of_isothermal (A := A₂) (x := F q)
      (he₂' _) (h₂ q (hOK hq))
    rw [haA hq]
    exact planarClassicalCovector_comp_stream hgud hgvd hFq (hpush q hq) h2
  have hstream' : ∀ q ∈ shiftedFlatHalfBallOpen k c r,
      planarClassicalCovector (fun x => -u x) q =
        streamCovector (a q) (planarClassicalCovector v q) := by
    intro q hq
    rw [hstream q hq, haA hq, streamCovector_streamCovector (hA₁pos q hq) (hA₁det q hq),
      planarClassicalCovector_neg]
  have hu' : ContDiffOn ℝ ∞ u (shiftedFlatHalfBallCore k c s) :=
    contDiffOn_core_of_stream_dirichlet hc (hU.inter hU₂) (subset_inter hBU hBU₂)
      (hEll.mono_set inter_subset_left) (fun i j => (ha i j).mono inter_subset_left)
      (hgu.mono inter_subset_right) hu hv
      (fun x hx hk => by simp only [u, hface x hx hk]) hstream hs0 hsr
  have hv' : ContDiffOn ℝ ∞ v (shiftedFlatHalfBallCore k c s) :=
    contDiffOn_core_of_stream_dirichlet hc (hU.inter hU₂) (subset_inter hBU hBU₂)
      (hEll.mono_set inter_subset_left) (fun i j => (ha i j).mono inter_subset_left)
      (hgv.mono inter_subset_right) hv hu.neg
      (fun x hx hk => by simp only [v, hface x hx hk]) hstream' hs0 hsr
  -- the isothermal coordinate read through `F` is smooth on the closed half ball
  let H : E → ℂ := fun y => e₂ (φ (F y))
  have hH : ContDiffOn ℝ ∞ H (shiftedFlatHalfBallCore k c s) := by
    have h := Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (hu'.prodMk hv')
    refine h.congr fun q _ => ?_
    simp [u, v, gu, gv, H, Complex.equivRealProdCLM_symm_apply]
  -- invert the isothermal coordinate
  let g : ChartPlane ≃ₜ ℂ := chartComplexIso.toHomeomorph.trans e₂
  have hgapp : ∀ y, g y = e₂ (chartComplexIso y) := fun _ => rfl
  have hFeq : F = fun y => g.symm (H y) := by
    funext y
    simp only [H, φ]
    rw [← hgapp, g.symm_apply_apply]
  intro y hy
  have hyr : y ∈ shiftedFlatHalfBallCore k c r :=
    ⟨closedBall_subset_closedBall hsr.le hy.1, hy.2⟩
  have hFy : F y ∈ U₂ := hFU hyr
  have hcg : ContDiffAt ℝ ∞ (g : ChartPlane → ℂ) (F y) := he₂.contDiffAt (hU₂.mem_nhds hFy)
  obtain ⟨hP₂, -⟩ := h₂ y hyr
  have hD₂ : LinearMap.det
      ((fderiv ℝ e₂ (chartComplexIso (F y)) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, ← complexRealJacobian_eq_toMatrix]
    exact hP₂.ne'
  let L₂ : ℂ ≃L[ℝ] ℂ := (LinearMap.equivOfDetNeZero _ hD₂).toContinuousLinearEquiv
  have hL₂ : (L₂ : ℂ →L[ℝ] ℂ) = fderiv ℝ e₂ (chartComplexIso (F y)) := rfl
  have hgd : HasFDerivAt (g.toOpenPartialHomeomorph : ChartPlane → ℂ)
      ((chartComplexIso.toContinuousLinearEquiv.trans L₂ : ChartPlane ≃L[ℝ] ℂ) :
        ChartPlane →L[ℝ] ℂ) (g.toOpenPartialHomeomorph.symm (g (F y))) := by
    have h1 := (he₂' (chartComplexIso (F y))).hasFDerivAt
    rw [← hL₂] at h1
    have h2 := h1.comp (F y) (chartComplexIso.toContinuousLinearEquiv.hasFDerivAt (x := F y))
    have e : g.toOpenPartialHomeomorph.symm (g (F y)) = F y := g.symm_apply_apply (F y)
    rw [e]
    exact h2
  have hcgs : ContDiffAt ℝ ∞ (g.symm : ℂ → ChartPlane) (g (F y)) := by
    have := g.toOpenPartialHomeomorph.contDiffAt_symm (n := ∞) (mem_univ _) hgd
      (by simpa using hcg)
    simpa using this
  have hHy : H y = g (F y) := rfl
  rw [← hHy] at hcgs
  rw [hFeq]
  exact hcgs.comp_contDiffWithinAt y (hH y hy)


/-- **Step B7, boundary case, with the coefficient extension.**  Let `F` be `C¹` on the closed
flat half ball `closedBall c r ∩ {x₀ ≥ 0}` (with `c₀ = 0`), fix the flat face pointwise, keep
the closed half ball in `{x₀ ≥ 0}` and push `A₁` to `A₂` on the open half ball, where `A₁` is a
smooth positive determinant-one density on the closed half ball.  If `A₂` has an isothermal
coordinate `e₂` smooth on an open `U₂ ∋ c` and normalizing `A₂` on `U₂ ∩ {x₀ ≥ 0}`, then `F` is
smooth on a closed half ball around `c`, flat face included. -/
theorem exists_contDiffOn_flatHalfBallCore_of_isothermal_push
    (c : E) (hc : c 0 = 0) {r : ℝ} (hr : 0 < r)
    {F : E → E} (hF : ContDiffOn ℝ 1 F (shiftedFlatHalfBallCore 0 c r))
    (hface : ∀ x ∈ shiftedFlatHalfBallCore 0 c r, x 0 = 0 → F x = x)
    (hFH : MapsTo F (shiftedFlatHalfBallCore 0 c r) {z | 0 ≤ z 0})
    {A₁ A₂ : E → Mat₂}
    (hA₁ : ∀ i j, ContDiffOn ℝ ∞ (fun y => A₁ y i j) (shiftedFlatHalfBallCore 0 c r))
    (hA₁pos : ∀ y ∈ shiftedFlatHalfBallCore 0 c r, (A₁ y).PosDef)
    (hA₁det : ∀ y ∈ shiftedFlatHalfBallCore 0 c r, (A₁ y).det = 1)
    (hpush : ∀ y ∈ shiftedFlatHalfBallOpen 0 c r, let J := euclideanJacobian (fderiv ℝ F y);
      0 < J.det ∧ A₂ (F y) = J.det⁻¹ • (J * A₁ y * Jᵀ))
    {e₂ : ℂ ≃ₜ ℂ} {U₂ : Set E} (hU₂ : IsOpen U₂) (hcU₂ : c ∈ U₂)
    (he₂ : ContDiffOn ℝ ∞ (fun y => e₂ (chartComplexIso y)) U₂)
    (he₂' : Differentiable ℝ e₂)
    (h₂ : ∀ z ∈ U₂ ∩ {z | 0 ≤ z 0},
      let P := complexRealJacobian (fderiv ℝ e₂ (chartComplexIso z))
      0 < P.det ∧ P.det⁻¹ • (P * A₂ z * Pᵀ) = 1) :
    ∃ s > 0, ContDiffOn ℝ ∞ F (shiftedFlatHalfBallCore 0 c s) := by
  let K := shiftedFlatHalfBallCore 0 c r
  have hKeq : closedBall c r ∩ {x | 0 ≤ (x - c) 0} = K := by
    ext x
    simp [K, shiftedFlatHalfBallCore, hc]
  have hcK : c ∈ K := ⟨mem_closedBall_self hr.le, by simp [hc]⟩
  -- Seeley extension of the coefficient across the face
  let f : E → Fin 2 → Fin 2 → ℝ := fun y i j => A₁ y i j
  have hf : ContDiffOn ℝ ∞ f (closedBall c r ∩ {x | 0 ≤ (x - c) 0}) := by
    rw [hKeq]
    exact contDiffOn_pi.2 fun i => contDiffOn_pi.2 (hA₁ i)
  obtain ⟨U₀, hU₀, hcU₀, -, Bf, hBf, hBfA⟩ := exists_contDiffOn_flatChartExtension_smooth c hr hf
  have hB : ∀ i j, ContDiffOn ℝ ∞ (fun y => Bf y i j) U₀ := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hBf i) j
  have hBA : ∀ y ∈ U₀ ∩ K, ∀ i j, Bf y i j = A₁ y i j := by
    intro y hy i j
    have hy' : y ∈ U₀ ∩ {x | 0 ≤ (x - c) 0} := ⟨hy.1, by simpa [hc] using hy.2.2⟩
    rw [hBfA hy']
  -- symmetrize
  let S : E → Mat₂ := fun y => Matrix.of fun i j => (1 / 2 : ℝ) * (Bf y i j + Bf y j i)
  have hS : ∀ i j, ContDiffOn ℝ ∞ (fun y => S y i j) U₀ := fun i j => by
    simp only [S, Matrix.of_apply]
    exact contDiffOn_const.mul ((hB i j).add (hB j i))
  have hAsymm : ∀ y ∈ K, ∀ i j, A₁ y j i = A₁ y i j := fun y hy i j => by
    have h := congrArg (fun M : Mat₂ => M i j) (hA₁pos y hy).isHermitian.eq
    simpa using h
  have hSA : EqOn S A₁ (U₀ ∩ K) := fun y hy => by
    ext i j
    simp only [S, Matrix.of_apply, hBA y hy, hAsymm y hy.2 i j]
    ring
  have hSherm : ∀ y, (S y).IsHermitian := fun y => by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp only [S, Matrix.transpose_apply, Matrix.of_apply]
    ring
  have hdetS : ContinuousOn (fun y => (S y).det) U₀ := by
    simp only [Matrix.det_fin_two]
    exact (((hS 0 0).mul (hS 1 1)).sub ((hS 0 1).mul (hS 1 0))).continuousOn
  let U₁ := U₀ ∩ (fun y => (S y 0 0, (S y).det)) ⁻¹' (Ioi 0 ×ˢ Ioi 0)
  have hU₁ : IsOpen U₁ :=
    ((hS 0 0).continuousOn.prodMk hdetS).isOpen_inter_preimage hU₀ (isOpen_Ioi.prod isOpen_Ioi)
  have hSpos : ∀ y ∈ U₁, (S y).PosDef := fun y hy => posDef_of_mat₂ (hSherm y) hy.2.1 hy.2.2
  have hcU₁ : c ∈ U₁ := by
    refine ⟨hcU₀, ?_⟩
    change 0 < S c 0 0 ∧ 0 < (S c).det
    rw [hSA ⟨hcU₀, hcK⟩]
    exact ⟨(hA₁pos c hcK).diag_pos, (hA₁pos c hcK).det_pos⟩
  -- continuity of `F` at the fixed boundary point
  have hFc : F c = c := hface c hcK hc
  have hFnhds : F ⁻¹' U₂ ∈ 𝓝[K] c :=
    (hF.continuousOn c hcK) (by rw [hFc]; exact hU₂.mem_nhds hcU₂)
  obtain ⟨δ, hδ, hδK⟩ := Metric.mem_nhdsWithin_iff.mp hFnhds
  obtain ⟨ρ₀, hρ₀, hρ₀U⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hU₁.inter hU₂).mem_nhds ⟨hcU₁, hcU₂⟩)
  set ρ := min ρ₀ (min (δ / 2) (r / 2)) with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ (lt_min (by linarith) (by linarith))
  have hρρ₀ : ρ ≤ ρ₀ := min_le_left _ _
  have hρδ : ρ < δ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hρr : ρ < r := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hBρ : closedBall c ρ ⊆ U₁ ∩ U₂ := (closedBall_subset_closedBall hρρ₀).trans hρ₀U
  -- uniform ellipticity of the symmetrized extension
  have hSc : ContinuousOn S (closedBall c ρ) :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j =>
      (hS i j).continuousOn.mono fun y hy => (hBρ hy).1.1
  obtain ⟨lam, Lam, hEll⟩ := exists_uniformlyEllipticOn_of_compact_posDef
    (isCompact_closedBall c ρ) hSc fun y hy => hSpos y (hBρ hy).1
  have hKρ : shiftedFlatHalfBallCore 0 c (ρ / 2) ⊆ K :=
    fun x hx => ⟨closedBall_subset_closedBall (by linarith) hx.1, hx.2⟩
  have hOρ : shiftedFlatHalfBallOpen 0 c (ρ / 2) ⊆ K :=
    (shiftedFlatHalfBallOpen_subset_core 0 c (ρ / 2)).trans hKρ
  have hOρr : shiftedFlatHalfBallOpen 0 c (ρ / 2) ⊆ shiftedFlatHalfBallOpen 0 c r :=
    fun x hx => ⟨ball_subset_ball (by linarith) hx.1, hx.2⟩
  have hFU : MapsTo F (shiftedFlatHalfBallCore 0 c (ρ / 2)) U₂ := by
    intro x hx
    refine hδK ⟨?_, hKρ hx⟩
    exact mem_ball.mpr ((mem_closedBall.mp hx.1).trans_lt (by linarith))
  have hballρ : ball c ρ ⊆ U₁ := fun y hy => (hBρ (ball_subset_closedBall hy)).1
  refine ⟨ρ / 4, by linarith, ?_⟩
  exact contDiffOn_flatHalfBallCore_of_isothermal_push 0 c hc (hF.mono hKρ)
    (fun x hx hx0 => hface x (hKρ hx) hx0) (fun y hy => hpush y (hOρr hy))
    (fun y hy => hA₁pos y (hOρ hy)) (fun y hy => hA₁det y (hOρ hy)) isOpen_ball
    (closedBall_subset_ball (by linarith)) (hEll.mono_set ball_subset_closedBall)
    (fun i j => (hS i j).mono fun y hy => (hballρ hy).1)
    (fun y hy => hSA ⟨(hballρ (ball_subset_ball (by linarith) hy.1)).1, hOρ hy⟩)
    hU₂ ((closedBall_subset_closedBall (by linarith)).trans fun y hy => (hBρ hy).2) he₂ he₂' hFU
    (fun y hy => h₂ (F y) ⟨hFU hy, hFH (hKρ hy)⟩) (by linarith) (by linarith)

end PLaplaceGenus

#print axioms PLaplaceGenus.transpose_mulVec_streamCovector_push
#print axioms PLaplaceGenus.planarClassicalCovector_comp
#print axioms PLaplaceGenus.planarClassicalCovector_im_eq_stream_of_isothermal
#print axioms PLaplaceGenus.isothermal_re_im_weak_solution
#print axioms PLaplaceGenus.planarClassicalCovector_comp_stream
#print axioms PLaplaceGenus.exists_W1p_of_contDiffOn_shiftedFlatHalfBallCore
#print axioms PLaplaceGenus.exists_W1p0_halfSpace_of_contDiffOn_core
#print axioms PLaplaceGenus.exists_weak_solution_of_stream_core
#print axioms PLaplaceGenus.contDiffOn_core_of_stream_dirichlet
#print axioms PLaplaceGenus.contDiffOn_flatHalfBallCore_of_isothermal_push
#print axioms PLaplaceGenus.exists_contDiffOn_flatHalfBallCore_of_isothermal_push
