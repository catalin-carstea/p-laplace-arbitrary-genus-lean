import Proof.Glue.G17ECWinding
import Proof.Glue.G17ECEndpoint
import Proof.Glue.G17Transport

/-!
# Endpoint clauses for Theorem 1.7: the clauses from abstract canonical data

`clauses_of_data` derives `Transport17.Clauses` from the data of `CanonicalMeasuredMaximum`
(abstracted over the section space, trace map and energies) and analytic facts about them.
-/

noncomputable section

open Set Filter Function MeasureTheory TopologicalSpace TauCeti Bundle Complex
open scoped Manifold ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

namespace PLaplaceGenus.EndpointClauses17

open RelativelyCompactSurfaceChart SurfaceExtension Genus17
attribute [local instance] SobolevChartFamily.sectionNormedAddCommGroup

local notation "H" => EuclideanHalfSpace 2
local notation "HS" => 𝓡∂ 2
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IB" => 𝓡 1
local notation "IR" => 𝓘(ℝ, ℝ)

/-- The circle parametrisations `s ↦ e (standardBoundaryCircle s)` are smooth. -/
theorem contMDiff_circleParam {N : Type*} [TopologicalSpace N] [ChartedSpace E₁ N]
    (e : Circle → N) (he : IsLocalDiffeomorph IB IB ∞ e) :
    ContMDiff IR IB ∞ (fun s => e (standardBoundaryCircle s)) := by
  have hStandard : IsLocalDiffeomorph IR IB ∞ standardBoundaryCircle := by
    let C := surfaceBoundaryCoordinate
    have h : IsLocalDiffeomorph IR IB ∞
        ((fun x : E₁ => standardBoundaryCircle (C x)) ∘ C.symm) := fun t =>
      (C.symm.toDiffeomorph.isLocalDiffeomorph t).comp
        (hg := isLocalDiffeomorph_standardBoundaryCoordinate (C.symm t))
    simpa only [Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] using h
  exact he.contMDiff.comp hStandard.contMDiff

theorem standardBoundaryCircle_add_one (s : ℝ) :
    standardBoundaryCircle (s + 1) = standardBoundaryCircle s := by
  simp only [standardBoundaryCircle, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]

theorem standardBoundaryCircle_add_sign {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (s : ℝ) :
    standardBoundaryCircle (s + ε) = standardBoundaryCircle s := by
  rcases hε with rfl | rfl
  · exact standardBoundaryCircle_add_one s
  · have := standardBoundaryCircle_add_one (s + -1)
    rw [show s + -1 + 1 = s by ring] at this
    exact this.symm

theorem pair_ne_zero_iff (a b : ℝ) : (a, b) ≠ (0, 0) ↔ (⟨a, b⟩ : ℂ) ≠ 0 := by
  simp [Complex.ext_iff, Prod.ext_iff]

theorem continuous_mk {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun s => (⟨f s, g s⟩ : ℂ) := by
  have : (fun s => (⟨f s, g s⟩ : ℂ)) = fun s => (f s : ℂ) + (g s : ℂ) * Complex.I :=
    funext fun s => Complex.mk_eq_add_mul_I _ _
  rw [this]
  fun_prop

theorem deriv_periodic_of_periodic {f : ℝ → ℝ} (hf : ∀ s, f (s + 1) = f s) (s : ℝ) :
    deriv f (s + 1) = deriv f s := by
  rw [← deriv_comp_add_const]
  congr 1
  funext r
  exact hf r

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace H M] [IsManifold HS ∞ M] [Nonempty ↥((HS).boundary M)]
  [MeasurableSpace ↥((HS).boundary M)] [BorelSpace ↥((HS).boundary M)]

local instance boundaryManifoldEC : IsManifold IB ∞ ((HS).boundary M) := isManifold_boundary M

set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
/-- **The analytic clauses from abstract canonical data.**  `V`, `X`, `T`, `E`, `bulk`, `Rep`
are the section space, trace space, trace map, reduced energy, bulk energy and representation
relation; `u, Fc, Λ, Jc, L, j, dt, m` the data of `CanonicalMeasuredMaximum`. -/
theorem clauses_of_data
    {V X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : V → X) (En : X → ℝ)
    (bulk : V → ℝ) (Rep : V → (M → ℝ) → Prop)
    [Fintype (ConnectedComponents ↥((HS).boundary M))]
    (e : ConnectedComponents ↥((HS).boundary M) → C(Circle, ↥((HS).boundary M)))
    (he : ∀ i, IsLocalDiffeomorph IB IB ∞ (e i))
    (density : ConnectedComponents ↥((HS).boundary M) → Circle → ℝ≥0)
    (hdc : ∀ i, Continuous (density i)) (hdpos : ∀ i z, 0 < density i z)
    (μ : Measure ↥((HS).boundary M)) (FSeed : M → ℝ) (hSeed : ContMDiff HS IR ∞ FSeed)
    (u : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ → V)
    (Fc : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ → M → ℝ)
    (Λ : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ → X →L[ℝ] ℝ)
    (Jc : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ → C(↥((HS).boundary M), ℝ))
    (L : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ → C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ → X)
    (j dt : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ → ConnectedComponents ↥((HS).boundary M) →
      C(unitInterval, ℝ))
    (hF1 : ∀ b, ContMDiff HS IR 1 (Fc b)) (hFb : ∀ b (y : ↥((HS).boundary M)), Fc b y.val = b y)
    (hRead : ∀ b, Rep (u b) (Fc b))
    (hMin : ∀ b (w : V), T w = T (u b) → bulk (u b) ≤ bulk w)
    (hPair : ∀ b φ, Λ b (L b φ) = ∫ y, φ y * Jc b y ∂μ)
    (hLφ : ∀ b φ, L b φ = T (u φ))
    (hjd : ∀ b i (t : unitInterval), j b i t = Jc b (e i (standardBoundaryCircle t)) ∧
      dt b i t = deriv (fun s : ℝ => b (e i (standardBoundaryCircle s))) t /
        (density i (standardBoundaryCircle t) : ℝ))
    (hadm : ∀ b, (∀ i (t : unitInterval), (j b i t, dt b i t) ≠ (0, 0)) ↔
      ∀ y ∈ (HS).boundary M, mfderiv HS IR (Fc b) y ≠ 0)
    (χ : ℤ)
    (b₀ : {b : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ // ∀ i (t : unitInterval), (j b i t, dt b i t) ≠ (0, 0)})
    (z : {b : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯ // ∀ i (t : unitInterval), (j b i t, dt b i t) ≠ (0, 0)} →
      ConnectedComponents ↥((HS).boundary M) → Circle)
    (m : ∀ b i, Path (z b i) (z b i))
    (hb₀ : ∀ y : ↥((HS).boundary M), b₀.val y = FSeed y.val)
    (hm : ∀ b i (t : unitInterval), (m b i t : ℂ) = Complex.mk (j b.val i t) (dt b.val i t) /
      ‖Complex.mk (j b.val i t) (dt b.val i t)‖)
    (hw₀ : ∑ i, circleWinding (m b₀ i) = -χ)
    (hle : ∀ b, ∑ i, circleWinding (m b i) ≤ ∑ i, circleWinding (m b₀ i))
    (hiff : ∀ b, ∑ i, circleWinding (m b i) = ∑ i, circleWinding (m b₀ i) ↔
      ∀ y, mfderiv HS IR (Fc b.val) y ≠ 0)
    -- analytic facts
    (hrep : ∀ F, ContMDiff HS IR ∞ F → ∃ zF : V, Rep zF F)
    (htrace : ∀ (b : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯) (F₁ F₂ : M → ℝ) (z₁ z₂ : V),
      Continuous F₁ → Continuous F₂ →
      (∀ y : ↥((HS).boundary M), F₁ y.val = b y) → (∀ y : ↥((HS).boundary M), F₂ y.val = b y) →
      Rep z₁ F₁ → Rep z₂ F₂ → T z₁ = T z₂)
    (hderiv : ∀ b (w : V), fderiv ℝ En (T (u b)) (T w) = Λ b (T w))
    (hext : ∀ φ : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯, ∃ (f : M → ℝ) (zf : V),
      ContMDiff HS IR ∞ f ∧ (∀ y : ↥((HS).boundary M), f y.val = φ y) ∧ Rep zf f)
    (huniqmin : ∀ u₁ u₂ : V, T u₁ = T u₂ → (∀ w, T w = T u₁ → bulk u₁ ≤ bulk w) →
      (∀ w, T w = T u₂ → bulk u₂ ≤ bulk w) → u₁ = u₂)
    (hcontrep : ∀ (U F : M → ℝ) (z : V), Continuous U → Continuous F → Rep z U → Rep z F → U = F)
    -- the curves
    {κ : Type} [Fintype κ] (γ : κ → ℝ → M)
    (hγ : ∀ k, ContMDiff IR HS ∞ (γ k))
    (hγperiodic : ∀ k t, γ k (t + 1) = γ k t)
    (hγboundary : ∀ k t, γ k t ∈ (HS).boundary M)
    (dens : κ → ℝ → ℝ) (hdens : ∀ k, ContDiff ℝ ∞ (dens k))
    (hdensperiodic : ∀ k t, dens k (t + 1) = dens k t) (hdenspos : ∀ k t, 0 < dens k t)
    (hμ : ∀ f : C(↥((HS).boundary M), ℝ), ∫ y, f y ∂μ =
      ∑ k, ∫ t in (0 : ℝ)..1, f ⟨γ k t, hγboundary k t⟩ * dens k t)
    (hUniq : ∀ J₁ J₂ : κ → ℝ → ℝ, (∀ k, Continuous (J₁ k)) → (∀ k, Continuous (J₂ k)) →
      (∀ k t, J₁ k (t + 1) = J₁ k t) → (∀ k t, J₂ k (t + 1) = J₂ k t) →
      (∀ φ : C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯,
        ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * J₁ k t * dens k t =
          ∑ k, ∫ t in (0 : ℝ)..1, φ ⟨γ k t, hγboundary k t⟩ * J₂ k t * dens k t) → J₁ = J₂)
    (hRep : ∃ τ : κ ≃ ConnectedComponents ↥((HS).boundary M), ∀ k, ∃ (φ φ' : ℝ → ℝ) (ε : ℝ),
      (ε = 1 ∨ ε = -1) ∧ (∀ t, φ (t + 1) = φ t + ε) ∧ (∀ t, HasDerivAt φ (φ' t) t) ∧
      Continuous φ' ∧ (∀ t, 0 < ε * φ' t) ∧
      ∀ t, (⟨γ k t, hγboundary k t⟩ : ↥((HS).boundary M)) = e (τ k) (standardBoundaryCircle (φ t))) :
    Transport17.Clauses γ dens (Transport17.CD γ dens T En Rep) (Transport17.NC T bulk Rep) χ := by
  classical
  have hIncl : ContMDiff IB HS ∞ (Subtype.val : ↥((HS).boundary M) → M) :=
    (isImmersion_subtypeVal_boundary (k := ∞) M).contMDiff
  obtain ⟨τ, hτ⟩ := hRep
  choose φ φ' ε hε hφper hφd hφ'c hεφ' hγφ using hτ
  let Test := C^∞⟮IB, ↥((HS).boundary M); IR, ℝ⟯
  let bd : ∀ F : M → ℝ, ContMDiff HS IR ∞ F → Test := fun F hF =>
    ⟨fun y => F y.val, hF.comp hIncl⟩
  let x : ConnectedComponents ↥((HS).boundary M) → ℝ → ↥((HS).boundary M) := fun i s =>
    e i (standardBoundaryCircle s)
  let γb : κ → ℝ → ↥((HS).boundary M) := fun k t => ⟨γ k t, hγboundary k t⟩
  have hγbc : ∀ k, Continuous (γb k) := fun k => (hγ k).continuous.subtype_mk _
  have hx : ∀ i, ContMDiff IR IB ∞ (x i) := fun i => contMDiff_circleParam (e i) (he i)
  have hxper : ∀ i s, x i (s + 1) = x i s := fun i s => by
    simp only [x, standardBoundaryCircle_add_one]
  have hbx : ∀ (b : Test) i, ContDiff ℝ ∞ (fun s => b (x i s)) := fun b i =>
    contMDiff_iff_contDiff.mp (b.contMDiff.comp (hx i))
  ---------------------------------------------------------------- the current of `F`
  let Jcur : ∀ F : M → ℝ, ContMDiff HS IR ∞ F → κ → ℝ → ℝ := fun F hF k t =>
    Jc (bd F hF) (γb k t)
  have hJcont : ∀ F hF k, Continuous (Jcur F hF k) := fun F hF k =>
    (Jc (bd F hF)).continuous.comp (hγbc k)
  have hγbper : ∀ k t, γb k (t + 1) = γb k t := fun k t => Subtype.ext (hγperiodic k t)
  have hJper : ∀ F hF k t, Jcur F hF k (t + 1) = Jcur F hF k t := fun F hF k t => by
    simp only [Jcur, hγbper]
  have hcur : ∀ F (hF : ContMDiff HS IR ∞ F) (zF : V), Rep zF F →
      ∀ (K : M → ℝ) (zK : V), ContMDiff HS IR ∞ K → Rep zK K →
        fderiv ℝ En (T zF) (T zK) = ∑ k, ∫ t in (0 : ℝ)..1, K (γ k t) * Jcur F hF k t * dens k t := by
    intro F hF zF hzF K zK hK hzK
    have hT1 : T zF = T (u (bd F hF)) :=
      htrace (bd F hF) F (Fc (bd F hF)) zF (u (bd F hF)) hF.continuous (hF1 _).continuous
        (fun y => rfl) (hFb _) hzF (hRead _)
    have hT2 : T zK = L (bd F hF) (bd K hK) := by
      rw [hLφ (bd F hF) (bd K hK)]
      exact htrace (bd K hK) K (Fc (bd K hK)) zK (u (bd K hK)) hK.continuous (hF1 _).continuous
        (fun y => rfl) (hFb _) hzK (hRead _)
    rw [hT1, hderiv, hT2, hPair (bd F hF) (bd K hK)]
    exact hμ ⟨fun y => bd K hK y * Jc (bd F hF) y, by fun_prop⟩
  have hCD : ∀ F (hF : ContMDiff HS IR ∞ F), Transport17.CD γ dens T En Rep F (Jcur F hF) := by
    intro F hF
    obtain ⟨zF, hzF⟩ := hrep F hF
    exact ⟨hJcont F hF, hJper F hF, zF, hzF, hcur F hF zF hzF⟩
  have huniqJ : ∀ F (hF : ContMDiff HS IR ∞ F) (J : κ → ℝ → ℝ),
      Transport17.CD γ dens T En Rep F J → J = Jcur F hF := by
    rintro F hF J ⟨hJc, hJp, zF, hzF, hid⟩
    apply hUniq J (Jcur F hF) hJc (hJcont F hF) hJp (hJper F hF)
    intro ψ
    obtain ⟨f, zf, hf, hfb, hzf⟩ := hext ψ
    have h1 := hid f zf hf hzf
    rw [hcur F hF zF hzF f zf hf hzf] at h1
    have hfγ : ∀ k t, f (γ k t) = ψ ⟨γ k t, hγboundary k t⟩ := fun k t =>
      hfb ⟨γ k t, hγboundary k t⟩
    simp only [hfγ] at h1
    exact h1.symm
  ---------------------------------------------------------------- boundary vectors
  let w : Test → ConnectedComponents ↥((HS).boundary M) → ℝ → ℂ := fun b i s =>
    ⟨Jc b (x i s), deriv (fun r => b (x i r)) s / (density i (standardBoundaryCircle s) : ℝ)⟩
  have hdcs : ∀ i, Continuous fun s => (density i (standardBoundaryCircle s) : ℝ) := fun i =>
    NNReal.continuous_coe.comp ((hdc i).comp (by unfold standardBoundaryCircle; fun_prop))
  have hwc : ∀ b i, Continuous (w b i) := fun b i =>
    continuous_mk ((Jc b).continuous.comp (hx i).continuous)
      (((hbx b i).continuous_deriv (by simp)).div (hdcs i)
        (fun s => (NNReal.coe_pos.mpr (hdpos i _)).ne'))
  have hwper : ∀ b i s, w b i (s + 1) = w b i s := fun b i s => by
    simp only [w, hxper, standardBoundaryCircle_add_one]
    rw [deriv_periodic_of_periodic (fun r => by simp only [hxper])]
  have hjdt : ∀ b i (t : unitInterval), (j b i t, dt b i t) ≠ (0, 0) ↔ w b i t ≠ 0 := by
    intro b i t
    rw [(hjd b i t).1, (hjd b i t).2, pair_ne_zero_iff]
  have hwall : ∀ b i, (∀ t : unitInterval, w b i t ≠ 0) ↔ ∀ s, w b i s ≠ 0 := by
    intro b i
    refine ⟨fun h s => ?_, fun h t => h t⟩
    have hP : Function.Periodic (w b i) 1 := hwper b i
    have hfr : Int.fract s ∈ unitInterval := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have := h ⟨Int.fract s, hfr⟩
    have hs : ((⟨Int.fract s, hfr⟩ : unitInterval) : ℝ) = s - (⌊s⌋ : ℤ) * 1 := by
      rw [mul_one]; rfl
    rwa [hs, hP.sub_int_mul_eq] at this
  -- the rescaling factors
  let lam : κ → ℝ → ℝ := fun k t =>
    φ' k t * (density (τ k) (standardBoundaryCircle (φ k t)) : ℝ) / dens k t
  have hdφ : ∀ k t, (density (τ k) (standardBoundaryCircle (φ k t)) : ℝ) ≠ 0 := fun k t =>
    (NNReal.coe_pos.mpr (hdpos _ _)).ne'
  have hφc : ∀ k, Continuous (φ k) := fun k =>
    continuous_iff_continuousAt.2 fun t => (hφd k t).continuousAt
  have hlamc : ∀ k, Continuous (lam k) := fun k =>
    ((hφ'c k).mul ((hdcs (τ k)).comp (hφc k))).div (hdens k).continuous
      (fun t => (hdenspos k t).ne')
  have hlampos : ∀ k t, 0 < ε k * lam k t := fun k t => by
    have h1 := hεφ' k t
    have h2 : (0 : ℝ) < density (τ k) (standardBoundaryCircle (φ k t)) :=
      NNReal.coe_pos.mpr (hdpos _ _)
    have h3 := hdenspos k t
    simp only [lam]
    rw [mul_div_assoc, ← mul_assoc]
    exact mul_pos h1 (div_pos h2 h3)
  have hlam0 : ∀ k t, lam k t ≠ 0 := fun k t h => by
    have := hlampos k t
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  have hlamper : ∀ k, lam k 1 = lam k 0 := fun k => by
    have h1 : φ' k 1 = φ' k 0 := by simpa using deriv_periodic (hφper k) (hφd k) 0
    have h2 : φ k 1 = φ k 0 + ε k := by simpa using hφper k 0
    have h3 : dens k 1 = dens k 0 := by simpa using hdensperiodic k 0
    simp only [lam, h1, h2, h3, standardBoundaryCircle_add_sign (hε k)]
  have hv : ∀ F (hF : ContMDiff HS IR ∞ F) k t,
      (⟨Jcur F hF k t, deriv (fun s => F (γ k s)) t / dens k t⟩ : ℂ) =
        scaleIm (lam k t) (w (bd F hF) (τ k) (φ k t)) := by
    intro F hF k t
    have hfun : (fun s => F (γ k s)) = fun s => (fun r => bd F hF (x (τ k) r)) (φ k s) := by
      funext s
      exact congrArg (bd F hF) (hγφ k s)
    have hdiff : Differentiable ℝ (fun r => bd F hF (x (τ k) r)) :=
      (hbx (bd F hF) (τ k)).differentiable (by simp)
    apply Complex.ext
    · simp only [scaleIm_re, w, Jcur]
      exact congrArg (Jc (bd F hF)) (hγφ k t)
    · simp only [scaleIm_im, w]
      rw [hfun, tangential_eq hdiff (hφd k) (dens k)
        (fun r => (density (τ k) (standardBoundaryCircle r) : ℝ)) t (hdφ k t)]
  have hDefined : ∀ F (hF : ContMDiff HS IR ∞ F),
      (∀ k t, (Jcur F hF k t, deriv (fun s => F (γ k s)) t / dens k t) ≠ (0, 0)) ↔
        ∀ i (t : unitInterval), (j (bd F hF) i t, dt (bd F hF) i t) ≠ (0, 0) := by
    intro F hF
    simp only [hjdt, hwall, pair_ne_zero_iff, hv]
    constructor
    · intro h i s
      obtain ⟨t, ht⟩ := surjective_of_shift (hφc (τ.symm i)) (hε _) (hφper _) s
      have := h (τ.symm i) t
      rw [ht, Equiv.apply_symm_apply] at this
      exact fun h0 => this ((scaleIm_eq_zero_iff (hlam0 _ _) _).mpr h0)
    · intro h k t h0
      exact h (τ k) (φ k t) ((scaleIm_eq_zero_iff (hlam0 _ _) _).mp h0)
  ---------------------------------------------------------------- winding
  have hwind : ∀ F (hF : ContMDiff HS IR ∞ F)
      (hb : ∀ i (t : unitInterval), (j (bd F hF) i t, dt (bd F hF) i t) ≠ (0, 0)) (θ : κ → ℝ → ℝ),
      (∀ k, IsArgLift (fun t => (⟨Jcur F hF k t, deriv (fun s => F (γ k s)) t / dens k t⟩ : ℂ))
        (θ k)) →
      ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi) =
        ((∑ i, circleWinding (m ⟨bd F hF, hb⟩ i) : ℤ) : ℝ) := by
    intro F hF hb θ hθ
    have hw0 : ∀ i s, w (bd F hF) i s ≠ 0 := fun i =>
      (hwall _ i).mp fun t => (hjdt _ i t).mp (hb i t)
    push_cast
    rw [← Equiv.sum_comp τ]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hθk := hθ k
    simp only [hv] at hθk
    refine increment_eq_circleWinding (hwc _ (τ k)) (hw0 (τ k)) (hwper _ (τ k))
      (m ⟨bd F hF, hb⟩ (τ k)) ?_ (hφc k) (hε k) (hφper k) (hlamc k) (hlampos k) (hlamper k) hθk
    intro t
    rw [hm ⟨bd F hF, hb⟩ (τ k) t]
    show (⟨j (bd F hF) (τ k) t, dt (bd F hF) (τ k) t⟩ : ℂ) /
      ((‖(⟨j (bd F hF) (τ k) t, dt (bd F hF) (τ k) t⟩ : ℂ)‖ : ℝ) : ℂ) = _
    rw [(hjd (bd F hF) (τ k) t).1, (hjd (bd F hF) (τ k) t).2]
  have hlift : ∀ F (hF : ContMDiff HS IR ∞ F),
      (∀ k t, (Jcur F hF k t, deriv (fun s => F (γ k s)) t / dens k t) ≠ (0, 0)) →
      ∃ θ : κ → ℝ → ℝ, ∀ k,
        IsArgLift (fun t => (⟨Jcur F hF k t, deriv (fun s => F (γ k s)) t / dens k t⟩ : ℂ)) (θ k) := by
    intro F hF hdef
    have hc' : ∀ k, Continuous fun t =>
        (⟨Jcur F hF k t, deriv (fun s => F (γ k s)) t / dens k t⟩ : ℂ) := fun k =>
      continuous_mk (hJcont F hF k)
        (((contMDiff_iff_contDiff.mp (hF.comp (hγ k))).continuous_deriv (by simp)).div
          (hdens k).continuous (fun t => (hdenspos k t).ne'))
    choose θ hθ using fun k => exists_isArgLift (hc' k)
      (fun t => (pair_ne_zero_iff _ _).mp (hdef k t))
    exact ⟨θ, hθ⟩
  ---------------------------------------------------------------- noncriticality
  have hNC : ∀ F (hF : ContMDiff HS IR ∞ F),
      Transport17.NC T bulk Rep F ↔ ∀ y, mfderiv HS IR (Fc (bd F hF)) y ≠ 0 := by
    intro F hF
    have hT' : ∀ zF : V, Rep zF F → T zF = T (u (bd F hF)) := fun zF hzF =>
      htrace (bd F hF) F (Fc (bd F hF)) zF (u (bd F hF)) hF.continuous (hF1 _).continuous
        (fun y => rfl) (hFb _) hzF (hRead _)
    constructor
    · rintro ⟨zF, u', U, hzF, hTu, hmin', hU1, hUnz, hU'⟩
      have hT := hT' zF hzF
      have hu : u' = u (bd F hF) :=
        huniqmin u' (u (bd F hF)) (hTu.trans hT) (fun w hw => hmin' w (hw.trans hTu))
          (hMin (bd F hF))
      subst hu
      have hUF : U = Fc (bd F hF) :=
        hcontrep U (Fc (bd F hF)) _ hU1.continuous (hF1 _).continuous hU' (hRead _)
      rw [← hUF]
      exact hUnz
    · intro h
      obtain ⟨zF, hzF⟩ := hrep F hF
      have hT := hT' zF hzF
      exact ⟨zF, u (bd F hF), Fc (bd F hF), hzF, hT.symm, fun w hw => hMin _ w (hw.trans hT),
        hF1 _, h, hRead _⟩
  ---------------------------------------------------------------- the clauses
  have hb₀eq : b₀.val = bd FSeed hSeed := by
    ext y
    exact hb₀ y
  unfold Transport17.Clauses
  intro Smooth tangential Defined ArgumentLift wind
  refine ⟨fun F hF => ⟨Jcur F hF, hCD F hF, fun J hJ => huniqJ F hF J hJ⟩, ?_, ?_, ?_⟩
  · -- clause 2
    have hadm0 : ∀ i (t : unitInterval), (j (bd FSeed hSeed) i t, dt (bd FSeed hSeed) i t) ≠ (0, 0) := by
      rw [← hb₀eq]
      exact b₀.property
    have hdef := (hDefined FSeed hSeed).mpr hadm0
    obtain ⟨θ, hθ⟩ := hlift FSeed hSeed hdef
    refine ⟨FSeed, Jcur FSeed hSeed, θ, hSeed, hCD FSeed hSeed, hdef, hθ, ?_⟩
    change ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi) = _
    rw [hwind FSeed hSeed hadm0 θ hθ]
    have hb : (⟨bd FSeed hSeed, hadm0⟩ :
        {b : Test // ∀ i (t : unitInterval), (j b i t, dt b i t) ≠ (0, 0)}) = b₀ :=
      Subtype.ext hb₀eq.symm
    rw [hb, hw₀]
    push_cast
    ring
  · -- clause 3
    intro F J θ hF hJ hdef hθ
    have hJe := huniqJ F hF J hJ
    subst hJe
    have hadm1 := (hDefined F hF).mp hdef
    have hW := hwind F hF hadm1 θ hθ
    change ∑ k, (θ k 1 - θ k 0) / (2 * Real.pi) ≤ _ ∧
      (∑ k, (θ k 1 - θ k 0) / (2 * Real.pi) = _ ↔ _)
    rw [hW]
    have hle' := hle ⟨bd F hF, hadm1⟩
    have hiff' := hiff ⟨bd F hF, hadm1⟩
    rw [hw₀] at hle' hiff'
    refine ⟨by exact_mod_cast hle', ?_⟩
    rw [← (hNC F hF)] at hiff'
    rw [← hiff']
    constructor
    · intro h
      exact_mod_cast h
    · intro h
      exact_mod_cast h
  · -- clause 4
    intro F J hF hJ hnc
    have hJe := huniqJ F hF J hJ
    subst hJe
    have h := (hNC F hF).mp hnc
    exact (hDefined F hF).mpr ((hadm (bd F hF)).mpr fun y _ => h y)

end PLaplaceGenus.EndpointClauses17

#print axioms PLaplaceGenus.EndpointClauses17.clauses_of_data
