import GNZeroCancelMove
import GNZeroCancelDouble

/-!
# Gunning–Narasimhan E3, input T: the zero pushed to the puncture

On `U = Y ∖ {p}`, `Y` a smooth surface with a smooth almost complex structure `J`
(`J² = -1`), take a Cauchy–Riemann chart `e` of `Y` at the puncture `p` and a point `a` near
`p`. The planar dipole `Φ` (`GNZeroCancelDipole`) with zero at `e a` and pole at `e p`, read
through `e`, is a smooth function on `U` with a simple zero at `a`, zero-free elsewhere, and
holomorphic outside a compact subset of `U`: it is `1` far from `p` and `(e - e a)/(e - e p)`
near `p` (`exists_simpleZeroDivisor_compl_point`).

With `GNZeroCancelMove` (one divisor function gives all) and `GNZeroCancelPoint`,
`GNZeroCancel` this proves input **T** on the punctured double:

* `GNChain.zeroCancellationPremise_doubleJ`: `ZeroCancellationPremise (doubleJ b J)`;
* `GNChain.p3_of_I1_I2`: **P3 from I1 and I2**.
-/

noncomputable section
open Set Function Filter Topology TauCeti Metric TopologicalSpace
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNZeroCancel

open GNNonvanishing

/-- A function complex differentiable in a Cauchy–Riemann coordinate is Cauchy–Riemann. -/
theorem isCRAt_comp_coord {X : Type*} [TopologicalSpace X] [ChartedSpace EM X]
    {Jf : X → EM →L[ℝ] EM} {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) {q : X}
    (hq : q ∈ e.source) {h : ℂ → ℂ} (hh : DifferentiableAt ℂ h (e q)) :
    IsCRAt Jf q (h ∘ e) := by
  have hhr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (e q) :=
    (hh.restrictScalars ℝ).mdifferentiableAt
  have hcomp := mfderiv_comp q hhr (he.mdifferentiableAt hq)
  have hD : fderiv ℝ h (e q) = (fderiv ℂ h (e q)).restrictScalars ℝ :=
    (hh.hasFDerivAt.restrictScalars ℝ).fderiv
  have hval (v : EM) : cDeriv (I := I₂) (h ∘ e) q v =
      fderiv ℂ h (e q) (cDeriv (I := I₂) e q v) := by
    unfold cDeriv
    rw [hcomp, mfderiv_eq_fderiv, hD]
    rfl
  refine ⟨hhr.comp q (he.mdifferentiableAt hq), fun v => ?_⟩
  rw [hval, hval, he.cr q hq v]
  have := (fderiv ℂ h (e q)).map_smul Complex.I (cDeriv (I := I₂) e q v)
  simpa only [smul_eq_mul] using this

section Opens

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace EM Y] [IsManifold I₂ ∞ Y]

/-- The restriction of a Cauchy–Riemann chart to an open subset is a Cauchy–Riemann
coordinate. -/
theorem isCRCoord_subtypeRestr
    {J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Y ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)}
    {e : OpenPartialHomeomorph Y ℂ} (he : ComplexAtlas.IsCRChart J e) (U : Opens Y)
    (hne : Nonempty U) :
    IsCRCoord (fun q : U => (J q.val : EM →L[ℝ] EM)) (e.subtypeRestr hne) := by
  set e' : OpenPartialHomeomorph U ℂ := e.subtypeRestr hne
  have hsrc : ∀ x : U, x ∈ e'.source ↔ x.val ∈ e.source := fun x => by simp [e']
  have happ : ∀ x : U, e' x = e x.val := fun x => rfl
  have hfun : (e' : U → ℂ) = (fun x : U => e x.val) := rfl
  have hsm : ∀ x : U, x.val ∈ e.source → ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (e' : U → ℂ) x := by
    intro x hx
    rw [hfun]
    exact contMDiffAt_subtype_iff.mpr (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx))
  have hsymm : ∀ w ∈ e'.target, (e'.symm w).val = e.symm w := by
    intro w hw
    have h1 : e'.symm w ∈ e'.source := e'.map_target hw
    have h2 : e' (e'.symm w) = w := e'.right_inv hw
    rw [happ] at h2
    have h3 := e.left_inv ((hsrc _).mp h1)
    rw [h2] at h3
    exact h3.symm
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact (hsm x ((hsrc x).mp hx)).contMDiffWithinAt
  · intro z hz
    have hz' : z ∈ e.target := e.subtypeRestr_target_subset hne hz
    have hY : ContMDiffAt 𝓘(ℝ, ℂ) I₂ ∞ e.symm z :=
      he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hz')
    have hval : ContMDiffAt 𝓘(ℝ, ℂ) I₂ ∞ (Subtype.val ∘ e'.symm) z :=
      hY.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (e'.open_target.mem_nhds hz)
        fun w hw => hsymm w hw)
    exact ((ContMDiffAt.subtypeVal_comp_iff U e'.symm z).mp hval).contMDiffWithinAt
  · intro x hx v
    have hxe : x.val ∈ e.source := (hsrc x).mp hx
    have hdY : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) e x.val :=
      (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hxe)).mdifferentiableAt (by simp)
    have hD : ∀ w : EM, cDeriv (I := I₂) (e' : U → ℂ) x w = ComplexAtlas.crDeriv e x.val w := by
      intro w
      have hcomp := mfderiv_comp (I := I₂) (I' := I₂) (I'' := 𝓘(ℝ, ℂ)) x hdY
        ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      have hv : (mfderiv I₂ I₂ (Subtype.val : U → Y) x : EM →L[ℝ] EM) w = w := by
        rw [TauCeti.Manifold.mfderiv_subtype_val]; rfl
      unfold cDeriv
      rw [hfun]
      change mfderiv I₂ 𝓘(ℝ, ℂ) ((e : Y → ℂ) ∘ Subtype.val) x w = _
      rw [hcomp]
      change (mfderiv I₂ 𝓘(ℝ, ℂ) e x.val : EM →L[ℝ] ℂ)
        ((mfderiv I₂ I₂ (Subtype.val : U → Y) x : EM →L[ℝ] EM) w) = _
      rw [hv]
      rfl
    rw [hD, hD]
    exact he.cr x.val hxe v

variable [T2Space Y]

/-- **A divisor function on a punctured surface**, with its zero near the puncture and its
pole at the puncture. -/
theorem exists_simpleZeroDivisor_compl_point
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Y ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ x v, J x (J x v) = -v) (p : Y) (U : Opens Y) (hU : (U : Set Y) = {p}ᶜ) :
    ∃ a : U, HasSimpleZeroDivisor (fun q : U => (J q.val : EM →L[ℝ] EM)) a := by
  classical
  obtain ⟨e, hp, he⟩ := ComplexAtlas.exists_crChart J hJ p
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.mp e.open_target (e p) (e.map_source hp)
  set w₀ : ℂ := e p + ((R / 8 : ℝ) : ℂ)
  have hw₀p : ‖w₀ - e p‖ = R / 8 := by
    simp only [w₀, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_pos (by linarith)
  have hw₀t : w₀ ∈ e.target := hRt (by rw [mem_ball, dist_eq_norm, hw₀p]; linarith)
  set a₀ : Y := e.symm w₀
  have ha₀s : a₀ ∈ e.source := e.map_target hw₀t
  have hea₀ : e a₀ = w₀ := e.right_inv hw₀t
  have ha₀p : a₀ ≠ p := by
    intro h
    have : ‖w₀ - e p‖ = 0 := by rw [← hea₀, h, sub_self, norm_zero]
    rw [hw₀p] at this; linarith
  have hmemU : ∀ y : Y, y ≠ p → y ∈ U := fun y hy => by rw [← SetLike.mem_coe, hU]; exact hy
  have hvalp : ∀ y : U, y.val ≠ p := fun y => by
    have := y.2; rw [← SetLike.mem_coe, hU] at this; exact this
  set a : U := ⟨a₀, hmemU a₀ ha₀p⟩
  have hne : Nonempty U := ⟨a⟩
  set e' : OpenPartialHomeomorph U ℂ := e.subtypeRestr hne
  have he' : IsCRCoord (fun q : U => (J q.val : EM →L[ℝ] EM)) e' := isCRCoord_subtypeRestr he U hne
  have hsrc : ∀ x : U, x ∈ e'.source ↔ x.val ∈ e.source := fun x => by simp [e']
  have hfun : (e' : U → ℂ) = (fun x : U => e x.val) := rfl
  have hesm : ∀ y : U, y.val ∈ e.source → ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun x : U => e x.val) y :=
    fun y hy => contMDiffAt_subtype_iff.mpr (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hy))
  -- the dipole
  have hpa : ‖e p - w₀‖ < R / 4 := by rw [norm_sub_rev, hw₀p]; linarith
  obtain ⟨Φ, hΦs, hΦr, hΦ1, hΦ0⟩ :=
    exists_planar_dipole w₀ (e p) (r₁ := R / 4) (r₂ := 3 * R / 8) hpa (by linarith)
  have hcb : closedBall w₀ (3 * R / 8) ⊆ e.target := by
    intro w hw
    apply hRt
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_ball, dist_eq_norm]
    calc ‖w - e p‖ = ‖(w - w₀) + (w₀ - e p)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w - w₀‖ + ‖w₀ - e p‖ := norm_add_le _ _
      _ < R := by rw [hw₀p]; linarith
  set C : Set Y := e.symm '' closedBall w₀ (3 * R / 8)
  have hCc : IsCompact C :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hcb)
  have hCs : C ⊆ e.source := by
    rintro _ ⟨w, hw, rfl⟩; exact e.map_target (hcb hw)
  have hCo : IsOpen (Subtype.val ⁻¹' Cᶜ : Set U) :=
    hCc.isClosed.isOpen_compl.preimage continuous_subtype_val
  set G : U → ℂ := fun y => if y.val ∈ e.source then Φ (e y.val) else 1
  have hG1 : ∀ y : U, y.val ∉ C → G y = 1 := by
    intro y hy
    by_cases hys : y.val ∈ e.source
    · simp only [G, hys, ↓reduceIte]
      apply hΦ1
      by_contra hlt
      push Not at hlt
      exact hy ⟨e y.val, by rw [mem_closedBall, dist_eq_norm]; exact hlt.le, e.left_inv hys⟩
    · simp only [G, hys, ↓reduceIte]
  -- near the puncture `G = (e - w₀)/(e - e p)`
  set O : Set Y := e.source ∩ e ⁻¹' ball (e p) (R / 16)
  have hOo : IsOpen O := e.isOpen_inter_preimage isOpen_ball
  have hpO : p ∈ O := ⟨hp, by simp only [mem_preimage]; exact mem_ball_self (by linarith)⟩
  have hOball : ∀ y ∈ O, e y ∈ ball w₀ (R / 4) := by
    intro y ⟨_, hy⟩
    rw [mem_preimage, mem_ball, dist_eq_norm] at hy
    rw [mem_ball, dist_eq_norm]
    calc ‖e y - w₀‖ = ‖(e y - e p) - (w₀ - e p)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖e y - e p‖ + ‖w₀ - e p‖ := norm_sub_le _ _
      _ < R / 4 := by rw [hw₀p]; linarith
  set ratio : ℂ → ℂ := fun w => (w - w₀) / (w - e p)
  have hGr : ∀ y : U, y.val ∈ e.source → e y.val ∈ ball w₀ (R / 4) → G y = ratio (e y.val) := by
    intro y hys hyb
    simp only [G, hys, ↓reduceIte]
    exact hΦr _ hyb
  set KY : Set Y := C ∩ Oᶜ
  have hKYc : IsCompact KY := hCc.inter_right hOo.isClosed_compl
  have hKYp : p ∉ KY := fun h => h.2 hpO
  set KU : Set U := Subtype.val ⁻¹' KY
  have hKUc : IsCompact KU := by
    rw [Subtype.isCompact_iff]
    convert hKYc using 1
    ext y
    simp only [mem_image, mem_preimage, KU]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hy
      exact ⟨⟨y, hmemU y fun h => hKYp (h ▸ hy)⟩, hy, rfl⟩
  refine ⟨a, G, fun y => ?_, fun q hq => ?_, ⟨KU, hKUc, fun q hq v => ?_⟩, e', he',
    (hsrc a).mpr ha₀s, fun y => (e y.val - e p)⁻¹, ?_, ?_, ?_⟩
  · -- smoothness
    by_cases hys : y.val ∈ e.source
    · have hey : e y.val ≠ e p := fun h => hvalp y (e.injOn hys hp h)
      have h1 : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (Φ ∘ fun x : U => e x.val) y :=
        ContDiffAt.comp_contMDiffAt (f := fun x : U => e x.val) (hΦs _ hey) (hesm y hys)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(e.open_source.preimage continuous_subtype_val).mem_nhds
        (show y ∈ Subtype.val ⁻¹' e.source from hys)] with y' hy'
      simp only [G, show y'.val ∈ e.source from hy', ↓reduceIte, comp_apply]
    · have hyC : y.val ∉ C := fun h => hys (hCs h)
      refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hCo.mem_nhds (show y ∈ Subtype.val ⁻¹' Cᶜ from hyC)] with y' hy'
      exact hG1 y' hy'
  · -- zero-free off `a`
    by_cases hqs : q.val ∈ e.source
    · simp only [G, hqs, ↓reduceIte]
      refine hΦ0 _ (fun h => hq ?_) (fun h => hvalp q (e.injOn hqs hp h))
      apply Subtype.ext
      rw [← hea₀] at h
      exact e.injOn hqs ha₀s h
    · simp only [G, hqs, ↓reduceIte]; exact one_ne_zero
  · -- holomorphic outside `KU`
    have hq' : q.val ∉ C ∨ q.val ∈ O := by
      by_contra h
      push Not at h
      exact hq ⟨h.1, h.2⟩
    rcases hq' with hqC | hqO
    · have heq : G =ᶠ[𝓝 q] fun _ => (1 : ℂ) := by
        filter_upwards [hCo.mem_nhds (show q ∈ Subtype.val ⁻¹' Cᶜ from hqC)] with y hy
        exact hG1 y hy
      have hD : cDeriv (I := I₂) G q = cDeriv (I := I₂) (fun _ : U => (1 : ℂ)) q :=
        heq.mfderiv_eq
      rw [hD, cDeriv_const]
      simp
    · have hqs : q ∈ e'.source := (hsrc q).mpr hqO.1
      have heq : G =ᶠ[𝓝 q] ratio ∘ e' := by
        filter_upwards [(hOo.preimage continuous_subtype_val).mem_nhds
          (show q ∈ Subtype.val ⁻¹' O from hqO)] with y hy
        rw [comp_apply, hfun]
        exact hGr y hy.1 (hOball _ hy)
      have heqp : e' q ≠ e p := fun h => hvalp q (e.injOn hqO.1 hp h)
      have hn1 : DifferentiableAt ℂ (fun w : ℂ => w - w₀) (e' q) :=
        (differentiableAt_id (𝕜 := ℂ) (x := e' q)).sub_const w₀
      have hn2 : DifferentiableAt ℂ (fun w : ℂ => w - e p) (e' q) :=
        (differentiableAt_id (𝕜 := ℂ) (x := e' q)).sub_const (e p)
      have hrd : DifferentiableAt ℂ ratio (e' q) := hn1.div hn2 (sub_ne_zero.mpr heqp)
      have hcr := (isCRAt_comp_coord he' hqs hrd).2 v
      have hD : cDeriv (I := I₂) G q = cDeriv (I := I₂) (ratio ∘ e') q := heq.mfderiv_eq
      rw [hD]
      exact hcr
  · -- the unit is smooth at `a`
    have hsub : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun x : U => e x.val - e p) a :=
      (hesm a ha₀s).sub contMDiffAt_const
    have hap : e a₀ - e p ≠ 0 := sub_ne_zero.mpr fun h => ha₀p (e.injOn ha₀s hp h)
    have hi : ContDiffAt ℝ ∞ (fun z : ℂ => z⁻¹) (e a₀ - e p) := contDiffAt_inv ℝ hap
    exact ContDiffAt.comp_contMDiffAt (f := fun x : U => e x.val - e p) hi hsub
  · exact inv_ne_zero (sub_ne_zero.mpr fun h => ha₀p (e.injOn ha₀s hp h))
  · have haball : e a₀ ∈ ball w₀ (R / 4) := by rw [hea₀]; exact mem_ball_self (by linarith)
    filter_upwards [(e.open_source.preimage continuous_subtype_val).mem_nhds
        (show a ∈ Subtype.val ⁻¹' e.source from ha₀s),
      ((hesm a ha₀s).continuousAt).preimage_mem_nhds (isOpen_ball.mem_nhds haball)] with y hy hy'
    rw [hGr y hy hy', hfun]
    simp only [ratio, a, hea₀, div_eq_mul_inv]

end Opens

namespace GNChain

open SurfaceDouble SurfaceExtension GNIntegrate.GNChain

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

omit [ConnectedSpace M] [Nonempty (Boundary M)] in
/-- A one-point divisor function on the punctured double. -/
theorem exists_simpleZeroDivisor_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    ∃ a, HasSimpleZeroDivisor (doubleJ b J) a :=
  exists_simpleZeroDivisor_compl_point J hJ (backPoint d b) (Punctured d b) rfl

/-- **Input T on the punctured double.** Every holomorphic `1`-form which is not identically
zero and nonzero outside a compact set admits a zero cancellation. -/
theorem zeroCancellationPremise_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    ZeroCancellationPremise (doubleJ b J) :=
  zeroCancellationPremise_of_exists_simpleZeroDivisor (hasCRCoords_doubleJ d b J hJ)
    (exists_simpleZeroDivisor_doubleJ d b J hJ)

/-- **P3 from I1 and I2** on the punctured double (input T is proved). -/
theorem p3_of_I1_I2 (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v)
    (h1 : DbarFrameSolvable (doubleJ b J)) (h2 : HolOneFormZerosCompact (doubleJ b J)) :
    P3 d b J :=
  GNNonvanishing.GNChain.p3_of_I1_I2_T d b J hJ h1 h2 (zeroCancellationPremise_doubleJ d b J hJ)

end GNChain

end PLaplaceGenus.GNIntegrate.GNZeroCancel

#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.isCRAt_comp_coord
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.isCRCoord_subtypeRestr
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.exists_simpleZeroDivisor_compl_point
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.GNChain.exists_simpleZeroDivisor_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.GNChain.zeroCancellationPremise_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.GNChain.p3_of_I1_I2
