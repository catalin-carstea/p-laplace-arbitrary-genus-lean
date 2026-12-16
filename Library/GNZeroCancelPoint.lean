import GNZeroCancel
import Mathlib.Analysis.Calculus.DSlope

/-!
# Gunning–Narasimhan E3, input T: divisor functions from one-point divisor functions

`PointDivisorPremise Jf` asks, for each point `z`, for a smooth function `G` with a simple
zero at `z` (`G = (e - e z) · u` near `z` in *some* Cauchy–Riemann coordinate `e`, `u z ≠ 0`),
zero-free elsewhere and holomorphic outside a compact set.

* `hasDerivAt_comp_symm`: a function satisfying the Cauchy–Riemann identity at a point is
  complex differentiable in any Cauchy–Riemann coordinate;
* `exists_coord_ratio`: two Cauchy–Riemann coordinates at `z` satisfy
  `e' - e' z = (e - e z) · r` near `z` with `r` smooth at `z` and `r z ≠ 0`;
* `IsCRAt`: the Cauchy–Riemann identity at a point is preserved by products and powers;
* `divisorFunctionPremise_of_pointDivisor`: `g = ∏_{z ∈ Z} G_z ^ m z` gives
  `DivisorFunctionPremise Jf`, hence (`GNZeroCancel`) `ZeroCancellationPremise Jf`.
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNZeroCancel

open GNNonvanishing

universe u

variable {X : Type u} [TopologicalSpace X] [ChartedSpace EM X]
variable {Jf : X → EM →L[ℝ] EM}

variable (Jf) in
/-- **One-point divisor functions.** For each point `z` a smooth function with a simple
zero at `z` (in some Cauchy–Riemann coordinate), zero-free elsewhere and holomorphic outside a
compact set. -/
def PointDivisorPremise : Prop :=
  ∀ z : X, ∃ G : X → ℂ, ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ G ∧ (∀ q, q ≠ z → G q ≠ 0) ∧
    (∃ K : Set X, IsCompact K ∧ ∀ q ∉ K, ∀ v,
      cDeriv (I := I₂) G q (Jf q v) = Complex.I * cDeriv (I := I₂) G q v) ∧
    ∃ e : OpenPartialHomeomorph X ℂ, IsCRCoord Jf e ∧ z ∈ e.source ∧
      ∃ u : X → ℂ, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ u z ∧ u z ≠ 0 ∧
        ∀ᶠ y in 𝓝 z, G y = (e y - e z) * u y

variable (Jf) in
/-- `f` is differentiable at `q` and satisfies the Cauchy–Riemann identity there. -/
def IsCRAt (q : X) (f : X → ℂ) : Prop :=
  MDifferentiableAt I₂ 𝓘(ℝ, ℂ) f q ∧
    ∀ v, cDeriv (I := I₂) f q (Jf q v) = Complex.I * cDeriv (I := I₂) f q v

theorem IsCRAt.mul {q : X} {f h : X → ℂ} (hf : IsCRAt Jf q f) (hh : IsCRAt Jf q h) :
    IsCRAt Jf q (f * h) := by
  refine ⟨hf.1.mul hh.1, fun v => ?_⟩
  have hd := (hf.1.hasMFDerivAt.mul hh.1.hasMFDerivAt).mfderiv
  unfold cDeriv
  rw [hd]
  change f q * cDeriv (I := I₂) h q (Jf q v) + h q * cDeriv (I := I₂) f q (Jf q v) =
    Complex.I * (f q * cDeriv (I := I₂) h q v + h q * cDeriv (I := I₂) f q v)
  rw [hf.2, hh.2]
  ring

theorem isCRAt_one (q : X) : IsCRAt Jf q 1 := by
  refine ⟨mdifferentiableAt_const, fun v => ?_⟩
  have h := cDeriv_const (X := X) (1 : ℂ) q
  change cDeriv (I := I₂) (fun _ : X => (1 : ℂ)) q (Jf q v) =
    Complex.I * cDeriv (I := I₂) (fun _ : X => (1 : ℂ)) q v
  rw [h]
  simp

theorem IsCRAt.pow {q : X} {f : X → ℂ} (hf : IsCRAt Jf q f) (n : ℕ) : IsCRAt Jf q (f ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isCRAt_one q
  | succ n ih => rw [pow_succ]; exact ih.mul hf

/-- A function satisfying the Cauchy–Riemann identity at `e⁻¹ w` is complex differentiable
at `w` when read in a Cauchy–Riemann coordinate `e`. -/
theorem hasDerivAt_comp_symm {e : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e) {w : ℂ}
    (hw : w ∈ e.target) {F : X → ℂ} (hF : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) F (e.symm w))
    (hcr : ∀ v, cDeriv (I := I₂) F (e.symm w) (Jf (e.symm w) v) =
      Complex.I * cDeriv (I := I₂) F (e.symm w) v) :
    HasDerivAt (F ∘ e.symm)
      (cDeriv (I := I₂) F (e.symm w) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm w : ℂ →L[ℝ] EM) (1 : ℂ))) w := by
  have h1 := he.mdifferentiableAt_symm hw
  have h2 := hF.comp w h1
  have hdr : DifferentiableAt ℝ (F ∘ e.symm) w := mdifferentiableAt_iff_differentiableAt.mp h2
  have hcomp := mfderiv_comp w hF h1
  set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm w
  have hval (a : ℂ) : fderiv ℝ (F ∘ e.symm) w a = cDeriv (I := I₂) F (e.symm w) (S a) := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L a) hcomp
    rw [mfderiv_eq_fderiv] at this
    exact this
  have hS : S Complex.I = Jf (e.symm w) (S 1) := by
    have := he.mfderiv_symm_I_mul hw 1
    rwa [mul_one] at this
  have hI : fderiv ℝ (F ∘ e.symm) w Complex.I = Complex.I • fderiv ℝ (F ∘ e.symm) w 1 := by
    rw [hval, hval, smul_eq_mul, hS, hcr]
  let K := (fderiv ℝ (F ∘ e.symm) w).complexOfReal hI
  have hK : K.restrictScalars ℝ = fderiv ℝ (F ∘ e.symm) w := rfl
  have hFD := hasFDerivAt_of_restrictScalars ℝ hdr.hasFDerivAt hK
  have hK1 : K 1 = cDeriv (I := I₂) F (e.symm w) (S 1) := by
    change fderiv ℝ (F ∘ e.symm) w 1 = _
    rw [hval]
  have := hFD.hasDerivAt
  rwa [hK1] at this

/-- **Change of Cauchy–Riemann coordinate at a point.** -/
theorem exists_coord_ratio {e e' : OpenPartialHomeomorph X ℂ} (he : IsCRCoord Jf e)
    (he' : IsCRCoord Jf e') {z : X} (hz : z ∈ e.source) (hz' : z ∈ e'.source) :
    ∃ r : X → ℂ, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ r z ∧ r z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, e' y - e' z = (e y - e z) * r y := by
  set W : Set ℂ := e.target ∩ e.symm ⁻¹' e'.source
  have hW : IsOpen W := e.isOpen_inter_preimage_symm e'.open_source
  set a : ℂ := e z
  have haW : a ∈ W := ⟨e.map_source hz, by simp only [mem_preimage, a, e.left_inv hz]; exact hz'⟩
  set h : ℂ → ℂ := e' ∘ e.symm
  have hd : ∀ w ∈ W, HasDerivAt h (cDeriv (I := I₂) e' (e.symm w)
      ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm w : ℂ →L[ℝ] EM) (1 : ℂ))) w := fun w hw =>
    hasDerivAt_comp_symm he hw.1 (he'.mdifferentiableAt hw.2) (he'.cr _ hw.2)
  have han : AnalyticAt ℂ h a :=
    DifferentiableOn.analyticAt (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (hW.mem_nhds haW)
  refine ⟨fun y => dslope h a (e y), ?_, ?_, ?_⟩
  · exact ((han.dslope a).contDiffAt.restrict_scalars ℝ).comp_contMDiffAt
      (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hz))
  · change dslope h a a ≠ 0
    rw [dslope_same, (hd a haW).deriv]
    have hza : e.symm a = z := e.left_inv hz
    set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm a
    have hS1 : S (1 : ℂ) ≠ 0 := by
      intro h0
      have : cDeriv (I := I₂) e (e.symm a) (S (1 : ℂ)) = 1 := he.cDeriv_mfderiv_symm haW.1 (1 : ℂ)
      rw [h0, map_zero] at this
      exact zero_ne_one this
    exact cDeriv_ne_zero he' haW.2 hS1
  · filter_upwards [e.open_source.mem_nhds hz] with y hy
    have h1 := sub_smul_dslope h a (e y)
    have hy' : h (e y) = e' y := by simp only [h, comp_apply, e.left_inv hy]
    have ha' : h a = e' z := by simp only [h, a, comp_apply, e.left_inv hz]
    rw [hy', ha', smul_eq_mul] at h1
    exact h1.symm

/-- Products of complex-valued functions smooth at a point. -/
theorem contMDiffAt_mul' {f h : X → ℂ} {x : X} (hf : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ f x)
    (hh : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ h x) : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (f * h) x :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.comp_contMDiffAt (hf.prodMk_space hh)

theorem contMDiffAt_pow' {f : X → ℂ} {x : X} (hf : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ f x) (n : ℕ) :
    ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (f ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact contMDiffAt_const
  | succ n ih => rw [pow_succ]; exact contMDiffAt_mul' ih hf

theorem contMDiffAt_prod_pow (s : Finset X) (G : X → X → ℂ) (m : X → ℕ)
    (hG : ∀ w, ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ (G w)) (x : X) :
    ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y => ∏ w ∈ s, G w y ^ m w) x := by
  have h : (fun y => ∏ w ∈ s, G w y ^ m w) = ∏ w ∈ s, G w ^ m w := by
    ext y; simp [Finset.prod_apply]
  rw [h]
  exact Finset.prod_induction _ (fun f => ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ f x)
    (fun f h hf hh => contMDiffAt_mul' hf hh) contMDiffAt_const
    fun w _ => contMDiffAt_pow' (hG w x) (m w)

/-- **Divisor functions from one-point divisor functions:** `g = ∏_{z ∈ Z} G_z ^ m z`. -/
theorem divisorFunctionPremise_of_pointDivisor (hP : PointDivisorPremise Jf) :
    DivisorFunctionPremise Jf := by
  classical
  intro Z m
  unfold PointDivisorPremise at hP
  choose G hG hGne hKex hEx using hP
  choose K hK hKG using hKex
  choose e he hze u hu hu0 hGu using hEx
  set g : X → ℂ := fun y => ∏ z ∈ Z, G z y ^ m z
  have hgfun : g = ∏ z ∈ Z, G z ^ m z := by
    ext y; simp [g, Finset.prod_apply]
  refine ⟨g, contMDiffAt_prod_pow Z G m hG, ?_, ?_, ?_⟩
  · intro q hq
    exact Finset.prod_ne_zero_iff.mpr fun z hz =>
      pow_ne_zero _ (hGne z q fun h => hq (h ▸ hz))
  · refine ⟨⋃ z ∈ Z, K z, Z.isCompact_biUnion fun z _ => hK z, fun q hq v => ?_⟩
    have hP : IsCRAt Jf q g := by
      rw [hgfun]
      refine Finset.prod_induction _ (IsCRAt Jf q) (fun f h hf hh => hf.mul hh)
        (isCRAt_one q) fun z hz => ?_
      have hqK : q ∉ K z := fun h => hq (mem_biUnion hz h)
      exact IsCRAt.pow ⟨(hG z q).mdifferentiableAt (by simp), hKG z q hqK⟩ (m z)
    exact hP.2 v
  · intro z hz e' he' hz'
    obtain ⟨r, hr, hr0, hrr⟩ := exists_coord_ratio he' (he z) hz' (hze z)
    refine ⟨fun y => (r y * u z y) ^ m z * ∏ w ∈ Z.erase z, G w y ^ m w, ?_, ?_, ?_⟩
    · have h1 : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ ((r * u z) ^ m z) z :=
        contMDiffAt_pow' (contMDiffAt_mul' hr (hu z)) (m z)
      exact contMDiffAt_mul' h1 (contMDiffAt_prod_pow (Z.erase z) G m hG z)
    · refine mul_ne_zero (pow_ne_zero _ (mul_ne_zero hr0 (hu0 z))) ?_
      exact Finset.prod_ne_zero_iff.mpr fun w hw =>
        pow_ne_zero _ (hGne w z (Finset.ne_of_mem_erase hw).symm)
    · filter_upwards [hGu z, hrr] with y hy1 hy2
      simp only [g]
      rw [← Finset.mul_prod_erase Z (fun w => G w y ^ m w) hz, hy1, hy2]
      simp only [mul_pow]
      ring

/-- **T from one-point divisor functions.** -/
theorem zeroCancellationPremise_of_pointDivisor [IsManifold I₂ ∞ X] [T2Space X]
    [ConnectedSpace X] (hC : HasCRCoords Jf) (hP : PointDivisorPremise Jf) :
    ZeroCancellationPremise Jf :=
  zeroCancellationPremise_of_divisorFunction hC (divisorFunctionPremise_of_pointDivisor hP)

end PLaplaceGenus.GNIntegrate.GNZeroCancel

#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.exists_coord_ratio
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.divisorFunctionPremise_of_pointDivisor
#print axioms PLaplaceGenus.GNIntegrate.GNZeroCancel.zeroCancellationPremise_of_pointDivisor
