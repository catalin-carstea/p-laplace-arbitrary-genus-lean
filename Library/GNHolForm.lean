import GNHolFormReadout
import PunctureMeromorphicFunction

/-!
# Gunning–Narasimhan E3, input I2 on the punctured double

`HolOneFormZerosCompact (doubleJ b J)` (input **I2** of `GNNonvanishing`): the punctured
double `S = X̂ ∖ {p}` carries a holomorphic `1`-form, not identically zero, which is nonzero
outside a compact subset of `S`.

The double `X̂ = Space d` with the complex structure of the Cauchy–Riemann charts of `J`
(`ComplexAtlas.CRSurface`) is a compact connected Riemann surface. By the Riemann–Roch
step `PLaplaceGenus.exists_meromorphic_unique_pole_of_finiteCohomology` (finite-dimensional
`H¹(X̂, 𝒪)` is Tau Ceti's
`TauCeti.RiemannSurface.finiteDimensional_divisorCechCohomology_one`) it has a meromorphic
function `f` whose only pole is the puncture `p`. Its finite part `F` is holomorphic on `S`,
so `η = dF` is a holomorphic `1`-form on `S` (`GNHolFormReadout`). In a Cauchy–Riemann chart
at `p`, `F` has negative order, so its complex derivative is nonzero on a punctured
neighbourhood `O ∖ {p}` of `p` (`GNHolFormLocal`). Hence `η` is nonzero off the compact set
`S ∖ O = X̂ ∖ O`, and in particular not identically zero.

* `GNChain.holOneFormZerosCompact_doubleJ`: **I2** on the punctured double (for a compact
  connected surface `M : Type` with nonempty boundary).
* `GNChain.p3_of_I1`: **P3 from I1 alone** (inputs I2 and T are proved).

The universe of `M` is `0` because the Tau Ceti Riemann surface interface is stated for
`X : Type`.
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNHolForm

namespace GNChain

open ComplexAtlas SurfaceDouble SurfaceExtension GNIntegrate.GNChain GNNonvanishing
open TauCeti.RiemannSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **Input I2 on the punctured double.** For a compact connected surface `M` with nonempty
boundary and a smooth almost complex structure `J` on its double, the punctured double carries
a holomorphic `1`-form for `J` which is not identically zero and nonzero outside a compact
set: `η = dF` for the finite part `F` of a meromorphic function on the double whose only pole
is the puncture. -/
theorem holOneFormZerosCompact_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    HolOneFormZerosCompact (doubleJ b J) := by
  classical
  set A : AlmostComplexStructure (Space d) := ⟨J, hJ⟩
  have : CompactSpace (CRSurface A) := inferInstanceAs (CompactSpace (Space d))
  have : T2Space (CRSurface A) := inferInstanceAs (T2Space (Space d))
  have : ConnectedSpace (CRSurface A) := inferInstanceAs (ConnectedSpace (Space d))
  set p₀ : Space d := backPoint d b
  obtain ⟨f, hf⟩ := exists_meromorphic_unique_pole_of_finiteCohomology (toCRSurface A p₀)
  set F : CRSurface A → ℂ := f.finitePart
  set W : Set (Space d) := {p₀}ᶜ
  have hW : IsOpen W := isOpen_compl_singleton
  have hFW : ∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (toCRSurface A y) := fun y hy =>
    f.mdifferentiableAt_finitePart (fun h => hy ((hf _).1 h))
  have hSW : ∀ q : Punctured d b, q.val ∈ W := fun q => q.2
  set G : Space d → ℂ := F ∘ toCRSurface A
  set Fs : Punctured d b → ℂ := fun y => G y.val
  have hGsm : ∀ y ∈ W, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ G y := fun y hy =>
    (readout_at A hW hFW hy (mem_crChartAt_source A y)).1
  have hFs : ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ Fs := fun q =>
    contMDiffAt_comp_val (Punctured d b) (hGsm q.val (hSW q))
  have hdFs : ∀ (q : Punctured d b) (v : EM), cDeriv (I := I₂) Fs q v = crDeriv G q.val v :=
    fun q v => cDeriv_comp_val (Punctured d b) ((hGsm q.val (hSW q)).mdifferentiableAt
      (by simp)) v
  -- the form `η = dF`
  set η : RoughForm I₂ (Punctured d b) ℂ 1 := mextDeriv (RoughForm.ofFunction I₂ Fs)
  have hev : ∀ q v, ev1 η q v = crDeriv G q.val v := fun q v =>
    (mextDeriv_ofFunction_apply (I := I₂) Fs q v).trans (hdFs q v)
  have hη : IsHolomorphicOneForm (doubleJ b J) η := by
    refine ⟨isSmoothForm_mextDeriv (isSmoothForm_ofFunction_iff.mpr hFs) (by simp),
      mextDeriv_mextDeriv_ofFunction (hFs.of_le (by simp)), fun q v => ?_⟩
    rw [hev, hev]
    exact cr_readout_at A hW hFW (hSW q) v
  -- the pole: the derivative of `F` near the puncture
  set c := chartAt ℂ (toCRSurface A p₀)
  have hp : toCRSurface A p₀ ∈ c.source := mem_chart_source ℂ _
  set g : ℂ → ℂ := F ∘ c.symm
  have hmer : _root_.MeromorphicAt g (c (toCRSurface A p₀)) :=
    f.meromorphicAt_finitePart (toCRSurface A p₀)
  have hord : _root_.meromorphicOrderAt g (c (toCRSurface A p₀)) < 0 := by
    have h := (MeromorphicFunction.order_neg_iff (f := f) (x := toCRSurface A p₀)).2
      ((hf _).2 rfl)
    rw [MeromorphicFunction.order_apply] at h
    exact h
  have hloc := eventually_hasDerivAt_ne_zero_of_order_neg hmer hord
  have hpull : ∀ᶠ y in 𝓝[≠] (toCRSurface A p₀), ∃ a : ℂ, a ≠ 0 ∧ HasDerivAt g a (c y) :=
    (c.tendsto_nhdsNE hp).eventually hloc
  have hsrc : ∀ᶠ y in 𝓝[≠] (toCRSurface A p₀), y ∈ c.source :=
    nhdsWithin_le_nhds (c.open_source.mem_nhds hp)
  obtain ⟨O, hOo, hpO, hO⟩ := mem_nhdsWithin.mp (hpull.and hsrc)
  have hnv : ∀ q : Punctured d b, toCRSurface A q.val ∈ O → ∀ v : EM, v ≠ 0 →
      ev1 η q v ≠ 0 := by
    intro q hqO v hv
    obtain ⟨⟨a, ha, hder⟩, hqs⟩ := hO ⟨hqO, hSW q⟩
    have hqs' : q.val ∈ (crChartAt A p₀).source := hqs
    have hfd : fderiv ℂ (F ∘ (chartAt ℂ (toCRSurface A p₀)).symm) (crChartAt A p₀ q.val) =
        ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) a := hder.hasFDerivAt.fderiv
    rw [hev, (readout_at A hW hFW (hSW q) hqs').2 v, hfd]
    simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    refine mul_ne_zero (fun h0 => hv ?_) ha
    exact ((isCRChart_crChartAt A p₀).injective_crDeriv hqs') (h0.trans (map_zero _).symm)
  -- some point of `O` other than the puncture
  have : (𝓝[≠] (toCRSurface A p₀)).NeBot := c.nhdsNE_neBot hp
  have hev1 : ∀ᶠ y in 𝓝[≠] (toCRSurface A p₀), y ∈ O :=
    nhdsWithin_le_nhds (hOo.mem_nhds hpO)
  have hev2 : ∀ᶠ y in 𝓝[≠] (toCRSurface A p₀), y ∈ ({toCRSurface A p₀}ᶜ : Set _) :=
    self_mem_nhdsWithin
  obtain ⟨y, hyO, hyp⟩ := (hev1.and hev2).exists
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EM)
  -- the compact set `S ∖ O`
  set OY : Set (Space d) := toCRSurface A ⁻¹' O
  have hOY : IsOpen OY := hOo.preimage (toCRSurface A).continuous
  set KY : Set (Space d) := OYᶜ
  have hKYc : IsCompact KY := hOY.isClosed_compl.isCompact
  have hKYp : p₀ ∉ KY := fun h => h hpO
  set KU : Set (Punctured d b) := Subtype.val ⁻¹' KY
  have hKUc : IsCompact KU := by
    rw [Subtype.isCompact_iff]
    convert hKYc using 1
    ext z
    simp only [mem_image, mem_preimage, KU]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · intro hz
      have hzp : z ≠ p₀ := fun h => hKYp (h ▸ hz)
      exact ⟨⟨z, hzp⟩, hz, rfl⟩
  exact ⟨η, hη, ⟨⟨y, hyp⟩, v₀, hnv ⟨y, hyp⟩ hyO v₀ hv₀⟩, KU, hKUc,
    fun q hq v hv => hnv q (not_not.mp hq) v hv⟩

/-- **P3 from I1 alone** on the punctured double: inputs I2
(`holOneFormZerosCompact_doubleJ`) and T (`GNZeroCancel.GNChain.zeroCancellationPremise_doubleJ`)
are proved. -/
theorem p3_of_I1 (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h1 : DbarFrameSolvable (doubleJ b J)) :
    P3 d b J :=
  GNZeroCancel.GNChain.p3_of_I1_I2 d b J hJ h1 (holOneFormZerosCompact_doubleJ d b J hJ)

end GNChain

end PLaplaceGenus.GNIntegrate.GNHolForm

#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.GNChain.holOneFormZerosCompact_doubleJ
#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.GNChain.p3_of_I1
