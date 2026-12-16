import ConformalMapSmoothnessTransfer
import HolomorphicInterpolationSeparation
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Boundary-smooth germ coordinates from a smoothly immersed realization

`SmoothCoordinateRealizationPremise` (R^s) asks for a realization `M ⊂ Y` in which germs give
boundary-smooth local coordinates on `M`. Here (R^s) is derived from

* **(R^i) `SmoothImmersionRealizationPremise`**: each smooth density has a realization whose
  embedding `emb : M → Y` is a smooth immersion up to `∂M` (`IsSmoothImmersion`: at every
  `y : M` some chart of the family reads `emb` as a smooth map with invertible derivative within
  the half-space at `y`),

and Lemma 4 (b) (`HolChartFamily.exists_holomorphic_localCoordinate`, formalized).

* `contMDiff_germOnM_of_isSmoothImmersion` : for a smoothly immersed realization, every germ
  restricts to a function smooth up to `∂M`.
* `exists_germ_coordinate_of_isSmoothImmersion` : at every `y : M` some germ restricts to a
  function with invertible chart derivative at `y`.
* `smoothCoordinateRealizationPremise_of_immersion` : (R^i) ⇒ (R^s).
* `conformalRecoveryPremiseDN_of_immersion` : **B5a from (R^i) and (T^s)**, and
  `conformalRecoveryPremiseDN_of_immersion_claim` : **B5a from (R^i), (D), (C).**
* `exists_smoothTransfer_of_immersion` : for an immersed realization, (C) and the formalized
  smooth Dirichlet problem give smooth transfers (no smooth-boundary-data premise).
* `conformalRecoveryPremiseDN_of_immersion_root` : **B5a from (R^i) and (C)** with a root chart
  on the boundary.
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

namespace HolChartFamily

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {κ : Type*} {F : HolChartFamily Y κ}

/-- A function holomorphic on an open set reads smoothly (over `ℝ`) in every chart. -/
theorem contDiffAt_comp_symm_of_holAt {f : Y → ℂ} {V : Set Y} (hV : IsOpen V)
    (hf : ∀ z ∈ V, F.HolAt f z) {p : Y} (hpV : p ∈ V) {j : κ} (hpj : p ∈ (F.chart j).source) :
    ContDiffAt ℝ ∞ (f ∘ (F.chart j).symm) (F.chart j p) := by
  set e := F.chart j
  set W := e.target ∩ e.symm ⁻¹' V
  have hWo : IsOpen W := e.isOpen_inter_preimage_symm hV
  have hpW : e p ∈ W := ⟨e.map_source hpj, by simp only [mem_preimage, e.left_inv hpj]; exact hpV⟩
  have hd : DifferentiableOn ℂ (f ∘ e.symm) W := by
    intro w hw
    have hs : e.symm w ∈ e.source := e.map_target hw.1
    have h := hf (e.symm w) hw.2 j hs
    rw [e.right_inv hw.1] at h
    exact h.differentiableWithinAt
  exact ((hd.contDiffOn hWo).contDiffAt (hWo.mem_nhds hpW)).restrict_scalars ℝ

end HolChartFamily

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
  {c : ι → RelativelyCompactSurfaceChart M} {hA : OrientedSurfaceCover c}
  {N : InteriorConformalDensity c}

namespace EnlargedConformalRealization

/-- **Smooth immersion up to the boundary.** At every `y : M` some chart of the family reads the
embedding as a map smooth at `y` with invertible derivative within the half-space. -/
def IsSmoothImmersion (R : EnlargedConformalRealization hA N) : Prop :=
  ∀ y : M, ∃ j, R.emb y ∈ (R.F.chart j).source ∧
    ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (R.F.chart j ∘ R.emb) y ∧
    ∃ A : E₂ ≃L[ℝ] ℂ, HasFDerivWithinAt ((R.F.chart j ∘ R.emb) ∘ (extChartAt (𝓡∂ 2) y).symm)
      (A : E₂ →L[ℝ] ℂ) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) y y)

variable (R : EnlargedConformalRealization hA N)

/-- Near `y`, `f ∘ emb` is `(f ∘ chart⁻¹) ∘ (chart ∘ emb)`. -/
theorem comp_emb_eventuallyEq {j} {y : M} (hj : R.emb y ∈ (R.F.chart j).source) (f : R.Y → ℂ) :
    (f ∘ R.emb) =ᶠ[𝓝 y] (f ∘ (R.F.chart j).symm) ∘ (R.F.chart j ∘ R.emb) := by
  have hc : ContinuousAt R.emb y := R.isEmbedding.continuous.continuousAt
  filter_upwards [hc.preimage_mem_nhds ((R.F.chart j).open_source.mem_nhds hj)] with z hz
  simp only [Function.comp_apply, (R.F.chart j).left_inv hz]

/-- A function holomorphic near `range emb` restricts smoothly to `M` when `emb` is a smooth
immersion. -/
theorem contMDiff_comp_emb_of_holAt (hE : R.IsSmoothImmersion) {f : R.Y → ℂ} {V : Set R.Y}
    (hV : IsOpen V) (hMV : R.img ⊆ V) (hf : ∀ z ∈ V, R.F.HolAt f z) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (f ∘ R.emb) := by
  intro y
  obtain ⟨j, hj, hsm, -⟩ := hE y
  have hg := HolChartFamily.contDiffAt_comp_symm_of_holAt hV hf (hMV (mem_range_self y)) hj
  have hg' : ContDiffAt ℝ ∞ (f ∘ (R.F.chart j).symm) ((R.F.chart j ∘ R.emb) y) := hg
  exact (hg'.comp_contMDiffAt hsm).congr_of_eventuallyEq (R.comp_emb_eventuallyEq hj f)

/-- **Germs restrict smoothly.** -/
theorem contMDiff_germOnM_of_isSmoothImmersion (hE : R.IsSmoothImmersion)
    (u : R.F.germAlgebra R.img) : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (R.germOnM u) := by
  obtain ⟨f, V, hV, hMV, hf, hu⟩ := u.2
  have he : R.germOnM u = f ∘ R.emb := funext fun x => hu (R.homeo x)
  rw [he]
  exact R.contMDiff_comp_emb_of_holAt hE hV hMV hf

/-- Multiplication by a nonzero complex number as a real linear equivalence. -/
def mulEquivReal (d : ℂ) (hd : d ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.lsmul ℝ ℂ d))
    ((ContinuousLinearMap.lsmul ℝ ℂ d⁻¹))
    (fun z => by simp [smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hd])
    (fun z => by simp [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd])

@[simp] theorem mulEquivReal_apply (d : ℂ) (hd : d ≠ 0) (z : ℂ) : mulEquivReal d hd z = d * z := rfl

/-- **Germ coordinates.** At every `y : M` some germ restricts to a function with invertible
chart derivative at `y`. -/
theorem exists_germ_coordinate_of_isSmoothImmersion (hE : R.IsSmoothImmersion) (y : M) :
    ∃ u : R.F.germAlgebra R.img, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (R.germOnM u) ∧
      ∃ A : E₂ ≃L[ℝ] ℂ, HasFDerivWithinAt (R.germOnM u ∘ (extChartAt (𝓡∂ 2) y).symm)
        (A : E₂ →L[ℝ] ℂ) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) y y) := by
  have S := R.setting
  obtain ⟨G, V, hV, hXV, -, hG, -, hG'⟩ := HolChartFamily.exists_holomorphic_localCoordinate
    S.hK S.hKc S.hF S.hΩ S.hΩK S.hΩc S.hMΩ S.hM (mem_range_self y)
  let u : R.F.germAlgebra R.img := ⟨fun x => G x, G, V, hV, hXV, hG, fun _ => rfl⟩
  have he : R.germOnM u = G ∘ R.emb := rfl
  refine ⟨u, R.contMDiff_germOnM_of_isSmoothImmersion hE u, ?_⟩
  obtain ⟨j, hj, -, A, hA⟩ := hE y
  set e := R.F.chart j
  set g : ℂ → ℂ := G ∘ e.symm
  have hd : DifferentiableAt ℂ g (e (R.emb y)) := hG (R.emb y) (hXV (mem_range_self y)) j hj
  have hd0 : deriv g (e (R.emb y)) ≠ 0 := hG' j hj
  set d := deriv g (e (R.emb y))
  have hgd : HasFDerivAt g ((mulEquivReal d hd0 : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (e (R.emb y)) := by
    have h := hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    convert h using 1
    ext z
    simp [d, mul_comm]
  refine ⟨A.trans (mulEquivReal d hd0), ?_⟩
  have hpt : ((e ∘ R.emb) ∘ (extChartAt (𝓡∂ 2) y).symm) (extChartAt (𝓡∂ 2) y y) =
      e (R.emb y) := by
    simp only [Function.comp_apply, extChartAt_to_inv]
  have hgd' : HasFDerivAt g ((mulEquivReal d hd0 : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (((e ∘ R.emb) ∘ (extChartAt (𝓡∂ 2) y).symm) (extChartAt (𝓡∂ 2) y y)) := by
    rw [hpt]; exact hgd
  have hcomp := hgd'.comp_hasFDerivWithinAt (extChartAt (𝓡∂ 2) y y) hA
  -- identify the composite with the germ near the point
  have hev : (R.germOnM u ∘ (extChartAt (𝓡∂ 2) y).symm) =ᶠ[𝓝[range (𝓡∂ 2)] extChartAt (𝓡∂ 2) y y]
      (g ∘ ((e ∘ R.emb) ∘ (extChartAt (𝓡∂ 2) y).symm)) := by
    have hcont : ContinuousAt (R.emb ∘ (extChartAt (𝓡∂ 2) y).symm) (extChartAt (𝓡∂ 2) y y) := by
      refine ContinuousAt.comp (f := (extChartAt (𝓡∂ 2) y).symm) ?_ (continuousAt_extChartAt_symm y)
      rw [extChartAt_to_inv]
      exact R.isEmbedding.continuous.continuousAt
    have hmem : (R.emb ∘ (extChartAt (𝓡∂ 2) y).symm) (extChartAt (𝓡∂ 2) y y) ∈ e.source := by
      show R.emb ((extChartAt (𝓡∂ 2) y).symm (extChartAt (𝓡∂ 2) y y)) ∈ e.source
      rw [extChartAt_to_inv]; exact hj
    filter_upwards [nhdsWithin_le_nhds (hcont.preimage_mem_nhds (e.open_source.mem_nhds hmem))]
      with q hq
    have hq' : R.emb ((extChartAt (𝓡∂ 2) y).symm q) ∈ e.source := hq
    simp only [he, Function.comp_apply, g]
    rw [e.left_inv hq']
  have hval : (R.germOnM u ∘ (extChartAt (𝓡∂ 2) y).symm) (extChartAt (𝓡∂ 2) y y) =
      (g ∘ ((e ∘ R.emb) ∘ (extChartAt (𝓡∂ 2) y).symm)) (extChartAt (𝓡∂ 2) y y) := by
    simp only [he, Function.comp_apply, g, extChartAt_to_inv, e.left_inv hj]
  exact hcomp.congr_of_eventuallyEq hev hval

end EnlargedConformalRealization

open EnlargedConformalRealization

variable [Fintype ι]

/-- **(R^i) Smoothly immersed enlarged-surface realization.** Each smooth density has a
realization whose embedding is a smooth immersion up to the boundary. -/
def SmoothImmersionRealizationPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c),
      ∃ R : EnlargedConformalRealization hA
          (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient), R.IsSmoothImmersion

omit [Fintype ι] in
/-- **(R^i) ⇒ (R^s)**, by Lemma 4 (b). -/
theorem smoothCoordinateRealizationPremise_of_immersion [CompactSpace M] [ConnectedSpace M]
    (hRi : SmoothImmersionRealizationPremise c) : SmoothCoordinateRealizationPremise c := by
  intro hA hcover hbd C hC
  obtain ⟨R, hE⟩ := hRi hA hcover hbd C hC
  exact ⟨R, R.exists_germ_coordinate_of_isSmoothImmersion hE⟩

/-- **Smooth transfers for a smoothly immersed realization, from (C).** For a realization whose
embedding is a smooth immersion, the boundary datum of every germ is smooth, the smooth
Dirichlet problem (`exists_normalizedDensity_harmonic_extension`, formalized; root chart on the
boundary) gives its harmonic extensions `h`, `l`, and the claim (C) of Lemma 9 makes `h + i l`
holomorphic inside. -/
theorem exists_smoothTransfer_of_immersion [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0) (hC : HolomorphicTraceClaimPremise c)
    (hA : OrientedSurfaceCover c) (hcover : (⋃ i, (c i).innerSource) = univ)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty)
    (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (hDN : SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂)
    (R₁ : EnlargedConformalRealization hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
    (hE : R₁.IsSmoothImmersion) (u : R₁.F.germAlgebra R₁.img) :
    ∃ φ : M → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ ∧
      IsHolInside hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) φ ∧
      ∀ b ∈ (𝓡∂ 2).boundary M, φ b = R₁.germOnM u b := by
  have hφ := R₁.contMDiff_germOnM_of_isSmoothImmersion hE u
  have hre : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (R₁.germOnM u x).re) :=
    Complex.reCLM.contDiff.comp_contMDiff hφ
  have him : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => (R₁.germOnM u x).im) :=
    Complex.imCLM.contDiff.comp_contMDiff hφ
  obtain ⟨h, hh, hhh, hhb⟩ := exists_normalizedDensity_harmonic_extension hA.mem_atlas
    hA.orient hcover root hroot C₂ h₂ hre
  obtain ⟨l, hl, hlh, hlb⟩ := exists_normalizedDensity_harmonic_extension hA.mem_atlas
    hA.orient hcover root hroot C₂ h₂ him
  have htr : ∀ b ∈ (𝓡∂ 2).boundary M, (h b : ℂ) + (l b : ℂ) * Complex.I =
      (u : R₁.img → ℂ) (R₁.homeo b) := by
    intro b hb
    rw [hhb b hb, hlb b hb]
    exact Complex.re_add_im (R₁.germOnM u b)
  obtain ⟨hdh, hdl⟩ := hC hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u h l hh hl hhh hlh htr
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡∂ 2) isClosed_univ
    (fun i => (c i).source) (fun i => (c i).isOpen_source) (by
      intro x _
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ i, (c i).innerSource)
      exact mem_iUnion.2 ⟨i, (c i).innerSource_subset_source hi⟩)
  refine ⟨fun x => (h x : ℂ) + (l x : ℂ) * Complex.I, ?_, ?_, htr⟩
  · have h1 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => (h x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp_contMDiff hh
    have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (fun x => l x • Complex.I) :=
      hl.smul contMDiff_const
    have h3 : (fun x => (h x : ℂ) + (l x : ℂ) * Complex.I) =
        fun x => (h x : ℂ) + l x • Complex.I := by
      funext x; rw [Complex.real_smul]
    rw [h3]
    exact h1.add h2
  · intro x hx
    exact holomorphicTrace_mdifferentiable_of_strip hA.mem_atlas hA.orient C₂ h₂ hA ρ hρ hh hl
      hhh hlh (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      hdh hdl (ConformalInterior.mk x hx)

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **B5a from (R^i) and (T^s).** -/
theorem conformalRecoveryPremiseDN_of_immersion [CompactSpace M] [ConnectedSpace M]
    (hRi : SmoothImmersionRealizationPremise c) (hTs : SmoothTransferPremise c) :
    ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_smoothTransfer hc horient
    (smoothCoordinateRealizationPremise_of_immersion hRi) hTs

/-- **B5a from (R^i), (D), (C).** -/
theorem conformalRecoveryPremiseDN_of_immersion_claim [CompactSpace M] [ConnectedSpace M]
    (hRi : SmoothImmersionRealizationPremise c) (hD : HarmonicTraceExtensionPremise c)
    (hC : HolomorphicTraceClaimPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_claim_smooth hc horient
    (smoothCoordinateRealizationPremise_of_immersion hRi) hD hC

/-- **B5a from (R^i) and (C)**, for a chart family with a chart centered on the boundary.
Neither (S) nor (D) nor smooth boundary data are assumed: smoothness of the boundary data
comes from the immersion, (D) from the formalized smooth Dirichlet problem, and smoothness of
the conformal map from local inversion up to the boundary. -/
theorem conformalRecoveryPremiseDN_of_immersion_root [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (hRi : SmoothImmersionRealizationPremise c) (hC : HolomorphicTraceClaimPremise c) :
    ConformalRecoveryPremiseDN hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN
  let hA : OrientedSurfaceCover c := OrientedSurfaceCover.of_innerSource hc horient hcover
  obtain ⟨R₁, hE₁⟩ := hRi hA hcover hbd C₁ h₁
  obtain ⟨R₂, hE₂⟩ := hRi hA hcover hbd C₂ h₂
  exact exists_conformal_diffeomorph_of_smoothTransfers hA hbd h₁ h₂ R₁ R₂
    (R₁.exists_germ_coordinate_of_isSmoothImmersion hE₁)
    (R₂.exists_germ_coordinate_of_isSmoothImmersion hE₂)
    (exists_smoothTransfer_of_immersion root hroot hC hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ hE₁)
    (exists_smoothTransfer_of_immersion root hroot hC hA hcover hbd C₂ C₁ h₂ h₁
      (sameWeakLinearDN_symm hDN) R₂ hE₂)

end PLaplaceGenus

#print axioms PLaplaceGenus.HolChartFamily.contDiffAt_comp_symm_of_holAt
#print axioms PLaplaceGenus.EnlargedConformalRealization.contMDiff_germOnM_of_isSmoothImmersion
#print axioms PLaplaceGenus.EnlargedConformalRealization.exists_germ_coordinate_of_isSmoothImmersion
#print axioms PLaplaceGenus.smoothCoordinateRealizationPremise_of_immersion
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_immersion
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_immersion_claim
#print axioms PLaplaceGenus.exists_smoothTransfer_of_immersion
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_immersion_root
