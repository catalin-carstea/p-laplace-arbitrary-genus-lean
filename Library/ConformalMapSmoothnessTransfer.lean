import ConformalMapSmoothnessCaller
import HarmonicTraceExtension

/-!
# B5a without premise (S): smooth transfers and a boundary-smooth realization

The paper obtains smoothness of the map of Lemma 10 from two facts: the transferred functions
are smooth up to `∂M` (they are `h + i l` with `h`, `l` solutions of the smooth Dirichlet
problem), and a holomorphic local coordinate from `A_j` (Lemma 4) has invertible derivative
("local inversion"). Here premise (S) is removed:

* **(T^s) `SmoothTransferPremise`.** (T) with transfers smooth up to `∂M`.
  `smoothTransferPremise_of_claim` proves it from (D) and (C) by the proof of
  `holomorphicTransferPremise_of_claim`: the transfer built there is `h + i l` with `h`, `l`
  smooth.
* **(R^s) `SmoothCoordinateRealizationPremise`.** Each smooth density has an enlarged-surface
  realization in which, at every point `y` of `M`, some germ restricts to a function smooth up to
  `∂M` with invertible chart derivative at `y`. This is the smoothness of `M ⊂ X_j` up to the
  boundary together with Lemma 4 (holomorphic local coordinates from `A_j`); it implies (R)
  (`enlargedRealizationPremise_of_smoothCoordinate`).

* `conformalRecoveryPremiseDN_of_smoothTransfer` : **B5a from (R^s) and (T^s).** The map `Φ` of
  Lemma 10 reads every germ `v` of structure `2` as its transfer, `v ∘ Φ = τ(v)`
  (`exists_holomorphic_homeomorph_of_transfer₂`); with a germ coordinate at `Φ x` from (R^s)
  and smoothness of `τ(v)`, local inversion up to the boundary
  (`contMDiffAt_of_localCoordinate`) makes `Φ` smooth at `x`; symmetrically for `Ψ`.
* `conformalRecoveryPremiseDN_of_claim_smooth` : **B5a from (R^s), (D), (C).**
* `conformalRecoveryPremiseDN_of_smoothCoordinate_smoothTrace` : **B5a from (R^s), smooth boundary data,
  (C)**, with a root chart on the boundary.
-/

open Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace PLaplaceGenus

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

universe u

variable {M : Type u} {ι : Type*} [TopologicalSpace M] [T2Space M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]

open EnlargedConformalRealization

/-- **(T^s) Smooth transfer of holomorphic traces.** As `HolomorphicTransferPremise`, with the
transferred function smooth up to the boundary. -/
def SmoothTransferPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C₁ C₂ : SurfaceConductivityDensity c) (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c),
      SameWeakLinearDN hA.mem_atlas hA.orient C₁ C₂ →
      ∀ (R₁ : EnlargedConformalRealization hA
          (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
        (u : R₁.F.germAlgebra R₁.img),
        ∃ φ : M → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ ∧
          IsHolInside hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) φ ∧
          ∀ b ∈ (𝓡∂ 2).boundary M, φ b = (u : R₁.img → ℂ) (R₁.homeo b)

/-- **(R^s) Enlarged-surface realization with boundary-smooth germ coordinates.** Each smooth
density has a realization in which every point `y` of `M` has a germ whose restriction to `M`
is smooth up to the boundary with invertible chart derivative at `y`. -/
def SmoothCoordinateRealizationPremise (c : ι → RelativelyCompactSurfaceChart M) [CompactSpace M]
    [ConnectedSpace M] : Prop :=
  ∀ (hA : OrientedSurfaceCover c), (⋃ i, (c i).innerSource) = univ →
    ((𝓡∂ 2).boundary M).Nonempty →
    ∀ (C : SurfaceConductivityDensity c) (hC : C.IsSmooth c),
      ∃ R : EnlargedConformalRealization hA
          (C.toInteriorConformalDensity hC hA.mem_atlas hA.orient),
        ∀ y : M, ∃ u : R.F.germAlgebra R.img, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (R.germOnM u) ∧
          ∃ A : E₂ ≃L[ℝ] ℂ, HasFDerivWithinAt (R.germOnM u ∘ (extChartAt (𝓡∂ 2) y).symm)
            (A : E₂ →L[ℝ] ℂ) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) y y)

variable {c : ι → RelativelyCompactSurfaceChart M}

omit [Fintype ι] in
/-- **(R^s) ⇒ (R).** -/
theorem enlargedRealizationPremise_of_smoothCoordinate [CompactSpace M] [ConnectedSpace M]
    (hRs : SmoothCoordinateRealizationPremise c) : EnlargedRealizationPremise c := by
  intro hA hcover hbd C hC
  obtain ⟨R, -⟩ := hRs hA hcover hbd C hC
  exact ⟨R⟩

/-- **(T^s) ⇒ (T).** -/
theorem holomorphicTransferPremise_of_smooth [CompactSpace M] [ConnectedSpace M]
    (hTs : SmoothTransferPremise c) : HolomorphicTransferPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u
  obtain ⟨φ, hφ, hhol, hb⟩ := hTs hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u
  exact ⟨φ, hφ.continuous, hhol, hb⟩

/-- **(T^s) from (D) and (C)**, through the energy identity of Lemma 9: the transfer is
`h + i l` with `h`, `l` the smooth harmonic extensions of (D). -/
theorem smoothTransferPremise_of_claim [CompactSpace M] [ConnectedSpace M]
    (hD : HarmonicTraceExtensionPremise c) (hC : HolomorphicTraceClaimPremise c) :
    SmoothTransferPremise c := by
  intro hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u
  obtain ⟨h, l, hh, hl, hhh, hlh, htr⟩ := hD hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁ u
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

omit [Fintype ι] in
/-- **Lemma 10 with smoothness, for given realizations.** Realizations `R₁`, `R₂` of the two
structures with boundary-smooth germ coordinates, and smooth transfers in both directions, give
a smooth boundary-fixing diffeomorphism `Φ` with `Φ^* N₂ = N₁`. The map is that of
`exists_holomorphic_homeomorph_of_transfer₂`; it reads each germ `v` of structure `2` as its
(smooth) transfer, and local inversion up to the boundary at a germ coordinate makes it smooth. -/
theorem exists_conformal_diffeomorph_of_smoothTransfers (hA : OrientedSurfaceCover c)
    (hbd : ((𝓡∂ 2).boundary M).Nonempty) {C₁ C₂ : SurfaceConductivityDensity c}
    (h₁ : C₁.IsSmooth c) (h₂ : C₂.IsSmooth c)
    (R₁ : EnlargedConformalRealization hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient))
    (R₂ : EnlargedConformalRealization hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient))
    (hR₁ : ∀ y : M, ∃ u : R₁.F.germAlgebra R₁.img, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (R₁.germOnM u) ∧
      ∃ A : E₂ ≃L[ℝ] ℂ, HasFDerivWithinAt (R₁.germOnM u ∘ (extChartAt (𝓡∂ 2) y).symm)
        (A : E₂ →L[ℝ] ℂ) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) y y))
    (hR₂ : ∀ y : M, ∃ v : R₂.F.germAlgebra R₂.img, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (R₂.germOnM v) ∧
      ∃ A : E₂ ≃L[ℝ] ℂ, HasFDerivWithinAt (R₂.germOnM v ∘ (extChartAt (𝓡∂ 2) y).symm)
        (A : E₂ →L[ℝ] ℂ) (range (𝓡∂ 2)) (extChartAt (𝓡∂ 2) y y))
    (hTs₁₂ : ∀ u : R₁.F.germAlgebra R₁.img, ∃ φ : M → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ ∧
      IsHolInside hA (C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) φ ∧
      ∀ b ∈ (𝓡∂ 2).boundary M, φ b = R₁.germOnM u b)
    (hTs₂₁ : ∀ v : R₂.F.germAlgebra R₂.img, ∃ φ : M → ℂ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ φ ∧
      IsHolInside hA (C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient) φ ∧
      ∀ b ∈ (𝓡∂ 2).boundary M, φ b = R₂.germOnM v b) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M, (∀ x ∈ (𝓡∂ 2).boundary M, Φ x = x) ∧
      SurfaceConductivityDensity.ConformalPullbackEq c Φ C₁ C₂ := by
  have hT₁₂ : TransferExists R₁ (N₂ := C₂.toInteriorConformalDensity h₂ hA.mem_atlas hA.orient) :=
    fun u => by
      obtain ⟨φ, hφ, hhol, hb⟩ := hTs₁₂ u
      exact ⟨φ, hφ.continuous, hhol, hb⟩
  have hT₂₁ : TransferExists R₂ (N₂ := C₁.toInteriorConformalDensity h₁ hA.mem_atlas hA.orient) :=
    fun v => by
      obtain ⟨φ, hφ, hhol, hb⟩ := hTs₂₁ v
      exact ⟨φ, hφ.continuous, hhol, hb⟩
  -- the chosen transfers are the smooth ones, by uniqueness
  have hs₁₂ : ∀ u, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (transferFun hT₁₂ u) := by
    intro u
    obtain ⟨φ, hφ, hhol, hb⟩ := hTs₁₂ u
    rw [transferFun_eq R₂ hbd hT₁₂ u hφ.continuous hhol hb]
    exact hφ
  have hs₂₁ : ∀ v, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (transferFun hT₂₁ v) := by
    intro v
    obtain ⟨φ, hφ, hhol, hb⟩ := hTs₂₁ v
    rw [transferFun_eq R₁ hbd hT₂₁ v hφ.continuous hhol hb]
    exact hφ
  obtain ⟨Φ, Ψ, hΦc, hΨc, hΨΦ, hΦΨ, hfix, hint, hhol, -, hΦtr, hΨtr⟩ :=
    exists_holomorphic_homeomorph_of_transfer₂ (R₁ := R₁) (R₂ := R₂) hbd hT₁₂ hT₂₁
  have hΦs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Φ := by
    refine contMDiff_of_localCoordinates (F := ℂ) hΦc fun x => ?_
    obtain ⟨v, hv, A, hA'⟩ := hR₂ (Φ x)
    refine ⟨R₂.germOnM v, hv, ⟨A, hA'⟩, ?_⟩
    have e : R₂.germOnM v ∘ Φ = transferFun hT₂₁ v := funext (hΦtr v)
    rw [e]
    exact hs₂₁ v x
  have hΨs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ Ψ := by
    refine contMDiff_of_localCoordinates (F := ℂ) hΨc fun y => ?_
    obtain ⟨u, hu, A, hA'⟩ := hR₁ (Ψ y)
    refine ⟨R₁.germOnM u, hu, ⟨A, hA'⟩, ?_⟩
    have e : R₁.germOnM u ∘ Ψ = transferFun hT₁₂ u := funext (hΨtr u)
    rw [e]
    exact hs₁₂ u y
  let Φ' : M ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M := ⟨⟨Φ, Ψ, hΨΦ, hΦΨ⟩, hΦs, hΨs⟩
  exact ⟨Φ', hfix, conformalPullbackEq_of_holomorphicGermPullback hA h₁ h₂ Φ' hint hhol⟩

variable (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)

/-- **B5a from (R^s) and (T^s).** No smoothness premise on conformal maps is used. -/
theorem conformalRecoveryPremiseDN_of_smoothTransfer [CompactSpace M] [ConnectedSpace M]
    (hRs : SmoothCoordinateRealizationPremise c) (hTs : SmoothTransferPremise c) :
    ConformalRecoveryPremiseDN hc horient := by
  intro hcover hbd C₁ C₂ h₁ h₂ hDN
  let hA : OrientedSurfaceCover c := OrientedSurfaceCover.of_innerSource hc horient hcover
  obtain ⟨R₁, hR₁⟩ := hRs hA hcover hbd C₁ h₁
  obtain ⟨R₂, hR₂⟩ := hRs hA hcover hbd C₂ h₂
  exact exists_conformal_diffeomorph_of_smoothTransfers hA hbd h₁ h₂ R₁ R₂ hR₁ hR₂
    (hTs hA hcover hbd C₁ C₂ h₁ h₂ hDN R₁)
    (hTs hA hcover hbd C₂ C₁ h₂ h₁ (sameWeakLinearDN_symm hDN) R₂)

/-- **B5a from (R^s), (D), (C).** -/
theorem conformalRecoveryPremiseDN_of_claim_smooth [CompactSpace M] [ConnectedSpace M]
    (hRs : SmoothCoordinateRealizationPremise c) (hD : HarmonicTraceExtensionPremise c)
    (hC : HolomorphicTraceClaimPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_smoothTransfer hc horient hRs (smoothTransferPremise_of_claim hD hC)

/-- **B5a from (R^s), smooth boundary data and (C)**, for a chart family with a chart centered on
the boundary. -/
theorem conformalRecoveryPremiseDN_of_smoothCoordinate_smoothTrace [CompactSpace M] [ConnectedSpace M]
    (root : ι) (hroot : (c root).center.val 0 = 0)
    (hRs : SmoothCoordinateRealizationPremise c) (hD : SmoothBoundaryTracePremise c)
    (hC : HolomorphicTraceClaimPremise c) : ConformalRecoveryPremiseDN hc horient :=
  conformalRecoveryPremiseDN_of_claim_smooth hc horient hRs
    (harmonicTraceExtensionPremise_of_smoothTrace root hroot hD) hC

end PLaplaceGenus

#print axioms PLaplaceGenus.enlargedRealizationPremise_of_smoothCoordinate
#print axioms PLaplaceGenus.holomorphicTransferPremise_of_smooth
#print axioms PLaplaceGenus.smoothTransferPremise_of_claim
#print axioms PLaplaceGenus.exists_conformal_diffeomorph_of_smoothTransfers
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_smoothTransfer
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_claim_smooth
#print axioms PLaplaceGenus.conformalRecoveryPremiseDN_of_smoothCoordinate_smoothTrace
