import WolffDevelopingGlobalWeak

noncomputable section

open Filter Set Function TopologicalSpace MeasureTheory
open scoped ContDiff Manifold Distributions Topology BigOperators

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "Dκ" => mfderiv I 𝓘(ℝ, E)
local notation "Dₘ" => mfderiv I 𝓘(ℝ, ℝ)

variable {M ι α : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M] [SigmaCompactSpace M] [Fintype ι]

omit [T2Space M] [MeasurableSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M] [SigmaCompactSpace M] in
/-- The sheet on the open subtype and the ambient source restricted to the
open subdomain have the same planar testing domain. -/
theorem developingBranchDomain_restrOpen (e : OpenPartialHomeomorph M E) {D : Opens M}
    (hD : Nonempty D) :
    developingBranchDomain (e.subtypeRestr hD) =
      ⟨(e.restrOpen D D.isOpen).target, (e.restrOpen D D.isOpen).open_target⟩ := by
  apply Opens.ext
  change (e.subtypeRestr hD).target = e.target ∩ e.symm ⁻¹' (D : Set M)
  exact developingBranch_subtypeRestr_target e hD

/-- Compatibility wrapper retaining the atlas read while identifying the two
equivalent descriptions of its planar testing domains. -/
theorem developingAtlas_intrinsic_weak_of_chart_tests_eq_domains
    {D : Opens M} {ν : Measure D} (e : ι → OpenPartialHomeomorph M E)
    (hSrc : ∀ i, (e i).source ⊆ (D : Set M))
    {Ω : ι → Opens E} (hΩ : Ω = fun i => ⟨(e i).target, (e i).open_target⟩)
    (A : DevelopingScalarAtlas ν Ω)
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ (e i).target → (A.read i x : M) = (e i).symm x)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (hsmooth : ∀ i (g : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ g →
      ContDiffOn ℝ ∞ (g ∘ (e i).symm) (e i).target)
    (V : ∀ y : D, TangentSpace I (y : M)) (F : ι → E → E)
    (hFlux : ∀ i, F i =ᵐ[(volume : Measure E).restrict (Ω i)]
      fun x => Dκ κ (A.read i x : M) (V (A.read i x)))
    (hInt : ∀ φ : SurfaceCompactSmoothTests (D : Set M),
      Integrable (fun y : D => (show ℝ from Dₘ φ.val (y : M) (V y))) ν)
    (hTest : ∀ i (f : 𝓓(Ω i, ℝ)),
      (∫ x in (Ω i : Set E), fderiv ℝ (f : E → ℝ) x (F i x)) = 0)
    (φ : SurfaceCompactSmoothTests (D : Set M)) :
    (∫ y : D, (show ℝ from Dₘ φ.val (y : M) (V y)) ∂ν) = 0 := by
  subst Ω
  exact developingAtlas_intrinsic_weak_of_chart_tests e hSrc A hPatch hRead κ hκ he hsmooth
    V F (fun i => hFlux i) hInt hTest φ

/-- Integrate on the actual open-subdomain atlas. Its inverse pullbacks
are smooth by immersion, including for different sheets with coincident
developing image subsets. -/
theorem developingAtlas_intrinsic_weak_of_subdomain_chart_tests
    (c : α → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hCov : (univ : Set M) ⊆ ⋃ j, (c j).source)
    {D : Opens M} (hD : Nonempty D) (hInterior : (D : Set M) ⊆ (𝓡∂ 2).interior M)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) ∞ κ)
    (hImm : ∀ x, Injective (Dκ κ x))
    (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    {ν : Measure D}
    (A : DevelopingScalarAtlas ν (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    (V : ∀ y : D, TangentSpace I (y : M)) (F : ι → E → E)
    (hFlux : ∀ i, F i =ᵐ[(volume : Measure E).restrict ((e i).subtypeRestr hD).target]
      fun x => Dκ κ (A.read i x : M) (V (A.read i x)))
    (hInt : ∀ φ : SurfaceCompactSmoothTests (D : Set M),
      Integrable (fun y : D => (show ℝ from Dₘ φ.val (y : M) (V y))) ν)
    (hTest : ∀ i (f : 𝓓(developingBranchDomain ((e i).subtypeRestr hD), ℝ)),
      (∫ x in ((e i).subtypeRestr hD).target, fderiv ℝ (f : E → ℝ) x (F i x)) = 0)
    (φ : SurfaceCompactSmoothTests (D : Set M)) :
    (∫ y : D, (show ℝ from Dₘ φ.val (y : M) (V y)) ∂ν) = 0 := by
  let e' (i : ι) := (e i).restrOpen D D.isOpen
  have hΩ : (fun i => developingBranchDomain ((e i).subtypeRestr hD)) =
      fun i => ⟨(e' i).target, (e' i).open_target⟩ :=
    funext fun i => developingBranchDomain_restrOpen (e i) hD
  have hSrc (i : ι) : (e' i).source ⊆ (D : Set M) := inter_subset_right
  have he' (i : ι) : EqOn (e' i) κ (e' i).source := fun _ hx => he i hx.1
  refine developingAtlas_intrinsic_weak_of_chart_tests_eq_domains e' hSrc hΩ A ?_ ?_ κ hκ he'
    ?_ V F (fun i => hFlux i) hInt hTest φ
  · intro i
    ext y
    show y ∈ A.patch i ↔ (y : M) ∈ (e i).source ∩ (D : Set M)
    rw [hPatch]
    exact ⟨fun hy => ⟨hy, y.property⟩, And.left⟩
  · intro i x hx
    have ht : ((e i).subtypeRestr hD).target = (e' i).target :=
      congrArg (fun t : Opens E => (t : Set E)) (congrFun hΩ i)
    exact hRead i x (ht.symm ▸ hx)
  · intro i g hg
    exact contDiffOn_developingBranch_read c hc hCov κ hκ hImm (e' i) (he' i)
      ((hSrc i).trans hInterior) g hg

#print axioms developingAtlas_intrinsic_weak_of_subdomain_chart_tests
end PLaplaceGenus.Wolff
