import WolffDevelopingBranchDerivative
import WolffSurfaceDevelopingFlatTranspose

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped Manifold ContDiff Topology Distributions BigOperators

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "∂" => adaptedChartPartial

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- A compact smooth test on a true inverse sheet lifts to exactly that
sheet, with its support contained in the physical testing region. -/
theorem exists_surfaceCompactSmoothTests_inverseSheet_lift
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ)
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source)
    {O : Opens E} {D : Set M} (hO : (O : Set E) ⊆ e.target)
    (hD : e.symm '' (O : Set E) ⊆ D) (φ : 𝓓(O, ℝ)) :
    ∃ f : SurfaceCompactSmoothTests D,
      tsupport f.val ⊆ e.symm '' tsupport (φ : E → ℝ) ∧
      EqOn (f.val ∘ e.symm) (φ : E → ℝ) e.target := by
  classical
  let f := e.source.indicator ((φ : E → ℝ) ∘ κ)
  let K := e.symm '' tsupport (φ : E → ℝ)
  have hK : IsCompact K := φ.hasCompactSupport.image_of_continuousOn
    (e.symm.continuousOn.mono (φ.tsupport_subset.trans hO))
  have hKs : K ⊆ e.source := by
    rintro _ ⟨q,hq,rfl⟩
    exact e.map_target (hO (φ.tsupport_subset hq))
  have hSupp : tsupport f ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    have hxs : x ∈ e.source := by
      by_contra hn
      exact hx (Set.indicator_of_notMem hn _)
    refine ⟨e x,subset_tsupport _ ?_,e.left_inv hxs⟩
    change φ (e x) ≠ 0
    change f x ≠ 0 at hx
    simpa only [f,Set.indicator_of_mem hxs,comp_apply,he hxs] using hx
  have hf : ContMDiff I IR ∞ f := by
    intro x
    by_cases hx : x ∈ e.source
    · apply ((φ.contDiff.contMDiff.comp hκ).contMDiffAt.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      exact Set.indicator_of_mem hy _
    · apply ((contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hxK => hx (hKs hxK))] with y hy
      exact image_eq_zero_of_notMem_tsupport (fun h => hy (hSupp h))
  refine ⟨⟨f,hf,hK.of_isClosed_subset (isClosed_tsupport f) hSupp,
    hSupp.trans ((image_mono φ.tsupport_subset).trans hD)⟩,hSupp,?_⟩
  intro x hx
  change f (e.symm x) = φ x
  rw [show f (e.symm x) = φ (κ (e.symm x)) from Set.indicator_of_mem (e.map_target hx) _,
    ← he (e.map_target hx),e.right_inv hx]

/-- The surface transpose has its flat Cartesian expression on any
actual developing inverse sheet, regardless of the reference atlas. -/
theorem surfaceDevelopingTransposeEnd_inverseSheet_read
    {ι : Type*} (c : ι → RelativelyCompactSurfaceChart M)
    (hc : ∀ i, (c i).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (hImm : ∀ x, Injective (mfderiv I IE κ x))
    (e : OpenPartialHomeomorph M E) (he : EqOn e κ e.source) (heInt : e.source ⊆ (I).interior M)
    {D : Set M} (hD : D ⊆ (I).interior M)
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ i j, ContMDiff I IR ∞ (a i j))
    (hb : ∀ i, ContMDiff I IR ∞ (b i)) (hd : ContMDiff I IR ∞ d)
    (f : SurfaceCompactSmoothTests D) (φ : E → ℝ) (hφ : EqOn (f.val ∘ e.symm) φ e.target) :
    EqOn (fun x => (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd f).val
      (e.symm x)) (fun x =>
        (∑ i, ∑ j, ∂ j (∂ i (fun q => a i j (e.symm q) * φ q)) x) -
          (∑ j, ∂ j (fun q => b j (e.symm q) * φ q) x) + d (e.symm x) * φ x) e.target := by
  let Dv := surfaceDevelopingDualTestEnd c hc hcover κ hκ hImm hD
  let mul := surfaceSmoothMultiplyTestEnd (O := D)
  have hCov : (univ : Set M) ⊆ ⋃ i, (c i).source := by
    rw [← hcover]
    exact iUnion_mono fun i => (c i).innerSource_subset_source
  have hRead (i : Fin 2) (g : SurfaceCompactSmoothTests D) {x : E} (hx : x ∈ e.target) :
      (Dv i g).val (e.symm x) = ∂ i (g.val ∘ e.symm) x :=
    (fderiv_developingBranch_eq_dualDerivative c hc hCov κ hκ hImm e he heInt
      g.val g.property.1 hx i).symm
  have hCoeff (u : M → ℝ) (hu : ContMDiff I IR ∞ u) :
      EqOn ((mul u hu f).val ∘ e.symm) (fun q => u (e.symm q) * φ q) e.target :=
    fun _ hx => congrArg (u (e.symm _) * ·) (hφ hx)
  have hFirst (i : Fin 2) (u : M → ℝ) (hu : ContMDiff I IR ∞ u) :
      EqOn ((Dv i (mul u hu f)).val ∘ e.symm) (∂ i (fun q => u (e.symm q) * φ q)) e.target := by
    intro x hx
    rw [comp_apply,hRead i _ hx]
    exact DFunLike.congr_fun ((hCoeff u hu).eventuallyEq_of_mem
      (e.open_target.mem_nhds hx)).fderiv_eq (chartAxis i)
  have hSecond (i j : Fin 2) {x : E} (hx : x ∈ e.target) :
      (Dv j (Dv i (mul (a i j) (ha i j) f))).val (e.symm x) =
        ∂ j (∂ i (fun q => a i j (e.symm q) * φ q)) x := by
    rw [hRead j _ hx]
    exact DFunLike.congr_fun ((hFirst i (a i j) (ha i j)).eventuallyEq_of_mem
      (e.open_target.mem_nhds hx)).fderiv_eq (chartAxis j)
  intro x hx
  let eval : SurfaceCompactSmoothTests D →ₗ[ℝ] ℝ :=
    (LinearMap.proj (R := ℝ) (e.symm x)).comp (SurfaceCompactSmoothTests D).subtype
  change eval (surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd f) = _
  rw [surfaceDevelopingTransposeEnd,LinearMap.add_apply,LinearMap.sub_apply,map_add,map_sub,
    LinearMap.sum_apply,LinearMap.sum_apply,map_sum,map_sum]
  simp only [LinearMap.sum_apply,map_sum,mul_apply_eq_comp,eval,LinearMap.comp_apply,
    LinearMap.proj_apply,Submodule.subtype_apply]
  change (∑ i, ∑ j, (Dv j (Dv i (mul (a i j) (ha i j) f))).val (e.symm x)) -
    (∑ j, (Dv j (mul (b j) (hb j) f)).val (e.symm x)) +
      (mul d hd f).val (e.symm x) = _
  have hbRead (j : Fin 2) := hFirst j (b j) (hb j) hx
  have hdRead := hCoeff d hd hx
  simp only [hSecond _ _ hx,Function.comp_apply] at hbRead hdRead ⊢
  rw [hdRead]
  simp only [hbRead]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_surfaceCompactSmoothTests_inverseSheet_lift
#print axioms PLaplaceGenus.Wolff.surfaceDevelopingTransposeEnd_inverseSheet_read
