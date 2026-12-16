import WolffDevelopingSubdomainLp
import WolffInverseSheetFormalTest
import WolffSurfaceTransposeChartRead
import WolffDevelopingTransposeMeasurableRead
import WolffLocalNormalizedLinearTest

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace TauCeti
open scoped ENNReal Manifold ContDiff Distributions Topology

namespace PLaplaceGenus.Wolff
open RelativelyCompactSurfaceChart

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

set_option maxHeartbeats 1600000 in
/-- A compact sheet test and its scaled formal transpose have the
literal zero-extension L² readings on that same inverse branch. -/
theorem exists_actualSubdomainSheet_formalTest_zeroExtension
    {M ι ν : Type*} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {Ω : ι → Opens E}
    (D : Opens M) (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω) (i : ι)
    (c : ν → RelativelyCompactSurfaceChart M)
    (hc : ∀ j, (c j).chart ∈ atlas (EuclideanHalfSpace 2) M)
    (hcover : (⋃ j, (c j).innerSource) = univ)
    (κ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x))
    (g : OpenPartialHomeomorph M E) (hg : EqOn g κ g.source)
    (hgInt : g.source ⊆ (HS).interior M)
    (hO : (Ω i : Set E) ⊆ g.target) (hRead : EqOn (Subtype.val ∘ A.read i) g.symm (Ω i))
    (hPatch : A.patch i = Subtype.val ⁻¹' (g.symm '' (Ω i : Set E)))
     (hD : (D : Set M) ⊆ (HS).interior M) (hOD : g.symm '' (Ω i : Set E) ⊆ (D : Set M))
    (a : Fin 2 → Fin 2 → M → ℝ) (b : Fin 2 → M → ℝ) (d : M → ℝ)
    (ha : ∀ j k, ContMDiff HS IR ∞ (a j k)) (hb : ∀ j, ContMDiff HS IR ∞ (b j))
    (hd : ContMDiff HS IR ∞ d) (h : ℝ) (φ : 𝓓(Ω i, ℝ)) :
    let P := surfaceDevelopingTransposeEnd c hc hcover κ hκ hImm hD a b d ha hb hd
    let flat := fun x => h^2 * wolffSheetFlatTranspose (fun j k => a j k ∘ g.symm)
      (fun j => b j ∘ g.symm) (d ∘ g.symm) φ x
    ∃ (f : SurfaceCompactSmoothTests D) (T : E → ℝ) (hm : Measurable T)
      (h2 : MemLp T 2 ((volume : Measure E).restrict (Ω i))),
      T =ᵐ[(volume : Measure E).restrict (Ω i)] flat ∧
      developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) f) = developingCompactChartTestLp A i φ ∧
      developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) ((h^2) • P f)) = developingChartTestLp A i hm h2 := by
  intro P flat
  obtain ⟨f,hfS,hfRead⟩ :=
    exists_surfaceCompactSmoothTests_inverseSheet_lift κ hκ g hg hO hOD φ
  let testLp (v : SurfaceCompactSmoothTests D) :=
    developingSubdomainLpEquiv μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) v)
  have hSupp : tsupport f.val ⊆ g.symm '' (Ω i : Set E) :=
    hfS.trans (image_mono φ.tsupport_subset)
  have hPS : tsupport (((h ^ 2) • P f).val) ⊆ g.symm '' (Ω i : Set E) := by
    change tsupport (fun x => h^2 * (P f).val x) ⊆ g.symm '' (Ω i : Set E)
    exact tsupport_mul_subset_right.trans
      ((tsupport_surfaceDevelopingTransposeEnd_subset c hc hcover κ hκ hImm hD a b d ha hb hd f).trans hSupp)
  have hTestLp (v : SurfaceCompactSmoothTests D) :
      (testLp v : D → ℝ) =ᵐ[developingSubdomainMeasure μ D] v.val ∘ Subtype.val :=
    (developingSubdomainLpEquiv_ae μ D (surfaceCompactSmoothTestsToLp (μ.restrict D) v)).trans
      ((measurePreserving_developingSubdomain_val μ D).quasiMeasurePreserving.ae_eq_comp
        (surfaceCompactSmoothTestsToLp_ae (μ.restrict D) v))
  have hcanon (v : SurfaceCompactSmoothTests D)
      (hv : tsupport v.val ⊆ g.symm '' (Ω i : Set E)) :
      ∀ᵐ y ∂developingSubdomainMeasure μ D, y ∉ A.patch i → testLp v y = 0 := by
    filter_upwards [hTestLp v] with y hy hout
    rw [hy]
    change v.val (y : M) = 0
    exact image_eq_zero_of_notMem_tsupport (fun hs => hout (hPatch.symm ▸ (show y ∈ Subtype.val ⁻¹' (g.symm '' (Ω i : Set E)) from hv hs)))
  have hChartRead (v : SurfaceCompactSmoothTests D) :
      (testLp v : D → ℝ) ∘ A.read i =ᵐ[(volume : Measure E).restrict (Ω i)]
        v.val ∘ Subtype.val ∘ A.read i :=
    (A.chartMeasure i).quasiMeasurePreserving.ae_eq_comp
      (ae_mono Measure.restrict_le_self (hTestLp v))
  have hφRead : (testLp f : D → ℝ) ∘ A.read i
      =ᵐ[(volume : Measure E).restrict (Ω i)] (φ : E → ℝ) := by
    filter_upwards [hChartRead f, ae_restrict_mem (Ω i).isOpen.measurableSet] with x hx hmem
    exact hx.trans ((congrArg f.val (hRead hmem)).trans (hfRead (hO hmem)))
  have hφ := developingCompactChartTestLp_eq_of_read_and_support A i _ φ hφRead (hcanon f hSupp)
  have hFlat := surfaceDevelopingTransposeEnd_inverseSheet_read c hc hcover κ hκ hImm g hg hgInt
    hD a b d ha hb hd f (φ : E → ℝ) hfRead
  have hPRead : (testLp ((h^2) • P f) : D → ℝ) ∘ A.read i
      =ᵐ[(volume : Measure E).restrict (Ω i)] flat := by
    filter_upwards [hChartRead ((h^2) • P f), ae_restrict_mem (Ω i).isOpen.measurableSet]
      with x hx hmem
    refine hx.trans ?_
    have hy : (A.read i x : M) = g.symm x := hRead hmem
    change h^2 * (P f).val (A.read i x : M) = _
    rw [hy]
    exact congrArg (h^2 * ·) (hFlat (hO hmem))
  obtain ⟨T,hm,h2,hEq,hTest⟩ :=
    exists_measurable_developingChartTestLp_of_read_and_support A i
      (testLp ((h^2) • P f)) flat hPRead (hcanon ((h^2) • P f) hPS)
  exact ⟨f,T,hm,h2,hEq.symm,hφ,hTest⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_actualSubdomainSheet_formalTest_zeroExtension
