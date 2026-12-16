import WolffDevelopingWindowAtlas
import WolffMovingWindowGeometry
import WolffExactAmbientChartRead

noncomputable section

open Function MeasureTheory Set Topology TopologicalSpace TauCeti

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The forcing atlas retains the actual branch sources and overlaps
needed to glue the corrected representative. Any exact ambient forcing
read is the canonical read of these same charts. -/
theorem exists_preparedForcingAtlas
    (μ : Measure M) (D : Opens M) (hD : Nonempty D)
    (Φ : M → E) (hΦ : Measurable Φ)
    (e g : ι → OpenPartialHomeomorph M E) (F : ι → E ≃ₜ E)
    (hInv : ∀ i, ((g i).symm : E → M) = (e i).symm ∘ (F i).symm)
    (hg : ∀ i, EqOn (g i) Φ (g i).source)
    (hArea : ∀ i, Measure.map (g i).symm ((volume : Measure E).restrict (g i).target) =
      μ.restrict (g i).source)
    (Ω₀ Ω : ι → Opens E)
    (hCover : (D : Set M) = ⋃ i, (e i).symm '' (Ω₀ i : Set E))
    (hΩ : ∀ i, (Ω i : Set E) = F i '' (Ω₀ i : Set E))
    (hTarget : ∀ i, (Ω i : Set E) ⊆ (g i).target)
    (J : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (Ω i))
    (hJ : ∀ i f, (J i f : E → ℝ) =ᵐ[(volume : Measure E).restrict (Ω i)]
      (f : M → ℝ) ∘ (g i).symm) :
    let g' (i : ι) := developingWindowBranch (g i) (Ω i)
    (∀ i, EqOn (g' i) Φ (g' i).source) ∧
    (∀ i, (g' i).source ⊆ D) ∧
    (Ω = fun i => developingBranchDomain ((g' i).subtypeRestr hD)) ∧
    ∃ A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) Ω,
      (∀ i q, q ∈ Ω i → (A.read i q : M) = (g i).symm q) ∧
      (∀ i, A.patch i = Subtype.val ⁻¹' (g' i).source) ∧
      (∀ i j, (A.overlap i j : Set E) = Φ '' (Subtype.val '' (A.patch i ∩ A.patch j))) ∧
      J = developingAmbientChartReadL μ D A := by
  intro g'
  have hUnion : (D : Set M) = ⋃ i, (g i).symm '' (Ω i : Set E) := by
    rw [hCover]
    exact iUnion_congr fun i => by rw [hΩ i,movingWindow_inverse_image _ _ _ (hInv i)]
  have hPhysical (i : ι) : (g i).symm '' (Ω i : Set E) ⊆ D := by
    rw [hUnion]
    exact subset_iUnion (fun i => (g i).symm '' (Ω i : Set E)) i
  have hSrc (i : ι) : (g' i).source = (g i).symm '' (Ω i : Set E) :=
    developingWindowBranch_source _ _ (hTarget i)
  have hg' (i : ι) : EqOn (g' i) Φ (g' i).source := by
    intro x hx
    change g i x = Φ x
    exact hg i ((image_mono (hTarget i)).trans (g i).symm.mapsTo.image_subset
      ((hSrc i) ▸ hx))
  have hDom : Ω = fun i => developingBranchDomain ((g' i).subtypeRestr hD) :=
    funext fun i => (developingWindowBranch_subtypeRestr_domain (g i) (Ω i) (hTarget i) hD
      (hPhysical i)).symm
  obtain ⟨A,hRead,hPatch,hOverlap⟩ :=
    exists_developingAtlas_on_window_union_exact μ Φ hΦ g Ω hTarget hg hArea D hD hUnion
  exact ⟨hg',fun i => (hSrc i).symm ▸ hPhysical i,hDom,A,hRead,hPatch,hOverlap,
    exactAmbientChartRead_eq_canonical μ D A (fun i => (g i).symm) hRead J hJ⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_preparedForcingAtlas
