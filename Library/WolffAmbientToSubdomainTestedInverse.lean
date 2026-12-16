import WolffAmbientToSubdomainGraph

noncomputable section

set_option maxHeartbeats 1500000

open Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped InnerProductSpace

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι T : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]

private theorem nested_restriction_ambient
    (μ : Measure M) {D U : Opens M} {G : Set M}
    (hDU : D ≤ U) (hUG : (U : Set M) ⊆ G) (v : Lp ℝ 2 (μ.restrict G)) :
    developingNestedSubdomainLpRestrictionL μ hDU
      (developingSubdomainLpEquiv μ U (lpMeasureRestrictionL (Measure.restrict_mono_set μ hUG) v)) =
    developingSubdomainLpEquiv μ D (lpMeasureRestrictionL
      (Measure.restrict_mono_set μ (show (D : Set M) ⊆ G from (show (D : Set M) ⊆ U from hDU).trans hUG)) v) := by
  change developingSubdomainLpEquiv μ D
    (lpMeasureRestrictionL (Measure.restrict_mono_set μ hDU)
      ((developingSubdomainLpEquiv μ U).symm (developingSubdomainLpEquiv μ U
        (lpMeasureRestrictionL (Measure.restrict_mono_set μ hUG) v)))) = _
  rw [LinearIsometryEquiv.symm_apply_apply,lpMeasureRestrictionL_apply_comp]

/-- The larger ambient inverse gives a tested inverse into the actual
correction atlas. The test sees exactly its original forcing restriction. -/
theorem exists_ambientToSubdomainTestedInverse
    (μ : Measure M) (D₁ U : Opens M) {D₂ : Set M}
    (h₁U : D₁ ≤ U) (hU₂ : (U : Set M) ⊆ D₂)
    {Ω V : ι → Opens E}
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ U) V)
    (read : ι → E → M)
    (hA : ∀ i, EqOn (read i) (Subtype.val ∘ A.read i) (V i))
    (J : ∀ i, Lp ℝ 2 (μ.restrict D₁) →L[ℝ] ChartValue (Ω i))
    (K : ∀ i, Lp ℝ 2 (μ.restrict D₂) →L[ℝ] ChartValue (V i))
    (hK : ∀ u i, (K i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (V i)]
      (u : M → ℝ) ∘ read i)
    (R : ChartSobolevGraph Ω 2 J →L[ℝ] ChartSobolevGraph V 4 K)
    (φ ψ : T → Lp ℝ 2 (μ.restrict D₁)) {h C : ℝ} (hh : 0 < h)
    (hR : ∀ f, normalizedSurfaceGraphNorm h (R f) ≤ C * normalizedSurfaceGraphNorm h f)
    (hTest : ∀ f t,
      ⟪lpMeasureRestrictionL (Measure.restrict_mono_set μ
        (show (D₁ : Set M) ⊆ D₂ from (show (D₁ : Set M) ⊆ U from h₁U).trans hU₂)) (R f).val.1, ψ t⟫_ℝ =
        ⟪f.val.1, φ t⟫_ℝ) :
    ∃ S : ChartSobolevGraph Ω 2 (developingSubdomainChartRead μ D₁ J) →L[ℝ]
        ChartSobolevGraph V 4 (developingAtlasChartReadL A),
      (∀ f, normalizedSurfaceGraphNorm h (S f) ≤ C * normalizedSurfaceGraphNorm h f) ∧
      ∀ f t, ⟪developingNestedSubdomainLpRestrictionL μ h₁U (S f).val.1,
        developingSubdomainLpEquiv μ D₁ (ψ t)⟫_ℝ =
          ⟪f.val.1, developingSubdomainLpEquiv μ D₁ (φ t)⟫_ℝ := by
  have hOut := exists_ambientToSubdomainGraph μ U hU₂ A read hA K hK 4
  refine Exists.elim hOut fun L hL => ?_
  let I := developingSubdomainGraphEquiv μ D₁ 2 J
  refine ⟨L.comp (R.comp I.symm.toContinuousLinearEquiv.toContinuousLinearMap),?_,?_⟩
  · intro f
    let X := ChartSobolevGraph Ω 2 (developingSubdomainChartRead μ D₁ J)
    let w := I.symm f
    have he : I w = f := I.apply_symm_apply f
    let size : X → ℝ := normalizedSurfaceGraphNorm h
    have hI : size (I w) = normalizedSurfaceGraphNorm h w :=
      developingSubdomainGraphEquiv_normalizedNorm μ D₁ h J w
    have hNorm : normalizedSurfaceGraphNorm h w = size f :=
      hI.symm.trans (congrArg size he)
    change normalizedSurfaceGraphNorm h (L (R w)) ≤ C * size f
    exact ((hL (R w)).2.2 h hh).trans ((hR w).trans_eq (congrArg (C * ·) hNorm))
  · intro f t
    let X := ChartSobolevGraph Ω 2 (developingSubdomainChartRead μ D₁ J)
    let value (u : X) := u.val.1
    have hI : f.val.1 = developingSubdomainLpEquiv μ D₁ (I.symm f).val.1 :=
      (congrArg value (I.apply_symm_apply f).symm).trans
        (developingSubdomainGraphEquiv_physical μ D₁ J (I.symm f))
    let v := R (I.symm f)
    have hComp := (congrArg (developingNestedSubdomainLpRestrictionL μ h₁U) (hL v).1).trans
      (nested_restriction_ambient μ h₁U hU₂ v.val.1)
    change ⟪developingNestedSubdomainLpRestrictionL μ h₁U (L v).val.1,
      developingSubdomainLpEquiv μ D₁ (ψ t)⟫_ℝ =
        ⟪f.val.1, developingSubdomainLpEquiv μ D₁ (φ t)⟫_ℝ
    exact (congrArg (fun z => ⟪z,developingSubdomainLpEquiv μ D₁ (ψ t)⟫_ℝ) hComp).trans
      ((developingSubdomainLpEquiv_inner μ D₁ _ _).trans
        ((hTest (I.symm f) t).trans
          ((developingSubdomainLpEquiv_inner μ D₁ _ _).symm.trans
            (congrArg (fun z => ⟪z,developingSubdomainLpEquiv μ D₁ (φ t)⟫_ℝ) hI.symm))))

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_ambientToSubdomainTestedInverse
