import WolffChartSobolevGraphNorm
import WolffDevelopingSubdomainInverseTransport
import WolffNestedSubdomainLp

noncomputable section

open Filter Function MeasureTheory Set Topology TopologicalSpace TauCeti
open scoped ENNReal BigOperators

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  {V : ι → Opens E}

/-- Restrict a bigger-domain ambient correction directly to the smaller
carrier of its correction atlas. The returned graph has the exact
physical restriction and uses the canonical reads of that atlas. -/
theorem exists_ambientToSubdomainGraph
    (μ : Measure M) {D : Set M} (U : Opens M) (hUD : (U : Set M) ⊆ D)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ U) V)
    (read : ι → E → M)
    (hA : ∀ i, EqOn (read i) (Subtype.val ∘ A.read i) (V i))
    (K : ∀ i, Lp ℝ 2 (μ.restrict D) →L[ℝ] ChartValue (V i))
    (hK : ∀ u i, (K i u : E → ℝ) =ᵐ[(volume : Measure E).restrict (V i)]
      (u : M → ℝ) ∘ read i) (k : ℕ) :
    let L := developingAtlasChartReadL A
    let pull := (developingSubdomainLpEquiv μ U).toLinearIsometry.toContinuousLinearMap.comp
      (lpMeasureRestrictionL (Measure.restrict_mono_set μ hUD))
    ∃ R : ChartSobolevGraph V k K →L[ℝ] ChartSobolevGraph V k L,
      ∀ w, (R w).val.1 = pull w.val.1 ∧
        (R w).val.2 = w.val.2 ∧
        ∀ h, 0 < h → normalizedSurfaceGraphNorm h (R w) ≤ normalizedSurfaceGraphNorm h w := by
  intro L pull
  have hDom := Measure.restrict_mono_set μ hUD
  have hPull (v : Lp ℝ 2 (μ.restrict D)) : ‖pull v‖ ≤ ‖v‖ := by
    change ‖developingSubdomainLpEquiv μ U (lpMeasureRestrictionL hDom v)‖ ≤ ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    exact lpMeasureRestrictionL_norm_apply_le hDom v
  have hVal (v : Lp ℝ 2 (μ.restrict D)) :
      (pull v : U → ℝ) =ᵐ[developingSubdomainMeasure μ U] (v : M → ℝ) ∘ Subtype.val := by
    have hV := developingSubdomainLpEquiv_ae μ U (lpMeasureRestrictionL hDom v)
    have hP := (measurePreserving_developingSubdomain_val μ U).quasiMeasurePreserving.ae_eq_comp
      (lpMeasureRestrictionL_apply_ae hDom v)
    exact hV.trans hP
  have hRead (v : Lp ℝ 2 (μ.restrict D)) (i : ι) : K i v = L i (pull v) := by
    apply Lp.ext
    refine (hK v i).trans ?_
    have hMapped : (pull v : U → ℝ) =ᵐ[Measure.map (A.read i) ((volume : Measure E).restrict (V i))]
        (v : M → ℝ) ∘ Subtype.val := by
      rw [(A.chartMeasure i).map_eq]
      exact ae_mono Measure.restrict_le_self (hVal v)
    have hLift : (pull v : U → ℝ) ∘ A.read i =ᵐ[(volume : Measure E).restrict (V i)]
        ((v : M → ℝ) ∘ Subtype.val) ∘ A.read i :=
      ae_of_ae_map (A.chartMeasure i).aemeasurable hMapped
    have hExact : (v : M → ℝ) ∘ read i =ᵐ[(volume : Measure E).restrict (V i)]
        ((v : M → ℝ) ∘ Subtype.val) ∘ A.read i :=
      (ae_restrict_mem (V i).isOpen.measurableSet).mono fun q hq => congrArg (v : M → ℝ) (hA i hq)
    exact hExact.trans (hLift.symm.trans (developingAtlasChartReadL_ae A (pull v) i).symm)
  let X := ChartSobolevGraph V k K
  let T : X →L[ℝ] Lp ℝ 2 (developingSubdomainMeasure μ U) × ChartSobolevProduct V k :=
    (pull.prodMap (ContinuousLinearMap.id ℝ (ChartSobolevProduct V k))).comp X.subtypeL
  have hT (w : X) : T w ∈ ChartSobolevGraph V k L := by
    apply mem_chartSobolevGraph_iff.mpr
    intro i
    exact ((mem_chartSobolevGraph_iff.mp w.property) i).trans (hRead w.val.1 i)
  refine ⟨T.codRestrict _ hT, fun w => ⟨rfl,rfl,?_⟩⟩
  intro h hh
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hh.le)
  apply Real.sqrt_le_sqrt
  change ‖pull w.val.1‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h k (w.val.2 i) ≤
    ‖w.val.1‖ ^ 2 + ∑ i, semiclassicalWkpNormSq h k (w.val.2 i)
  exact add_le_add ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hPull w.val.1)) le_rfl

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_ambientToSubdomainGraph
