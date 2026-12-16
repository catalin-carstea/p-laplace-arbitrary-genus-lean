import WolffCorrectedPhysicalSmoothNeighborhood

noncomputable section

set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

open Function Set Topology TopologicalSpace MeasureTheory TauCeti
open scoped ContDiff Manifold Gradient Distributions Matrix.Norms.Elementwise

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M N ι : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [MeasurableSpace M] [BorelSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [ChartedSpace (EuclideanHalfSpace 2) N]

private theorem protected_chart_gradient_of_absolute_displacement
    {Ω : Opens E} {h : ℝ} (hh : 0 < h) {r : ChartH Ω 4}
    (J : PhysicalClosedH4Jet Ω h r) (bg : E → ℝ) (hBg : ContDiffOn ℝ 1 bg Ω)
    (P : closure (Ω : Set E) → E →L[ℝ] E) (a : closure (Ω : Set E) → E)
    {c C B : ℝ} (hC : 0 ≤ C)
    (hApprox : ∀ q : closure (Ω : Set E),
      (h * Real.exp (-(q : E) 0 / h)) • P q (gradient bg q) = a q)
    (hFloor : ∀ q, c ≤ ‖a q‖) (hP : ∀ q, ‖P q‖ ≤ C)
    (hDisp : ∀ q, ‖J.scaledDisplacement q‖ ≤ B) (hGap : C * B < c)
    (q : E) (hq : q ∈ Ω) :
    DifferentiableAt ℝ (correctedChartFunction J bg) q ∧
      gradient (correctedChartFunction J bg) q ≠ 0 := by
  have hBgD := ((hBg q hq).contDiffAt (Ω.isOpen.mem_nhds hq)).differentiableAt (by decide)
  have hFirst := correctedChartFunction_hasGradientAt J le_rfl hh q hq hBgD
  have hNZ := correctedClosedGradient_nonvanishing J hh bg P a hApprox
    hC hFloor hP hDisp hGap ⟨q,subset_closure hq⟩
  exact ⟨hFirst.differentiableAt,fun hz => hNZ.2 (hFirst.gradient.symm.trans hz)⟩

/-- A closed-jet displacement estimate from the larger correction
region suffices to reconstruct the smooth noncritical solution near
the original surface. -/
theorem exists_protectedCorrection_smooth
    (μ : Measure M) {D : Opens M} (hD : Nonempty D)
    (Φ : M → E) (hΦ : ContMDiff I 𝓘(ℝ,E) ∞ Φ)
    (hImm : ∀ x, Injective (mfderiv I 𝓘(ℝ,E) Φ x))
    (g : ι → OpenPartialHomeomorph M E) (hg : ∀ i, EqOn (g i) Φ (g i).source)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D) (fun i => developingBranchDomain ((g i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (g i).source)
    (hRead : ∀ i q, q ∈ (developingBranchDomain ((g i).subtypeRestr hD)) → (A.read i q : M) = (g i).symm q)
    (hOverlap : ∀ i j, (A.overlap i j : Set E) = Φ '' (Subtype.val '' (A.patch i ∩ A.patch j)))
    {h : ℝ} (hh : 0 < h)
    (r : ChartSobolevGraph (fun i => developingBranchDomain ((g i).subtypeRestr hD)) 4 (developingSubdomainAtlasChartReadL μ D A))
    (J : ∀ i, PhysicalClosedH4Jet (developingBranchDomain ((g i).subtypeRestr hD)) h (r.val.2 i))
    (u₀ : M → ℝ) (hu₀ : ContMDiffOn I IR 1 u₀ D)
    (bg : ι → E → ℝ) (hbg : ∀ i q, q ∈ (developingBranchDomain ((g i).subtypeRestr hD)) → u₀ (A.read i q) = bg i q)
    (hBg : ∀ i, ContDiffOn ℝ 1 (bg i) (developingBranchDomain ((g i).subtypeRestr hD)))
    (P : ∀ i, closure (developingBranchDomain ((g i).subtypeRestr hD) : Set E) → E →L[ℝ] E)
    (a : ∀ i, closure (developingBranchDomain ((g i).subtypeRestr hD) : Set E) → E)
    {c C B : ℝ} (hC : 0 ≤ C)
    (hApprox : ∀ i (q : closure (developingBranchDomain ((g i).subtypeRestr hD) : Set E)),
      (h * Real.exp (-(q : E) 0 / h)) • P i q (gradient (bg i) q) = a i q)
    (hFloor : ∀ i q, c ≤ ‖a i q‖) (hP : ∀ i q, ‖P i q‖ ≤ C)
    (hDisp : ∀ i q, ‖(J i).scaledDisplacement q‖ ≤ B) (hGap : C * B < c)
    {p : ℝ} (hp : 1 < p) (G : ι → E → Mat₂)
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (G i) (developingBranchDomain ((g i).subtypeRestr hD)))
    (hPos : ∀ i q, q ∈ (developingBranchDomain ((g i).subtypeRestr hD)) → (G i q).PosDef)
    (hWeak : ∀ i (f : 𝓓(developingBranchDomain ((g i).subtypeRestr hD), ℝ)),
      (∫ x in (developingBranchDomain ((g i).subtypeRestr hD) : Set E), fderiv ℝ (f : E → ℝ) x
        (WithLp.toLp 2 (pChartFlux p (G i x)
          (WithLp.ofLp (gradient (correctedChartFunction (J i) (bg i)) x))))) = 0)
    (j : N → M) (hj : ContMDiff I I 1 j)
    (hjImm : ∀ x, Injective (mfderiv I I j x)) (hjD : ∀ x, j x ∈ D) :
    ∃ u : M → ℝ, ContMDiffOn I IR 1 u D ∧
      (∀ i q, q ∈ (developingBranchDomain ((g i).subtypeRestr hD)) → u (A.read i q) = correctedChartFunction (J i) (bg i) q) ∧
      ∃ V : Opens M, V ≤ D ∧ (∀ x, j x ∈ V) ∧ ContMDiffOn I IR ∞ u V ∧
        ∀ x ∈ V, mfderiv I IR u x ≠ 0 := by
  have hΦ₁ : ContMDiff I 𝓘(ℝ,E) 1 Φ := hΦ.of_le (by simp)
  have hCorrected := @exists_developingCorrected_contMDiffOn_one M ι _ _ _ _
    μ D hD Φ hΦ₁ g (fun i => hg i) A (fun i => hPatch i) (fun i q hq => hRead i q hq)
    (fun i k => hOverlap i k) h hh r (fun i => J i) u₀ hu₀ bg (fun i q hq => hbg i q hq)
  refine Exists.elim hCorrected (fun u hData => ?_)
  let f (i : ι) := correctedChartFunction (J i) (bg i)
  have hChart : ∀ i q, q ∈ ((g i).subtypeRestr hD).target → u (A.read i q) = f i q :=
    hData.2
  have hOne (i : ι) : ContDiffOn ℝ 1 (f i) ((g i).subtypeRestr hD).target :=
    correctedChartFunction_contDiffOn_one hh (J i) (hBg i)
  have hLocal (i : ι) (q : E) (hq : q ∈ ((g i).subtypeRestr hD).target) :
      DifferentiableAt ℝ (f i) q ∧ gradient (f i) q ≠ 0 :=
    protected_chart_gradient_of_absolute_displacement hh (J i) (bg i) (hBg i)
      (P i) (a i) hC (hApprox i) (hFloor i) (hP i) (hDisp i) hGap q hq
  have hNZ : ∀ x ∈ (D : Set M), mfderiv I IR u x ≠ 0 :=
    developingAtlas_mfderiv_ne_zero_of_chart_gradients hD Φ hΦ₁ hImm g hg A hPatch hRead
      u f hChart hLocal
  have hTrace : ∀ x, mfderiv I IR (u ∘ j) x ≠ 0 :=
    mfderiv_ne_zero_traceRepresentative j hj hjImm hjD hData.1 hNZ
  refine ⟨u,hData.1,hChart,?_⟩
  exact exists_smooth_offCriticalNeighborhood_of_developingAtlas_tests
    hD Φ hΦ hImm g hg A hPatch hRead f hChart hOne hp (weightedChartOffCriticalStep_of_exponent hp)
    G hSmooth hPos (fun i φ => hWeak i φ) j hj hjD hTrace

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_protectedCorrection_smooth
