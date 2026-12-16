import WolffDevelopingCorrectionRepresentative

noncomputable section
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

open Filter Function Set TopologicalSpace MeasureTheory TauCeti
open scoped ENNReal Manifold ContDiff Topology Gradient

namespace PLaplaceGenus.Wolff

open RelativelyCompactSurfaceChart
local notation "E" => ChartPlane
local notation "I" => 𝓡∂ 2

/-- A continuous gradient read of a differentiable function gives C¹ on
its open chart domain. -/
theorem contDiffOn_one_of_continuousGradient
    {Ω : Opens E} {f : E → ℝ} {v : E → E}
    (hv : ContinuousOn v Ω) (hFirst : ∀ x ∈ Ω, HasGradientAt f (v x) x) :
    ContDiffOn ℝ 1 f Ω := by
  have hEq : EqOn (fderiv ℝ f) ((InnerProductSpace.toDual ℝ E) ∘ v) Ω := by
    intro x hx
    exact (hFirst x hx).hasFDerivAt.fderiv
  have hc : ContinuousOn (fderiv ℝ f) Ω :=
    ((InnerProductSpace.toDual ℝ E).continuous.comp_continuousOn hv).congr hEq
  have hD : DifferentiableOn ℝ f Ω := fun x hx =>
    (hFirst x hx).differentiableAt.differentiableWithinAt
  have h := (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) Ω.isOpen).2
    ⟨hD, by simp, contDiffOn_zero.mpr hc⟩
  exact h

/-- The bundled closed H⁴ jet supplies the actual C¹ correction in the
interior, with no independent smoothness premise. -/
theorem PhysicalClosedH4Jet.contDiffOn_one_value
    {Ω : Opens E} {h : ℝ} (hh : 0 < h) {r : ChartH Ω 4}
    (J : PhysicalClosedH4Jet Ω h r) :
    ContDiffOn ℝ 1 (closedJetExtend J.value) Ω := by
  let d (j : Fin 2) (x : E) := h⁻¹ * closedJetExtend (J.scaledDerivative j) x
  let v (x : E) := ∑ j : Fin 2, d j x • chartAxis j
  have hd (j : Fin 2) : ContinuousOn (d j) Ω :=
    continuousOn_const.mul ((continuousOn_closedJetExtend_closure (J.continuous_scaledDerivative j)).mono
      subset_closure)
  have hv : ContinuousOn v Ω := continuousOn_finsetSum _ fun j _ => (hd j).smul continuousOn_const
  refine contDiffOn_one_of_continuousGradient hv (fun x hx => ?_)
  have hFirst := J.hasFDerivAt_value le_rfl hh.ne' x hx
  rw [hasGradientAt_iff_hasFDerivAt]
  change HasFDerivAt _ ((InnerProductSpace.toDual ℝ E) (v x)) x
  have hEq (j : Fin 2) : closedJetExtend (J.scaledDerivative j) x =
      J.scaledDerivative j ⟨x, subset_closure hx⟩ :=
    closedJetExtend_apply_of_mem _ ⟨x, subset_closure hx⟩
  simp only [v, d, map_sum, map_smul, hEq]
  exact hFirst

variable {M ι : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M] [Fintype ι]
  [ChartedSpace (EuclideanHalfSpace 2) M]

omit [BorelSpace M] [Fintype ι] in
/-- Local C¹ representatives with the compatible chart values of the
single H⁴ correction define a C¹ function on the whole solving domain. -/
theorem exists_developingAtlas_contMDiffOn_one
    (μ : Measure M) {D : Opens M} (hD : Nonempty D)
    (κ : M → E) (hκ : ContMDiff I 𝓘(ℝ, E) 1 κ)
    (e : ι → OpenPartialHomeomorph M E)
    (he : ∀ i, EqOn (e i) κ (e i).source)
    (A : DevelopingScalarAtlas (developingSubdomainMeasure μ D)
      (fun i => developingBranchDomain ((e i).subtypeRestr hD)))
    (hPatch : ∀ i, A.patch i = Subtype.val ⁻¹' (e i).source)
    (hRead : ∀ i x, x ∈ ((e i).subtypeRestr hD).target → (A.read i x : M) = (e i).symm x)
    (hOverlap : ∀ i j, (A.overlap i j : Set E) = κ '' (Subtype.val '' (A.patch i ∩ A.patch j)))
    (R : ι → E → ℝ) (g : D → ℝ)
    (hJ : ∀ i, ContDiffOn ℝ 1 (R i) ((e i).subtypeRestr hD).target)
    (hReads : ∀ i, R i =ᵐ[(volume : Measure E).restrict ((e i).subtypeRestr hD).target] g ∘ A.read i) :
    ∃ f : M → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) 1 f D ∧
      ∀ i x, x ∈ ((e i).subtypeRestr hD).target → f (A.read i x) = R i x := by
  classical
  obtain ⟨fD, _, hRep, hChart⟩ := exists_developingCorrection_continuousRepresentative μ hD
    κ hκ.continuous e he A hPatch hRead hOverlap R g
    (fun i => (hJ i).continuousOn) hReads
  let f (x : M) := if hx : x ∈ (D : Set M) then fD ⟨x, hx⟩ else 0
  refine ⟨f, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (A.covers (mem_univ (⟨x, hx⟩ : D)))
    have hMem : (⟨x, hx⟩ : D) ∈ Subtype.val ⁻¹' (e i).source := hPatch i ▸ hi
    have heSrc : x ∈ (e i).source := hMem
    have hTarget : κ x ∈ ((e i).subtypeRestr hD).target := by
      have hx' : (⟨x, hx⟩ : D) ∈ ((e i).subtypeRestr hD).source := by
        rw [OpenPartialHomeomorph.subtypeRestr_source]
        exact heSrc
      have ht := ((e i).subtypeRestr hD).map_source hx'
      change e i x ∈ ((e i).subtypeRestr hD).target at ht
      rwa [he i heSrc] at ht
    have hC := (hJ i (κ x) hTarget).contDiffAt (((e i).subtypeRestr hD).open_target.mem_nhds hTarget)
    have hComp := hC.contMDiffAt.comp x (hκ x)
    have hEq : f =ᶠ[nhds x] (R i ∘ κ) := by
      filter_upwards [D.isOpen.mem_nhds hx, (e i).open_source.mem_nhds heSrc] with y hy hySrc
      change (if hyD : y ∈ (D : Set M) then fD ⟨y, hyD⟩ else 0) = _
      rw [dite_eq_left hy]
      have hym : (⟨y, hy⟩ : D) ∈ Subtype.val ⁻¹' (e i).source := hySrc
      exact hRep i ⟨y, hy⟩ ((hPatch i).symm ▸ hym)
    exact (hComp.congr_of_eventuallyEq hEq).contMDiffWithinAt
  · intro i x hx
    have hy : (A.read i x : M) ∈ (D : Set M) := (A.read i x).property
    unfold f
    rw [dite_eq_left hy]
    exact hChart i x hx

#print axioms contDiffOn_one_of_continuousGradient
#print axioms PhysicalClosedH4Jet.contDiffOn_one_value
#print axioms exists_developingAtlas_contMDiffOn_one
end PLaplaceGenus.Wolff
