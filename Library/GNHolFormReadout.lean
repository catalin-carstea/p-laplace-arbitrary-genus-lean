import GNZeroCancelEnd
import GNHolFormLocal

/-!
# Gunning–Narasimhan E3, input I2: holomorphic functions on `CRSurface A`, read locally

For a smooth almost complex structure `A` on a boundaryless surface `X`, a function
`F : CRSurface A → ℂ` which is holomorphic on an open set `W` (not necessarily everywhere,
unlike `ComplexAtlas.holomorphic_readout`) is a real smooth Cauchy–Riemann function on `W`.
At a point `x ∈ W` lying in the Cauchy–Riemann chart `e = crChartAt A x₀`, its derivative is
`dF = F'_e(e x) · de`, where `F'_e` is the complex derivative of `F ∘ e⁻¹`.

* `differentiableAt_comp_chartAt_symm`: `F ∘ e⁻¹` is complex differentiable at `e x`.
* `readout_at`: smoothness of `F` at `x` and the chain rule `dF = F'_e(e x) ∘ de`.
* `cr_readout_at`: the Cauchy–Riemann equations for `F` at `x`.
* `contMDiffAt_comp_val`, `cDeriv_comp_val`: restriction to an open subset `U ∋ x`.
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNIntegrate.GNHolForm

open ComplexAtlas

section Readout

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
variable (A : AlmostComplexStructure X)

/-- A function holomorphic at `x` on `CRSurface A`, read in the chart `crChartAt A x₀`, is
complex differentiable at the image of `x`. -/
theorem differentiableAt_comp_chartAt_symm {F : CRSurface A → ℂ} {x₀ x : X}
    (hx : x ∈ (crChartAt A x₀).source)
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (toCRSurface A x)) :
    DifferentiableAt ℂ (F ∘ (chartAt ℂ (toCRSurface A x₀)).symm) (crChartAt A x₀ x) := by
  set c := chartAt ℂ (toCRSurface A x₀)
  have hz : c (toCRSurface A x) ∈ c.target := c.map_source hx
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm (c (toCRSurface A x)) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) hz
  have hl : c.symm (c (toCRSurface A x)) = toCRSurface A x := c.left_inv hx
  have hF' : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (c.symm (c (toCRSurface A x))) := by
    rw [hl]; exact hF
  exact mdifferentiableAt_iff_differentiableAt.mp (hF'.comp _ h1)

/-- **Local readout.** If `F : CRSurface A → ℂ` is holomorphic on an open set `W ∋ x` and `x`
lies in the chart `e = crChartAt A x₀`, then `F` is real smooth at `x` and
`dF_x = (F ∘ e⁻¹)'(e x) ∘ de_x`. -/
theorem readout_at {F : CRSurface A → ℂ} {W : Set X} (hW : IsOpen W)
    (hFW : ∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (toCRSurface A y)) {x₀ x : X}
    (hxW : x ∈ W) (hx : x ∈ (crChartAt A x₀).source) :
    ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (F ∘ toCRSurface A) x ∧
      ∀ v : EM, crDeriv (F ∘ toCRSurface A) x v =
        fderiv ℂ (F ∘ (chartAt ℂ (toCRSurface A x₀)).symm) (crChartAt A x₀ x)
          (crDeriv (crChartAt A x₀) x v) := by
  set c := chartAt ℂ (toCRSurface A x₀)
  set e := crChartAt A x₀
  have he : IsCRChart A.toSection e := isCRChart_crChartAt A x₀
  set g : ℂ → ℂ := F ∘ c.symm
  set W' : Set (CRSurface A) := (toCRSurface A).symm ⁻¹' W
  have hW' : IsOpen W' := hW.preimage (toCRSurface A).symm.continuous
  set T : Set ℂ := c.target ∩ c.symm ⁻¹' W'
  have hT : IsOpen T := c.isOpen_inter_preimage_symm hW'
  have hgT : DifferentiableOn ℂ g T := by
    intro z hz
    have hzs : c.symm z ∈ e.source := c.map_target hz.1
    have hFz := hFW _ hz.2
    rw [Homeomorph.apply_symm_apply] at hFz
    have h := differentiableAt_comp_chartAt_symm A hzs hFz
    have hcz : e (c.symm z) = z := c.right_inv hz.1
    rw [hcz] at h
    exact h.differentiableWithinAt
  have hl : c.symm (c (toCRSurface A x)) = toCRSurface A x := c.left_inv hx
  have hzT : e x ∈ T := ⟨c.map_source hx, by
    show (toCRSurface A).symm (c.symm (c (toCRSurface A x))) ∈ W
    rw [hl, Homeomorph.symm_apply_apply]; exact hxW⟩
  have hgat : DifferentiableAt ℂ g (e x) := hgT.differentiableAt (hT.mem_nhds hzT)
  have hgc : ContDiffAt ℝ ∞ g (e x) :=
    (((hgT.contDiffOn hT).restrict_scalars ℝ).contDiffAt (hT.mem_nhds hzT))
  have heq : (g ∘ e) =ᶠ[𝓝 x] (F ∘ toCRSurface A) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [g, comp_apply]
    congr 1
    exact c.left_inv hy
  have hesm : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ e x :=
    he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)
  refine ⟨(ContDiffAt.comp_contMDiffAt (f := (e : X → ℂ)) hgc hesm).congr_of_eventuallyEq
    heq.symm, fun v => ?_⟩
  have hgdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (e x) :=
    (hgat.restrictScalars ℝ).mdifferentiableAt
  have hcomp := mfderiv_comp (I := I₂) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x hgdiff
    (hesm.mdifferentiableAt (by simp))
  have hD : fderiv ℝ g (e x) = (fderiv ℂ g (e x)).restrictScalars ℝ :=
    (hgat.hasFDerivAt.restrictScalars ℝ).fderiv
  unfold crDeriv
  rw [heq.symm.mfderiv_eq]
  change (mfderiv I₂ 𝓘(ℝ, ℂ) (g ∘ e) x : EM →L[ℝ] ℂ) v = _
  rw [hcomp, mfderiv_eq_fderiv, hD]
  rfl

/-- **Cauchy–Riemann equations** for a function holomorphic near `x` on `CRSurface A`. -/
theorem cr_readout_at {F : CRSurface A → ℂ} {W : Set X} (hW : IsOpen W)
    (hFW : ∀ y ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (toCRSurface A y)) {x : X} (hxW : x ∈ W)
    (v : EM) :
    crDeriv (F ∘ toCRSurface A) x (A.toSection x v) =
      Complex.I * crDeriv (F ∘ toCRSurface A) x v := by
  have hx := mem_crChartAt_source A x
  have he : IsCRChart A.toSection (crChartAt A x) := isCRChart_crChartAt A x
  have h := (readout_at A hW hFW hxW hx).2
  rw [h (A.toSection x v), h v, he.cr x hx v]
  have := (fderiv ℂ (F ∘ (chartAt ℂ (toCRSurface A x)).symm) (crChartAt A x x)).map_smul
    Complex.I (crDeriv (crChartAt A x) x v)
  simpa only [smul_eq_mul] using this

end Readout

section Restrict

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

omit [IsManifold I₂ ∞ X] in
/-- Restriction of a function smooth at a point to an open subset. -/
theorem contMDiffAt_comp_val {G : X → ℂ} (U : Opens X) {q : U}
    (hG : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ G q.val) :
    ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun y : U => G y.val) q :=
  contMDiffAt_subtype_iff.mpr hG

omit [IsManifold I₂ ∞ X] in
/-- The derivative of the restriction to an open subset is the derivative of the function. -/
theorem cDeriv_comp_val {G : X → ℂ} (U : Opens X) {q : U}
    (hG : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) G q.val) (v : EM) :
    cDeriv (I := I₂) (fun y : U => G y.val) q v = crDeriv G q.val v := by
  have hcomp := mfderiv_comp (I := I₂) (I' := I₂) (I'' := 𝓘(ℝ, ℂ)) q hG
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have hv : (mfderiv I₂ I₂ (Subtype.val : U → X) q : EM →L[ℝ] EM) v = v :=
    TauCeti.Manifold.mfderiv_subtype_val_apply q v
  unfold cDeriv crDeriv
  change mfderiv I₂ 𝓘(ℝ, ℂ) (G ∘ Subtype.val) q v = _
  rw [hcomp]
  change (mfderiv I₂ 𝓘(ℝ, ℂ) G q.val : EM →L[ℝ] ℂ)
    ((mfderiv I₂ I₂ (Subtype.val : U → X) q : EM →L[ℝ] EM) v) = _
  rw [hv]
  rfl

end Restrict

end PLaplaceGenus.GNIntegrate.GNHolForm

#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.differentiableAt_comp_chartAt_symm
#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.readout_at
#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.cr_readout_at
#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.contMDiffAt_comp_val
#print axioms PLaplaceGenus.GNIntegrate.GNHolForm.cDeriv_comp_val
