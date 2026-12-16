import GNComplexAtlasPlanar
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Gunning–Narasimhan E1: Cauchy–Riemann charts of a smooth almost complex surface

`X` is a boundaryless smooth surface modelled on `EuclideanSpace ℝ (Fin 2)` and `J` a
smooth section of `End(TX)` with `J ∘ J = -1`. (On the double, `J` is the positive
quarter-turn of the extended metric from `exists_metric_positiveRotation_double`.)

* `chartJ J x₀` reads `J` in the chart at `x₀`: it is a smooth field of real
  endomorphisms of the model plane on the chart target (`contDiffOn_chartJ`).
* `exists_crChart`: every point lies in the source of a chart `e : X → ℂ` that is a
  diffeomorphism onto its open image and satisfies `de ∘ J = i · de`.
-/

open Set Function Metric Topology Bundle
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace PLaplaceGenus.ComplexAtlas

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

variable (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
  (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))

/-- `J` read in the chart at `x₀`, as a field on the model plane. -/
def chartJ (x₀ : X) (y : EM) : EM →L[ℝ] EM :=
  ContinuousLinearMap.inCoordinates EM (TangentSpace I₂) EM (TangentSpace I₂) x₀
    ((extChartAt I₂ x₀).symm y) x₀ ((extChartAt I₂ x₀).symm y) (J ((extChartAt I₂ x₀).symm y))

theorem contMDiffOn_inCoordinates_J (x₀ : X) :
    ContMDiffOn I₂ 𝓘(ℝ, EM →L[ℝ] EM) ∞
      (fun x => ContinuousLinearMap.inCoordinates EM (TangentSpace I₂) EM (TangentSpace I₂)
        x₀ x x₀ x (J x)) (chartAt EM x₀).source := by
  have h := (Trivialization.contMDiffOn_section_baseSet_iff
    (e := trivializationAt (EM →L[ℝ] EM)
      (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x) x₀)).mp
    J.contMDiff.contMDiffOn
  have hb : (trivializationAt (EM →L[ℝ] EM)
      (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x) x₀).baseSet =
      (chartAt EM x₀).source := by
    simp
  rw [hb] at h
  exact h

theorem contDiffOn_chartJ (x₀ : X) :
    ContDiffOn ℝ ∞ (chartJ J x₀) (extChartAt I₂ x₀).target := by
  have h1 := contMDiffOn_inCoordinates_J J x₀
  have h2 : ContMDiffOn 𝓘(ℝ, EM) I₂ ∞ (extChartAt I₂ x₀).symm (extChartAt I₂ x₀).target :=
    contMDiffOn_extChartAt_symm x₀
  have h3 := h1.comp h2 (fun y hy => by
    have := (extChartAt I₂ x₀).map_target hy
    simpa using this)
  exact contMDiffOn_iff_contDiffOn.mp h3

theorem chartJ_extChartAt_eq {x₀ x : X} (hx : x ∈ (chartAt EM x₀).source) :
    chartJ J x₀ (extChartAt I₂ x₀ x) =
      ContinuousLinearMap.inCoordinates EM (TangentSpace I₂) EM (TangentSpace I₂)
        x₀ x x₀ x (J x) := by
  have hx' : x ∈ (extChartAt I₂ x₀).source := by simpa using hx
  have hl : (extChartAt I₂ x₀).symm (extChartAt I₂ x₀ x) = x := (extChartAt I₂ x₀).left_inv hx'
  unfold chartJ
  exact congrArg (fun p : X => ContinuousLinearMap.inCoordinates EM (TangentSpace I₂) EM
    (TangentSpace I₂) x₀ p x₀ p (J p)) hl

/-- The chart reading of `J` conjugates `J` by the chart derivative. -/
theorem chartJ_extChartAt_apply {x₀ x : X} (hx : x ∈ (chartAt EM x₀).source) (v : EM) :
    chartJ J x₀ (extChartAt I₂ x₀ x) v =
      mfderiv I₂ I₂ (extChartAt I₂ x₀) x
        (J x (mfderiv[range I₂] (extChartAt I₂ x₀).symm (extChartAt I₂ x₀ x) v)) := by
  rw [chartJ_extChartAt_eq J hx]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.coe_comp, comp_apply]
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hx,
    TangentBundle.symmL_trivializationAt hx]
  rfl

/-- `chartJ` squares to `-1` on the chart target. -/
theorem chartJ_chartJ (hJ : ∀ x v, J x (J x v) = -v) {x₀ : X} {y : EM}
    (hy : y ∈ (extChartAt I₂ x₀).target) (v : EM) :
    chartJ J x₀ y (chartJ J x₀ y v) = -v := by
  set x := (extChartAt I₂ x₀).symm y
  have hx' : x ∈ (extChartAt I₂ x₀).source := (extChartAt I₂ x₀).map_target hy
  have hx : x ∈ (chartAt EM x₀).source := by simpa using hx'
  have hyx : extChartAt I₂ x₀ x = y := (extChartAt I₂ x₀).right_inv hy
  have hST := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I₂) hx'
  have hTS := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' (I := I₂) hx'
  rw [← hyx, chartJ_extChartAt_apply J hx, chartJ_extChartAt_apply J hx]
  set T : EM →L[ℝ] EM := mfderiv I₂ I₂ (extChartAt I₂ x₀) x
  set S : EM →L[ℝ] EM := mfderiv[range I₂] (extChartAt I₂ x₀).symm (extChartAt I₂ x₀ x)
  set Jx : EM →L[ℝ] EM := J x
  have hST' (u : EM) : S (T u) = u := congrArg (fun L : EM →L[ℝ] EM => L u) hST
  have hTS' (u : EM) : T (S u) = u := congrArg (fun L : EM →L[ℝ] EM => L u) hTS
  have hJx (u : EM) : Jx (Jx u) = -u := hJ x u
  change T (Jx (S (T (Jx (S v))))) = -v
  rw [hST', hJx, map_neg, hTS']

/-- The real Euclidean plane identified with `ℂ` (`e₀ ↦ 1`, `e₁ ↦ i`). -/
abbrev cplx : EM ≃ₗᵢ[ℝ] ℂ := chartComplexIso

/-- `J` read in the chart at `x₀`, on the complex plane. -/
def chartK (x₀ : X) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  ((cplx : EM ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv : EM →L[ℝ] ℂ).comp
    ((chartJ J x₀ (cplx.symm z)).comp
      ((cplx.symm : ℂ ≃ₗᵢ[ℝ] EM).toContinuousLinearEquiv : ℂ →L[ℝ] EM))

theorem chartK_apply (x₀ : X) (z w : ℂ) :
    chartK J x₀ z w = cplx (chartJ J x₀ (cplx.symm z) (cplx.symm w)) := rfl

theorem contDiffOn_chartK (x₀ : X) :
    ContDiffOn ℝ ∞ (chartK J x₀) (cplx.symm ⁻¹' (extChartAt I₂ x₀).target) := by
  have h : ContDiffOn ℝ ∞ (fun z => chartJ J x₀ (cplx.symm z))
      (cplx.symm ⁻¹' (extChartAt I₂ x₀).target) :=
    (contDiffOn_chartJ J x₀).comp
      (cplx.symm.toContinuousLinearEquiv.contDiff.contDiffOn) (fun z hz => hz)
  have hL : ContDiff ℝ ∞ (fun L : EM →L[ℝ] EM =>
      ((cplx : EM ≃ₗᵢ[ℝ] ℂ).toContinuousLinearEquiv : EM →L[ℝ] ℂ).comp
        (L.comp ((cplx.symm : ℂ ≃ₗᵢ[ℝ] EM).toContinuousLinearEquiv : ℂ →L[ℝ] EM))) := by
    exact (ContinuousLinearMap.compL ℝ ℂ EM ℂ (cplx.toContinuousLinearEquiv : EM →L[ℝ] ℂ)).contDiff.comp
      (((ContinuousLinearMap.compL ℝ ℂ EM EM).flip
        (cplx.symm.toContinuousLinearEquiv : ℂ →L[ℝ] EM)).contDiff)
  exact hL.comp_contDiffOn h

theorem chartK_chartK (hJ : ∀ x v, J x (J x v) = -v) {x₀ : X} {z : ℂ}
    (hz : z ∈ cplx.symm ⁻¹' (extChartAt I₂ x₀).target) (w : ℂ) :
    chartK J x₀ z (chartK J x₀ z w) = -w := by
  simp only [chartK_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [chartJ_chartJ J hJ hz, map_neg, LinearIsometryEquiv.apply_symm_apply]

/-- Inverse function theorem for a homeomorphism of the plane with injective derivative. -/
theorem contDiffAt_symm_of_injective {ζ : ℂ ≃ₜ ℂ} {w : ℂ} (h : ContDiffAt ℝ ∞ ζ w)
    (hinj : Injective (fderiv ℝ ζ w)) : ContDiffAt ℝ ∞ ζ.symm (ζ w) := by
  let L : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ ζ w).toLinearMap hinj).toContinuousLinearEquiv
  have hL : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ ζ w := by ext1 u; rfl
  have hd : HasFDerivAt (ζ.toOpenPartialHomeomorph : ℂ → ℂ) (L : ℂ →L[ℝ] ℂ)
      (ζ.toOpenPartialHomeomorph.symm (ζ w)) := by
    have e : ζ.toOpenPartialHomeomorph.symm (ζ w) = w := ζ.symm_apply_apply w
    rw [e, hL]
    exact (h.differentiableAt (by simp)).hasFDerivAt
  have := ζ.toOpenPartialHomeomorph.contDiffAt_symm (n := ∞) (mem_univ _) hd
    (by simpa using h)
  simpa using this

/-- The real derivative of a complex-valued function on `X`. -/
def crDeriv (f : X → ℂ) (x : X) : EM →L[ℝ] ℂ := mfderiv I₂ 𝓘(ℝ, ℂ) f x

variable {J} in
/-- A **Cauchy–Riemann chart** for `J`: a chart into `ℂ`, smooth with smooth inverse,
whose derivative satisfies `de ∘ J = i · de`. -/
structure IsCRChart (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (e : OpenPartialHomeomorph X ℂ) : Prop where
  contMDiffOn : ContMDiffOn I₂ 𝓘(ℝ, ℂ) ∞ e e.source
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℂ) I₂ ∞ e.symm e.target
  cr : ∀ x ∈ e.source, ∀ v : TangentSpace I₂ x,
    crDeriv e x (J x v) = Complex.I * crDeriv e x v

/-- **Local Cauchy–Riemann charts.** Every point of a smooth almost complex surface lies
in a Cauchy–Riemann chart. -/
theorem exists_crChart (hJ : ∀ x v, J x (J x v) = -v) (x₀ : X) :
    ∃ e : OpenPartialHomeomorph X ℂ, x₀ ∈ e.source ∧ IsCRChart J e := by
  set Ω : Set ℂ := cplx.symm ⁻¹' (extChartAt I₂ x₀).target
  have hΩ : IsOpen Ω := (isOpen_extChartAt_target x₀).preimage cplx.symm.continuous
  set c : ℂ := cplx (extChartAt I₂ x₀ x₀)
  have hc : c ∈ Ω := by
    simp only [Ω, c, mem_preimage, LinearIsometryEquiv.symm_apply_apply]
    exact mem_extChartAt_target x₀
  obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp hΩ c hc
  obtain ⟨s, hs, hsr, ζ, hζ1, hζ1', hζS, hζE⟩ := exists_crChart_planar hr
    ((contDiffOn_chartK J x₀).mono hrΩ) (fun z hz w => chartK_chartK J hJ (hrΩ hz) w)
  set ψ : EM ≃ₜ ℂ := cplx.toHomeomorph.trans ζ
  have hψ : ∀ y, ψ y = ζ (cplx y) := fun _ => rfl
  set V : Set EM := cplx ⁻¹' ball c s
  have hV : IsOpen V := isOpen_ball.preimage cplx.continuous
  set S : Set X := (chartAt EM x₀).source ∩ (chartAt EM x₀) ⁻¹' V
  have hS : IsOpen S := (chartAt EM x₀).continuousOn.isOpen_inter_preimage
    (chartAt EM x₀).open_source hV
  set e : OpenPartialHomeomorph X ℂ :=
    ((chartAt EM x₀).trans ψ.toOpenPartialHomeomorph).restrOpen S hS
  have he : ∀ x, e x = ζ (cplx (chartAt EM x₀ x)) := fun _ => rfl
  have he_symm : ∀ z, e.symm z = (chartAt EM x₀).symm (cplx.symm (ζ.symm z)) := fun _ => rfl
  have hsrc : ∀ x, x ∈ e.source ↔ x ∈ (chartAt EM x₀).source ∧ cplx (chartAt EM x₀ x) ∈ ball c s := by
    intro x
    simp only [e, S, V, OpenPartialHomeomorph.restrOpen_source,
      OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ, mem_inter_iff, mem_preimage]
    tauto
  have hball : ball c s ⊆ ball c r := ball_subset_ball hsr
  -- the planar map `y ↦ ζ (cplx y)` is smooth on `V`
  have hζV : ContDiffOn ℝ ∞ (fun y : EM => ζ (cplx y)) V :=
    hζS.comp cplx.toContinuousLinearEquiv.contDiff.contDiffOn (fun y hy => hy)
  refine ⟨e, (hsrc x₀).2 ⟨mem_chart_source EM x₀, by simp [c, hs]⟩,
    ⟨?_, ?_, ?_⟩⟩
  · -- smoothness of the chart
    have h1 : ContMDiffOn I₂ I₂ ∞ (chartAt EM x₀) (chartAt EM x₀).source := contMDiffOn_chart
    have h2 : ContMDiffOn 𝓘(ℝ, EM) 𝓘(ℝ, ℂ) ∞ (fun y : EM => ζ (cplx y)) V :=
      contMDiffOn_iff_contDiffOn.mpr hζV
    exact (h2.comp (h1.mono (fun x hx => ((hsrc x).1 hx).1))
      (fun x hx => ((hsrc x).1 hx).2)).congr (fun x _ => he x)
  · -- smoothness of the inverse
    intro z hz
    have hx := e.map_target hz
    have hzx : e (e.symm z) = z := e.right_inv hz
    obtain ⟨hxc, hxb⟩ := (hsrc _).1 hx
    set w := cplx (chartAt EM x₀ (e.symm z))
    have hzw : ζ w = z := by rw [← hzx, he]
    have hζw : ContDiffAt ℝ ∞ ζ w := hζS.contDiffAt (isOpen_ball.mem_nhds hxb)
    have hsym : ContDiffAt ℝ ∞ ζ.symm z := by
      rw [← hzw]; exact contDiffAt_symm_of_injective hζw (hζE w hxb).1
    have hplan : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EM) ∞ (fun z => cplx.symm (ζ.symm z)) z :=
      contMDiffAt_iff_contDiffAt.mpr
        (cplx.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z hsym)
    have hwt : cplx.symm (ζ.symm z) ∈ (chartAt EM x₀).target := by
      rw [← hzw, Homeomorph.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
      exact (chartAt EM x₀).map_source hxc
    have hch : ContMDiffAt I₂ I₂ ∞ (chartAt EM x₀).symm (cplx.symm (ζ.symm z)) :=
      contMDiffOn_chart_symm.contMDiffAt ((chartAt EM x₀).open_target.mem_nhds hwt)
    exact (hch.comp z hplan).contMDiffWithinAt.congr (fun z' _ => he_symm z') (he_symm z)
  · -- Cauchy–Riemann equations
    intro x hx (v : EM)
    obtain ⟨hxc, hxb⟩ := (hsrc x).1 hx
    have hx' : x ∈ (extChartAt I₂ x₀).source := by simpa using hxc
    set y := extChartAt I₂ x₀ x
    have hy : chartAt EM x₀ x = y := by simp [y]
    have hfun : (e : X → ℂ) = (fun y : EM => ζ (cplx y)) ∘ (extChartAt I₂ x₀) := by
      funext x'; simp [he]
    have hζy : DifferentiableAt ℝ (fun y : EM => ζ (cplx y)) y := by
      rw [← hy]
      exact (hζV.contDiffAt (hV.mem_nhds hxb)).differentiableAt (by simp)
    have hζd : DifferentiableAt ℝ ζ (cplx y) := by
      rw [← hy]
      exact (hζS.contDiffAt (isOpen_ball.mem_nhds hxb)).differentiableAt (by simp)
    have hcomp := mfderiv_comp (I := I₂) (I' := 𝓘(ℝ, EM)) (I'' := 𝓘(ℝ, ℂ)) x
      (g := fun y : EM => ζ (cplx y)) (f := extChartAt I₂ x₀)
      hζy.mdifferentiableAt (mdifferentiableAt_extChartAt hxc)
    have hD2 : fderiv ℝ (fun y : EM => ζ (cplx y)) y =
        (fderiv ℝ ζ (cplx y)).comp (cplx.toContinuousLinearEquiv : EM →L[ℝ] ℂ) := by
      have := hζd.hasFDerivAt.comp y cplx.toContinuousLinearEquiv.hasFDerivAt
      exact this.fderiv
    set T : EM →L[ℝ] EM := mfderiv I₂ I₂ (extChartAt I₂ x₀) x
    set Sd : EM →L[ℝ] EM := mfderiv[range I₂] (extChartAt I₂ x₀).symm (extChartAt I₂ x₀ x)
    have hST := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I₂) hx'
    have hST' (u : EM) : Sd (T u) = u := congrArg (fun L : EM →L[ℝ] EM => L u) hST
    set Jx : EM →L[ℝ] EM := J x
    have hJT : T (Jx v) = chartJ J x₀ y (T v) := by
      rw [chartJ_extChartAt_apply J hxc]
      change T (Jx v) = T (Jx (Sd (T v)))
      rw [hST']
    have hyb : cplx y ∈ ball c s := by rw [← hy]; exact hxb
    have hK := (hζE (cplx y) hyb).2 (cplx (T v))
    rw [chartK_apply, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] at hK
    have hval (u : EM) : crDeriv e x u = fderiv ℝ ζ (cplx y) (cplx (T u)) := by
      have h1 := congrArg (fun f : X → ℂ => crDeriv f x u) hfun
      rw [h1]
      unfold crDeriv
      rw [hcomp, mfderiv_eq_fderiv, hD2]
      rfl
    change crDeriv e x (Jx v) = Complex.I * crDeriv e x v
    rw [hval, hval]
    rw [hJT, hK]

end PLaplaceGenus.ComplexAtlas

#print axioms PLaplaceGenus.ComplexAtlas.contDiffOn_chartJ
#print axioms PLaplaceGenus.ComplexAtlas.exists_crChart
