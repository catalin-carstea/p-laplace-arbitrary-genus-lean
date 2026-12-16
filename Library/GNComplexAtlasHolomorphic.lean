import GNComplexAtlasChart
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars

/-!
# Gunning–Narasimhan E1: transitions of Cauchy–Riemann charts are holomorphic

Two Cauchy–Riemann charts for the same almost complex structure `J` differ by a map
whose real derivative commutes with multiplication by `i`, hence by a complex
differentiable map on the (open) overlap.
-/

open Set Function Metric Topology Bundle Filter
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace PLaplaceGenus.ComplexAtlas

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]
  {J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
    (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)}

namespace IsCRChart

variable {e e' : OpenPartialHomeomorph X ℂ}

theorem contMDiffOn_trans (he : IsCRChart J e) (he' : IsCRChart J e') :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  refine he'.contMDiffOn.comp (he.contMDiffOn_symm.mono fun z hz => ?_) fun z hz => ?_
  · rw [OpenPartialHomeomorph.trans_source] at hz
    exact hz.1
  · rw [OpenPartialHomeomorph.trans_source] at hz
    exact hz.2

/-- Transitions between Cauchy–Riemann charts are real smooth. -/
theorem contDiffOn_trans (he : IsCRChart J e) (he' : IsCRChart J e') :
    ContDiffOn ℝ ∞ (e' ∘ e.symm) (e.symm ≫ₕ e').source :=
  contMDiffOn_iff_contDiffOn.mp (he.contMDiffOn_trans he')

theorem mdifferentiableAt (he : IsCRChart J e) {x : X} (hx : x ∈ e.source) :
    MDifferentiableAt I₂ 𝓘(ℝ, ℂ) e x :=
  (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp)

theorem mdifferentiableAt_symm (he : IsCRChart J e) {z : ℂ} (hz : z ∈ e.target) :
    MDifferentiableAt 𝓘(ℝ, ℂ) I₂ e.symm z :=
  (he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hz)).mdifferentiableAt (by simp)

/-- The derivative of the inverse chart is a right inverse of the chart derivative. -/
theorem crDeriv_mfderiv_symm (he : IsCRChart J e) {z : ℂ} (hz : z ∈ e.target) (w : ℂ) :
    crDeriv e (e.symm z) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) w) = w := by
  have hx : e.symm z ∈ e.source := e.map_target hz
  have hcomp := mfderiv_comp z (he.mdifferentiableAt hx) (he.mdifferentiableAt_symm hz)
  have hid : (e ∘ e.symm) =ᶠ[𝓝 z] id :=
    Filter.eventuallyEq_of_mem (e.open_target.mem_nhds hz) fun z' hz' => e.right_inv hz'
  have h := hid.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
  rw [hcomp, mfderiv_id] at h
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h

/-- The derivative of the inverse chart is a left inverse of the chart derivative. -/
theorem mfderiv_symm_crDeriv (he : IsCRChart J e) {z : ℂ} (hz : z ∈ e.target) (v : EM) :
    (mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) (crDeriv e (e.symm z) v) = v := by
  have hx : e.symm z ∈ e.source := e.map_target hz
  have hez : e (e.symm z) = z := e.right_inv hz
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℂ) I₂ e.symm (e (e.symm z)) := by
    rw [hez]; exact he.mdifferentiableAt_symm hz
  have hcomp := mfderiv_comp (e.symm z) hsymm (he.mdifferentiableAt hx)
  have hid : (e.symm ∘ e) =ᶠ[𝓝 (e.symm z)] id :=
    Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hx) fun x' hx' => e.left_inv hx'
  have h := hid.mfderiv_eq (I := I₂) (I' := I₂)
  rw [hcomp, mfderiv_id] at h
  have h' := congrArg (fun L : EM →L[ℝ] EM => L v) h
  simp only [comp_apply] at h'
  rw [hez] at h'
  exact h'

/-- The real derivative of a transition between Cauchy–Riemann charts commutes with
multiplication by `i`. -/
theorem fderiv_trans_I_mul (he : IsCRChart J e) (he' : IsCRChart J e') {z : ℂ}
    (hz : z ∈ (e.symm ≫ₕ e').source) (w : ℂ) :
    fderiv ℝ (e' ∘ e.symm) z (Complex.I * w) = Complex.I * fderiv ℝ (e' ∘ e.symm) z w := by
  rw [OpenPartialHomeomorph.trans_source] at hz
  obtain ⟨hzt, hz'⟩ := hz
  have hx : e.symm z ∈ e.source := e.map_target hzt
  have hcomp := mfderiv_comp z (he'.mdifferentiableAt hz') (he.mdifferentiableAt_symm hzt)
  set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z
  set T' : EM →L[ℝ] ℂ := crDeriv e' (e.symm z)
  set Jx : EM →L[ℝ] EM := J (e.symm z)
  have hf (u : ℂ) : fderiv ℝ (e' ∘ e.symm) z u = T' (S u) := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp
    rw [mfderiv_eq_fderiv] at this
    exact this
  rw [hf, hf]
  have hTS : ∀ u, crDeriv e (e.symm z) (S u) = u := he.crDeriv_mfderiv_symm hzt
  have hST : ∀ v, S (crDeriv e (e.symm z) v) = v := he.mfderiv_symm_crDeriv hzt
  have hcr : crDeriv e (e.symm z) (Jx (S w)) = Complex.I * crDeriv e (e.symm z) (S w) :=
    he.cr _ hx (S w)
  rw [hTS] at hcr
  have hS : S (Complex.I * w) = Jx (S w) := by
    rw [← hcr]; exact (hST _)
  rw [hS]
  exact he'.cr _ hz' (S w)

/-- **Holomorphic transitions.** Transitions between Cauchy–Riemann charts for the same
almost complex structure are complex differentiable on their open domain. -/
theorem differentiableOn_trans (he : IsCRChart J e) (he' : IsCRChart J e') :
    DifferentiableOn ℂ (e' ∘ e.symm) (e.symm ≫ₕ e').source := by
  intro z hz
  have hO : IsOpen (e.symm ≫ₕ e').source := (e.symm ≫ₕ e').open_source
  have hd : DifferentiableAt ℝ (e' ∘ e.symm) z :=
    ((he.contDiffOn_trans he').contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  set D := fderiv ℝ (e' ∘ e.symm) z
  have hDI : D Complex.I = Complex.I • D 1 := by
    have := he.fderiv_trans_I_mul he' hz 1
    simpa using this
  let K := D.complexOfReal hDI
  have hK : K.restrictScalars ℝ = D := rfl
  exact (hasFDerivAt_of_restrictScalars ℝ hd.hasFDerivAt hK).differentiableAt.differentiableWithinAt

end IsCRChart

end PLaplaceGenus.ComplexAtlas

#print axioms PLaplaceGenus.ComplexAtlas.IsCRChart.differentiableOn_trans
