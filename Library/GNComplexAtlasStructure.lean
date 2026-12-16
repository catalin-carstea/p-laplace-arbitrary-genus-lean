import GNComplexAtlasHolomorphic

/-!
# Gunning–Narasimhan E1: the Riemann surface of a smooth almost complex surface

For a smooth almost complex structure `A` on a boundaryless smooth surface `X`
(modelled on `EuclideanSpace ℝ (Fin 2)`), `CRSurface A` is `X` with the maximal atlas
of Cauchy–Riemann charts of `A`. It is a complex manifold (`IsManifold 𝓘(ℂ) ω`), also
a real smooth manifold with model `𝓘(ℝ, ℂ)`, and the identity `X ≃ₜ CRSurface A` is a
diffeomorphism whose derivative intertwines `A` with multiplication by `i`.
-/

open Set Function Metric Topology Bundle Filter
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace PLaplaceGenus.ComplexAtlas

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

variable (X) in
/-- A smooth almost complex structure on a surface: a smooth section `J` of `End(TX)`
with `J ∘ J = -1`. -/
structure AlmostComplexStructure where
  /-- The endomorphism field. -/
  toSection : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
    (fun x : X ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)
  /-- `J ∘ J = -1`. -/
  sq : ∀ x v, toSection x (toSection x v) = -v

variable (A : AlmostComplexStructure X)

/-- A chosen Cauchy–Riemann chart at each point. -/
def crChartAt (x : X) : OpenPartialHomeomorph X ℂ :=
  Classical.choose (exists_crChart A.toSection A.sq x)

theorem mem_crChartAt_source (x : X) : x ∈ (crChartAt A x).source :=
  (Classical.choose_spec (exists_crChart A.toSection A.sq x)).1

theorem isCRChart_crChartAt (x : X) : IsCRChart A.toSection (crChartAt A x) :=
  (Classical.choose_spec (exists_crChart A.toSection A.sq x)).2

/-- `X` with the complex structure of its Cauchy–Riemann charts (a type synonym). -/
@[nolint unusedArguments]
def CRSurface (_A : AlmostComplexStructure X) : Type _ := X

instance : TopologicalSpace (CRSurface A) := inferInstanceAs (TopologicalSpace X)

/-- The identity of the underlying spaces. -/
def toCRSurface : X ≃ₜ CRSurface A := Homeomorph.refl X

@[simp] theorem toCRSurface_apply (x : X) : (toCRSurface A x : X) = x := rfl

@[simp] theorem toCRSurface_symm_apply (p : CRSurface A) : ((toCRSurface A).symm p : X) = p :=
  rfl

/-- Charts of `CRSurface A` are charts of `X`. -/
def chartOf (e : OpenPartialHomeomorph (CRSurface A) ℂ) : OpenPartialHomeomorph X ℂ := e

instance : ChartedSpace ℂ (CRSurface A) where
  atlas := {e | IsCRChart A.toSection (chartOf A e)}
  chartAt x := crChartAt (X := X) A x
  mem_chart_source x := mem_crChartAt_source (X := X) A x
  chart_mem_atlas x := isCRChart_crChartAt (X := X) A x

theorem isCRChart_of_mem_atlas {e : OpenPartialHomeomorph (CRSurface A) ℂ}
    (he : e ∈ atlas ℂ (CRSurface A)) : IsCRChart A.toSection (chartOf A e) := he

theorem chartAt_eq (p : CRSurface A) : chartOf A (chartAt ℂ p) = crChartAt (X := X) A p := rfl

/-- **The complex structure.** The Cauchy–Riemann charts form a holomorphic atlas. -/
instance isManifold_complex : IsManifold 𝓘(ℂ) ω (CRSurface A) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (isCRChart_of_mem_atlas A he).differentiableOn_trans (isCRChart_of_mem_atlas A he')
  simp only [modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
  rw [OpenPartialHomeomorph.coe_trans]
  exact h.contDiffOn (e.symm ≫ₕ e').open_source

/-- The underlying real smooth structure of the complex atlas. -/
instance isManifold_real : IsManifold 𝓘(ℝ, ℂ) ∞ (CRSurface A) := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  have h := (isCRChart_of_mem_atlas A he).contDiffOn_trans (isCRChart_of_mem_atlas A he')
  simp only [modelWithCornersSelf_coe, range_id, preimage_id, inter_univ,
    modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id]
  rw [OpenPartialHomeomorph.coe_trans]
  exact h

/-- The identity `CRSurface A → X` is smooth. -/
theorem contMDiff_toCRSurface_symm :
    ContMDiff 𝓘(ℝ, ℂ) I₂ ∞ (toCRSurface A).symm := by
  intro p
  set e := chartAt ℂ p
  have he := isCRChart_crChartAt A p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e e.source := contMDiffOn_chart
  have h2 := he.contMDiffOn_symm.comp h1 (fun q hq => e.map_source hq)
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) I₂ ∞ ((crChartAt A p).symm ∘ e) p :=
    h2.contMDiffAt (e.open_source.mem_nhds hp)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hp] with q hq
  exact (e.left_inv hq).symm

/-- The identity `X → CRSurface A` is smooth. -/
theorem contMDiff_toCRSurface :
    ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ (toCRSurface A) := by
  intro x
  set e := crChartAt A x
  have he := isCRChart_crChartAt A x
  have hx : x ∈ e.source := mem_crChartAt_source A x
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (chartAt ℂ (toCRSurface A x)).symm
      (chartAt ℂ (toCRSurface A x)).target := contMDiffOn_chart_symm
  have h2 := h1.comp he.contMDiffOn (fun q hq => e.map_source hq)
  have h3 := h2.contMDiffAt (e.open_source.mem_nhds hx)
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with q hq
  exact (e.left_inv hq).symm

/-- **Compatibility with `J`.** The derivative of the identity `CRSurface A → X`
intertwines multiplication by `i` with `J`. -/
theorem mfderiv_toCRSurface_symm_I_mul (p : CRSurface A) (w : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) I₂ (toCRSurface A).symm p : ℂ →L[ℝ] EM) (Complex.I * w) =
      A.toSection p ((mfderiv 𝓘(ℝ, ℂ) I₂ (toCRSurface A).symm p : ℂ →L[ℝ] EM) w) := by
  set e := chartAt ℂ p
  have he : IsCRChart A.toSection (crChartAt A p) := isCRChart_crChartAt A p
  have hp : p ∈ e.source := mem_chart_source ℂ p
  have hz : e p ∈ e.target := e.map_source hp
  have hep : e.symm (e p) = p := e.left_inv hp
  -- the identity agrees with `e.symm ∘ e` near `p`
  have heq : ((crChartAt A p).symm ∘ e) =ᶠ[𝓝 p] (toCRSurface A).symm := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    exact e.left_inv hq
  have hsymm : MDifferentiableAt 𝓘(ℝ, ℂ) I₂ (crChartAt A p).symm (e p) :=
    he.mdifferentiableAt_symm hz
  have hcomp := mfderiv_comp p hsymm
    ((contMDiffAt_of_mem_maximalAtlas (n := ∞) (IsManifold.chart_mem_maximalAtlas p)
      hp).mdifferentiableAt (by simp))
  have hself : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e p = ContinuousLinearMap.id ℝ ℂ := by
    have := mfderiv_extChartAt_self (I := 𝓘(ℝ, ℂ)) (x := p)
    simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv] at this
    exact this
  set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ (crChartAt A p).symm (e p)
  set Jx : EM →L[ℝ] EM := A.toSection ((crChartAt A p).symm (e p))
  have hD (u : ℂ) : (mfderiv 𝓘(ℝ, ℂ) I₂ (toCRSurface A).symm p : ℂ →L[ℝ] EM) u = S u := by
    rw [heq.symm.mfderiv_eq]
    change (mfderiv 𝓘(ℝ, ℂ) I₂ ((crChartAt A p).symm ∘ e) p : ℂ →L[ℝ] EM) u = S u
    rw [hcomp, hself]
    rfl
  rw [hD, hD]
  have hTS : ∀ u, crDeriv (crChartAt A p) ((crChartAt A p).symm (e p)) (S u) = u :=
    he.crDeriv_mfderiv_symm hz
  have hST : ∀ v, S (crDeriv (crChartAt A p) ((crChartAt A p).symm (e p)) v) = v :=
    he.mfderiv_symm_crDeriv hz
  have hx : (crChartAt A p).symm (e p) ∈ (crChartAt A p).source := (crChartAt A p).map_target hz
  have hcr : crDeriv (crChartAt A p) ((crChartAt A p).symm (e p)) (Jx (S w)) =
      Complex.I * crDeriv (crChartAt A p) ((crChartAt A p).symm (e p)) (S w) :=
    he.cr _ hx (S w)
  rw [hTS] at hcr
  rw [← hcr, hST]
  change Jx (S w) = A.toSection p (S w)
  exact @congrArg X EM _ _ (fun q => A.toSection q (S w)) hep

end PLaplaceGenus.ComplexAtlas

#print axioms PLaplaceGenus.ComplexAtlas.isManifold_complex
#print axioms PLaplaceGenus.ComplexAtlas.contMDiff_toCRSurface
#print axioms PLaplaceGenus.ComplexAtlas.contMDiff_toCRSurface_symm
#print axioms PLaplaceGenus.ComplexAtlas.mfderiv_toCRSurface_symm_I_mul
