import GNComplexAtlasStructure

/-!
# Gunning–Narasimhan E1: holomorphic functions on `CRSurface A` read on `X`

* `holomorphic_readout`: a holomorphic function on `CRSurface A` is a real smooth
  function on `X` whose derivative satisfies `dF ∘ J = i · dF`.
* `mdifferentiable_of_cr`: conversely, a real differentiable function on `X` satisfying
  `dF ∘ J = i · dF` is holomorphic on `CRSurface A`.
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

variable {e : OpenPartialHomeomorph X ℂ}

/-- The inverse of a Cauchy–Riemann chart intertwines `i` with `J`. -/
theorem mfderiv_symm_I_mul (he : IsCRChart J e) {z : ℂ} (hz : z ∈ e.target) (w : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) (Complex.I * w) =
      (J (e.symm z) : EM →L[ℝ] EM) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) w) := by
  set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z
  set Jx : EM →L[ℝ] EM := J (e.symm z)
  change S (Complex.I * w) = Jx (S w)
  have hTS : ∀ u, crDeriv e (e.symm z) (S u) = u := he.crDeriv_mfderiv_symm hz
  have hST : ∀ v, S (crDeriv e (e.symm z) v) = v := he.mfderiv_symm_crDeriv hz
  have hcr : crDeriv e (e.symm z) (Jx (S w)) = Complex.I * crDeriv e (e.symm z) (S w) :=
    he.cr _ (e.map_target hz) (S w)
  rw [hTS] at hcr
  rw [← hcr, hST]

end IsCRChart

variable (A : AlmostComplexStructure X)

/-- A holomorphic function on `CRSurface A`, read in the chart `crChartAt A x`, is
complex differentiable on the chart target. -/
theorem differentiableOn_comp_crChartAt_symm {F : CRSurface A → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (x : X) :
    DifferentiableOn ℂ (F ∘ (chartAt ℂ (toCRSurface A x)).symm)
      (chartAt ℂ (toCRSurface A x)).target := by
  intro z hz
  have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (toCRSurface A x)).symm z :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) hz
  have h2 := (hF _).comp z h1
  exact (mdifferentiableAt_iff_differentiableAt.mp h2).differentiableWithinAt

/-- **Holomorphic functions are real smooth Cauchy–Riemann functions on `X`.** -/
theorem holomorphic_readout {F : CRSurface A → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) :
    ContMDiff I₂ 𝓘(ℝ, ℂ) ∞ (F ∘ toCRSurface A) ∧
      ∀ (x : X) (v : EM), crDeriv (F ∘ toCRSurface A) x (A.toSection x v) =
        Complex.I * crDeriv (F ∘ toCRSurface A) x v := by
  have key : ∀ x : X, ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (F ∘ toCRSurface A) x ∧
      ∀ v : EM, crDeriv (F ∘ toCRSurface A) x (A.toSection x v) =
        Complex.I * crDeriv (F ∘ toCRSurface A) x v := by
    intro x
    set c := chartAt ℂ (toCRSurface A x)
    set e := crChartAt A x
    have he : IsCRChart A.toSection e := isCRChart_crChartAt A x
    have hce : (c : CRSurface A → ℂ) = (e : X → ℂ) := rfl
    have hx : x ∈ e.source := mem_crChartAt_source A x
    have hzt : e x ∈ c.target := e.map_source hx
    set g : ℂ → ℂ := F ∘ c.symm
    have hg : DifferentiableOn ℂ g c.target := differentiableOn_comp_crChartAt_symm A hF x
    have hgc : ContDiffOn ℝ ∞ g c.target :=
      (hg.contDiffOn c.open_target).restrict_scalars ℝ
    have hgat : DifferentiableAt ℂ g (e x) := hg.differentiableAt (c.open_target.mem_nhds hzt)
    have heq : (g ∘ e) =ᶠ[𝓝 x] (F ∘ toCRSurface A) := by
      filter_upwards [e.open_source.mem_nhds hx] with y hy
      simp only [g, comp_apply]
      congr 1
      exact c.left_inv hy
    have hge : ContMDiffOn I₂ 𝓘(ℝ, ℂ) ∞ (g ∘ e) e.source :=
      (contMDiffOn_iff_contDiffOn.mpr hgc).comp he.contMDiffOn (fun y hy => e.map_source hy)
    refine ⟨(hge.contMDiffAt (e.open_source.mem_nhds hx)).congr_of_eventuallyEq heq.symm,
      fun v => ?_⟩
    have hgdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (e x) :=
      (hgat.restrictScalars ℝ).mdifferentiableAt
    have hcomp := mfderiv_comp (I := I₂) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) x hgdiff
      (he.mdifferentiableAt hx)
    have hD : fderiv ℝ g (e x) = (fderiv ℂ g (e x)).restrictScalars ℝ :=
      (hgat.hasFDerivAt.restrictScalars ℝ).fderiv
    have hval (u : EM) : crDeriv (F ∘ toCRSurface A) x u =
        fderiv ℂ g (e x) (crDeriv e x u) := by
      unfold crDeriv
      rw [heq.symm.mfderiv_eq]
      change (mfderiv I₂ 𝓘(ℝ, ℂ) (g ∘ e) x : EM →L[ℝ] ℂ) u = _
      rw [hcomp, mfderiv_eq_fderiv, hD]
      rfl
    set Jx : EM →L[ℝ] EM := A.toSection x
    have hcrx : crDeriv e x (Jx v) = Complex.I * crDeriv e x v := he.cr x hx v
    change crDeriv (F ∘ toCRSurface A) x (Jx v) = Complex.I * crDeriv (F ∘ toCRSurface A) x v
    rw [hval, hval, hcrx]
    have := (fderiv ℂ g (e x)).map_smul Complex.I (crDeriv e x v)
    simpa only [smul_eq_mul] using this
  exact ⟨fun x => (key x).1, fun x => (key x).2⟩

/-- **Cauchy–Riemann functions on `X` are holomorphic on `CRSurface A`.** -/
theorem mdifferentiable_of_cr {f : X → ℂ} (hf : MDifferentiable I₂ 𝓘(ℝ, ℂ) f)
    (hcr : ∀ (x : X) (v : EM), crDeriv f x (A.toSection x v) = Complex.I * crDeriv f x v) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f ∘ (toCRSurface A).symm) := by
  intro p
  set c := chartAt ℂ p
  set e := crChartAt A p
  have he : IsCRChart A.toSection e := isCRChart_crChartAt A p
  have hp : p ∈ c.source := mem_chart_source ℂ p
  have hz : c p ∈ c.target := c.map_source hp
  set g : ℂ → ℂ := f ∘ e.symm
  -- `g` is real differentiable near `c p` with complex-linear derivative
  have hgd : ∀ z ∈ c.target, DifferentiableAt ℂ g z := by
    intro z hzt
    have h1 := he.mdifferentiableAt_symm hzt
    have h2 := (hf (e.symm z)).comp z h1
    have hdr : DifferentiableAt ℝ g z := mdifferentiableAt_iff_differentiableAt.mp h2
    have hcomp := mfderiv_comp z (hf (e.symm z)) h1
    have hval (u : ℂ) : fderiv ℝ g z u =
        crDeriv f (e.symm z) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) u) := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp
      rw [mfderiv_eq_fderiv] at this
      exact this
    have hI : fderiv ℝ g z Complex.I = Complex.I • fderiv ℝ g z 1 := by
      rw [hval, hval, smul_eq_mul]
      set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z
      set Jz : EM →L[ℝ] EM := A.toSection (e.symm z)
      have h : S Complex.I = Jz (S 1) := by
        have := he.mfderiv_symm_I_mul hzt 1
        rw [mul_one] at this
        exact this
      have hcr' : crDeriv f (e.symm z) (Jz (S 1)) = Complex.I * crDeriv f (e.symm z) (S 1) :=
        hcr _ _
      change crDeriv f (e.symm z) (S Complex.I) = Complex.I * crDeriv f (e.symm z) (S 1)
      rw [h, hcr']
    let K := (fderiv ℝ g z).complexOfReal hI
    have hK : K.restrictScalars ℝ = fderiv ℝ g z := rfl
    exact (hasFDerivAt_of_restrictScalars ℝ hdr.hasFDerivAt hK).differentiableAt
  have hgat := hgd (c p) hz
  have heq : (g ∘ c) =ᶠ[𝓝 p] (f ∘ (toCRSurface A).symm) := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    simp only [g, comp_apply]
    congr 1
    exact c.left_inv hq
  have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c p := mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hp
  have hgm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (c p) := hgat.mdifferentiableAt
  have := hgm.comp p hc
  exact this.congr_of_eventuallyEq heq.symm

end PLaplaceGenus.ComplexAtlas

#print axioms PLaplaceGenus.ComplexAtlas.holomorphic_readout
#print axioms PLaplaceGenus.ComplexAtlas.mdifferentiable_of_cr
