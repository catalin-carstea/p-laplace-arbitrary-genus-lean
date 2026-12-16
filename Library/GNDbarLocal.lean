import GNComplexAtlasFunctions
import GNNonvanishingDbar
import TauCeti.Analysis.Complex.Wirtinger.DolbeaultLemma
import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Local `∂̄`-solutions and holomorphy in Cauchy–Riemann charts

On a smooth surface `X` with an almost complex structure `A` (`J = A.toSection`, `J² = -1`):

* `cr_of_dbar_eq_zero`: `∂̄u = 0` at a point is the Cauchy–Riemann equation `du ∘ J = i du`.
* `mdifferentiableAt_of_crAt`: a real differentiable function whose differential at `p` is
  complex linear for `J` is holomorphic at `p` on the Riemann surface `CRSurface A`
  (pointwise form of `ComplexAtlas.mdifferentiable_of_cr`).
* `contMDiffAt_of_cr_on`: a function real differentiable and Cauchy–Riemann on an open set is
  holomorphic (`C^ω` for `𝓘(ℂ)`) on `CRSurface A` at each point of that set.
* `exists_dbar_eq_on_chart`: in a Cauchy–Riemann chart `e`, every smooth `(0,1)`-form `β` is
  `∂̄u` on `e.source` for a function `u` smooth on `e.source`. The form is read in the chart as
  `f w = β_{e⁻¹ w}(d(e⁻¹)_w 1)` (smooth, being the pullback `(e⁻¹)^*β` evaluated on `1`), and
  `u = g ∘ e` with `\bar∂ g = f` on `e.target` by the Dolbeault lemma on open subsets of the plane
  (`IsOpen.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq`).
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology ComplexConjugate

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNDbar

open PLaplaceGenus.ComplexAtlas PLaplaceGenus.GNIntegrate PLaplaceGenus.GNIntegrate.GNNonvanishing

/-- For a real linear `L : ℂ → ℂ`, `(L a + i L (i a)) / 2 = ā (L 1 + i L i) / 2`. -/
theorem antilinear_part_apply (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    (L a + Complex.I * L (Complex.I * a)) / 2 =
      conj a * ((L 1 + Complex.I * L Complex.I) / 2) := by
  set r : ℝ := a.re
  set t : ℝ := a.im
  have ha : a = r • (1 : ℂ) + t • Complex.I := by
    apply Complex.ext <;> simp [r, t]
  have hIa : Complex.I * a = r • Complex.I - t • (1 : ℂ) := by
    apply Complex.ext <;> simp [r, t]
  have hc : conj a = (r : ℂ) - (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [r, t]
  have h1 : L a = (r : ℂ) * L 1 + (t : ℂ) * L Complex.I := by
    conv_lhs => rw [ha]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have h2 : L (Complex.I * a) = (r : ℂ) * L Complex.I - (t : ℂ) * L 1 := by
    rw [hIa, map_sub, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [h1, h2, hc]
  ring_nf
  rw [Complex.I_sq]
  ring

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

omit [IsManifold I₂ ∞ X] in
/-- `∂̄u = 0` at `q` is the Cauchy–Riemann equation at `q`. -/
theorem cr_of_dbar_eq_zero {Jf : X → EM →L[ℝ] EM} {u : X → ℂ} {q : X}
    (h : ∀ v, dbar Jf u q v = 0) (v : EM) :
    cDeriv (I := I₂) u q (Jf q v) = Complex.I * cDeriv (I := I₂) u q v := by
  have hv := h v
  rw [dbar, div_eq_zero_iff] at hv
  rcases hv with hv | hv
  · linear_combination (-Complex.I) * hv + (cDeriv (I := I₂) u q (Jf q v)) * Complex.I_sq
  · norm_num at hv

variable (A : AlmostComplexStructure X)

instance isManifold_crSurface_one : IsManifold 𝓘(ℂ) 1 (CRSurface A) :=
  IsManifold.of_le (n := ω) (by simp)

/-- **Pointwise Cauchy–Riemann functions are holomorphic at the point.** -/
theorem mdifferentiableAt_of_crAt {f : X → ℂ} (p : CRSurface A)
    (hf : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) f ((toCRSurface A).symm p))
    (hcr : ∀ v : EM, crDeriv f ((toCRSurface A).symm p) (A.toSection ((toCRSurface A).symm p) v) =
      Complex.I * crDeriv f ((toCRSurface A).symm p) v) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ (toCRSurface A).symm) p := by
  set c := chartAt ℂ p
  set e := crChartAt A p
  have he : IsCRChart A.toSection e := isCRChart_crChartAt A p
  have hp : p ∈ c.source := mem_chart_source ℂ p
  have hz : c p ∈ c.target := c.map_source hp
  set g : ℂ → ℂ := f ∘ e.symm
  set z := c p
  have hzt : z ∈ e.target := hz
  have hez : e.symm z = (toCRSurface A).symm p := c.left_inv hp
  have hgat : DifferentiableAt ℂ g z := by
    have h1 := he.mdifferentiableAt_symm hzt
    have hf' : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) f (e.symm z) := by rw [hez]; exact hf
    have h2 := hf'.comp z h1
    have hdr : DifferentiableAt ℝ g z := mdifferentiableAt_iff_differentiableAt.mp h2
    have hcomp := mfderiv_comp z hf' h1
    have hval (u : ℂ) : fderiv ℝ g z u =
        crDeriv f (e.symm z) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z : ℂ →L[ℝ] EM) u) := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L u) hcomp
      rw [mfderiv_eq_fderiv] at this
      exact this
    have hI : fderiv ℝ g z Complex.I = Complex.I • fderiv ℝ g z 1 := by
      rw [hval, hval, smul_eq_mul]
      set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z
      have h : S Complex.I = A.toSection (e.symm z) (S 1) := by
        have := he.mfderiv_symm_I_mul hzt 1
        rw [mul_one] at this
        exact this
      have hcr' := hcr (S 1)
      rw [← hez] at hcr'
      change crDeriv f (e.symm z) (S Complex.I) = Complex.I * crDeriv f (e.symm z) (S 1)
      rw [h, hcr']
    let K := (fderiv ℝ g z).complexOfReal hI
    have hK : K.restrictScalars ℝ = fderiv ℝ g z := rfl
    exact (hasFDerivAt_of_restrictScalars ℝ hdr.hasFDerivAt hK).differentiableAt
  have heq : (g ∘ c) =ᶠ[𝓝 p] (f ∘ (toCRSurface A).symm) := by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    simp only [g, comp_apply]
    congr 1
    exact c.left_inv hq
  have hc : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c p := mdifferentiableAt_atlas (chart_mem_atlas ℂ p) hp
  have hgm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (c p) := hgat.mdifferentiableAt
  exact (hgm.comp p hc).congr_of_eventuallyEq heq.symm

/-- **Cauchy–Riemann functions on an open set are holomorphic there.** -/
theorem contMDiffAt_of_cr_on {f : X → ℂ} {W : Set X} (hW : IsOpen W)
    (hf : ∀ y ∈ W, MDifferentiableAt I₂ 𝓘(ℝ, ℂ) f y)
    (hcr : ∀ y ∈ W, ∀ v : EM, crDeriv f y (A.toSection y v) = Complex.I * crDeriv f y v)
    {z : X} (hz : z ∈ W) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (f ∘ (toCRSurface A).symm) (toCRSurface A z) := by
  rw [contMDiffAt_iff_eventually_mdifferentiableAt (by simp)]
  have hW' : IsOpen ((toCRSurface A).symm ⁻¹' W) := hW.preimage (toCRSurface A).symm.continuous
  filter_upwards [hW'.mem_nhds (show (toCRSurface A).symm (toCRSurface A z) ∈ W by simpa)]
    with p hp
  exact mdifferentiableAt_of_crAt A p (hf _ hp) (hcr _ hp)

/-- **Local `∂̄`-solutions in a Cauchy–Riemann chart.** -/
theorem exists_dbar_eq_on_chart {e : OpenPartialHomeomorph X ℂ} (he : IsCRChart A.toSection e)
    {β : RoughForm I₂ X ℂ 1} (hβ : IsSmoothForm I₂ ∞ β)
    (h01 : IsTypeZeroOne (fun q => (A.toSection q : EM →L[ℝ] EM)) β) :
    ∃ u : X → ℂ, ContMDiffOn I₂ 𝓘(ℝ, ℂ) ∞ u e.source ∧
      ∀ q ∈ e.source, ∀ v, dbar (fun q => (A.toSection q : EM →L[ℝ] EM)) u q v = ev1 β q v := by
  set f : ℂ → ℂ := fun w => ev1 β (e.symm w) ((mfderiv 𝓘(ℝ, ℂ) I₂ e.symm w : ℂ →L[ℝ] EM) (1 : ℂ))
    with hfdef
  -- the coefficient of `β` in the chart is smooth on the chart target
  have hf : ContDiffOn ℝ (⊤ : ℕ∞) f e.target := by
    intro w hw
    have hsymm : ContMDiffAt 𝓘(ℝ, ℂ) I₂ ∞ e.symm w :=
      he.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hw)
    have hpb := (hβ.contMDiff (e.symm w)).mpullback_form hsymm (by simp)
    have hcd := RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
      (s := univ) hpb.contMDiffWithinAt
    replace hcd := hcd.contDiffAt Filter.univ_mem
    have hev := ((ContinuousAlternatingMap.apply ℝ ℂ ℂ ![(1 : ℂ)]).contDiff.contDiffAt).comp w hcd
    refine (hev.congr_of_eventuallyEq ?_).contDiffWithinAt
    exact Eventually.of_forall fun w' => by
      change β (e.symm w') ![(mfderiv 𝓘(ℝ, ℂ) I₂ e.symm w' : ℂ →L[ℝ] EM) (1 : ℂ)] =
        ((mpullback 𝓘(ℝ, ℂ) I₂ e.symm β) w') ![(1 : ℂ)]
      rw [mpullback_apply]
      congr 1
      funext i
      fin_cases i
      rfl
  obtain ⟨g, hg, hgf⟩ :=
    e.open_target.exists_contDiffOn_conjWirtingerDeriv_apply_one_eq (n := (⊤ : ℕ∞)) le_top hf
  refine ⟨g ∘ e, (contMDiffOn_iff_contDiffOn.mpr hg).comp he.contMDiffOn
    (fun y hy => e.map_source hy), fun q hq v => ?_⟩
  set Jq : EM →L[ℝ] EM := A.toSection q
  set z := e q with hzdef
  have hz : z ∈ e.target := e.map_source hq
  have hqz : e.symm z = q := e.left_inv hq
  have hgz : ContDiffAt ℝ (⊤ : ℕ∞) g z := hg.contDiffAt (e.open_target.mem_nhds hz)
  have hgdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z :=
    (hgz.differentiableAt (by simp)).mdifferentiableAt
  set T : EM →L[ℝ] ℂ := crDeriv e q
  set L : ℂ →L[ℝ] ℂ := fderiv ℝ g z
  have hcomp := mfderiv_comp (I := I₂) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) q hgdiff
    (he.mdifferentiableAt hq)
  have hval (w : EM) : cDeriv (I := I₂) (g ∘ e) q w = L (T w) := by
    have := congrArg (fun L : EM →L[ℝ] ℂ => L w) hcomp
    rw [mfderiv_eq_fderiv] at this
    exact this
  have hTJ : T (Jq v) = Complex.I * T v := he.cr q hq v
  -- left side: `∂̄(g ∘ e) v = conj (T v) · \bar∂ g`
  have hlhs : dbar (fun q => (A.toSection q : EM →L[ℝ] EM)) (g ∘ e) q v =
      conj (T v) * f z := by
    change (cDeriv (I := I₂) (g ∘ e) q v + Complex.I * cDeriv (I := I₂) (g ∘ e) q (Jq v)) / 2 = _
    rw [hval, hval, hTJ, antilinear_part_apply, ← hgf z hz, conjWirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one]
    ring
  -- right side: `β v = conj (T v) · β (S 1)` for the inverse derivative `S`
  set S : ℂ →L[ℝ] EM := mfderiv 𝓘(ℝ, ℂ) I₂ e.symm z
  have hS : S Complex.I = Jq (S 1) := by
    have := he.mfderiv_symm_I_mul hz 1
    rw [mul_one, hqz] at this
    exact this
  have hST : S (T v) = v := by
    have := he.mfderiv_symm_crDeriv hz v
    rwa [hqz] at this
  have hrhs : ev1 β q v = conj (T v) * f z := by
    have ha : T v = ((T v).re : ℝ) • (1 : ℂ) + ((T v).im : ℝ) • Complex.I := by
      apply Complex.ext <;> simp
    have hlin : ev1 β q (S (T v)) =
        ((T v).re : ℝ) • ev1 β q (S 1) + ((T v).im : ℝ) • ev1 β q (S Complex.I) := by
      conv_lhs => rw [ha]
      rw [map_add, map_smul, map_smul, ← ev1Lin_apply, map_add, map_smul, map_smul,
        ev1Lin_apply, ev1Lin_apply]
    have hfz : f z = ev1 β q (S 1) := by
      simp only [f, hqz]
      rfl
    rw [← hST, hlin, hS, h01 q (S 1), hST, hfz]
    conv_rhs => rw [ha]
    simp only [Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, map_one, Complex.conj_I]
    ring
  rw [hlhs, hrhs]

end Surface

end PLaplaceGenus.GNDbar

#print axioms PLaplaceGenus.GNDbar.antilinear_part_apply
#print axioms PLaplaceGenus.GNDbar.cr_of_dbar_eq_zero
#print axioms PLaplaceGenus.GNDbar.mdifferentiableAt_of_crAt
#print axioms PLaplaceGenus.GNDbar.contMDiffAt_of_cr_on
#print axioms PLaplaceGenus.GNDbar.exists_dbar_eq_on_chart
