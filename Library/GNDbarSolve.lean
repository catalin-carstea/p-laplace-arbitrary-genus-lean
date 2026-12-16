import GNDbarLocal
import GNDbarGlue

/-!
# `∂̄u = β` off one point of a compact almost complex surface

Let `Y` be a compact connected Hausdorff smooth surface with an almost complex structure `A`
(`J = A.toSection`) and `p ∈ Y`. For every smooth `(0,1)`-form `β` on `Y` there is a function
`u : Y → ℂ`, smooth on `Y ∖ {p}`, with `∂̄u = β` on `Y ∖ {p}` (`exists_dbar_eq_off_point`).

Proof: solve `∂̄u_x = β` on the Cauchy–Riemann chart at each point `x`
(`exists_dbar_eq_on_chart`); the differences `u_y - u_x` are Cauchy–Riemann, hence holomorphic
on the Riemann surface `CRSurface A` (`contMDiffAt_of_cr_on`); they glue, after holomorphic
corrections with a pole allowed at `p`, by `H¹(𝒪(N p)) = 0` (`exists_glue_off_point`). The glued
function differs from each `u_x` by a holomorphic function off `p`, which is real smooth and has
`∂̄ = 0` (`readout_at`).
-/

noncomputable section
open Set Function Filter Topology TauCeti
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNDbar

open PLaplaceGenus.ComplexAtlas PLaplaceGenus.GNIntegrate PLaplaceGenus.GNIntegrate.GNNonvanishing

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace EM X] [IsManifold I₂ ∞ X]

omit [IsManifold I₂ ∞ X] in
theorem dbar_add {Jf : X → EM →L[ℝ] EM} {f h : X → ℂ} {q : X}
    (hf : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) f q) (hh : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) h q) (v : EM) :
    dbar Jf (fun w => f w + h w) q v = dbar Jf f q v + dbar Jf h q v := by
  have hD : cDeriv (I := I₂) (fun w => f w + h w) q = cDeriv (I := I₂) f q + cDeriv (I := I₂) h q :=
    mfderiv_add hf hh
  simp only [dbar, hD, add_apply]
  ring

omit [IsManifold I₂ ∞ X] in
theorem dbar_sub {Jf : X → EM →L[ℝ] EM} {f h : X → ℂ} {q : X}
    (hf : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) f q) (hh : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) h q) (v : EM) :
    dbar Jf (fun w => f w - h w) q v = dbar Jf f q v - dbar Jf h q v := by
  have hD : cDeriv (I := I₂) (fun w => f w - h w) q = cDeriv (I := I₂) f q - cDeriv (I := I₂) h q :=
    mfderiv_sub hf hh
  simp only [dbar, hD, sub_apply]
  ring

omit [IsManifold I₂ ∞ X] in
theorem dbar_eq_zero_of_cr {Jf : X → EM →L[ℝ] EM} {f : X → ℂ} {q : X}
    (hcr : ∀ v, cDeriv (I := I₂) f q (Jf q v) = Complex.I * cDeriv (I := I₂) f q v) (v : EM) :
    dbar Jf f q v = 0 := by
  rw [dbar, hcr]
  ring_nf
  rw [Complex.I_sq]
  ring

variable (A : AlmostComplexStructure X)

/-- **Pointwise readout.** A function holomorphic at a point of `CRSurface A` is real smooth there
and Cauchy–Riemann there. -/
theorem readout_at {F : CRSurface A → ℂ} {z : X}
    (hF : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω F (toCRSurface A z)) :
    ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (F ∘ toCRSurface A) z ∧
      ∀ v : EM, crDeriv (F ∘ toCRSurface A) z (A.toSection z v) =
        Complex.I * crDeriv (F ∘ toCRSurface A) z v := by
  set p : CRSurface A := toCRSurface A z
  set c := chartAt ℂ p
  set e := crChartAt A z
  have he : IsCRChart A.toSection e := isCRChart_crChartAt A z
  have hce : (c : CRSurface A → ℂ) = (e : X → ℂ) := rfl
  have hx : z ∈ e.source := mem_crChartAt_source A z
  have hzt : e z ∈ c.target := e.map_source hx
  set g : ℂ → ℂ := F ∘ c.symm
  obtain ⟨N, hN, hNo, hpN⟩ := eventually_nhds_iff.1
    ((contMDiffAt_iff_eventually_mdifferentiableAt (by simp)).1 hF)
  set O : Set ℂ := c.target ∩ c.symm ⁻¹' N
  have hO : IsOpen O := c.isOpen_inter_preimage_symm hNo
  have hzO : e z ∈ O := ⟨hzt, by
    show c.symm (c p) ∈ N
    rw [c.left_inv (mem_chart_source ℂ p)]
    exact hpN⟩
  have hg : DifferentiableOn ℂ g O := by
    intro w hw
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) c.symm w :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ _) hw.1
    have h2 := (hN _ hw.2).comp w h1
    exact (mdifferentiableAt_iff_differentiableAt.mp h2).differentiableWithinAt
  have hgc : ContDiffOn ℝ ∞ g O := (hg.contDiffOn hO).restrict_scalars ℝ
  have hgat : DifferentiableAt ℂ g (e z) := hg.differentiableAt (hO.mem_nhds hzO)
  have heq : (g ∘ e) =ᶠ[𝓝 z] (F ∘ toCRSurface A) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    simp only [g, comp_apply]
    congr 1
    exact c.left_inv hy
  have hge : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (g ∘ e) z :=
    (hgc.contDiffAt (hO.mem_nhds hzO)).comp_contMDiffAt
      (he.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hx))
  refine ⟨hge.congr_of_eventuallyEq heq.symm, fun v => ?_⟩
  have hgdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (e z) :=
    (hgat.restrictScalars ℝ).mdifferentiableAt
  have hcomp := mfderiv_comp (I := I₂) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ)) z hgdiff
    (he.mdifferentiableAt hx)
  have hD : fderiv ℝ g (e z) = (fderiv ℂ g (e z)).restrictScalars ℝ :=
    (hgat.hasFDerivAt.restrictScalars ℝ).fderiv
  have hval (u : EM) : crDeriv (F ∘ toCRSurface A) z u =
      fderiv ℂ g (e z) (crDeriv e z u) := by
    unfold crDeriv
    rw [heq.symm.mfderiv_eq]
    have := congrArg (fun L : EM →L[ℝ] ℂ => L u) hcomp
    rw [mfderiv_eq_fderiv, hD] at this
    exact this
  set Jx : EM →L[ℝ] EM := A.toSection z
  have hcrx : crDeriv e z (Jx v) = Complex.I * crDeriv e z v := he.cr z hx v
  change crDeriv (F ∘ toCRSurface A) z (Jx v) = Complex.I * crDeriv (F ∘ toCRSurface A) z v
  rw [hval, hval, hcrx]
  have := (fderiv ℂ g (e z)).map_smul Complex.I (crDeriv e z v)
  simpa only [smul_eq_mul] using this

end Surface

section Compact

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace EM Y] [IsManifold I₂ ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **`∂̄u = β` off one point.** On a compact connected Hausdorff surface with an almost complex
structure `A`, every smooth `(0,1)`-form `β` is `∂̄u` on `Y ∖ {p}` for a function `u` smooth on
`Y ∖ {p}`. -/
theorem exists_dbar_eq_off_point (A : AlmostComplexStructure Y) {β : RoughForm I₂ Y ℂ 1}
    (hβ : IsSmoothForm I₂ ∞ β)
    (h01 : IsTypeZeroOne (fun q => (A.toSection q : EM →L[ℝ] EM)) β) (p : Y) :
    ∃ u : Y → ℂ, ∀ q, q ≠ p → ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ u q ∧
      ∀ v, dbar (fun q => (A.toSection q : EM →L[ℝ] EM)) u q v = ev1 β q v := by
  choose u hu hdu using fun x => exists_dbar_eq_on_chart A (isCRChart_crChartAt A x) hβ h01
  set W : Y → Set Y := fun x => (crChartAt A x).source with hW
  have hWo : ∀ x, IsOpen (W x) := fun x => (crChartAt A x).open_source
  have hxW : ∀ x, x ∈ W x := fun x => mem_crChartAt_source A x
  have hud : ∀ x, ∀ w ∈ W x, MDifferentiableAt I₂ 𝓘(ℝ, ℂ) (u x) w := fun x w hw =>
    ((hu x).contMDiffAt ((hWo x).mem_nhds hw)).mdifferentiableAt (by simp)
  have : CompactSpace (CRSurface A) := inferInstanceAs (CompactSpace Y)
  have : T2Space (CRSurface A) := inferInstanceAs (T2Space Y)
  have : ConnectedSpace (CRSurface A) := inferInstanceAs (ConnectedSpace Y)
  have hg : ∀ x y : CRSurface A, ∀ z ∈ W x ∩ W y,
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : CRSurface A => u y w - u x w) z := by
    intro x y z hz
    have hO : IsOpen (W x ∩ W y) := (hWo x).inter (hWo y)
    have hdiff : ∀ w ∈ W x ∩ W y, MDifferentiableAt I₂ 𝓘(ℝ, ℂ) (fun w => u y w - u x w) w :=
      fun w hw => (hud y w hw.2).sub (hud x w hw.1)
    have hcr : ∀ w ∈ W x ∩ W y, ∀ v : EM,
        crDeriv (fun w => u y w - u x w) w (A.toSection w v) =
          Complex.I * crDeriv (fun w => u y w - u x w) w v := by
      intro w hw v
      refine cr_of_dbar_eq_zero (Jf := fun q => (A.toSection q : EM →L[ℝ] EM)) (fun v' => ?_) v
      have hds := dbar_sub (Jf := fun q => (A.toSection q : EM →L[ℝ] EM)) (hud y w hw.2)
        (hud x w hw.1) v'
      rw [hdu y w hw.2, hdu x w hw.1, sub_self] at hds
      exact hds
    exact contMDiffAt_of_cr_on A hO hdiff hcr hz
  have hWo' : ∀ x : CRSurface A, IsOpen (X := CRSurface A) (W x) := hWo
  obtain ⟨U, hU⟩ := @exists_glue_off_point (CRSurface A) _ _ _ _ _ _ (toCRSurface A p) W hWo' hxW
    (fun x w => u x w) hg
  refine ⟨U, fun q hq => ?_⟩
  obtain ⟨hsm, hcr⟩ := readout_at A (hU q q (hxW q) hq)
  have huq : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (u q) q := (hu q).contMDiffAt ((hWo q).mem_nhds (hxW q))
  have hsm' : ContMDiffAt I₂ 𝓘(ℝ, ℂ) ∞ (fun w : Y => U w - u q w) q := hsm
  have hUeq : U = fun w => (U w - u q w) + u q w := by funext w; ring
  refine ⟨?_, fun v => ?_⟩
  · rw [hUeq]
    exact hsm'.add huq
  · have hda := dbar_add (Jf := fun q => (A.toSection q : EM →L[ℝ] EM))
      (hsm'.mdifferentiableAt (by simp)) (huq.mdifferentiableAt (by simp)) v
    have h0 := dbar_eq_zero_of_cr (Jf := fun q => (A.toSection q : EM →L[ℝ] EM))
      (f := fun w : Y => U w - u q w) (q := q) (fun v' => hcr v') v
    rw [h0, zero_add, hdu q q (hxW q)] at hda
    simpa only [sub_add_cancel] using hda

end Compact

end PLaplaceGenus.GNDbar

#print axioms PLaplaceGenus.GNDbar.dbar_add
#print axioms PLaplaceGenus.GNDbar.dbar_sub
#print axioms PLaplaceGenus.GNDbar.dbar_eq_zero_of_cr
#print axioms PLaplaceGenus.GNDbar.readout_at
#print axioms PLaplaceGenus.GNDbar.exists_dbar_eq_off_point
