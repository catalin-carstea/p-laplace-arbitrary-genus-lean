import PlanarLocalFlatIteration
import PlanarHalfBallH2ToH4
import PlanarSobolevRestriction

noncomputable section

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Set TopologicalSpace MeasureTheory Matrix TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace Gradient

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "b" => EuclideanSpace.basisFun (Fin 2) ℝ

/-- A local H² weak solution with a homogeneous flat Dirichlet witness gains H⁴
on a smaller boundary patch when the principal coefficients are C³ and the
right-hand side is W²,². -/
theorem planar_flat_weak_H4_of_H2
    {Ω H U₀ V₁ V₂ : Opens E} (hΩH : Ω ≤ H)
    (hgeom : (Ω : Set E) ∩ U₀ = (H : Set E) ∩ U₀)
    (hΩ : IsCompact (closure (Ω : Set E)))
    (hV₁U : closure (V₁ : Set E) ⊆ U₀)
    (hV₂V₁ : closure (V₂ : Set E) ⊆ V₁)
    (hV₁ : IsCompact (closure (V₁ : Set E))) (hV₂ : IsCompact (closure (V₂ : Set E)))
    {U : Set E} (hU : IsOpen U) (hΩU : closure (Ω : Set E) ⊆ U)
    (j k : Fin 2) (hjk : j ≠ k) (hH : ∀ x, x ∈ H ↔ 0 < x k)
    {A a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam lam₀ Lam₀ : ℝ} {K K₀ : ℝ≥0}
    (hEll : UniformlyEllipticOn ((Ω : Set E) ∩ U₀) a lam Lam)
    (hLip : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) ((Ω : Set E) ∩ U₀))
    (hEll₀ : UniformlyEllipticOn H A lam₀ Lam₀)
    (hLip₀ : LipschitzOnWith K₀ (fun x => matrixBilinearForm (A x)) H)
    (ha : ∀ i l, ContDiffOn ℝ 3 (fun x => a x i l) U) (hAk : ∀ x ∈ U, a x k k ≠ 0)
    {f : Lp ℝ 2 ((volume : Measure E).restrict (H : Set E))}
    {w : W1p0 volume H 2} (hw : IsWeakSolutionDirichlet A 0 0 f w)
    {u : W1p volume Ω 2}
    (huv : (W1p.value w.val : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (W1p.value u : E → ℝ))
    (W F : Wkp volume Ω 2 2) (hW : Wkp.value 2 W = W1p.value u)
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value 2 F x) :
    ∃ Z : Wkp volume ((Ω ⊓ V₁) ⊓ V₂) 2 4,
      Wkp.value 4 Z = W1p.value (W1p.restrictL
        ((inf_le_left : (Ω ⊓ V₁) ⊓ V₂ ≤ Ω ⊓ V₁).trans inf_le_left) u) := by
  let Ω₁ : Opens E := Ω ⊓ V₁
  let Ω₂ : Opens E := Ω₁ ⊓ V₂
  have h₁ : Ω₁ ≤ Ω := inf_le_left
  have h₂ : Ω₂ ≤ Ω₁ := inf_le_left
  have h₁H : Ω₁ ≤ H := h₁.trans hΩH
  have h₁cl : closure (Ω₁ : Set E) ⊆ closure (Ω : Set E) := closure_mono h₁
  have h₂cl : closure (Ω₂ : Set E) ⊆ closure (Ω₁ : Set E) := closure_mono h₂
  have hΩ₁ : IsCompact (closure (Ω₁ : Set E)) := hΩ.of_isClosed_subset isClosed_closure h₁cl
  have hΩ₂ : IsCompact (closure (Ω₂ : Set E)) := hΩ₁.of_isClosed_subset isClosed_closure h₂cl
  have hΩ₁U : closure (Ω₁ : Set E) ⊆ U := h₁cl.trans hΩU
  have hΩ₂U : closure (Ω₂ : Set E) ⊆ U := h₂cl.trans hΩ₁U
  have hgeom₁ : (Ω₁ : Set E) ∩ V₁ = (H : Set E) ∩ V₁ := by
    apply Subset.antisymm
    · exact fun _ hx => ⟨h₁H hx.1, hx.2⟩
    · intro x hx
      have hxU := subset_closure.trans hV₁U hx.2
      have hxb : x ∈ (Ω : Set E) ∩ U₀ := hgeom ▸ ⟨hx.1, hxU⟩
      exact ⟨⟨hxb.1, hx.2⟩, hx.2⟩
  let e := b j
  let ν := b k
  have hν : ν ≠ 0 := by
    have h := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one k
    change ‖ν‖ = 1 at h
    intro hz
    simp [hz] at h
  have hHν (x : E) : x ∈ H ↔ 0 < ⟪x, ν⟫_ℝ := by
    rw [show ν = b k from rfl, EuclideanSpace.inner_basisFun_real]
    exact hH x
  have hflow (t : ℝ) : MapsTo (· + t • e) H H :=
    TauCeti.mapsTo_add_smul_of_halfSpace hHν ((EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.inner_eq_zero hjk) t
  have ha₂ (i l : Fin 2) : ContDiffOn ℝ 2 (fun x => a x i l) U := (ha i l).of_le (by norm_num)
  have haC (i l : Fin 2) : ContinuousOn (fun x => a x i l) (closure (Ω : Set E)) :=
    (ha i l).continuousOn.mono hΩU
  let F₁₀ := Wkp.lowerOrder 1 F
  have hu₁₀ (φ : 𝓓(Ω, ℝ)) : energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value 1 F₁₀ x := by
    simpa only [F₁₀, Wkp.value_succ] using hu φ
  obtain ⟨dH, G₀, hd₀, hG₀⟩ := planar_local_tangential_differentiation hΩH hU hΩ hΩU hflow
    hEll₀ hLip₀ hw huv 0 ha₂ W hW F₁₀ hu₁₀
  let d₀ := W1p.restrictL hΩH dH.val
  obtain ⟨D, A₁, K₁, w₁, g₁, hD, hEll₁, hLip₁, hw₁, hwv₁⟩ :=
    planar_local_flat_H2_and_globalWitness hΩH hgeom hΩ hν hHν haC hEll hLip dH
      (W1p.value_restrictL_ae hΩH dH.val) (Wkp.value 0 G₀) hG₀ hV₁ hV₁U
  let d₁ := Wkp.lowerOrder 1 D
  let u₁ := W1p.restrictL h₁ u
  let W₁ := Wkp.restrictL h₁ 2 W
  let F₁ := Wkp.restrictL h₁ 2 F
  have hW₁ : Wkp.value 2 W₁ = W1p.value u₁ := planar_wkp_restrict_value_eq_w1p h₁ 2 u W hW
  have hd₁ : (W1p.value d₁ : E → ℝ) =ᵐ[volume.restrict (Ω₁ : Set E)] (W1p.value d₀ : E → ℝ) :=
    by
      change (W1p.value (Wkp.lowerOrder 1 D) : E → ℝ) =ᵐ[volume.restrict (Ω₁ : Set E)] _
      rw [hD]
      exact W1p.value_restrictL_ae h₁ d₀
  have hwv₁' := hwv₁.trans hd₁.symm
  have hDval : Wkp.value 2 D = W1p.value d₁ := (Wkp.value_firstOrder 1 D).symm
  have hline₁ : HasWeakLineDerivOn volume Ω₁ (W1p.value u₁) (W1p.value d₁) e :=
    (((hd₀.mono h₁).congr_ae (W1p.value_restrictL_ae h₁ u).symm).congr_ae_deriv hd₁.symm)
  have hlineD : HasWeakLineDerivOn volume Ω₁ (W1p.value u₁) (Wkp.value 2 D) e := hDval.symm ▸ hline₁
  have hu₁ := planar_weak_equation_testFunction_restrict h₁ hΩ haC u 2 F hu
  let F₁' := Wkp.lowerOrder 1 F₁
  have hu₁' (φ : 𝓓(Ω₁, ℝ)) : energyFormH1 a 0 0 u₁ (W1p.ofTestFunctionₗ volume Ω₁ 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value 1 F₁' x := by simpa only [F₁', Wkp.value_succ] using hu₁ φ
  obtain ⟨W₃, hW₃⟩ := planar_exists_sobolev_order_of_weak_flux_and_tangent_nat
    hU hΩ₁ hΩ₁U 1 ha₂ j k hjk hAk u₁ W₁ hW₁ D hlineD F₁' hu₁'
  obtain ⟨G₁, hG₁⟩ := planar_finite_differentiated_equation hU hΩ₁ hΩ₁U 1 ha W₃ hW₃ F₁ hline₁ hu₁
  obtain ⟨ddH, G₂, hdd, hG₂⟩ := planar_local_tangential_differentiation h₁H hU hΩ₁ hΩ₁U hflow
    hEll₁ hLip₁.lipschitzOnWith hw₁ hwv₁' 0 ha₂ D hDval G₁ hG₁
  have hgeomSub : ((Ω₁ : Set E) ∩ V₁) ⊆ (Ω : Set E) ∩ U₀ :=
    fun _ hx => ⟨h₁ hx.1, subset_closure.trans hV₁U hx.2⟩
  obtain ⟨DD, _, _, _, _, hDD, _, _, _, _⟩ :=
    planar_local_flat_H2_and_globalWitness h₁H hgeom₁ hΩ₁ hν hHν
      (fun i l => (haC i l).mono h₁cl) (hEll.mono_set hgeomSub) (hLip.mono hgeomSub) ddH
      (W1p.value_restrictL_ae h₁H ddH.val) (Wkp.value 0 G₂) hG₂ hV₂ hV₂V₁
  let u₂ := W1p.restrictL h₂ u₁
  let W₂ := Wkp.restrictL h₂ 2 W₁
  let D₂ := Wkp.restrictL h₂ 2 D
  let F₂ := Wkp.restrictL h₂ 2 F₁
  have hW₂ : Wkp.value 2 W₂ = W1p.value u₂ := planar_wkp_restrict_value_eq_w1p h₂ 2 u₁ W₁ hW₁
  have hD₂' : Wkp.value 2 D₂ = W1p.value (W1p.restrictL h₂ d₁) :=
    planar_wkp_restrict_value_eq_w1p h₂ 2 d₁ D hDval
  have hDD₂ : (Wkp.value 2 DD : E → ℝ) =ᵐ[volume.restrict (Ω₂ : Set E)]
      (W1p.value (W1p.restrictL h₁H ddH.val) : E → ℝ) := by
    have hDD' : Wkp.value 2 DD = W1p.value (Wkp.lowerOrder 1 DD) :=
      (Wkp.value_firstOrder 1 DD).symm
    rw [hDD', hDD]
    exact W1p.value_restrictL_ae h₂ (W1p.restrictL h₁H ddH.val)
  have hdd₂ : HasWeakLineDerivOn volume Ω₂ (Wkp.value 2 D₂) (Wkp.value 2 DD) e := by
    rw [hD₂']
    exact (((hdd.mono h₂).congr_ae (W1p.value_restrictL_ae h₂ d₁).symm).congr_ae_deriv hDD₂.symm)
  have hu₂ := planar_weak_equation_testFunction_restrict h₂ hΩ₁
    (fun i l => (haC i l).mono h₁cl) u₁ 2 F₁ hu₁
  obtain ⟨Z, hZ⟩ := planar_H4_of_three_tangential_H2_fields hU hΩ₂ hΩ₂U ha
    j k hjk hAk u₂ W₂ D₂ DD F₂ hW₂ (planar_weakLineDeriv_restrict_wkp h₂ 2 D hlineD) hdd₂ hu₂
  refine ⟨Z, hZ.trans ?_⟩
  apply Lp.ext
  have hval : (W1p.value u₁ : E → ℝ) =ᵐ[volume.restrict (Ω₂ : Set E)] (W1p.value u : E → ℝ) :=
    ae_restrict_of_ae_restrict_of_subset h₂ (W1p.value_restrictL_ae h₁ u)
  exact (W1p.value_restrictL_ae h₂ u₁).trans
    (hval.trans (W1p.value_restrictL_ae (h₂.trans h₁) u).symm)

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_flat_weak_H4_of_H2
