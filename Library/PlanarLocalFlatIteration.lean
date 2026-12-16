import FlatZeroTraceCutoffRestriction
import FlatBoundaryGlobalWitness
import PlanarWeakEquationRestriction

noncomputable section

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 165000
set_option backward.isDefEq.respectTransparency false

open Filter Set TopologicalSpace MeasureTheory Matrix InnerProductSpace LineDeriv
open TauCeti TauCeti.PDE
open scoped NNReal ENNReal ContDiff Distributions InnerProductSpace Gradient

namespace PLaplaceGenus

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- Differentiate a local weak elliptic equation in a tangential direction,
retaining the global zero-trace witness for the differentiated field. -/
theorem planar_local_tangential_differentiation
    {Ω H : Opens E} (hΩH : Ω ≤ H) {U : Set E}
    (hU : IsOpen U) (hΩ : IsCompact (closure (Ω : Set E))) (hΩU : closure (Ω : Set E) ⊆ U)
    {e : E} (hflow : ∀ t : ℝ, MapsTo (· + t • e) H H)
    {A a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (hEll : UniformlyEllipticOn H A lam Lam)
    (hLip : LipschitzOnWith K (fun x => matrixBilinearForm (A x)) H)
    {f : Lp ℝ 2 (volume.restrict (H : Set E))} {w : W1p0 volume H 2}
    (hw : IsWeakSolutionDirichlet A 0 0 f w)
    {u : W1p volume Ω 2}
    (huv : (W1p.value w.val : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (W1p.value u : E → ℝ))
    (m : ℕ) (ha : ∀ i j, ContDiffOn ℝ (m + 2 : ℕ) (fun x => a x i j) U)
    (W : Wkp volume Ω 2 (m + 2)) (hW : Wkp.value (m + 2) W = W1p.value u)
    (F : Wkp volume Ω 2 (m + 1))
    (hu : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • Wkp.value (m + 1) F x) :
    ∃ (dH : W1p0 volume H 2) (G : Wkp volume Ω 2 m),
      let d := W1p.restrictL hΩH dH.val
      HasWeakLineDerivOn volume Ω (W1p.value u) (W1p.value d) e ∧
        ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume Ω 2 φ) =
          ∫ x, (φ : E → ℝ) x • Wkp.value m G x := by
  obtain ⟨dH, hdH⟩ := exists_zeroTrace_weakTangentialDerivative hflow hEll hLip hw
  let d := W1p.restrictL hΩH dH.val
  have hd : HasWeakLineDerivOn volume Ω (W1p.value u) (W1p.value d) e :=
    ((hdH.mono hΩH).congr_ae huv).congr_ae_deriv (W1p.value_restrictL_ae hΩH dH.val).symm
  obtain ⟨G, hG⟩ := planar_finite_differentiated_equation hU hΩ hΩU m ha W hW F hd hu
  exact ⟨dH, G, hd, hG⟩

/-- The flat H² gain and a new half-space weak solution for later
differentiation, from a local PDE and a zero-trace half-space representative. -/
theorem planar_local_flat_H2_and_globalWitness
    {Ω H U V : Opens E} (hΩH : Ω ≤ H) (hgeom : (Ω : Set E) ∩ U = (H : Set E) ∩ U)
    (hΩ : IsCompact (closure (Ω : Set E))) {ν : E} (hν : ν ≠ 0)
    (hH : ∀ x, x ∈ H ↔ 0 < ⟪x, ν⟫_ℝ)
    {a : E → Matrix (Fin 2) (Fin 2) ℝ} {lam Lam : ℝ} {K : ℝ≥0}
    (ha : ∀ i j, ContinuousOn (fun x => a x i j) (closure (Ω : Set E)))
    (hEll : UniformlyEllipticOn ((Ω : Set E) ∩ U) a lam Lam)
    (hLip : LipschitzOnWith K (fun x => matrixBilinearForm (a x)) ((Ω : Set E) ∩ U))
    (dH : W1p0 volume H 2) {d : W1p volume Ω 2}
    (hd : (W1p.value d : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] (W1p.value dH.val : E → ℝ))
    (G : Lp ℝ 2 (volume.restrict (Ω : Set E)))
    (hG : ∀ φ : 𝓓(Ω, ℝ), energyFormH1 a 0 0 d (W1p.ofTestFunctionₗ volume Ω 2 φ) =
      ∫ x, (φ : E → ℝ) x • G x)
    (hV : IsCompact (closure (V : Set E))) (hVU : closure (V : Set E) ⊆ U) :
    ∃ (D : Wkp volume (Ω ⊓ V) 2 2) (A : E → Matrix (Fin 2) (Fin 2) ℝ) (K' : ℝ≥0)
      (w : W1p0 volume H 2) (g : Lp ℝ 2 (volume.restrict (H : Set E))),
      Wkp.lowerOrder 1 D = W1p.restrictL (inf_le_left : Ω ⊓ V ≤ Ω) d ∧
      UniformlyEllipticOn H A lam Lam ∧ LipschitzWith K' (fun x => matrixBilinearForm (A x)) ∧
      IsWeakSolutionDirichlet A 0 0 g w ∧
      (W1p.value w.val : E → ℝ) =ᵐ[volume.restrict ((Ω ⊓ V : Opens E) : Set E)] (W1p.value d : E → ℝ) := by
  have heq := (planar_weak_equation_testFunction_iff hΩ ha d G).1 hG
  have hcut (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψC : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
      ∃ v : W1p0 volume Ω 2, (W1p.value v.val : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)]
        fun x => ψ x * W1p.value d x := by
    obtain ⟨B, hB, hψB, hgradB⟩ := (hψ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hψC
    have hψΩ : (H : Set E) ∩ tsupport ψ ⊆ Ω := fun x hx =>
      (show x ∈ (Ω : Set E) ∩ U from hgeom ▸ ⟨hx.1, hψU hx.2⟩).1
    obtain ⟨v, hv⟩ := exists_cutoff_restrict_zeroTrace hΩH dH hψ hψΩ hB
      (fun x _ => hψB x) (fun x _ => hgradB x)
    exact ⟨v, hv.trans (hd.symm.mono fun x hx => congrArg (ψ x * ·) hx)⟩
  obtain ⟨D, hD⟩ := hEll.exists_lowerOrder_eq_restrictL_of_halfSpace hν hH hgeom hLip
    (by simp) (by simp) heq hcut hV hVU
  obtain ⟨A, K', w, g, hA, hK', hw, hv, _⟩ :=
    hEll.exists_localized_weakSolution_of_flatBoundary hgeom hLip
      (by simp) (by simp) heq hcut hV hVU
  exact ⟨D, A, K', w, g, hD, hA, hK', hw, hv⟩

end PLaplaceGenus

#print axioms PLaplaceGenus.planar_local_tangential_differentiation
#print axioms PLaplaceGenus.planar_local_flat_H2_and_globalWitness
