import WolffGlobalModulatedDeveloping
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

noncomputable section

open Set Filter Function TauCeti
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

/-- A jointly smooth perturbation fixing the zero-wavelength map has
injective differential along all small slices on a fixed compact set. -/
theorem exists_uniform_slice_mfderiv_injective
    (P : ℝ × M → E) (hP : ContMDiff ((IR).prod I) IE ∞ P)
    {K : Set M} (hK : IsCompact K) (hInt : ∀ x ∈ K, I.IsInteriorPoint x)
    (hImm : ∀ x ∈ K, Injective (mfderiv I IE (fun y => P (0,y)) x)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo (-h₀) h₀, ∀ x ∈ K,
      Injective (mfderiv I IE (fun y => P (h,y)) x) := by
  let G (z : ℝ × M) : ℝ × E := (z.1, P z)
  have hG : ContMDiff ((IR).prod I) ((IR).prod IE) ∞ G := contMDiff_fst.prodMk hP
  let D (h : ℝ) (x : M) := mfderiv ((IR).prod I) ((IR).prod IE) G (h,x)
  let V (h : ℝ) (x : M) := mfderiv I IE (fun y => P (h,y)) x
  have hVert (h : ℝ) (x : M) (v : E) : D h x (0,v) = (0,V h x v) := by
    let j (y : M) : ℝ × M := (h,y)
    have hj : ContMDiff I ((IR).prod I) ∞ j := contMDiff_const.prodMk contMDiff_id
    have hjD : mfderiv I ((IR).prod I) j x v = (0,v) := by
      rw [show j = (fun y => (h,id y)) from rfl,
        mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id, mfderiv_const, mfderiv_id]
      rfl
    have hjP : MDifferentiableAt I IE (fun y => P (h,y)) x :=
      (hP.comp hj).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp x (hG.mdifferentiableAt (by simp))
      (hj.mdifferentiableAt (by simp))
    have heq : (mfderiv I ((IR).prod IE) (G ∘ j) x) v = (0,V h x v) := by
      change mfderiv I ((IR).prod IE) (fun y => (h,P (h,y))) x v = _
      rw [mfderiv_prodMk mdifferentiableAt_const hjP, mfderiv_const]
      rfl
    rw [hcomp] at heq
    change D h x (mfderiv I ((IR).prod I) j x v) = _ at heq
    rwa [hjD] at heq
  have hFst (h : ℝ) (x : M) (v : ℝ × E) : (D h x v).1 = v.1 := by
    dsimp only [D,G]
    rw [mfderiv_prodMk mdifferentiableAt_fst (hP.mdifferentiableAt (by simp)), mfderiv_fst]
    rfl
  have hInitial (x : M) (hx : x ∈ K) : IsLocalDiffeomorphAt ((IR).prod I) ((IR).prod IE) ∞ G (0,x) := by
    apply isLocalDiffeomorphAt_of_injective_mfderiv hG.contMDiffOn isOpen_univ (mem_univ _)
      _ (by simp) _ rfl
    · change (0,x) ∈ ((IR).prod I).interior (ℝ × M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, hInt x hx⟩
    · change Injective (D 0 x)
      apply (injective_iff_map_eq_zero (D 0 x)).2
      intro v hv
      have hv₀ : v.1 = 0 := by rw [← hFst 0 x v,hv]; rfl
      have he : v = (0,v.2) := Prod.ext hv₀ rfl
      rw [he,hVert] at hv
      have hv₁ : V 0 x v.2 = 0 := congrArg Prod.snd hv
      exact Prod.ext hv₀ ((injective_iff_map_eq_zero (V 0 x)).1 (hImm x hx) _ hv₁)
  let O : Set (ℝ × M) := {z | IsLocalDiffeomorphAt ((IR).prod I) ((IR).prod IE) ∞ G z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun z hz => (show IsLocalDiffeomorphAt _ _ _ G z from hz).eventually
  have hsub : {(0 : ℝ)} ×ˢ K ⊆ O := by
    rintro ⟨h,x⟩ ⟨hh,hx⟩
    rw [mem_singleton_iff] at hh
    change h = 0 at hh
    subst h
    exact hInitial x hx
  obtain ⟨U,W,hU,_,hz,hW,hUW⟩ := generalized_tube_lemma isCompact_singleton hK hO hsub
  obtain ⟨ε,hε,hεU⟩ := Metric.isOpen_iff.mp hU 0 (hz (mem_singleton _))
  refine ⟨ε,hε,fun h hh x hx v w hvw => ?_⟩
  have hhU : h ∈ U := hεU (by
    rwa [Real.ball_zero_eq_Ioo])
  have hLoc : IsLocalDiffeomorphAt ((IR).prod I) ((IR).prod IE) ∞ G (h,x) :=
    hUW ⟨hhU,hW hx⟩
  change (v : E) = (w : E)
  have hPair : ((0,V h x v) : ℝ × E) = (0,V h x w) :=
    congrArg (fun a : E => ((0,a) : ℝ × E)) hvw
  have hEq : D h x (0,(v : E)) = D h x (0,(w : E)) :=
    (hVert h x v).trans (hPair.trans (hVert h x w).symm)
  exact congrArg Prod.snd ((hLoc.isInvertible_mfderiv (by simp)).injective hEq)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_slice_mfderiv_injective
