import TauCeti.Analysis.PDE.Ellipticity.Basic

noncomputable section

set_option maxHeartbeats 1650000

open Function Set Matrix Metric TauCeti.PDE
open scoped Topology

namespace PLaplaceGenus

/-- A continuous positive-definite field on a compact set has both the
uniform quadratic lower bound and the uniform bilinear upper bound. -/
theorem exists_uniformlyEllipticOn_of_compact_posDef
    {X ι : Type*} [TopologicalSpace X] [Fintype ι] [DecidableEq ι]
    {s : Set X} (hs : IsCompact s) {a : X → Matrix ι ι ℝ}
    (ha : ContinuousOn a s) (hpos : ∀ x ∈ s, (a x).PosDef) :
    ∃ lam Lam : ℝ, UniformlyEllipticOn s a lam Lam := by
  let E := EuclideanSpace ℝ ι
  let B (x : X) := matrixBilinearForm (a x)
  let Z := s ×ˢ sphere (0 : E) 1
  have hZ : IsCompact Z := hs.prod (isCompact_sphere _ _)
  let q (x : X × E) := B x.1 x.2 x.2
  have hEntry (i j : ι) : ContinuousOn (fun x => a x i j) s :=
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn ha)
  have hqEq (x : X × E) : q x = ∑ i, ∑ j, x.2 i * (a x.1 i j * x.2 j) := by
    change matrixBilinearForm (a x.1) x.2 x.2 = _
    simp only [matrixBilinearForm_apply, dotProduct, mulVec, Finset.mul_sum]
  have hq : ContinuousOn q Z := by
    refine (continuousOn_finsetSum (f := fun i (x : X × E) => ∑ j, x.2 i * (a x.1 i j * x.2 j))
      Finset.univ (fun i _ => ?_)).congr (fun x _ => hqEq x)
    refine continuousOn_finsetSum (f := fun j (x : X × E) => x.2 i * (a x.1 i j * x.2 j))
      Finset.univ fun j _ => ?_
    have hA : ContinuousOn (fun (x : X × E) => a x.1 i j) Z :=
      (hEntry i j).comp continuous_fst.continuousOn (show MapsTo Prod.fst Z s from fun _ hx => hx.1)
    exact ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn.mul
      (hA.mul ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn)
  have hq₀ (x : X × E) (hx : x ∈ Z) : 0 < q x := by
    have hnx : ‖x.2‖ = 1 := mem_sphere_zero_iff_norm.mp hx.2
    have hn : x.2.ofLp ≠ 0 := by
      intro hh
      have hv : x.2 = 0 := WithLp.ofLp_injective 2 hh
      simp [hv] at hnx
    change 0 < matrixBilinearForm (a x.1) x.2 x.2
    rw [matrixBilinearForm_apply]
    exact (hpos x.1 hx.1).dotProduct_mulVec_pos hn
  obtain ⟨lam, hlam, hqLower⟩ := hZ.exists_forall_le' hq hq₀
  let bnd (x : X) := ∑ i, ∑ j, |a x i j|
  have hBn : ContinuousOn bnd s :=
    continuousOn_finsetSum (f := fun i (x : X) => ∑ j, |a x i j|) Finset.univ fun i _ =>
      continuousOn_finsetSum (f := fun j (x : X) => |a x i j|) Finset.univ fun j _ =>
        (hEntry i j).abs
  obtain ⟨L, hL⟩ := (hs.image_of_continuousOn hBn).bddAbove
  let Lam := max lam L
  refine ⟨lam, Lam, hlam, le_max_left _ _, ?_⟩
  intro x hx
  constructor
  · intro ξ
    by_cases hξ : ξ = 0
    · simp [hξ]
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    let u := ‖ξ‖⁻¹ • ξ
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hξpos.le),
        inv_mul_cancel₀ hξpos.ne']
    have h := hqLower (x, u) ⟨hx, mem_sphere_zero_iff_norm.mpr hu⟩
    have he : ξ = ‖ξ‖ • u := by
      change ξ = ‖ξ‖ • ‖ξ‖⁻¹ • ξ
      rw [smul_smul, mul_inv_cancel₀ hξpos.ne', one_smul]
    calc
      lam * ‖ξ‖ ^ 2 ≤ (B x u u) * ‖ξ‖ ^ 2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = (a x).toQuadraticForm' ξ := by
        rw [← matrixBilinearForm_self]
        change B x u u * ‖ξ‖ ^ 2 = B x ξ ξ
        conv_rhs => rw [he]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
  · intro η ξ
    have hBL : ‖B x‖ ≤ Lam :=
      (norm_matrixBilinearForm_le_sum_abs (a x)).trans ((hL ⟨x, hx, rfl⟩).trans (le_max_right _ _))
    calc
      |η ⬝ᵥ (a x *ᵥ ξ)| = ‖B x η ξ‖ := by rw [Real.norm_eq_abs, matrixBilinearForm_apply]
      _ ≤ ‖B x‖ * ‖η‖ * ‖ξ‖ := (B x).le_opNorm₂ _ _
      _ ≤ Lam * ‖η‖ * ‖ξ‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBL (norm_nonneg _)) (norm_nonneg _)

end PLaplaceGenus

#print axioms PLaplaceGenus.exists_uniformlyEllipticOn_of_compact_posDef
