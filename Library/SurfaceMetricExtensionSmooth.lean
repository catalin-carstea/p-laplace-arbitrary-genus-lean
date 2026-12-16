import SurfaceMetricScalarTerms
import MetricPositivityNeighborhood
import SurfaceScalarExtensionSmooth

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "EM" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty (Boundary M)]
  [RiemannianBundle (TangentSpace HS : M → Type _)]
  [IsContMDiffRiemannianBundle HS ∞ EM (TangentSpace HS : M → Type _)]

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The original metric extends as a smooth symmetric tangent form and
is positive definite on an open ambient neighborhood of the entire
compact inclusion. Its pullback by the inclusion is the original metric. -/
theorem Data.exists_smoothMetricExtension (d : Data M) :
    ∃ (Q : ∀ z : d.Space, BilinearFiber (𝓡 2) z) (W : Set d.Space),
      IsOpen W ∧ range d.inclusion ⊆ W ∧
      ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, BilinearModel EM)) ∞
        (fun z ↦ TotalSpace.mk' (BilinearModel EM) z (Q z)) ∧
      (∀ z v w, Q z v w = Q z w v) ∧
      (∀ z ∈ W, ∀ v, v ≠ 0 → 0 < Q z v v) ∧
      ∀ x v w, Q (d.inclusion x) (mfderiv HS (𝓡 2) d.inclusion x v)
          (mfderiv HS (𝓡 2) d.inclusion x w) = inner ℝ v w := by
  classical
  obtain ⟨s, F, C, hF, hC, heq⟩ := d.exists_metricScalarTerms
  choose A hA hAe using fun i j k ↦ d.exists_smoothScalarExtension (hC i j k)
  let coord (j : Fin 2) : EM →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j
  let f (i : s) (j : Fin 2) : d.Space → ℝ := coord j ∘ F i
  have hf (i : s) (j : Fin 2) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (f i j) :=
    (coord j).contMDiff.comp (hF i)
  let S (Q : ∀ z : d.Space, BilinearFiber (𝓡 2) z) : Prop :=
    ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, BilinearModel EM)) ∞
      (fun z ↦ TotalSpace.mk' (BilinearModel EM) z (Q z))
  let R (sw : Bool) (i : s) (j k : Fin 2) (z : d.Space) : BilinearFiber (𝓡 2) z :=
    A i j k z • (if sw then differentialProduct (I := (𝓡 2)) (f i k) (f i j) z
      else differentialProduct (I := (𝓡 2)) (f i j) (f i k) z)
  have hR (sw : Bool) (i : s) (j k : Fin 2) : S (R sw i j k) := by
    cases sw
    · exact (hA i j k).smul_section (contMDiff_differentialProduct (hf i j) (hf i k))
    · exact (hA i j k).smul_section (contMDiff_differentialProduct (hf i k) (hf i j))
  let P (sw : Bool) (z : d.Space) : BilinearFiber (𝓡 2) z :=
    ∑ i : s, ∑ j : Fin 2, ∑ k : Fin 2, R sw i j k z
  have hP (sw : Bool) : S (P sw) := by
    dsimp only [S, P]
    apply ContMDiff.sum_section
    intro i _
    apply ContMDiff.sum_section
    intro j _
    apply ContMDiff.sum_section
    exact fun k _ ↦ hR sw i j k
  let Q (z : d.Space) : BilinearFiber (𝓡 2) z := (1 / 2 : ℝ) • (P false z + P true z)
  have hQ : S Q := (contMDiff_const (c := (1 / 2 : ℝ))).smul_section ((hP false).add_section (hP true))
  have hflip (z : d.Space) (v w : TangentSpace (𝓡 2) z) : P true z v w = P false z w v := by
    simp only [P, R, Bool.false_eq_true, ↓reduceIte,
      sum_apply, smul_apply, differentialProduct_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hsymm (z : d.Space) (v w : TangentSpace (𝓡 2) z) : Q z v w = Q z w v := by
    simp only [Q, smul_apply, smul_eq_mul, add_apply, hflip]
    ring
  have hcoord (x : M) (v : TangentSpace HS x) (i : s) (j : Fin 2) :
      mvfderiv (𝓡 2) (f i j) (d.inclusion x) (mfderiv HS (𝓡 2) d.inclusion x v) =
        (mvfderiv HS (F i ∘ d.inclusion) x v) j := by
    rw [← mvfderiv_comp_apply x ((hf i j).mdifferentiableAt (by simp))
      (d.smooth_inclusion.mdifferentiableAt (by simp)) v]
    have hmap : ContMDiff HS (𝓡 2) ∞ (F i ∘ d.inclusion) :=
      (hF i).comp d.smooth_inclusion
    change mvfderiv HS (coord j ∘ (F i ∘ d.inclusion)) x v = _
    rw [mvfderiv_comp_apply x (coord j).mdifferentiableAt (hmap.mdifferentiableAt (by simp)),
      mvfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hPpull (x : M) (v w : TangentSpace HS x) :
      P false (d.inclusion x) (mfderiv HS (𝓡 2) d.inclusion x v)
          (mfderiv HS (𝓡 2) d.inclusion x w) = inner ℝ v w := by
    rw [heq x v w]
    simp only [P, R, Bool.false_eq_true, ↓reduceIte, sum_apply,
      smul_apply, smul_eq_mul, differentialProduct_apply, hAe, hcoord]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hpull (x : M) (v w : TangentSpace HS x) :
      Q (d.inclusion x) (mfderiv HS (𝓡 2) d.inclusion x v)
          (mfderiv HS (𝓡 2) d.inclusion x w) = inner ℝ v w := by
    simp only [Q, smul_apply, smul_eq_mul, add_apply, hflip, hPpull,
      real_inner_comm w v]
    ring
  let W : Set d.Space := {z | ∀ v : TangentSpace (𝓡 2) z, v ≠ 0 → 0 < Q z v v}
  refine ⟨Q, W, isOpen_positiveTangentFormLocus hQ, ?_, hQ, hsymm, fun _ h ↦ h, hpull⟩
  rintro _ ⟨x, rfl⟩ u hu
  let D : EM →L[ℝ] EM := mfderiv HS (𝓡 2) d.inclusion x
  have hDs : Surjective D := LinearMap.injective_iff_surjective.mp (d.inclusion_mfderiv_injective x)
  obtain ⟨v, rfl⟩ := hDs u
  have hv : v ≠ 0 := fun h ↦ hu (h ▸ D.map_zero)
  let v' : TangentSpace HS x := v
  change 0 < Q (d.inclusion x) (mfderiv HS (𝓡 2) d.inclusion x v')
    (mfderiv HS (𝓡 2) d.inclusion x v')
  rw [hpull x v' v']
  exact real_inner_self_pos.mpr hv

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_smoothMetricExtension
