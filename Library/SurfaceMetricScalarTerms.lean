import MetricInverseFrame

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle RealInnerProductSpace

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "EM" => EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (TangentSpace HS : M → Type _)]
  [IsContMDiffRiemannianBundle HS ∞ EM (TangentSpace HS : M → Type _)]

/-- Decompose the original smooth Riemannian metric into finitely many
scalar coefficients and ambient coordinate differentials. The partition
weights are included in the coefficients before extending them. -/
theorem Data.exists_metricScalarTerms (d : Data M) :
    ∃ (s : Finset M) (F : s → d.Space → EM) (C : s → Fin 2 → Fin 2 → M → ℝ),
      (∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (F i)) ∧
      (∀ i j k, ContMDiff HS 𝓘(ℝ) ∞ (C i j k)) ∧
      ∀ (x : M) (v w : TangentSpace HS x),
        inner ℝ v w = ∑ i : s, ∑ j : Fin 2, ∑ k : Fin 2,
          C i j k x *
            (mvfderiv HS (F i ∘ d.inclusion) x v) j *
            (mvfderiv HS (F i ∘ d.inclusion) x w) k := by
  classical
  obtain ⟨s, F, U, hU, hcov, hF, hinv⟩ := d.exists_finiteAmbientCoordinateCover
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate HS isClosed_univ U hU hcov
  let L (i : s) (x : M) := mvfderiv HS (F i ∘ d.inclusion) x
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let X (i : s) (j : Fin 2) (x : M) : TangentSpace HS x := (L i x).inverse (b j)
  let C (i : s) (j k : Fin 2) (x : M) := ρ i x * inner ℝ (X i j x) (X i k x)
  have hX (i : s) (j : Fin 2) (x : M) (hx : x ∈ U i) :
      ContMDiffAt HS (HS).tangent ∞ (fun y ↦ TotalSpace.mk' EM y (X i j y)) x :=
    contMDiffAt_inverseCoordinateField ((hF i).comp d.smooth_inclusion).contMDiffAt (hinv i x hx) _
  have hC (i : s) (j k : Fin 2) : ContMDiff HS 𝓘(ℝ) ∞ (C i j k) := by
    intro x
    by_cases hx : x ∈ tsupport (ρ i)
    · have hxU := hρ i hx
      exact ((ρ i).contMDiff.contMDiffAt.mul ((hX i j x hxU).inner_bundle (hX i k x hxU))).contMDiffWithinAt
    · refine ((contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      simp only [C, hy, Pi.zero_apply, zero_mul]
  refine ⟨s, F, C, hF, hC, ?_⟩
  intro x v w
  have hexpand (i : s) (hx : x ∈ U i) (v : TangentSpace HS x) :
      ∑ j : Fin 2, (L i x v) j • X i j x = v := by
    have hlin := congrArg ((L i x).inverse : EM → TangentSpace HS x)
      (b.toBasis.sum_repr (L i x v))
    have hrepr (j : Fin 2) : b.toBasis.repr (L i x v) j = (L i x v) j :=
      EuclideanSpace.basisFun_repr (Fin 2) ℝ _ _
    have hL : (L i x).IsInvertible := hinv i x hx
    simpa only [map_sum, map_smul, OrthonormalBasis.coe_toBasis, hrepr,
      hL.inverse_apply_self, X] using hlin
  have hsum (i : s) : ∑ j : Fin 2, ∑ k : Fin 2,
      C i j k x * (L i x v) j * (L i x w) k = ρ i x * inner ℝ v w := by
    by_cases hx : x ∈ tsupport (ρ i)
    · have hxU := hρ i hx
      have hp :
          ((∑ j : Fin 2, (L i x v) j • X i j x), (∑ k : Fin 2, (L i x w) k • X i k x)) =
            (v, w) := Prod.ext (hexpand i hxU v) (hexpand i hxU w)
      have hsum := congrArg (fun p : TangentSpace HS x × TangentSpace HS x ↦
        ρ i x * inner ℝ p.1 p.2) hp
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
        Finset.mul_sum] at hsum
      rw [Finset.sum_comm] at hsum
      rw [← hsum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [C]
      ring
    · simp only [C, image_eq_zero_of_notMem_tsupport hx, zero_mul, Finset.sum_const_zero]
  change _ = ∑ i : s, ∑ j : Fin 2, ∑ k : Fin 2, C i j k x * (L i x v) j * (L i x w) k
  simp_rw [hsum]
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, ρ.sum_eq_one (mem_univ _), one_mul]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_metricScalarTerms
