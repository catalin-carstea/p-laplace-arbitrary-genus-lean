import PositiveTangentMetric
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

noncomputable section

open Set Function Topology TopologicalSpace Bundle Bornology
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceExtension

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- A smooth positive tangent form near a compact set of a compact manifold
extends to a global smooth metric, agreeing exactly along the compact set. -/
theorem exists_completedTangentMetric (K V : Set X) (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) (R : ∀ z : X, BilinearFiber I z)
    (hR : ContMDiffOn I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
      (fun z ↦ TotalSpace.mk' (BilinearModel E) z (R z)) V)
    (hSym : ∀ z ∈ V, ∀ v w, R z v w = R z w v)
    (hPos : ∀ z ∈ V, ∀ v, v ≠ 0 → 0 < R z v v) :
    ∃ g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _),
      ∀ z ∈ K, ∀ v w, g.inner z v w = R z v w := by
  classical
  let : LocallyCompactSpace X := inferInstance
  obtain ⟨U, hU, hKU, hUV, _⟩ := exists_open_between_and_isCompact_closure hK hV hKV
  obtain ⟨c, hc, hcI, hcU, hcK⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := I) (n := ⊤) hU hK.isClosed hKU
  have hcV : tsupport c ⊆ V := by
    rw [tsupport, hcU]
    exact hUV
  obtain ⟨b⟩ := TauCeti.nonempty_contMDiffRiemannianMetric
    (IB := I) (n := ⊤) (F := E) (E := (TangentSpace I : X → Type _))
  let Q (z : X) : BilinearFiber I z := c z • R z + (1 - c z) • b.inner z
  have hQ : ContMDiff I (I.prod 𝓘(ℝ, BilinearModel E)) ∞
      (fun z ↦ TotalSpace.mk' (BilinearModel E) z (Q z)) :=
    (hc.contMDiffOn.smul_section_of_tsupport hV hcV hR).add_section
      ((contMDiff_const.sub hc).smul_section b.contMDiff)
  have hc_mem (z : X) : c z ∈ Icc (0 : ℝ) 1 := hcI (mem_range_self z)
  have hcz (z : X) (hz : z ∉ V) : c z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hcV h))
  have hsymm (z : X) (v w : TangentSpace I z) : Q z v w = Q z w v := by
    by_cases hz : z ∈ V
    · simp only [Q, add_apply, smul_apply, hSym z hz v w, b.symm z v w]
    · simpa [Q, hcz z hz] using b.symm z v w
  have hpos (z : X) (v : TangentSpace I z) (hv : v ≠ 0) : 0 < Q z v v := by
    by_cases hc0 : c z = 0
    · simpa [Q, hc0] using b.pos z v hv
    · have hz : z ∈ V := by
        by_contra hz
        exact hc0 (hcz z hz)
      have hcp : 0 < c z := lt_of_le_of_ne (hc_mem z).1 (Ne.symm hc0)
      exact add_pos_of_pos_of_nonneg (mul_pos hcp (hPos z hz v hv))
        (mul_nonneg (sub_nonneg.mpr (hc_mem z).2) (b.pos z v hv).le)
  let g : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : X → Type _) :=
    { inner := Q
      symm := hsymm
      pos := hpos
      isVonNBounded := fun z ↦ by
        let B : E →L[ℝ] E →L[ℝ] ℝ := Q z
        change IsVonNBounded ℝ {v | B v v < 1}
        exact isVonNBounded_bilinear_unitSublevel B (hpos z)
      contMDiff := hQ }
  refine ⟨g, fun z hz v w ↦ ?_⟩
  change Q z v w = R z v w
  simp [Q, (hcK z).mp hz]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.exists_completedTangentMetric
