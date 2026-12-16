import ManifoldSlabSmooth

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))
set_option quotPrecheck false in
local notation "TP" => (𝓘(ℝ).prod (𝓡 1))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [T2Space M] [CompactSpace M] [Nonempty (Boundary M)]

def blendScalar {B : Type*} (u v : ℝ × B → ℝ) (β : ℝ → ℝ) (p : ℝ × B) : ℝ :=
  if 0 ≤ p.1 then u p else β p.1 * v p

theorem smooth_blendScalar {B E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace B] [ChartedSpace E B] [IsManifold 𝓘(ℝ, E) ∞ B]
    {r a : ℝ} (hr : 0 < r)
    {u v : ℝ × B → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ u (Ico 0 a ×ˢ univ))
    (hv : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v (Ioo (-r) r ×ˢ univ))
    (heq : EqOn v u (Ico 0 r ×ˢ univ))
    (β : ContDiffBump (0 : ℝ)) (hβ : β.rOut < r) :
    ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (blendScalar u v β)
      (Ioo (-a) a ×ˢ univ) := by
  intro p hp
  rcases lt_trichotomy p.1 0 with hneg | hzero | hpos
  · by_cases hpr : p.1 ∈ Ioo (-r) r
    · have hloc := hv.contMDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hpr, mem_univ _⟩)
      have hmul := (β.contDiff.contMDiff.comp contMDiff_fst).contMDiffAt.mul hloc
      apply (hmul.congr_of_eventuallyEq _).contMDiffWithinAt
      filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds hneg)] with q hq
      simp only [blendScalar, ite_eq_right (not_le_of_gt hq), Pi.mul_apply, Function.comp_apply]
    · have hn : p.1 ∉ tsupport β := by
        rw [β.tsupport_eq]
        intro h
        have hdist := Metric.mem_closedBall.mp h
        rw [Real.dist_eq, sub_zero, abs_of_neg hneg] at hdist
        exact hpr ⟨by linarith, hneg.trans hr⟩
      refine ((contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds hneg),
        continuous_fst.continuousAt.eventually
          (notMem_tsupport_iff_eventuallyEq.mp hn)] with q hq hqβ
      simp only [blendScalar, ite_eq_right (not_le_of_gt hq), hqβ, Pi.zero_apply, zero_mul]
  · have hvp := hv.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show p ∈ Ioo (-r) r ×ˢ univ from ⟨⟨by linarith, by linarith⟩, mem_univ _⟩))
    apply (hvp.congr_of_eventuallyEq _).contMDiffWithinAt
    have hn : Metric.ball (0 : ℝ) β.rIn ∈ 𝓝 p.1 := by
      rw [hzero]
      exact Metric.ball_mem_nhds _ β.rIn_pos
    filter_upwards [continuous_fst.continuousAt.eventually hn,
      continuous_fst.continuousAt.eventually
        (Iio_mem_nhds (show p.1 < r by linarith))] with q hqb hqr
    by_cases hq : 0 ≤ q.1
    · simp only [blendScalar, ite_eq_left hq, heq ⟨⟨hq, hqr⟩, mem_univ _⟩]
    · simp only [blendScalar, ite_eq_right hq,
        β.one_of_mem_closedBall (Metric.ball_subset_closedBall hqb), one_mul]
  · have hup := (hu.mono
        (show Ioo (0 : ℝ) a ×ˢ (univ : Set B) ⊆ Ico 0 a ×ˢ univ from
          fun q hq ↦ ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2⟩)).contMDiffAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hpos, hp.1.2⟩, mem_univ _⟩)
    apply (hup.congr_of_eventuallyEq _).contMDiffWithinAt
    filter_upwards [continuous_fst.continuousAt.eventually (Ioi_mem_nhds hpos)] with q hq
    simp only [blendScalar, ite_eq_left (le_of_lt hq)]

/-- Every smooth scalar has a smooth extension to the signed ambient
surface, with exact pointwise restriction. -/
theorem Data.exists_smoothScalarExtension (d : Data M) {g : M → ℝ}
    (hg : ContMDiff HS 𝓘(ℝ) ∞ g) :
    ∃ G : d.Space → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ G ∧
      ∀ x, G (d.inclusion x) = g x := by
  let : IsManifold (𝓡 1) ∞ (Boundary M) :=
    TauCeti.isManifold_boundary (n := 1) (M := M) (k := ∞)
  let : CompactSpace (Boundary M) := isCompact_iff_compactSpace.mp
    (((𝓡∂ 2).isClosed_boundary (M := M) (n := ∞) (by simp)).isCompact)
  let u := d.forwardScalar g
  have hu : ContMDiffOn TP 𝓘(ℝ) ∞ u (Ico 0 d.a ×ˢ univ) := d.contMDiffOn_forwardScalar hg
  obtain ⟨r, v, hr, _, hv, heq⟩ := exists_smoothExtension_slab d.width_pos u hu
  let β : ContDiffBump (0 : ℝ) :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let w := blendScalar u v β
  have hw : ContMDiffOn TP 𝓘(ℝ) ∞ w (Ioo (-d.a) d.a ×ˢ univ) :=
    smooth_blendScalar hr hu hv heq β (by dsimp [β]; linarith)
  let G : d.Space → ℝ := fun z ↦
    if 0 ≤ time z then g z.val.1 else
      let q := (d.cyl_openEmbedding.toOpenPartialHomeomorph d.cylMap).symm z
      β q.val.2 * v (q.val.2, q.val.1)
  have hG (x : M) : G (d.inclusion x) = g x := by
    have hx : 0 ≤ time (d.inclusion x) := d.nonneg x
    simp only [G, ite_eq_left hx]
    rfl
  have hGc (q : Cylinder M d.a) : G (d.cylMap q) = w (q.val.2, q.val.1) := by
    by_cases hq : 0 ≤ time (d.cylMap q)
    · rw [show G (d.cylMap q) = g (d.cylMap q).val.1 by simp only [G, ite_eq_left hq]]
      change _ = if 0 ≤ q.val.2 then u (q.val.2, q.val.1) else _
      have hq' : 0 ≤ q.val.2 := hq
      rw [ite_eq_left hq']
      rfl
    · simp only [G, ite_eq_right hq, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      change _ = if 0 ≤ q.val.2 then u (q.val.2, q.val.1) else _
      have hq' : ¬ 0 ≤ q.val.2 := hq
      rw [ite_eq_right hq']
  refine ⟨G, ?_, hG⟩
  apply (TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding d.pieceOpen d.pieceCover d.pieceDeck).2
  intro i
  cases i
  · have he : G ∘ d.pieceMap false = g ∘ Subtype.val ∘ interiorDiffeomorph.symm :=
      funext fun y ↦ hG (interiorDiffeomorph.symm y)
    rw [he]
    exact hg.comp (contMDiff_subtype_val.comp interiorDiffeomorph.symm.contMDiff)
  · have hflip : ContMDiff CP TP ∞ (fun q : Cylinder M d.a ↦ (q.val.2, q.val.1)) :=
      (contMDiff_snd.comp contMDiff_subtype_val).prodMk
        (contMDiff_fst.comp contMDiff_subtype_val)
    have hgw : ContMDiff CP 𝓘(ℝ) ∞ (fun q : Cylinder M d.a ↦ w (q.val.2, q.val.1)) :=
      hw.comp_contMDiff hflip (fun q ↦ ⟨q.property.2, mem_univ _⟩)
    have he : G ∘ d.pieceMap true =
        (fun q : Cylinder M d.a ↦ w (q.val.2, q.val.1)) ∘ cylinderDiffeomorph.symm :=
      funext fun y ↦ hGc (cylinderDiffeomorph.symm y)
    rw [he]
    exact hgw.comp cylinderDiffeomorph.symm.contMDiff

/-- Extension of a strictly positive smooth scalar via its logarithm. -/
theorem Data.exists_positive_smoothScalarExtension (d : Data M) {g : M → ℝ}
    (hg : ContMDiff HS 𝓘(ℝ) ∞ g) (hp : ∀ x, 0 < g x) :
    ∃ G : d.Space → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ G ∧
      (∀ z, 0 < G z) ∧ ∀ x, G (d.inclusion x) = g x := by
  have hh : ContMDiff HS 𝓘(ℝ) ∞ (Real.log ∘ g) := by
    intro x
    exact (((Real.contDiffAt_log.mpr (ne_of_gt (hp x))).contMDiffAt).comp x
      hg.contMDiffAt).contMDiffWithinAt
  obtain ⟨G, hG, hEq⟩ := d.exists_smoothScalarExtension hh
  refine ⟨Real.exp ∘ G, Real.contDiff_exp.contMDiff.comp hG, fun _ ↦ Real.exp_pos _, ?_⟩
  intro x
  simp only [Function.comp_apply, hEq, Real.exp_log (hp x)]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_smoothScalarExtension
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_positive_smoothScalarExtension
