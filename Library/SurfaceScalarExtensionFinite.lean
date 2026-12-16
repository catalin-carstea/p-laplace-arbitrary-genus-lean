import SurfaceSmoothExtension
import ManifoldSlabReflection

noncomputable section

open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))
set_option quotPrecheck false in
local notation "TP" => (𝓘(ℝ).prod (𝓡 1))

theorem contMDiffOn_normalRay :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ normalRay (Ici 0) := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  have hL (s : ℝ) : L s 0 = s := by simp [L, PiLp.smul_apply]
  have hmap : MapsTo L (Ici (0 : ℝ)) (range (𝓡∂ 1)) := by
    intro u hu
    rw [range_modelWithCornersEuclideanHalfSpace]
    change 0 ≤ L u 0
    rw [hL]
    exact hu
  have hc : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) ∞ ((𝓡∂ 1).symm ∘ L) (Ici 0) :=
    (𝓡∂ 1).contMDiffOn_symm.comp L.contDiff.contMDiff.contMDiffOn hmap
  apply hc.congr
  intro u hu
  apply Subtype.ext
  change (normalRay u).val = ((𝓡∂ 1).symm (L u)).val
  rw [modelWithCornersEuclideanHalfSpace_symm_apply_of_le (by rw [hL]; exact hu)]
  ext i
  rw [Subsingleton.elim i 0, normalRay_coe_apply, hL, max_eq_left hu]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]
  [Nonempty (Boundary M)]
variable (d : Data M)

instance : Nonempty (Cylinder M d.a) :=
  let b := Classical.choice (inferInstance : Nonempty (Boundary M))
  ⟨⟨(b, 0), mem_univ _, neg_neg_of_pos d.width_pos, d.width_pos⟩⟩

def Data.forwardScalar (g : M → ℝ) (q : ℝ × Boundary M) : ℝ :=
  g (d.e (q.2, normalRay q.1))

omit [Nonempty (Boundary M)] in
theorem Data.contMDiffOn_forwardScalar {n : ℕ∞} {g : M → ℝ}
    (hg : ContMDiff HS 𝓘(ℝ) n g) :
    ContMDiffOn TP 𝓘(ℝ) n (d.forwardScalar g) (Ico 0 d.a ×ˢ univ) := by
  have hp : ContMDiffOn TP BP n (fun q : ℝ × Boundary M ↦ (q.2, normalRay q.1))
      (Ico 0 d.a ×ˢ univ) := by
    apply contMDiff_snd.contMDiffOn.prodMk
    refine (contMDiffOn_normalRay.of_le (by simp)).comp contMDiff_fst.contMDiffOn ?_
    exact fun _ hq ↦ hq.1.1
  have hm : MapsTo (fun q : ℝ × Boundary M ↦ (q.2, normalRay q.1))
      (Ico 0 d.a ×ˢ univ) d.e.source := by
    intro q hq
    rw [d.source]
    refine ⟨mem_univ _, ?_⟩
    rw [mem_normalIio, normalRay_coe_apply, max_eq_left hq.1.1]
    exact hq.1.2.trans_le d.width_le
  exact hg.comp_contMDiffOn ((d.e.contMDiffOn.of_le (by simp)).comp hp hm)

def Data.scalarExtension (k : ℕ) (g : M → ℝ) (z : d.Space) : ℝ :=
  if 0 ≤ time z then g z.val.1 else
    let q := (d.cyl_openEmbedding.toOpenPartialHomeomorph d.cylMap).symm z
    slabReflection (k + 1) (d.forwardScalar g) (q.val.2, q.val.1)

theorem Data.scalarExtension_inclusion (k : ℕ) (g : M → ℝ) (x : M) :
    d.scalarExtension k g (d.inclusion x) = g x := by
  have hx : 0 ≤ time (d.inclusion x) := d.nonneg x
  simp only [Data.scalarExtension, ite_eq_left hx]
  rfl

theorem Data.scalarExtension_cylinder (k : ℕ) (g : M → ℝ) (q : Cylinder M d.a) :
    d.scalarExtension k g (d.cylMap q) =
      slabReflection (k + 1) (d.forwardScalar g) (q.val.2, q.val.1) := by
  by_cases hq : 0 ≤ time (d.cylMap q)
  · rw [Data.scalarExtension, ite_eq_left hq, slabReflection_of_nonneg _ _ hq]
    rfl
  · rw [Data.scalarExtension, ite_eq_right hq, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- Exact finite-order scalar extension across the whole signed collar. -/
theorem Data.contMDiff_scalarExtension (k : ℕ) {g : M → ℝ}
    (hg : ContMDiff HS 𝓘(ℝ) k g) :
    ContMDiff (𝓡 2) 𝓘(ℝ) k (d.scalarExtension k g) := by
  let : IsManifold (𝓡 1) ∞ (Boundary M) :=
    TauCeti.isManifold_boundary (n := 1) (M := M) (k := ∞)
  have deck (i j : Bool) (x : d.Piece i) (y : d.Piece j)
      (hxy : d.pieceMap i x = d.pieceMap j y) :
      ∃ T : d.Piece i → d.Piece j, ContMDiffAt (𝓡 2) (𝓡 2) k T x ∧
        d.pieceMap j ∘ T =ᶠ[𝓝 x] d.pieceMap i := by
    obtain ⟨T, hT, heq⟩ := d.pieceDeck i j x y hxy
    exact ⟨T, hT.of_le (by simp), heq⟩
  apply (TauCeti.contMDiff_iff_chartedSpaceOfIsOpenEmbedding d.pieceOpen d.pieceCover deck).2
  intro i
  cases i
  · have heq : d.scalarExtension k g ∘ d.pieceMap false =
        g ∘ Subtype.val ∘ interiorDiffeomorph.symm := funext fun y ↦
      d.scalarExtension_inclusion k g (interiorDiffeomorph.symm y)
    rw [heq]
    exact hg.comp (contMDiff_subtype_val.comp (interiorDiffeomorph.symm.contMDiff.of_le (by simp)))
  · let u := slabReflection (k + 1) (d.forwardScalar g)
    have hu : ContMDiffOn TP 𝓘(ℝ) k u (Ioo (-d.a) d.a ×ˢ univ) :=
      contMDiffOn_slabReflection (Nat.lt_succ_self k) _ (d.contMDiffOn_forwardScalar hg)
    have hflip : ContMDiff CP TP k (fun q : Cylinder M d.a ↦ (q.val.2, q.val.1)) :=
      (contMDiff_snd.comp contMDiff_subtype_val).prodMk
        (contMDiff_fst.comp contMDiff_subtype_val)
    have hg' : ContMDiff CP 𝓘(ℝ) k (fun q : Cylinder M d.a ↦ u (q.val.2, q.val.1)) :=
      hu.comp_contMDiff hflip (fun q ↦ ⟨q.property.2, mem_univ _⟩)
    have heq : d.scalarExtension k g ∘ d.pieceMap true =
        (fun q : Cylinder M d.a ↦ u (q.val.2, q.val.1)) ∘ cylinderDiffeomorph.symm :=
      funext fun y ↦ d.scalarExtension_cylinder k g (cylinderDiffeomorph.symm y)
    rw [heq]
    exact hg'.comp (cylinderDiffeomorph.symm.contMDiff.of_le (by simp))

/-- A positive smooth scalar has a strictly positive finite-order
extension, using finite-order extension of its logarithm. -/
theorem Data.exists_positive_contMDiff_extension (k : ℕ) {g : M → ℝ}
    (hg : ContMDiff HS 𝓘(ℝ) k g) (hp : ∀ x, 0 < g x) :
    ∃ G : d.Space → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ) k G ∧
      (∀ z, 0 < G z) ∧ ∀ x, G (d.inclusion x) = g x := by
  let h := Real.log ∘ g
  have hh : ContMDiff HS 𝓘(ℝ) k h := by
    intro x
    exact (((Real.contDiffAt_log.mpr (ne_of_gt (hp x))).contMDiffAt).comp x
      hg.contMDiffAt).contMDiffWithinAt
  refine ⟨Real.exp ∘ d.scalarExtension k h,
    Real.contDiff_exp.contMDiff.comp (d.contMDiff_scalarExtension k hh),
    fun z ↦ Real.exp_pos _, ?_⟩
  intro x
  simp only [Function.comp_apply, d.scalarExtension_inclusion, h, Real.exp_log (hp x)]

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.contMDiff_scalarExtension
#print axioms PLaplaceGenus.SurfaceExtension.Data.exists_positive_contMDiff_extension
