import Proof.Glue.ImmersionDeveloping
import SurfaceDoubleAmbientMap
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The conformal phase on the collar double from the GN immersion

For every smooth metric `gM` on `M` (oriented by an admissible family `c`) and every collar datum
`d`, the GN readout of the punctured extension `Space d` is transported to the open set
`U = ambientMap⁻¹(Punctured d b)` of the actual collar double `d.Space`, which contains the front
copy `range d.inclusion`. This gives the inputs `(U, hU, κ, hκ, hImm, logFactor, hlogFactor,
hJac, hConf)` of `reconstructionNoncriticalWitnessPremise_of_conformalPhase`, with the developing
Jacobian condition `hJac` in `fderiv` form (the adapter states it through
`surfaceDevelopingJacobian`, which is `fderiv` by `surfaceDevelopingJacobian_eq_fderiv`; that
module is not imported here because of the `continuous_euclideanJacobian` name clash).
-/

noncomputable section

open Set Function Topology Bundle Filter TauCeti TopologicalSpace
open scoped Manifold ContDiff Bundle Topology RealInnerProductSpace

set_option backward.isDefEq.respectTransparency false

namespace PLaplaceGenus.ImmersionGlue

open PLaplaceGenus.SurfaceDouble SurfaceExtension RelativelyCompactSurfaceChart

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "IA" => (𝓡 2)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] [T2Space M]


set_option maxHeartbeats 2000000 in
/-- **The conformal phase on the collar double.** -/
theorem exists_conformalPhase_of_orientedAtlas [CompactSpace M] [ConnectedSpace M]
    [Nonempty (Boundary M)] {ι : Type} [Fintype ι]
    {c : ι → RelativelyCompactSurfaceChart M} (hc : ∀ i, (c i).chart ∈ atlas H M)
    (horient : ∀ i j, ∀ q ∈ ((c i).coordinateChange (c j)).source,
      0 < (fderivWithin ℝ ((c i).coordinateChange (c j))
        ((c i).coordinateChange (c j)).source q).det)
    (hcover : (⋃ i, (c i).innerSource) = univ)
    (gM : ContMDiffRiemannianMetric HS ∞ SurfacePlane (TangentSpace HS : M → Type))
    (d : Data M) :
    ∃ (U : Opens d.Space) (hU : range d.inclusion ⊆ U) (κ : U → E) (logFactor : U → ℝ),
      ContMDiff IA IA ∞ κ ∧ (∀ y, Injective (mfderiv IA IA κ y)) ∧
      ContMDiff IA IR ∞ logFactor ∧
      ContMDiff HS IA ∞ (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) ∧
      (∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ
        ((κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) ∘
          (c i).coordinates.symm) q).det) ∧
      ∀ x (v w : TangentSpace HS x), gM.toContinuousRiemannianMetric.inner x v w =
        Real.exp (2 * logFactor ⟨d.inclusion x, hU (mem_range_self x)⟩) *
          @inner ℝ E _
            (mfderiv HS IA (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) x v)
            (mfderiv HS IA (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) x w) := by
  let : RiemannianBundle (TangentSpace HS : M → Type) := ⟨gM.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle HS ∞ E (TangentSpace HS : M → Type) :=
    ⟨⟨gM.inner, gM.contMDiff, fun _ _ _ => rfl⟩⟩
  obtain ⟨A⟩ := exists_areaForm_of_orientedAtlas hc horient hcover
  let b : Boundary M := Classical.choice inferInstance
  obtain ⟨g, -, -, hfront, -, -, -, -, κ, lam, hκ, hImm, -, hlam, hconf, -⟩ :=
    PLaplaceGenus.ComplexAtlas.GNReadout.exists_readout_puncturedDouble_proved d A b
  have hamb := ambientMap_isLocalDiffeomorph d
  let U : Opens d.Space := ⟨ambientMap d ⁻¹' (Punctured d b : Set (Space d)),
    (Punctured d b).isOpen.preimage hamb.contMDiff.continuous⟩
  have hU : range d.inclusion ⊆ U := by
    rintro _ ⟨x, rfl⟩
    change ambientMap d (d.inclusion x) ∈ (Punctured d b : Set (Space d))
    rw [ambientMap_inclusion]
    exact (retainedFront d b x).property
  let r : U → Punctured d b := fun z => ⟨ambientMap d z.val, z.property⟩
  have hr : ContMDiff IA IA ∞ r :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp (hamb.contMDiff.comp contMDiff_subtype_val)
  have hrImm : ∀ y, Injective (mfderiv IA IA r y) := by
    intro y
    have hval : ((Subtype.val : Punctured d b → Space d) ∘ r) = ambientMap d ∘ Subtype.val := rfl
    have hkey : ∀ v, mfderiv IA IA r y v = mfderiv IA IA (ambientMap d ∘ Subtype.val) y v := by
      intro v
      rw [← hval]
      exact (TauCeti.Manifold.mfderiv_subtype_val_comp_apply v).symm
    have hinj : Injective (mfderiv IA IA (ambientMap d ∘ (Subtype.val : U → d.Space)) y) := by
      rw [mfderiv_comp y (hamb.contMDiff.mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
      exact (hamb.isInvertible_mfderiv (by simp) y.val).injective.comp
        (TauCeti.Manifold.mfderiv_subtype_val_injective y)
    intro v w hvw
    apply hinj
    rw [← hkey, ← hkey, hvw]
  have hrf : (r ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) =
      retainedFront d b := by
    funext x
    exact Subtype.ext (ambientMap_inclusion d x)
  -- the core construction, for a developing map with the chart sign already normalised
  have core : ∀ κ₀ : Punctured d b → E, ContMDiff IA IA ∞ κ₀ →
      (∀ q, Injective (mfderiv IA IA κ₀ q)) →
      (∀ q v w, g.inner q.val v w =
        Real.exp (2 * lam q) * ⟪mfderiv IA IA κ₀ q v, mfderiv IA IA κ₀ q w⟫) →
      (∀ i q, q ∈ (c i).domain → 0 < chartDet (κ₀ ∘ retainedFront d b) (c i) q) →
      ∃ (U : Opens d.Space) (hU : range d.inclusion ⊆ U) (κ : U → E) (logFactor : U → ℝ),
        ContMDiff IA IA ∞ κ ∧ (∀ y, Injective (mfderiv IA IA κ y)) ∧
        ContMDiff IA IR ∞ logFactor ∧
        ContMDiff HS IA ∞ (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) ∧
        (∀ i q, q ∈ (c i).domain → 0 < (fderiv ℝ
          ((κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) ∘
            (c i).coordinates.symm) q).det) ∧
        ∀ x (v w : TangentSpace HS x), gM.toContinuousRiemannianMetric.inner x v w =
          Real.exp (2 * logFactor ⟨d.inclusion x, hU (mem_range_self x)⟩) *
            @inner ℝ E _
              (mfderiv HS IA (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) x v)
              (mfderiv HS IA (κ ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U))
                x w) := by
    intro κ₀ hκ₀ hImm₀ hconf₀ hpos
    have hcomp : ((κ₀ ∘ r) ∘ fun x : M => (⟨d.inclusion x, hU (mem_range_self x)⟩ : U)) =
        κ₀ ∘ retainedFront d b := by
      rw [Function.comp_assoc, hrf]
    refine ⟨U, hU, κ₀ ∘ r, lam ∘ r, hκ₀.comp hr, fun y => ?_, hlam.comp hr, ?_, ?_, ?_⟩
    · rw [mfderiv_comp y (hκ₀.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp))]
      exact (hImm₀ _).comp (hrImm y)
    · rw [hcomp]
      exact hκ₀.comp (retainedFront_smooth d b)
    · intro i q hq
      rw [hcomp]
      exact hpos i q hq
    · intro x v w
      rw [hcomp]
      have hl : (lam ∘ r) ⟨d.inclusion x, hU (mem_range_self x)⟩ = lam (retainedFront d b x) :=
        congrArg lam (congrFun hrf x)
      rw [hl]
      have hD : ∀ u : TangentSpace HS x, mfderiv HS IA (κ₀ ∘ retainedFront d b) x u =
          mfderiv IA IA κ₀ (retainedFront d b x) (mfderiv HS IA (retainedFront d b) x u) := by
        intro u
        rw [mfderiv_comp x (hκ₀.mdifferentiableAt (by simp))
          ((retainedFront_smooth d b).mdifferentiableAt (by simp))]
        rfl
      have hF : ∀ u : TangentSpace HS x, mfderiv HS IA (front d) x u =
          mfderiv HS IA (retainedFront d b) x u := fun u =>
        TauCeti.Manifold.mfderiv_subtype_val_comp_apply (f := retainedFront d b) u
      rw [hD, hD]
      have h1 : gM.toContinuousRiemannianMetric.inner x v w = ⟪v, w⟫ := rfl
      rw [h1, ← hfront x v w, hF, hF]
      exact hconf₀ (retainedFront d b x) _ _
  -- uniform sign of the chart Jacobians, and the reflection if negative
  have hK : ContMDiff HS IA ∞ (κ ∘ retainedFront d b) := hκ.comp (retainedFront_smooth d b)
  have hKImm : ∀ x, Injective (mfderiv HS IA (κ ∘ retainedFront d b) x) := by
    intro x
    rw [mfderiv_comp x (hκ.mdifferentiableAt (by simp))
      ((retainedFront_smooth d b).mdifferentiableAt (by simp))]
    exact (hImm _).comp (retainedFront_mfderiv_injective d b x)
  have hCover : (⋃ i, (c i).source) = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨i, (c i).innerSource_subset_source hi⟩
  rcases chartDet_uniform_sign hc horient hCover _ hK hKImm with hs | hs
  · exact core κ hκ hImm hconf hs
  · have hflip : ∀ q, mfderiv IA IA (planeFlip ∘ κ) q = planeFlip.comp (mfderiv IA IA κ q) := by
      intro q
      rw [mfderiv_comp q ((planeFlip.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp))
        (hκ.mdifferentiableAt (by simp)), planeFlip.mfderiv_eq]
    refine core (planeFlip ∘ κ) ((planeFlip.contDiff (n := ∞)).contMDiff.comp hκ)
      (fun q => ?_) (fun q v w => ?_) (fun i q hq => ?_)
    · rw [hflip]
      exact injective_planeFlip.comp (hImm q)
    · rw [hflip, hconf q v w]
      exact congrArg _ (inner_planeFlip (mfderiv IA IA κ q v) (mfderiv IA IA κ q w)).symm
    · have h := chartDet_planeFlip _ hK (c i) (hc i) hq
      rw [show planeFlip ∘ κ ∘ retainedFront d b = (planeFlip ∘ κ) ∘ retainedFront d b from rfl]
        at h
      rw [h]
      exact neg_pos.mpr (hs i q hq)

end PLaplaceGenus.ImmersionGlue

#print axioms PLaplaceGenus.ImmersionGlue.exists_conformalPhase_of_orientedAtlas
