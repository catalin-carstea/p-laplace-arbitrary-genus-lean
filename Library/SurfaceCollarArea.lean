import AreaFormTimeTransport
import OrientedBilinearRay
import SurfaceDoubleCylinder
import SurfaceScalarExtensionFinite

noncomputable section

open Set Filter Function Topology Bundle
open scoped Manifold ContDiff Topology Bundle

namespace PLaplaceGenus.SurfaceDouble

open SurfaceExtension TauCeti.EuclideanHalfSpace

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
set_option quotPrecheck false in
local notation "CP" => ((𝓡 1).prod 𝓘(ℝ))
set_option quotPrecheck false in
local notation "BP" => ((𝓡 1).prod (𝓡∂ 1))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

local instance : IsManifold (𝓡 1) ∞ (Boundary M) :=
  TauCeti.isManifold_boundary (n := 1) (M := M) (k := ∞)

/-- Identify the signed time tangent line with the normal half-line
model. The coordinate at the sole index is the time. -/
def normalLinear : ℝ →L[ℝ] E₁ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)

@[simp] theorem normalLinear_coord (t : ℝ) : normalLinear t 0 = t := by
  simp [normalLinear, PiLp.smul_apply]

theorem normalLinear_surjective : Surjective normalLinear := by
  intro v
  refine ⟨v 0, ?_⟩
  ext i
  rw [Subsingleton.elim i 0, normalLinear_coord]

theorem mfderiv_normalRay {t : ℝ} (ht : 0 < t) :
    mfderiv 𝓘(ℝ) (𝓡∂ 1) normalRay t = normalLinear := by
  have hw : writtenInExtChartAt 𝓘(ℝ) (𝓡∂ 1) t normalRay =ᶠ[𝓝 t] normalLinear := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    change (normalRay u).val = normalLinear u
    ext i
    rw [Subsingleton.elim i 0, normalRay_coe_apply, normalLinear_coord, max_eq_left (le_of_lt hu)]
  rw [mfderiv, ite_eq_left ((contMDiffAt_normalRay ht).mdifferentiableAt (by simp)),
    ModelWithCorners.range_eq_univ, fderivWithin_univ]
  change fderiv ℝ (writtenInExtChartAt 𝓘(ℝ) (𝓡∂ 1) t normalRay) t = normalLinear
  rw [hw.fderiv_eq, ContinuousLinearMap.fderiv]

variable (d : Data M) (A : AreaFormOn HS M univ)

theorem halfCollar_source (b : Boundary M) {t : ℝ} (h0 : 0 ≤ t) (ht : t < d.a) :
    (b, normalRay t) ∈ d.e.source := by
  rw [d.source]
  refine ⟨mem_univ _, ?_⟩
  rw [mem_normalIio, normalRay_coe_apply, max_eq_left h0]
  exact ht.trans_le d.width_le

/-- The source orientation, read in smooth coordinates on its one-sided
collar. -/
def halfCollarArea :
    AreaFormOn BP (Boundary M × EuclideanHalfSpace 1) d.e.source :=
  A.pullback d.e.open_source isOpen_univ d.e.contMDiffOn (mapsTo_univ _ _)
    (fun _ h ↦ ((d.e.isLocalDiffeomorphAt BP HS ∞ h).isInvertible_mfderiv (by simp)).surjective)

/-- The seam orientation held constant in the signed time direction. -/
def signedCollarArea : AreaFormOn CP (Boundary M × ℝ) univ :=
  (halfCollarArea d A).pullbackTimeBlock (g := fun _ : ℝ ↦ 0) contMDiff_const d.e.open_source
    (fun q _ ↦ by
      have h := halfCollar_source d q.1 (t := 0) le_rfl d.width_pos
      have hz : normalRay 0 = 0 := eq_zero_iff.mpr (by rw [normalRay_coe_apply, max_self])
      rwa [hz] at h)
    normalLinear normalLinear_surjective

def halfCollarBasis : Module.Basis (Fin 2) ℝ (E₁ × E₁) :=
  (((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis)).reindex finSumFinEquiv

/-- At every positive time in the original collar the oriented area
form lies in the same positive ray as its value at time zero, when
both are read in the common product tangent model. -/
theorem halfCollarArea_sameOrientation (b : Boundary M) {t : ℝ} (h0 : 0 ≤ t) (ht : t < d.a) :
    SameOrientation
      (show BilinearModel (E₁ × E₁) from (halfCollarArea d A).form (b, normalRay t))
      (show BilinearModel (E₁ × E₁) from (halfCollarArea d A).form (b, 0)) := by
  let area := halfCollarArea d A
  let e := halfCollarBasis
  have hsrc (u : ℝ) (hu : u ∈ Icc 0 t) : (b, normalRay u) ∈ d.e.source :=
    halfCollar_source d b hu.1 (hu.2.trans_lt ht)
  have hz : normalRay 0 = 0 := eq_zero_iff.mpr (by rw [normalRay_coe_apply, max_self])
  have hAt := hsrc t (right_mem_Icc.mpr h0)
  have hA0 := hsrc 0 (left_mem_Icc.mpr h0)
  rw [← hz]
  apply sameOrientation_of_mul_pos e (area.form (b, normalRay t)) (area.form (b, normalRay 0))
    (area.skew _ hAt) (area.skew _ hA0)
  rw [mul_comm]
  apply mul_pos_of_continuousOn_nonzero_Icc h0
  · exact area.continuousOn_along_time b 0 continuous_normalRay.continuousOn hsrc (e 0) (e 1)
  · intro u hu
    exact skewForm_nonzero_pair e _ (area.skew _ (hsrc u hu)) (area.nonzero _ (hsrc u hu))

end PLaplaceGenus.SurfaceDouble

#print axioms PLaplaceGenus.SurfaceDouble.halfCollarArea_sameOrientation
