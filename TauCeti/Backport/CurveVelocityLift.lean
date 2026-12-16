-- Backport adapter (unified env, genus worker 2026-12-15): the velocity-lift section of
-- `TauCeti.Geometry.Manifold.MFDeriv.Curve` from the conformal-poisson-lean package of main 607497e
-- (lines 574-631, 637-659 and 717-760, verbatim except two `rfl` proofs
-- that need `curveVelocityWithin_univ` because 66dd4d8 does not expose `curveVelocity`), absent from the 66dd4d8 version of that module.
-- Only user: BoundaryRiemannianCircleDensity.
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Tangent

@[expose] public section

noncomputable section

open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

open Bundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ : 𝕜 → M} {s : Set 𝕜} {t : 𝕜}

variable (I) in
/-- **The velocity lift** of a curve to the tangent bundle: the curve `t ↦ (γ t, γ' t)`, with the
velocity taken within the parameter set `s`. It inherits the junk values of
`TauCeti.Manifold.curveVelocityWithin` where `γ` is not differentiable within `s`. -/
def curveVelocityLiftWithin (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) : TangentBundle I M :=
  TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t)

variable (I) in
/-- The velocity lift of a curve, with unrestricted velocity. This is the `s = Set.univ` case of
`TauCeti.Manifold.curveVelocityLiftWithin`. -/
def curveVelocityLift (γ : 𝕜 → M) : 𝕜 → TangentBundle I M :=
  curveVelocityLiftWithin I γ Set.univ

/-- The defining formula for the velocity lift. -/
theorem curveVelocityLiftWithin_apply (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    curveVelocityLiftWithin I γ s t =
      TotalSpace.mk' E (γ t) (curveVelocityWithin I γ s t) := (rfl)

/-- The defining formula for the unrestricted velocity lift. -/
theorem curveVelocityLift_apply (γ : 𝕜 → M) (t : 𝕜) :
    curveVelocityLift I γ t = TotalSpace.mk' E (γ t) (curveVelocity I γ t) := by
  -- 66dd4d8 does not expose `curveVelocity`; go through `curveVelocityWithin_univ`.
  rw [curveVelocityLift, curveVelocityLiftWithin_apply, curveVelocityWithin_univ]

/-- The velocity lift taken within the whole parameter space is the unrestricted lift. -/
@[simp]
theorem curveVelocityLiftWithin_univ (γ : 𝕜 → M) :
    curveVelocityLiftWithin I γ Set.univ = curveVelocityLift I γ := (rfl)

/-- The velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLiftWithin_proj (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).proj = γ t := (rfl)

/-- The fibre component of the velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLiftWithin_snd (γ : 𝕜 → M) (s : Set 𝕜) (t : 𝕜) :
    (curveVelocityLiftWithin I γ s t).2 = curveVelocityWithin I γ s t := (rfl)

/-- The unrestricted velocity lift lies over the curve. -/
@[simp]
theorem curveVelocityLift_proj (γ : 𝕜 → M) (t : 𝕜) :
    (curveVelocityLift I γ t).proj = γ t := (rfl)

/-- The fibre component of the unrestricted velocity lift is the velocity of the curve. -/
@[simp]
theorem curveVelocityLift_snd (γ : 𝕜 → M) (t : 𝕜) :
    (curveVelocityLift I γ t).2 = curveVelocity I γ t := by
  rw [curveVelocityLift_apply]

/-- The tangent map of the curve applied to the unit tangent vector is the velocity lift. -/
theorem tangentMapWithin_unit_eq_curveVelocityLiftWithin {u : Set 𝕜} (t : 𝕜) :
    tangentMapWithin 𝓘(𝕜, 𝕜) I γ u
        (TotalSpace.mk' 𝕜 t ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) t).symm 1)) =
      curveVelocityLiftWithin I γ u t := by
  have hunit : (NormedSpace.fromTangentSpace (𝕜 := 𝕜) t).symm (1 : 𝕜) =
      (1 : 𝕜) := by
    apply (NormedSpace.fromTangentSpace (𝕜 := 𝕜) t).injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  apply TotalSpace.ext
  · exact tangentMapWithin_proj
  · rw [tangentMapWithin_snd, curveVelocityLiftWithin_snd, hunit,
      curveVelocityWithin_apply]
    rfl


variable [IsManifold I 1 M]


/-- The within-domain velocity lift of a `C^n` curve is `C^m` on a domain with unique manifold
derivatives, when `m + 1 ≤ n`. -/
theorem _root_.ContMDiffOn.contMDiffOn_curveVelocityLiftWithin {m n : ℕ∞ω} {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I n γ u) (hmn : m + 1 ≤ n)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContMDiffOn 𝓘(𝕜, 𝕜) I.tangent m (curveVelocityLiftWithin I γ u) u := by
  let ι : 𝕜 → TangentBundle 𝓘(𝕜, 𝕜) 𝕜 := fun t ↦
    TotalSpace.mk' 𝕜 t ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) t).symm 1)
  have hι : ContMDiff 𝓘(𝕜, 𝕜) 𝓘(𝕜, 𝕜).tangent m ι := by
    intro t
    rw [contMDiffAt_totalSpace_iff]
    refine ⟨contMDiffAt_id, ?_⟩
    refine (contMDiffAt_const (c := (1 : 𝕜))).congr_of_eventuallyEq ?_
    filter_upwards with r
    rw [trivializationAt_model_space_apply]
    rfl
  have htangent := hγ.contMDiffOn_tangentMapWithin hmn hu
  have hcomp := htangent.comp hι.contMDiffOn (fun t ht ↦ by simpa [ι] using ht)
  refine hcomp.congr fun t _ ↦ ?_
  exact (tangentMapWithin_unit_eq_curveVelocityLiftWithin (I := I) (u := u) t).symm

/-- The within-domain velocity lift of a `C¹` curve is continuous on a domain with unique
manifold derivatives. -/
theorem ContMDiffOn.continuousOn_curveVelocityLiftWithin {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u)
    (hu : UniqueMDiffOn 𝓘(𝕜, 𝕜) u) :
    ContinuousOn (curveVelocityLiftWithin I γ u) u :=
  (hγ.contMDiffOn_curveVelocityLiftWithin (m := 0) (by simp) hu).continuousOn

/-- The velocity lift of a `C¹` curve is continuous on an open parameter set. The openness
ensures that the unrestricted velocity in `curveVelocityLift` agrees with the derivative within
the parameter set. -/
theorem ContMDiffOn.continuousOn_curveVelocityLift {u : Set 𝕜}
    (hγ : ContMDiffOn 𝓘(𝕜, 𝕜) I 1 γ u) (hu : IsOpen u) :
    ContinuousOn (curveVelocityLift I γ) u := by
  refine (ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ hu.uniqueMDiffOn).congr
    fun t ht ↦ ?_
  rw [curveVelocityLiftWithin_apply, curveVelocityLift_apply,
    curveVelocityWithin_of_mem_nhds (hu.mem_nhds ht)]

/-- The unrestricted case of `ContMDiffOn.continuousOn_curveVelocityLift`. -/
theorem ContMDiff.continuous_curveVelocityLift
    (hγ : ContMDiff 𝓘(𝕜, 𝕜) I 1 γ) : Continuous (curveVelocityLift I γ) := by
  rw [← continuousOn_univ, ← curveVelocityLiftWithin_univ]
  exact ContMDiffOn.continuousOn_curveVelocityLiftWithin hγ.contMDiffOn uniqueMDiffOn_univ


end TauCeti.Manifold

end

end
