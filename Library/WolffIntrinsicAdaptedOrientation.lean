import WolffIntrinsicAdaptedJacobian
import WolffCompactDevelopingDeterminant
import WolffEnlargedSublevelManifold
import WolffEnlargedModulationImmersion

noncomputable section

open Filter Function Set Topology TopologicalSpace TauCeti
open scoped ContDiff Manifold

namespace PLaplaceGenus.Wolff

local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M]

/-- The intrinsic adapted matrix reads the ordinary derivative of a
local Euclidean remapping, including on the boundary. -/
theorem intrinsicAdaptedJacobian_eq_of_germ
    (κ Φ : M → E) (hκ : ContMDiff HS IE ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS IE κ x)) (hΦ : ContMDiff HS IE ∞ Φ)
    {x : M} (F : E → E) (hF : DifferentiableAt ℝ F (κ x))
    (hEq : Φ =ᶠ[𝓝 x] F ∘ κ) :
    intrinsicAdaptedJacobian κ Φ x = euclideanJacobian (fderiv ℝ F (κ x)) := by
  have hD : mfderiv HS IE Φ x = (fderiv ℝ F (κ x)).comp (mfderiv HS IE κ x) := by
    rw [hEq.mfderiv_eq (I := HS) (I' := IE),
      mfderiv_comp x hF.mdifferentiableAt (hκ.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
    exact ContinuousLinearMap.ext fun _ => rfl
  funext i j
  let P : E →L[ℝ] ℝ := EuclideanSpace.proj i
  have hP : mfderiv IE IR P (Φ x) = P := by
    rw [mfderiv_eq_fderiv,P.fderiv]
    exact ContinuousLinearMap.ext fun _ => rfl
  change mfderiv HS IR (P ∘ Φ) x (surfaceDevelopingDualVector κ j x) = _
  rw [mfderiv_comp x P.differentiableAt.mdifferentiableAt (hΦ.mdifferentiableAt (by simp)),
    hP,hD]
  change (fderiv ℝ F (κ x) (mfderiv HS IE κ x (surfaceDevelopingDualVector κ j x))) i = _
  rw [mfderiv_surfaceDevelopingDualVector κ hImm j x,EuclideanSpace.basisFun_apply]
  exact (euclideanJacobian_apply_axis (fderiv ℝ F (κ x)) i j).symm

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.intrinsicAdaptedJacobian_eq_of_germ

namespace PLaplaceGenus.SurfaceExtension

open Wolff
local notation "E" => ChartPlane
local notation "HS" => 𝓡∂ 2
local notation "IA" => 𝓡 2
local notation "IR" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold HS ∞ M]

/-- The actual modulated carrier has positive intrinsic Jacobian with
one lower bound through the edge of the signed sublevel. -/
theorem Data.enlargedSublevel_intrinsicAdaptedOrientation
    (dS : Data M) {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p)
    (U : Opens dS.Space) (hU : {z | dS.signedDefiningFunction z ≤ δ} ⊆ (U : Set dS.Space))
    (hCompact : IsCompact {z | dS.signedDefiningFunction z ≤ δ})
    (κ : U → E) (hκ : ContMDiff IA IA ∞ κ) (hImm : ∀ x, Injective (mfderiv IA IA κ x))
    (b θ : ℝ × U → ℝ) (hb : ContMDiff ((IR).prod IA) IR ∞ b)
    (hθ : ContMDiff ((IR).prod IA) IR ∞ θ) :
    let S : Set dS.Space := {z | dS.signedDefiningFunction z ≤ δ}
    letI := dS.enlargedSublevelChartedSpace hδ
    let j (x : S) : U := ⟨x.val,hU x.property⟩
    ∃ ε d D : ℝ, 0 < ε ∧ 0 < d ∧ 0 < D ∧
      ∀ h ∈ Ioc (0 : ℝ) ε,
      let Φ := globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h) ∘ j
      ContMDiff HS IA ∞ Φ ∧ (∀ x : S, Injective (mfderiv HS IA Φ x)) ∧
      ∀ x : S, d ≤ (intrinsicAdaptedJacobian (κ ∘ j) Φ x).det ∧
        (intrinsicAdaptedJacobian (κ ∘ j) Φ x).det ≤ D := by
  let S : Set dS.Space := {z | dS.signedDefiningFunction z ≤ δ}
  let := dS.enlargedSublevelChartedSpace hδ
  dsimp only
  let j (x : S) : U := ⟨x.val,hU x.property⟩
  obtain ⟨hMan,_,_,_,_⟩ := dS.enlargedSublevel_geometry hδ
  let : IsManifold HS ∞ S := hMan
  obtain ⟨hj,hκS,hImmS⟩ := dS.enlargedSublevel_restrict_immersion hδ U hU κ hκ hImm
  let : CompactSpace S := isCompact_iff_compactSpace.mp hCompact
  obtain ⟨ε,d,D,hε,hd,hD,hGerm⟩ := exists_uniform_globalModulatedDeveloping_local_ratio
    hp κ hκ b θ hb hθ (isCompact_range hj.continuous)
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun x _ => hImm x)
  obtain ⟨r,hr,hΦ⟩ :=
    dS.enlargedSublevel_globalModulatedDeveloping_immersion hδ hp U hU hCompact κ hκ hImm b θ hb hθ
  refine ⟨min ε (r/2),d,D,lt_min hε (half_pos hr),hd,hD,?_⟩
  intro h hh
  have hhε : h ∈ Ioc (0 : ℝ) ε := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have hhr : h ∈ Ioo (0 : ℝ) r :=
    ⟨hh.1,(hh.2.trans (min_le_right ..)).trans_lt (half_lt_self hr)⟩
  obtain ⟨hΦS,hΦImm⟩ := hΦ h hhr
  refine ⟨hΦS,hΦImm,fun x => ?_⟩
  obtain ⟨F,hEq,hF,hLo,hHi⟩ := hGerm h hhε (j x) (mem_range_self x)
  have hEq' := hEq.comp_tendsto (hj.continuous.continuousAt (x := x))
  rw [intrinsicAdaptedJacobian_eq_of_germ (κ ∘ j) _ hκS hImmS hΦS F hF hEq',
    euclideanJacobian,LinearMap.det_toMatrix]
  exact ⟨hLo,hHi⟩

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.Data.enlargedSublevel_intrinsicAdaptedOrientation
