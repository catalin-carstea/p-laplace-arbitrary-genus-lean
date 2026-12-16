import GNDbarSolve
import GNZeroCancelEnd

/-!
# Input I1 on the punctured double

Let `Y` be a compact connected Hausdorff smooth surface with an almost complex structure `A`, and
`Uo` an open subset missing a point `p`. Then `Uo` has compactly supported Dolbeault solvability
(`dbarSolvable_of_notMem`): a smooth compactly supported `(0,1)`-form `β` on `Uo` extends by zero
to a smooth `(0,1)`-form `β̃` on `Y` (`isSmoothForm_extendForm`), which is `∂̄u` off `p`
(`exists_dbar_eq_off_point`); `u` restricted to `Uo` solves `∂̄u = β`.

On the punctured double `S = Punctured d b` (the double minus `backPoint d b`), with the double's
smooth `J` (`J² = -1`), this gives:

* `GNChain.dbarSolvable_doubleJ`: `DbarSolvable (doubleJ b J)` (standard I1);
* `GNChain.dbarFrameSolvable_doubleJ`: **input I1**, `DbarFrameSolvable (doubleJ b J)`;
* `GNChain.p3_of_I2`: **P3 from I2 alone** (I1 and T proved).

The cohomological input is Tau Ceti's `H¹(Y, 𝒪(D)) = 0` for `deg D > 2g - 2`
(`TauCeti.RiemannSurface.subsingleton_divisorCechCohomology_one_of_degree_gt`) on the compact
Riemann surface `CRSurface A`; Tau Ceti's Riemann-surface theory requires `Y : Type`, so the
surface (and `M` in the punctured-double statements) lives in `Type`.
-/

noncomputable section
open Set Function Filter Topology TauCeti TopologicalSpace Bundle
open scoped Manifold ContDiff Topology

local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

namespace PLaplaceGenus.GNDbar

open PLaplaceGenus.ComplexAtlas PLaplaceGenus.GNIntegrate PLaplaceGenus.GNIntegrate.GNNonvanishing

section Extend

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace EM Y] [IsManifold I₂ ∞ Y]

open Classical in
/-- A form on an open subset, extended by zero. -/
def extendForm (Uo : Opens Y) (β : RoughForm I₂ Uo ℂ 1) : RoughForm I₂ Y ℂ 1 :=
  fun y => if h : y ∈ Uo then β ⟨y, h⟩ else 0

omit [IsManifold I₂ ∞ Y] in
theorem extendForm_val (Uo : Opens Y) (β : RoughForm I₂ Uo ℂ 1) (x : Uo) :
    extendForm Uo β x.val = β x := by
  simp only [extendForm, x.property, ↓reduceDIte]
  rfl

omit [IsManifold I₂ ∞ Y] in
/-- The pullback of the extension by zero along the inclusion is the form itself. -/
theorem mpullback_val_extendForm (Uo : Opens Y) (β : RoughForm I₂ Uo ℂ 1) :
    mpullback I₂ I₂ (Subtype.val : Uo → Y) (extendForm Uo β) = β := by
  funext x
  ext v
  rw [mpullback_apply, extendForm_val]
  congr 1
  funext i
  exact TauCeti.Manifold.mfderiv_subtype_val_apply x (v i)

/-- **Extension by zero of a compactly supported smooth form is smooth.** -/
theorem isSmoothForm_extendForm [T2Space Y] (Uo : Opens Y) {β : RoughForm I₂ Uo ℂ 1}
    (hβ : IsSmoothForm I₂ ∞ β) {K : Set Uo} (hK : IsCompact K) (hKβ : ∀ q ∉ K, β q = 0) :
    IsSmoothForm I₂ ∞ (extendForm Uo β) := by
  classical
  rw [isSmoothForm_def]
  intro y
  by_cases hy : y ∈ Uo
  · set x : Uo := ⟨y, hy⟩
    let s : Y → Uo := fun z => if h : z ∈ Uo then ⟨z, h⟩ else x
    have hsv : ∀ z, z ∈ (Uo : Set Y) → ((s z : Uo) : Y) = z := fun z hz => by
      have hz' : z ∈ Uo := hz
      simp only [s, hz', ↓reduceDIte]
    have hs : ContMDiffOn I₂ I₂ ∞ s Uo := by
      intro z hz
      refine ContMDiffAt.contMDiffWithinAt ?_
      rw [← ContMDiffAt.subtypeVal_comp_iff]
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [Uo.isOpen.mem_nhds hz] with w hw
      exact hsv w hw
    have hiff : ContMDiffAt I₂ ((𝓡 2).prod 𝓘(ℝ, EM [⋀^Fin 1]→L[ℝ] ℂ)) ∞
          (fun z ↦ TotalSpace.mk' (EM [⋀^Fin 1]→L[ℝ] ℂ) z
            (mpullback I₂ I₂ (Subtype.val : Uo → Y) (extendForm Uo β) z)) x ↔
        ContMDiffAt I₂ ((𝓡 2).prod 𝓘(ℝ, EM [⋀^Fin 1]→L[ℝ] ℂ)) ∞
          (fun z ↦ TotalSpace.mk' (EM [⋀^Fin 1]→L[ℝ] ℂ) z (extendForm Uo β z)) y :=
      contMDiffAt_mpullback_form_iff_of_section (f := (Subtype.val : Uo → Y)) (n := ∞)
        Uo.isOpen (show (x : Y) ∈ (Uo : Set Y) from hy) (Subtype.ext (hsv y hy)) hs
        (fun z hz => hsv z hz) contMDiff_subtype_val.contMDiffAt (by simp)
    rw [mpullback_val_extendForm] at hiff
    exact hiff.1 (hβ.contMDiff x)
  · -- near `y` the extension vanishes
    have hKc : IsClosed ((Subtype.val : Uo → Y) '' K) :=
      (hK.image continuous_subtype_val).isClosed
    have hyK : y ∉ (Subtype.val : Uo → Y) '' K := fun ⟨z, _, hz⟩ => hy (hz ▸ z.property)
    refine ((IsSmoothForm.zero (I := I₂) (M := Y) (F := ℂ) (k := 1) ∞).contMDiff y).congr_of_eventuallyEq
      ?_
    filter_upwards [hKc.isOpen_compl.mem_nhds hyK] with z hz
    congr 1
    show extendForm Uo β z = 0
    by_cases hzU : z ∈ Uo
    · simp only [extendForm, hzU, ↓reduceDIte]
      exact hKβ _ fun hk => hz ⟨_, hk, rfl⟩
    · simp only [extendForm, hzU, ↓reduceDIte]

end Extend

section Compact

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace EM Y] [IsManifold I₂ ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

/-- **Compactly supported Dolbeault solvability on an open subset missing a point** of a compact
connected almost complex surface. -/
theorem dbarSolvable_of_notMem (A : AlmostComplexStructure Y) (Uo : Opens Y) {p : Y}
    (hp : p ∉ Uo) : DbarSolvable (fun q : Uo => (A.toSection q.val : EM →L[ℝ] EM)) := by
  intro β hβ h01 ⟨K, hK, hKβ⟩
  set Jf : Y → EM →L[ℝ] EM := fun q => (A.toSection q : EM →L[ℝ] EM)
  have hβ' := isSmoothForm_extendForm Uo hβ hK hKβ
  have h01' : IsTypeZeroOne Jf (extendForm Uo β) := by
    intro q v
    by_cases hq : q ∈ Uo
    · have := h01 ⟨q, hq⟩ v
      have he : extendForm Uo β q = β ⟨q, hq⟩ := extendForm_val Uo β ⟨q, hq⟩
      show extendForm Uo β q ![A.toSection q v] = -Complex.I * extendForm Uo β q ![v]
      rw [he]
      exact this
    · simp [ev1, extendForm, hq]
  obtain ⟨u, hu⟩ := exists_dbar_eq_off_point A hβ' h01' p
  have hne : ∀ x : Uo, x.val ≠ p := fun x h => hp (h ▸ x.property)
  refine ⟨u ∘ Subtype.val, fun x => ?_, fun x v => ?_⟩
  · exact (hu x.val (hne x)).1.comp x contMDiff_subtype_val.contMDiffAt
  · have hud : MDifferentiableAt I₂ 𝓘(ℝ, ℂ) u x.val :=
      (hu x.val (hne x)).1.mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp (I := I₂) (I' := I₂) (I'' := 𝓘(ℝ, ℂ)) x hud
      ((contMDiff_subtype_val (n := 1)).contMDiffAt.mdifferentiableAt one_ne_zero)
    have hD : ∀ w : EM, cDeriv (I := I₂) (u ∘ Subtype.val) x w = cDeriv (I := I₂) u x.val w := by
      intro w
      have := congrArg (fun L : EM →L[ℝ] ℂ => L w) hcomp
      refine this.trans ?_
      show (mfderiv I₂ 𝓘(ℝ, ℂ) u x.val) ((mfderiv I₂ I₂ (Subtype.val : Uo → Y) x) w) = _
      exact congrArg (mfderiv I₂ 𝓘(ℝ, ℂ) u x.val) (TauCeti.Manifold.mfderiv_subtype_val_apply x w)
    have h := (hu x.val (hne x)).2 v
    have hval : ev1 (extendForm Uo β) x.val v = ev1 β x v := by
      show extendForm Uo β x.val ![v] = β x ![v]
      rw [extendForm_val]
      rfl
    rw [hval] at h
    rw [← h]
    show (cDeriv (I := I₂) (u ∘ Subtype.val) x v +
        Complex.I * cDeriv (I := I₂) (u ∘ Subtype.val) x (A.toSection x.val v)) / 2 =
      (cDeriv (I := I₂) u x.val v + Complex.I * cDeriv (I := I₂) u x.val (A.toSection x.val v)) / 2
    rw [hD v]
    exact congrArg (fun t => (cDeriv (I := I₂) u x.val v + Complex.I * t) / 2)
      (hD (A.toSection x.val v))

end Compact

/-! ### The punctured double -/

namespace GNChain

open SurfaceDouble SurfaceExtension GNIntegrate.GNChain

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]
  [IsManifold (𝓡∂ 2) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [Nonempty (Boundary M)]

/-- **Standard I1 on the punctured double.** -/
theorem dbarSolvable_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    DbarSolvable (doubleJ b J) :=
  dbarSolvable_of_notMem (Y := Space d) (⟨J, hJ⟩ : AlmostComplexStructure (Space d)) (Punctured d b)
    (p := backPoint d b) (fun h => h rfl)

/-- **Input I1 on the punctured double.** -/
theorem dbarFrameSolvable_doubleJ (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) :
    DbarFrameSolvable (doubleJ b J) :=
  dbarFrameSolvable_of_dbarSolvable (fun q v => hJ q.val v) (dbarSolvable_doubleJ d b J hJ)

/-- **P3 from I2** on the punctured double (I1 and T are proved). -/
theorem p3_of_I2 (d : Data M) (b : Boundary M)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (h2 : HolOneFormZerosCompact (doubleJ b J)) :
    P3 d b J :=
  GNZeroCancel.GNChain.p3_of_I1_I2 d b J hJ (dbarFrameSolvable_doubleJ d b J hJ) h2

end GNChain

end PLaplaceGenus.GNDbar

#print axioms PLaplaceGenus.GNDbar.mpullback_val_extendForm
#print axioms PLaplaceGenus.GNDbar.isSmoothForm_extendForm
#print axioms PLaplaceGenus.GNDbar.dbarSolvable_of_notMem
#print axioms PLaplaceGenus.GNDbar.GNChain.dbarSolvable_doubleJ
#print axioms PLaplaceGenus.GNDbar.GNChain.dbarFrameSolvable_doubleJ
#print axioms PLaplaceGenus.GNDbar.GNChain.p3_of_I2
