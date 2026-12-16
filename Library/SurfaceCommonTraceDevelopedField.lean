import SurfaceDevelopingCovector
import SurfaceBoundaryNoncriticalActualCircles

noncomputable section

open Bundle Function Set TauCeti Complex unitInterval Filter
open scoped ContDiff Manifold Topology

namespace PLaplaceGenus

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M]

omit [IsManifold HS ∞ M] in
private theorem commonTraceDevelopingDeriv_isInvertible
    (κ : M → E) (x : M) (hκ : Injective (mfderiv HS (𝓡 2) κ x)) :
    (mfderiv HS (𝓡 2) κ x).IsInvertible := by
  let L : E →L[ℝ] E := mfderiv HS (𝓡 2) κ x
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hκ,LinearMap.injective_iff_surjective.mp hκ⟩).toContinuousLinearEquiv
  exact ⟨A,ContinuousLinearMap.ext fun _ => rfl⟩

/-- Reading a Cⁿ⁺¹ scalar in the smooth developing coframe is Cⁿ
at the same point, including at points of the smooth boundary. -/
theorem contMDiffAt_surfaceDevelopingCovector_nat
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    {f : M → ℝ} {x : M} {n : ℕ} (hf : ContMDiffAt HS IR ((n : ℕ∞ω) + 1) f x) :
    ContMDiffAt HS 𝓘(ℝ, ℂ) n (surfaceDevelopingCovector κ f) x := by
  have hD (k : Fin 2) : ContMDiffAt HS IR n (fun y => mfderiv HS IR f y
      (invFun (mfderiv HS (𝓡 2) κ y) (EuclideanSpace.basisFun (Fin 2) ℝ k))) x := by
    let v := EuclideanSpace.basisFun (Fin 2) ℝ k
    let V (y : E) : TangentSpace (𝓡 2) y := v
    have hV : ContMDiff (𝓡 2) ((𝓡 2).tangent) ∞ (T% V) :=
      (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ) (V := V)).mpr contDiff_const
    have hInv (y : M) := commonTraceDevelopingDeriv_isInvertible κ y (hImm y)
    have hPull := hV.mpullback_vectorField (m := ∞) hκ hInv (by simp)
    let U (y : M) := VectorField.mpullback HS (𝓡 2) κ V y
    have hU (y : M) : U y = invFun (mfderiv HS (𝓡 2) κ y) v := by
      change (mfderiv HS (𝓡 2) κ y).inverse v = invFun (mfderiv HS (𝓡 2) κ y) v
      apply (hInv y).injective
      exact ((hInv y).self_apply_inverse v).trans ((rightInverse_invFun (hInv y).surjective) v).symm
    let u (y : M) : TangentBundle HS M := ⟨y,U y⟩
    have hPullAt : ContMDiffAt HS (HS).tangent n u x := hPull.contMDiffAt.of_le (by simp)
    have hT : ContMDiffAt (HS).tangent (IR).tangent n (tangentMap HS IR f) (u x) :=
      hf.contMDiffAt_tangentMap le_rfl
    have hOut := ((contMDiff_snd_tangentBundle_modelSpace ℝ IR).contMDiffAt.of_le
      (show (n : ℕ∞ω) ≤ ∞ by simp)).comp x (hT.comp x hPullAt)
    have he : (fun y => (mfderiv HS IR f y) (invFun (mfderiv HS (𝓡 2) κ y) v)) =
        (fun p : TangentBundle IR ℝ => p.snd) ∘ tangentMap HS IR f ∘ u := by
      funext y
      exact congrArg (mfderiv HS IR f y) (hU y).symm
    rw [he]
    exact hOut
  have heat : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * (t : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  exact ((Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.of_le
      (show (n : ℕ∞ω) ≤ ∞ by simp)).comp x (hD 0)).add
    ((heat.contMDiff.contMDiffAt.of_le (show (n : ℕ∞ω) ≤ ∞ by simp)).comp x (hD 1))

/-- A global C¹ potential reads a continuous field in the developing coframe. -/
theorem continuous_surfaceDevelopingCovector_of_c1
    (κ : M → E) (hκ : ContMDiff HS (𝓡 2) ∞ κ)
    (hImm : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    {f : M → ℝ} (hf : ContMDiff HS IR 1 f) :
    Continuous (surfaceDevelopingCovector κ f) := continuous_iff_continuousAt.mpr fun x =>
  (contMDiffAt_surfaceDevelopingCovector_nat κ hκ hImm (n := 0) (by simpa using hf.contMDiffAt)).continuousAt

omit [IsManifold HS ∞ M] in
/-- Nonvanishing of the actual differential segment implies nonvanishing
of the segment of its complex coframe readings. -/
theorem surfaceDevelopingCovector_segment_ne_zero
    (κ : M → E) (hImm : ∀ x, Injective (mfderiv HS (𝓡 2) κ x))
    (a b : M → ℝ) (x : M) (t : ℝ)
    (ha : MDifferentiableAt HS IR a x) (hb : MDifferentiableAt HS IR b x)
    (hseg :
      let A : E →L[ℝ] ℝ := mfderiv HS IR a x
      let B : E →L[ℝ] ℝ := mfderiv HS IR b x
      (1-t) • A + t • B ≠ 0) :
    surfaceDevelopingCovector κ a x + t • (surfaceDevelopingCovector κ b x -
      surfaceDevelopingCovector κ a x) ≠ 0 := by
  let u (y : M) := (1-t) • a y + t • b y
  let A : E →L[ℝ] ℝ := mfderiv HS IR a x
  let B : E →L[ℝ] ℝ := mfderiv HS IR b x
  have hD : (mfderiv HS IR u x : E →L[ℝ] ℝ) = (1-t) • A + t • B :=
    ((ha.hasMFDerivAt.const_smul (1-t)).add (hb.hasMFDerivAt.const_smul t)).mfderiv
  have h := (surfaceDevelopingCovector_eq_zero_iff κ hImm u x).not.mpr (fun hz =>
    hseg (hD.symm.trans hz))
  intro h0
  apply h
  unfold surfaceDevelopingCovector at h0 ⊢
  rw [hD]
  simp only [add_apply,smul_apply,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one] at *
  simp only [Complex.real_smul] at h0
  linear_combination h0

end PLaplaceGenus

#print axioms PLaplaceGenus.contMDiffAt_surfaceDevelopingCovector_nat
#print axioms PLaplaceGenus.surfaceDevelopingCovector_segment_ne_zero
