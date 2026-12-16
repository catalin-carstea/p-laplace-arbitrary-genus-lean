import WolffModulationImmersion

noncomputable section

open Set Filter Function TauCeti TopologicalSpace
open scoped Manifold ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "IE" => 𝓘(ℝ, E)
local notation "IR" => 𝓘(ℝ, ℝ)

variable {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- The adapted phase is immersive for one common wavelength range
on a fixed compact subset of the manifold interior. -/
theorem exists_uniform_globalModulatedDeveloping_immersion {p : ℝ} (hp : 1 < p)
    (κ : M → E) (hκ : ContMDiff I IE ∞ κ) (b θ : ℝ × M → ℝ)
    (hb : ContMDiff ((IR).prod I) IR ∞ b) (hθ : ContMDiff ((IR).prod I) IR ∞ θ)
    {K : Set M} (hK : IsCompact K) (hInt : ∀ x ∈ K, I.IsInteriorPoint x)
    (hImm : ∀ x ∈ K, Injective (mfderiv I IE κ x)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h ∈ Ioo (0 : ℝ) h₀,
      ContMDiff I IE ∞ (globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h)) ∧
      ∀ x ∈ K, Injective
        (mfderiv I IE (globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h)) x) := by
  let L : E ≃L[ℝ] Covector := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  let B (z : ℝ × M) : Covector := ![b z, θ z]
  have hB : ContMDiff ((IR).prod I) 𝓘(ℝ, Covector) ∞ B := by
    apply contMDiff_pi_module_iff.mpr
    intro i
    fin_cases i
    · exact hb
    · exact hθ
  let P (z : ℝ × M) : E := κ z.2 + z.1 • L.symm (B z)
  have hP : ContMDiff ((IR).prod I) IE ∞ P := by
    apply (hκ.comp contMDiff_snd).add
    have hs : ContDiff ℝ ∞ (fun q : ℝ × E => q.1 • q.2) := contDiff_fst.smul contDiff_snd
    exact hs.contMDiff.comp
      (contMDiff_fst.prodMk_space (L.symm.toContinuousLinearMap.contMDiff.comp hB))
  have hP₀ : (fun x : M => P (0,x)) = κ := by
    funext x
    simp [P]
  obtain ⟨h₀,hh₀,hPImm⟩ := exists_uniform_slice_mfderiv_injective P hP hK hInt
    (fun x hx => by rw [hP₀]; exact hImm x hx)
  refine ⟨h₀,hh₀,fun h hh => ?_⟩
  let A : E ≃ₜ E := L.toHomeomorph.trans
    ((adaptedCoordinateHomeomorph hp hh.1.ne').trans L.symm.toHomeomorph)
  have hA : ContDiff ℝ (⊤ : ℕ∞) (A : E → E) :=
    L.symm.toContinuousLinearMap.contDiff.comp
      ((contDiff_adaptedCoordinates hp h).comp L.toContinuousLinearMap.contDiff)
  have hAi : ContDiff ℝ (⊤ : ℕ∞) (A.symm : E → E) :=
    L.symm.toContinuousLinearMap.contDiff.comp
      ((contDiff_inverseAdaptedCoordinates hp h).comp L.toContinuousLinearMap.contDiff)
  let Ph (x : M) := P (h,x)
  have hj : ContMDiff I ((IR).prod I) ∞ (fun x : M => (h,x)) :=
    contMDiff_const.prodMk contMDiff_id
  have hPh : ContMDiff I IE ∞ Ph := hP.comp hj
  have hEq : globalModulatedDeveloping hp h κ (b.curry h) (θ.curry h) = (A : E → E) ∘ Ph := by
    funext x
    change L.symm (adaptedCoordinates hp h (L (κ x) + h • B (h,x))) =
      L.symm (adaptedCoordinates hp h (L (κ x + h • L.symm (B (h,x)))))
    rw [map_add,map_smul,L.apply_symm_apply]
  rw [hEq]
  refine ⟨hA.contMDiff.comp hPh,fun x hx => ?_⟩
  have hDA : DifferentiableAt ℝ (A : E → E) (Ph x) := hA.differentiable (by simp) _
  have hDAi : DifferentiableAt ℝ (A.symm : E → E) (A (Ph x)) := hAi.differentiable (by simp) _
  have hInv : (fderiv ℝ (A.symm : E → E) (A (Ph x))).comp
      (fderiv ℝ (A : E → E) (Ph x)) = ContinuousLinearMap.id ℝ E := by
    rw [← fderiv_comp (Ph x) hDAi hDA, A.symm_comp_self, fderiv_id]
  have hLeft : LeftInverse (fderiv ℝ (A.symm : E → E) (A (Ph x)))
      (fderiv ℝ (A : E → E) (Ph x)) := fun v => DFunLike.congr_fun hInv v
  rw [mfderiv_comp x hDA.mdifferentiableAt (hPh.mdifferentiableAt (by simp)),mfderiv_eq_fderiv]
  exact hLeft.injective.comp (hPImm h ⟨(neg_lt_zero.mpr hh₀).trans hh.1,hh.2⟩ x hx)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_globalModulatedDeveloping_immersion
