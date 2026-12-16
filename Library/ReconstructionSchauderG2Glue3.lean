import ReconstructionSchauderG2Glue2

/-!
# Reconstruction, premise G2: the localised equation

For a cutoff `η` (smooth on the plane) and a solution `u` of `aⁱʲ∂ᵢ∂ⱼu = f` on the closed patch
`K` (with `∇u = v ∈ C^{1,γ}`), the function `U = η (u - ψ)` has explicit derivatives `dU`, `D2U`
within `K`, and solves `(sym a)ⁱʲ ∂ᵢ∂ⱼ U = G` on `K` with an explicit `G ∈ C^{1,γ}(K)`
(`rb_localized_equation`). Where `η = 1` near `x`, `∂₁∂ᵢU = ∂ᵢv₁ - ∂₁∂ᵢψ`.
-/

noncomputable section

open Set Filter Metric Matrix
open scoped NNReal Topology ContDiff

namespace PLaplaceGenus

local notation "e" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem rb_single_eq_basis (i : Fin 2) : (EuclideanSpace.single i (1 : ℝ) : E) = e i :=
  (EuclideanSpace.basisFun_apply (Fin 2) ℝ i).symm

/-- The contraction of the symmetrised coefficients with `rbLin ∘ D`, `D` symmetric. -/
theorem rb_contract_rbSym_rbLin (A : Mat₂) (D : E →L[ℝ] Covector) (hD : D (e 1) 0 = D (e 0) 1) :
    contractEllipticJet (rbSym A) ((ContinuousLinearMap.compL ℝ E Covector (E →L[ℝ] ℝ) rbLin) D) =
      ∑ i, ∑ j, A i j * D (e i) j := by
  simp only [contractEllipticJet, Fin.sum_univ_two, rb_single_eq_basis,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, rbLin_apply_basis, rbSym]
  rw [hD]
  ring

/-- The equation on the closed patch. -/
theorem rb_key_equation {γ : ℝ≥0} (hγ : 0 < γ) {q₀ : E} {R : ℝ} (hq₀ : 0 ≤ q₀ 0) (hR : 0 < R)
    {a : E → Mat₂} {f u : E → ℝ} {v : E → Covector}
    (ha : ∀ i j, RBHolderC γ (rrClosedPatch q₀ R) 1 ℝ (fun q => a q i j))
    (hf : RBHolderC γ (rrClosedPatch q₀ R) 1 ℝ f)
    (hdu : ∀ q ∈ rrPatch q₀ R, DifferentiableAt ℝ u q ∧ chartDifferential u q = v q)
    (hv : RBHolderC γ (rrClosedPatch q₀ R) 1 Covector v)
    (heq : ∀ q ∈ rrPatch q₀ R, ∑ i, ∑ j, a q i j * fderiv ℝ v q (e i) j = f q) :
    ∀ x ∈ rrClosedPatch q₀ R, contractEllipticJet (rbSym (a x))
      ((ContinuousLinearMap.compL ℝ E Covector (E →L[ℝ] ℝ) rbLin)
        (fderivWithin ℝ v (rrClosedPatch q₀ R) x)) = f x := by
  have hsym := rb_sym_closedPatch hγ hq₀ hR hdu hv
  have hSu := rb_uniqueDiffOn_rrClosedPatch hq₀ hR
  have hDvc : ContinuousOn (fderivWithin ℝ v (rrClosedPatch q₀ R)) (rrClosedPatch q₀ R) := by
    obtain ⟨_, _, hDv⟩ := hv
    obtain ⟨_, C, hC⟩ := hDv
    exact hC.continuousOn hγ
  have hac : ∀ i j, ContinuousOn (fun q => a q i j) (rrClosedPatch q₀ R) := fun i j =>
    ((ha i j).contDiffOn hSu hγ).continuousOn
  have hfc : ContinuousOn f (rrClosedPatch q₀ R) := (hf.contDiffOn hSu hγ).continuousOn
  have hcol : ∀ i j : Fin 2, ContinuousOn
      (fun q => fderivWithin ℝ v (rrClosedPatch q₀ R) q (e i) j) (rrClosedPatch q₀ R) :=
    fun i j => (continuous_apply j).comp_continuousOn (hDvc.clm_apply continuousOn_const)
  have hL : ContinuousOn (fun q => ∑ i, ∑ j, a q i j *
      fderivWithin ℝ v (rrClosedPatch q₀ R) q (e i) j) (rrClosedPatch q₀ R) := by
    simp only [Fin.sum_univ_two]
    exact (((hac 0 0).mul (hcol 0 0)).add ((hac 0 1).mul (hcol 0 1))).add
      (((hac 1 0).mul (hcol 1 0)).add ((hac 1 1).mul (hcol 1 1)))
  have hO : EqOn (fun q => ∑ i, ∑ j, a q i j * fderivWithin ℝ v (rrClosedPatch q₀ R) q (e i) j)
      f (rrPatch q₀ R) := by
    intro q hq
    have hn : rrClosedPatch q₀ R ∈ 𝓝 q :=
      mem_of_superset ((isOpen_rrPatch q₀ R).mem_nhds hq) (rrPatch_subset_rrClosedPatch q₀ R)
    simp only [fderivWithin_of_mem_nhds hn]
    exact heq q hq
  have hK := rb_eqOn_closedPatch hq₀ hR hL hfc hO
  intro x hx
  rw [rb_contract_rbSym_rbLin _ _ (hsym x hx)]
  exact hK hx

/-- Values of the cutoff derivatives off its support. -/
theorem rb_cutoff_off_support {η : E → ℝ} {x : E} (hx : x ∉ tsupport η) :
    η x = 0 ∧ fderiv ℝ η x = 0 ∧ fderiv ℝ (fderiv ℝ η) x = 0 :=
  ⟨image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx,
    fderiv_of_notMem_tsupport ℝ fun h => hx (tsupport_fderiv_subset ℝ h)⟩

/-- Values of the cutoff derivatives where it is locally `1`. -/
theorem rb_cutoff_one {η : E → ℝ} {x : E} (hx : ∀ᶠ y in 𝓝 x, η y = 1) :
    η x = 1 ∧ fderiv ℝ η x = 0 ∧ fderiv ℝ (fderiv ℝ η) x = 0 := by
  have h1 : ∀ᶠ y in 𝓝 x, fderiv ℝ η y = 0 := by
    filter_upwards [hx.eventually_nhds] with y hy
    have : η =ᶠ[𝓝 y] fun _ => (1 : ℝ) := hy
    rw [this.fderiv_eq]
    exact fderiv_const_apply 1
  refine ⟨hx.self_of_nhds, h1.self_of_nhds, ?_⟩
  have : fderiv ℝ η =ᶠ[𝓝 x] fun _ => (0 : E →L[ℝ] ℝ) := h1
  rw [this.fderiv_eq]
  exact fderiv_const_apply 0

end PLaplaceGenus

#print axioms PLaplaceGenus.rb_contract_rbSym_rbLin
#print axioms PLaplaceGenus.rb_key_equation
#print axioms PLaplaceGenus.rb_cutoff_off_support
#print axioms PLaplaceGenus.rb_cutoff_one
