import Proof.WolffActualAdaptedInverseJets

noncomputable section

open Function Set Matrix WithLp
open scoped ContDiff Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The slow derivatives at a fixed wavelength, with the wavelength
also retained as a smooth parameter of the coefficient family. -/
def parametricSlowModulationJacobian (b θ : ℝ × E → ℝ) (z : ℝ × E) : Mat₂ :=
  slowModulationJacobian (b.curry z.1) (θ.curry z.1) z.2

theorem contDiff_parametricSlowModulationJacobian (b θ : ℝ × E → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => parametricSlowModulationJacobian b θ z i j) := by
  let v := EuclideanSpace.single (𝕜 := ℝ) j 1
  have hs (f : ℝ × E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (z : ℝ × E) :
      fderiv ℝ (f.curry z.1) z.2 v = fderiv ℝ f z (0,v) := by
    let L := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
    have hEmbed : HasFDerivAt (fun q : E => (z.1,q)) L z.2 :=
      (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
    have hd := ((hf.differentiable (by simp) z).hasFDerivAt.comp z.2 hEmbed).fderiv
    exact DFunLike.congr_fun hd v
  have hfd (f : ℝ × E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × E => fderiv ℝ (f.curry z.1) z.2 v) := by
    simp_rw [hs f hf]
    exact (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  fin_cases i
  · exact hfd b hb
  · exact hfd θ hθ

/-- The exact joint adapted Jacobian for wavelength-dependent slow
modulations. Its fast phase is free until the final evaluation. -/
def parametricAdaptedJacobian {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × E → ℝ) (z : ℝ × (E × ℝ)) : Mat₂ :=
  modulatedAdaptedJointJacobian hp θ (parametricSlowModulationJacobian b θ)
    (z.1,(z.1,z.2.1),z.2.2)

theorem contDiff_parametricAdaptedJacobian {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × E → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (i j : Fin 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z => parametricAdaptedJacobian hp b θ z i j) :=
  (contDiff_modulatedAdaptedJointJacobian hp θ hθ _ (contDiff_parametricSlowModulationJacobian b θ hb hθ)
    i j).comp (contDiff_fst.prodMk ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd))

theorem periodic_parametricAdaptedJacobian {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × E → ℝ) (h : ℝ) (q : E) :
    Periodic (fun s => parametricAdaptedJacobian hp b θ (h,q,s)) (period p) :=
  periodic_modulatedAdaptedJointJacobian hp θ (parametricSlowModulationJacobian b θ) h (h,q)

theorem hasFDerivAt_parametricAdaptedJacobian {p h : ℝ} (hp : 1 < p) (hh : h ≠ 0)
    (b θ : ℝ × E → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (q : E) :
    HasFDerivAt (euclideanModulatedAdaptation hp h (b.curry h) (θ.curry h))
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (parametricAdaptedJacobian hp b θ (h,q,q 1/h))) q := by
  have hs (f : ℝ × E → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) : DifferentiableAt ℝ (f.curry h) q :=
    (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) q
  exact hasFDerivAt_euclideanModulatedAdaptation hp hh _ _ q (hs b hb) (hs θ hθ)

theorem exists_det_gap_parametricAdaptedJacobian {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × E → ℝ) (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    {K : Set E} (hK : IsCompact K) :
    ∃ ε d : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < d ∧
      ∀ h ∈ Ioc (0 : ℝ) ε, ∀ q ∈ K, ∀ s, d ≤ (parametricAdaptedJacobian hp b θ (h,q,s)).det := by
  have hD : Continuous (parametricSlowModulationJacobian b θ) :=
    continuous_pi fun i => continuous_pi fun j =>
      (contDiff_parametricSlowModulationJacobian b θ hb hθ i j).continuous
  obtain ⟨r,d,hr,hd,hgap⟩ := exists_det_gap_modulatedAdaptedJointJacobian hp θ
    (parametricSlowModulationJacobian b θ) ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK)
    hD.continuousOn
  refine ⟨min r 1,d,lt_min hr zero_lt_one,min_le_right ..,hd,?_⟩
  intro h hh q hq s
  exact hgap h ⟨hh.1,hh.2.trans (min_le_left ..)⟩ (h,q)
    ⟨⟨hh.1.le,hh.2.trans (min_le_right ..)⟩,hq⟩ s

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.hasFDerivAt_parametricAdaptedJacobian
#print axioms PLaplaceGenus.Wolff.exists_det_gap_parametricAdaptedJacobian
