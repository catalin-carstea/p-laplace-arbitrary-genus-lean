import WolffPreparedForcingCocycle

noncomputable section

open Filter Function Set MeasureTheory TopologicalSpace
open scoped ContDiff Topology Matrix

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The prepared-sheet germs give the exact overlap premise of
`exists_parametric_pzero_forcingOnAtlas` for the diagonal ambient
approximate scalar and the common modulated developing map. -/
theorem wolffAdaptedPzeroRead_agrees_of_preparedProfileSheets_comp
    {M ι Q X : Type*} [TopologicalSpace M] [MeasurableSpace X] {p h : ℝ} (hp : 1 < p) (hh : 0 < h)
    {μ : Measure X} {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω) (r : X → M)
    (κ : M → E) (hκ : Continuous κ) (a : M → Q) (γ : M → ℝ)
    (b₀ θ₀ : ℝ × Q → ℝ) (V : ℝ × (ℝ × (Q × ℝ)) → ℝ)
    (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (K : ι → Set E) (hKT : ∀ i, K i ⊆ (e i).target)
    (b θ : ι → ℝ × E → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (W : ι → ℝ × (ℝ × (E × ℝ)) → ℝ) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (Γ : ι → E → ℝ) (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (hΓpos : ∀ i q, 0 < Γ i q)
    (β : ι → E → E) (P : ι → E → Mat₂)
    (hβK : ∀ i, MapsTo (β i) (Ω i) (K i))
    (hRead : ∀ i, EqOn (r ∘ A.read i) ((e i).symm ∘ β i) (Ω i))
    (hSlow : ∀ i (z : ℝ × E), z.2 ∈ K i →
      (b i =ᶠ[𝓝 z] fun w => b₀ (w.1,a ((e i).symm w.2))) ∧
      (θ i =ᶠ[𝓝 z] fun w => θ₀ (w.1,a ((e i).symm w.2))))
    (hProfile : ∀ i (z : ℝ × (ℝ × (E × ℝ))), z.2.2.1 ∈ K i →
      W i =ᶠ[𝓝 z] fun w => V (w.1,w.2.1,a ((e i).symm w.2.2.1),w.2.2.2))
    (hγ : ∀ i q, q ∈ K i → Γ i =ᶠ[𝓝 q] γ ∘ (e i).symm)
    (hP : ∀ i X, X ∈ Ω i → P i X =
      parametricAdaptedJacobian hp (b i) (θ i) (h,β i X,(β i X) 1/h)) :
    ∀ i j, wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((W i).curry h) (Γ i) (β i) (P i)
      =ᵐ[(volume : Measure E).restrict (A.overlap i j)]
      wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((W j).curry h) (Γ j) (β j) (P j) := by
  let u := ambientApproximateProfile h κ a V
  let Φ := globalModulatedDeveloping hp h κ (fun x => b₀ (h,a x)) (fun x => θ₀ (h,a x))
  have hTarget (i : ι) : MapsTo (β i) (Ω i) (e i).target := fun _ hX => hKT i (hβK i hX)
  have hSource (i : ι) (X : E) (hX : X ∈ Ω i) : r (A.read i X) ∈ (e i).source := by
    rw [show r (A.read i X) = _ from hRead i hX]
    exact (e i).map_target (hTarget i hX)
  have hCoord (i : ι) (X : E) (hX : X ∈ Ω i) : κ (r (A.read i X)) = β i X := by
    rw [show r (A.read i X) = _ from hRead i hX]
    exact (he i ((e i).map_target (hTarget i hX))).symm.trans ((e i).right_inv (hTarget i hX))
  have hu (i : ι) (X : E) (hX : X ∈ Ω i) :
      u =ᶠ[𝓝 (r (A.read i X))] wolffDevelopedProfileFunction h ((W i).curry h) ∘ κ := by
    apply ambientApproximateProfile_eq_local κ a V (W i) (e i) (he i) hκ (hSource i X hX)
    rw [hCoord i X hX]
    exact hProfile i (h,h,β i X,β i X 1 / h) (hβK i hX)
  have hΦ (i : ι) (X : E) (hX : X ∈ Ω i) :
      Φ =ᶠ[𝓝 (r (A.read i X))]
        euclideanModulatedAdaptation hp h ((b i).curry h) ((θ i).curry h) ∘ κ := by
    have hx := hSource i X hX
    have hq : κ (r (A.read i X)) ∈ K i := by rw [hCoord i X hX]; exact hβK i hX
    obtain ⟨hBg,hΘg⟩ := hSlow i (h,κ (r (A.read i X))) hq
    have hArg : Tendsto (fun y : M => (h,κ y)) (𝓝 (r (A.read i X))) (𝓝 (h,κ (r (A.read i X)))) :=
      (continuous_const.prodMk hκ).continuousAt
    filter_upwards [hArg.eventually hBg,hArg.eventually hΘg,(e i).open_source.mem_nhds hx]
      with y hyb hyθ hy
    have hInv : (e i).symm (κ y) = y := by rw [← he i hy,(e i).left_inv hy]
    change b i (h,κ y) = b₀ (h,a ((e i).symm (κ y))) at hyb
    change θ i (h,κ y) = θ₀ (h,a ((e i).symm (κ y))) at hyθ
    rw [hInv] at hyb hyθ
    simp only [Φ,globalModulatedDeveloping,euclideanModulatedAdaptation,Function.comp_apply,
      Function.curry,hyb,hyθ]
  exact wolffAdaptedPzeroRead_agrees_of_developedGerms_comp hp hh A r κ Φ u γ J hJ e he b θ hb hθ
    W hW Γ hΓ hΓpos β P hTarget hRead hu hΦ (fun i X hX => hγ i (β i X) (hβK i hX)) hP

/-- The prepared-sheet germs give the exact overlap premise of
`exists_parametric_pzero_forcingOnAtlas` for the diagonal ambient
approximate scalar and the common modulated developing map. -/
theorem wolffAdaptedPzeroRead_agrees_of_preparedProfileSheets
    {M ι Q : Type*} [TopologicalSpace M] [MeasurableSpace M] {p h : ℝ} (hp : 1 < p) (hh : 0 < h)
    {μ : Measure M} {Ω : ι → Opens E} (A : DevelopingScalarAtlas μ Ω)
    (κ : M → E) (hκ : Continuous κ) (a : M → Q) (γ : M → ℝ)
    (b₀ θ₀ : ℝ × Q → ℝ) (V : ℝ × (ℝ × (Q × ℝ)) → ℝ)
    (J : E → E) (hJ : ContDiff ℝ ∞ J)
    (e : ι → OpenPartialHomeomorph M E) (he : ∀ i, EqOn (e i) κ (e i).source)
    (K : ι → Set E) (hKT : ∀ i, K i ⊆ (e i).target)
    (b θ : ι → ℝ × E → ℝ) (hb : ∀ i, ContDiff ℝ ∞ (b i))
    (hθ : ∀ i, ContDiff ℝ ∞ (θ i))
    (W : ι → ℝ × (ℝ × (E × ℝ)) → ℝ) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (Γ : ι → E → ℝ) (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) (hΓpos : ∀ i q, 0 < Γ i q)
    (β : ι → E → E) (P : ι → E → Mat₂)
    (hβK : ∀ i, MapsTo (β i) (Ω i) (K i))
    (hRead : ∀ i, EqOn (A.read i) ((e i).symm ∘ β i) (Ω i))
    (hSlow : ∀ i (z : ℝ × E), z.2 ∈ K i →
      (b i =ᶠ[𝓝 z] fun w => b₀ (w.1,a ((e i).symm w.2))) ∧
      (θ i =ᶠ[𝓝 z] fun w => θ₀ (w.1,a ((e i).symm w.2))))
    (hProfile : ∀ i (z : ℝ × (ℝ × (E × ℝ))), z.2.2.1 ∈ K i →
      W i =ᶠ[𝓝 z] fun w => V (w.1,w.2.1,a ((e i).symm w.2.2.1),w.2.2.2))
    (hγ : ∀ i q, q ∈ K i → Γ i =ᶠ[𝓝 q] γ ∘ (e i).symm)
    (hP : ∀ i X, X ∈ Ω i → P i X =
      parametricAdaptedJacobian hp (b i) (θ i) (h,β i X,(β i X) 1/h)) :
    ∀ i j, wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((W i).curry h) (Γ i) (β i) (P i)
      =ᵐ[(volume : Measure E).restrict (A.overlap i j)]
      wolffAdaptedPzeroRead p h (Real.sqrt (p-1)) J ((W j).curry h) (Γ j) (β j) (P j) :=
  wolffAdaptedPzeroRead_agrees_of_preparedProfileSheets_comp hp hh A id
    κ hκ a γ b₀ θ₀ V J hJ e he K hKT b θ hb hθ W hW Γ hΓ hΓpos β P
    hβK hRead hSlow hProfile hγ hP

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.wolffAdaptedPzeroRead_agrees_of_preparedProfileSheets

#print axioms PLaplaceGenus.Wolff.wolffAdaptedPzeroRead_agrees_of_preparedProfileSheets_comp
