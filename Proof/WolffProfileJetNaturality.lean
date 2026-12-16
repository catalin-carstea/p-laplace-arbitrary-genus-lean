import Proof.WolffJointProfileResidual

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The actual directional jet only depends on the germ of the profile. -/
theorem profileJetOf_congr_of_eventuallyEq {u v : X → ℝ} {x : X}
    (Y : Fin 3 → X → X) (h : u =ᶠ[𝓝 x] v) : profileJetOf Y u x = profileJetOf Y v x := by
  have hD (i : Fin 3) : profileDirection (Y i) u =ᶠ[𝓝 x] profileDirection (Y i) v := by
    filter_upwards [h.eventually_nhds] with y hy
    have he : u =ᶠ[𝓝 y] v := hy
    exact DFunLike.congr_fun he.fderiv_eq (Y i y)
  refine Prod.ext h.self_of_nhds (Prod.ext (funext fun i => (hD i).self_of_nhds) ?_)
  funext i j
  exact DFunLike.congr_fun (hD j).fderiv_eq (Y i x)

/-- A related family of directions differentiates a pulled back scalar
by the ordinary chain rule. -/
theorem profileDirection_comp_eqOn
    {e : X → Z} {S : Set X} (hS : IsOpen S) (he : DifferentiableOn ℝ e S)
    (Y : Z → Z) (D : X → X)
    (hD : ∀ x ∈ S, fderiv ℝ e x (D x) = Y (e x))
    {u : Z → ℝ} (hu : Differentiable ℝ u) :
    EqOn (profileDirection D (u ∘ e)) (profileDirection Y u ∘ e) S := by
  intro x hx
  have h := (hu (e x)).hasFDerivAt.comp x ((he x hx).differentiableAt (hS.mem_nhds hx)).hasFDerivAt
  change fderiv ℝ (u ∘ e) x (D x) = fderiv ℝ u (e x) (Y (e x))
  rw [h.fderiv, ContinuousLinearMap.comp_apply, hD x hx]

/-- The full two-direction jet is preserved at points where the frame
relations hold on an open chart neighborhood. -/
theorem profileJetOf_comp_eqOn
    {e : X → Z} {S : Set X} (hS : IsOpen S) (he : DifferentiableOn ℝ e S)
    (Y : Fin 3 → Z → Z) (D : Fin 3 → X → X)
    (hD : ∀ i x, x ∈ S → fderiv ℝ e x (D i x) = Y i (e x))
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    {u : Z → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    EqOn (profileJetOf D (u ∘ e)) (profileJetOf Y u ∘ e) S := by
  have hfirst (i : Fin 3) :=
    profileDirection_comp_eqOn hS he (Y i) (D i) (hD i) (hu.differentiable (by simp))
  intro x hx
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i
    exact hfirst i hx
  · funext i j
    change profileDirection (D i) (profileDirection (D j) (u ∘ e)) x =
      profileDirection (Y i) (profileDirection (Y j) u) (e x)
    change fderiv ℝ (profileDirection (D j) (u ∘ e)) x (D i x) = _
    rw [((hfirst j).eventuallyEq_of_mem (hS.mem_nhds hx)).fderiv_eq]
    exact profileDirection_comp_eqOn hS he (Y i) (D i) (hD i)
      ((contDiff_profileDirection (hY j) hu).differentiable (by simp)) hx

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A wavelength-independent chart read preserves the actual residual
and every vanishing wavelength derivative before the fast evaluation. -/
theorem jointProfileResidual_pullback_eq
    (p : ℝ) (J : Plane → Plane) (ℓ : Z → Fin 2 → ℝ)
    (Y : Fin 3 → (Z × ℝ) → Z × ℝ) (D : Fin 3 → (X × ℝ) → X × ℝ)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i)) (V : ℝ × (Z × ℝ) → ℝ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (e : X → Z) (S : Set (X × ℝ)) (hS : IsOpen S)
    (he : DifferentiableOn ℝ (fun z : X × ℝ => (e z.1,z.2)) S)
    (hD : ∀ i z, z ∈ S →
      fderiv ℝ (fun w : X × ℝ => (e w.1,w.2)) z (D i z) = Y i (e z.1,z.2))
    (z : X × ℝ) (hz : z ∈ S) :
    (fun h => jointProfileResidual p J (ℓ ∘ e) D
      (fun w => V (w.1,e w.2.1,w.2.2)) (h,z)) =
      fun h => jointProfileResidual p J ℓ Y V (h,e z.1,z.2) := by
  funext h
  let v (w : Z × ℝ) := V (h,w)
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := hV.comp (contDiff_const.prodMk contDiff_id)
  have heq := (profileJetOf_comp_eqOn hS he Y D hD hY hv) hz
  change profileResidualJet p J (ℓ (e z.1)) h
      (profileJetOf D (v ∘ fun w : X × ℝ => (e w.1,w.2)) z) =
    profileResidualJet p J (ℓ (e z.1)) h (profileJetOf Y v (e z.1,z.2))
  exact congrArg (profileResidualJet p J (ℓ (e z.1)) h) heq

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.profileJetOf_comp_eqOn
#print axioms PLaplaceGenus.Wolff.profileJetOf_congr_of_eventuallyEq
#print axioms PLaplaceGenus.Wolff.jointProfileResidual_pullback_eq
