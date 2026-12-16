import Proof.WolffParametricPhysicalCoefficients
import Proof.WolffParametricRelativeProfile
import Proof.WolffAdaptedFastCoefficientJets
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section

open Function Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Y" => EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

variable {ι : Type*} [Fintype ι]

/-- The same smooth coefficient representatives have exact physical
values and uniform scaled derivative bounds on every adapted sheet. -/
theorem exists_finite_parametricRemainderCoefficient_reads {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ)
    (b θ : ι → ℝ × E → ℝ) (γ : ι → E → ℝ)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hθ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i))
    (hγ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (γ i)) (hγPos : ∀ i x, 0 < γ i x)
    (K : ι → Set E) (hK : ∀ i, IsCompact (K i))
    (β : ℝ → ι → E → E) (S : ℝ → ι → Set E)
    {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, IsOpen (S h i))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ (⊤ : ℕ∞) (β h i) ∧
      MapsTo (β h i) (S h i) (K i) ∧ ∀ x ∈ S h i,
        ‖iteratedFDeriv ℝ 1 (β h i) x‖ ≤ A ∧
        h * ‖iteratedFDeriv ℝ 2 (β h i) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h i) x‖ ≤ A) :
    let τ := Option (Bool × (Fin 2 × Fin 2))
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 ≤ B ∧ ∀ h ∈ Ioc (0 : ℝ) δ,
      ∃ f : ι → τ → E → ℝ,
        (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (f i j)) ∧
        (∀ i j n, n ≤ 3 → ∀ x ∈ S h i, h^n * ‖iteratedFDeriv ℝ n (f i j) x‖ ≤ B) ∧
        ∀ i x, x ∈ S h i →
          let z := (h,β h i x,(β h i x) 1 / h)
          let Q := parametricAdaptedJacobian hp (b i) (θ i) z
          let w := γ i (β h i x)
          f i none x = (κ * w)⁻¹ ∧
          (∀ j k, f i (some (false,(j,k))) x = Qᵀ j k) ∧
          (∀ j k, f i (some (true,(j,k))) x = (w * Q.det⁻¹) * Q j k) := by
  classical
  intro τ
  choose t ht _ coeff hs hp' hr using fun i => exists_parametric_remainderCoefficientReads
    hp hκ (b i) (θ i) (γ i) (hb i) (hθ i) (hγ i) (hγPos i) (hK i)
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h ∈ Ioc (0 : ℝ) (t i) :=
    Filter.eventually_all.mpr fun i => mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨t i,ht i,Subset.rfl⟩
  obtain ⟨r,hr₀,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hall
  let δ := min ε r
  have hδε : δ ≤ ε := min_le_left .. 
  have hIn (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) δ) : h ∈ Ioc (0 : ℝ) ε :=
    ⟨hh.1,hh.2.trans hδε⟩
  let g (j : ι × τ) := coeff j.1 j.2
  obtain ⟨B,hB,hBound⟩ := exists_adaptedFastCoefficient_threeJetBound g
    (fun j => hs j.1 j.2) (fun _ => Y) (fun j => K j.1) (fun j => hK j.1)
    (period_pos hp) (fun j => hp' j.1 j.2)
    (fun h j => β h j.1) (fun h j => S h j.1)
    hε₁ hA (fun h hh j => hS h hh j.1) (fun h hh j => by
      obtain ⟨hβs,hβK,hβjet⟩ := hβ h hh j.1
      have h3 : ContDiff ℝ 3 (β h j.1) := hβs.of_le (WithTop.coe_le_coe.mpr le_top)
      exact ⟨h3.contDiffOn,hβK,hβjet⟩)
  refine ⟨δ,B,lt_min hε hr₀,hδε,hB,fun h hh => ?_⟩
  let f (i : ι) (j : τ) := ((fun q => coeff i j (h,q)) ∘ fastPhaseGraph Y h) ∘ β h i
  have hf (i : ι) (j : τ) : ContDiff ℝ (⊤ : ℕ∞) (f i j) :=
    ((((hs i j).comp (contDiff_const.prodMk contDiff_id)).comp
      (fastPhaseGraph Y h).contDiff).comp (hβ h (hIn h hh) i).1)
  refine ⟨f,hf,fun i j => (hBound h (hIn h hh) (i,j)).2,?_⟩
  intro i x hx
  have hphase : fastPhaseGraph Y h (β h i x) = (β h i x, (β h i x) 1 / h) := by
    refine Prod.ext rfl ?_
    change h⁻¹ * (β h i x) 1 = (β h i x) 1 / h
    rw [div_eq_mul_inv,mul_comm]
  simpa only [f,Function.comp_apply,hphase] using hr i h (hsub ⟨hh.1,hh.2.trans (min_le_right _ _)⟩ i) _
    ((hβ h (hIn h hh) i).2.1 hx) ((β h i x) 1 / h)

/-- The actual normalized approximate gradient retains its annulus
bounds and bounded scaled jets through order three on the same sheets. -/
theorem exists_finite_parametricProfile_scaledRead {p : ℝ} (hp : 1 < p)
    (b θ : ι → ℝ × E → ℝ) (V : ι → ℝ × (ℝ × (E × ℝ)) → ℝ)
    (X : ι → Fin 2 → E → E)
    (hb : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (b i)) (hθ : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (θ i))
    (hV : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (V i)) (hX : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (X i j))
    (hV₀ : ∀ i t, ((V i).curry t).curry 0 =
      modulatedLeadingProfile hp ((b i).curry t) ((θ i).curry t))
    (hVper : ∀ i t h x, Periodic (fun s => V i (t,h,x,s)) (period p))
    (K : ι → Set E) (hK : ∀ i, IsCompact (K i))
    (β : ℝ → ι → E → E) (S : ℝ → ι → Set E)
    {ε A : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, IsOpen (S h i))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i, ContDiff ℝ (⊤ : ℕ∞) (β h i) ∧
      MapsTo (β h i) (S h i) (K i) ∧ ∀ x ∈ S h i,
        ‖iteratedFDeriv ℝ 1 (β h i) x‖ ≤ A ∧
        h * ‖iteratedFDeriv ℝ 2 (β h i) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h i) x‖ ≤ A) :
    ∃ δ B : ℝ, 0 < δ ∧ δ ≤ ε ∧ 0 ≤ B ∧ ∀ h ∈ Ioc (0 : ℝ) δ, ∀ i,
      let a (x : E) := adaptedRelativeProfileCovector hp ((b i).curry h) ((θ i).curry h)
        ((V i).curry h) (X i) (h, fastPhaseGraph Y h (β h i x))
      ContDiff ℝ (⊤ : ℕ∞) a ∧
      (∀ x ∈ S h i, 1/2 ≤ ‖a x‖ ∧ ‖a x‖ ≤ 3/2) ∧
      ∀ n ≤ 3, ∀ x ∈ S h i, h^n * ‖iteratedFDeriv ℝ n a x‖ ≤ B := by
  classical
  choose t ht _ g hg hper hRead₀ hAnn using fun i => exists_parametric_relativeProfileRead
    hp (b i) (θ i) (V i) (X i) (hb i) (hθ i) (hV i) (hX i) (hV₀ i) (hVper i) (hK i)
  have hAll : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i, h ∈ Ioc (0 : ℝ) (t i) :=
    Filter.eventually_all.mpr fun i => mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨t i,ht i,Subset.rfl⟩
  obtain ⟨r,hr,hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hAll
  obtain ⟨B,hB,hBound⟩ := exists_adaptedFastCoefficient_threeJetBound g hg (fun _ => Y) K hK
    (period_pos hp) hper
    β S hε₁ hA hS (fun h hh i => by
      obtain ⟨hβs,hβK,hβjet⟩ := hβ h hh i
      have h3 : ContDiff ℝ 3 (β h i) := hβs.of_le (WithTop.coe_le_coe.mpr le_top)
      exact ⟨h3.contDiffOn,hβK,hβjet⟩)
  refine ⟨min ε r,B,lt_min hε hr,min_le_left ..,hB,?_⟩
  intro h hh i a
  have hhε : h ∈ Ioc (0 : ℝ) ε := ⟨hh.1,hh.2.trans (min_le_left ..)⟩
  have hRead : a = ((fun q => g i (h,q)) ∘ fastPhaseGraph Y h) ∘ β h i := by
    funext x
    exact (hRead₀ i h (β h i x) (h⁻¹ * (β h i x) 1)).symm
  rw [hRead]
  have ha : ContDiff ℝ (⊤ : ℕ∞) (((fun q => g i (h,q)) ∘ fastPhaseGraph Y h) ∘ β h i) :=
    ((((hg i).comp (contDiff_const.prodMk contDiff_id)).comp
      (fastPhaseGraph Y h).contDiff).comp (hβ h hhε i).1)
  refine ⟨ha,fun x hx => ?_,(hBound h hhε i).2⟩
  exact hAnn i h ⟨hh.1.le,(hsub ⟨hh.1,hh.2.trans (min_le_right ..)⟩ i).2⟩
    (β h i x) ((hβ h hhε i).2.1 hx) (h⁻¹ * (β h i x) 1)


end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_finite_parametricRemainderCoefficient_reads

#print axioms PLaplaceGenus.Wolff.exists_finite_parametricProfile_scaledRead
