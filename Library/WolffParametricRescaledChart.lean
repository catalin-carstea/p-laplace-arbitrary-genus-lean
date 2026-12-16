import Proof.WolffParametricPrincipalThreeJets
import WolffPhysicalChartScaledJets
import WolffAffineBallWkp

noncomputable section

open Filter Function Set Metric Matrix
open scoped ContDiff Matrix Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- The wavelength-dependent profile and actual inverse-chart jets
supply one local coefficient certificate uniformly in the wavelength
and the center of each admissible physical ball. -/
theorem exists_parametricPhysicalChart_localRescaledDriftBounds {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × E → ℝ) (V : ℝ × (ℝ × (E × ℝ)) → ℝ) (Y : Fin 2 → E → E)
    (hb : ContDiff ℝ ∞ b) (hθ : ContDiff ℝ ∞ θ)
    (hV : ContDiff ℝ ∞ V) (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hV₀ : ∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t))
    (hVper : ∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p))
    {K : Set E} (hK : IsCompact K)
    (β : ℝ → E → E) (S : ℝ → Set E) {ε A : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ContDiffOn ℝ ∞ (β h) (S h) ∧
      MapsTo (β h) (S h) K ∧ ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h) x‖ ≤ A)
    (L : E → ℝ) (hL : ContDiff ℝ ∞ L)
    (B : ℝ → E → Mat₂)
    (hB : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i j, ContDiffOn ℝ ∞ (fun x => B h x i j) (S h))
    (hBRead : ∀ h ∈ Ioc (0 : ℝ) ε, EqOn (B h)
      (modulatedPrincipalCoefficient hp (b.curry h) (θ.curry h) (V.curry h) Y h (β h)) (S h))
    {R : ℝ} (hR : 2 < R) :
    ∃ η C D : ℝ, 0 < η ∧ η ≤ ε ∧ 0 ≤ C ∧ 0 ≤ D ∧
      ∀ h ∈ Ioc (0 : ℝ) η, ∀ q : E, MapsTo (affineDilation q h) (ball 0 R) (S h) →
      let ℓ (i : Fin 2) := physicalChartPartial i (L ∘ β h)
      let A := physicalChartTransposePrincipalL (B h)
      let b := physicalChartDivergenceDrift p h (B h) ℓ
      let d := physicalChartMass p h (B h) ℓ
      let M := (C+1) + ((|p| + |p-1|) * (C+1) + 2 * ((C+1) + 4 * (D * (C+1))))
      let T := affineDilation q h
      LocalRescaledDriftBounds R (1/2) (3/2) M (3*M) M (4*(C+1)) (4*(C+1))
        (A ∘ T) (fun y => h • b (T y)) (fun y => h^2 * d (T y)) := by
  obtain ⟨ζ,hζ,hζε,C,hC,hErr⟩ := exists_parametricPrincipal_scaledThreeJetBound
    hp b θ V Y hb hθ hV hY hV₀ hVper hK β S hε hε₁ hA hS
    (fun h hh => ⟨((hβ h hh).1.of_le (by simp)), (hβ h hh).2⟩)
  obtain ⟨D,hD,hLog⟩ := exists_inverseChart_scaledLogDifferential_threeJetBound L hL hK β S
    hε₁ hA hS hβ
  let η := min ζ ((8 * (C + 1))⁻¹)
  have hηζ : η ≤ ζ := min_le_left _ _
  refine ⟨η,C,D,lt_min hζ (by positivity),hηζ.trans hζε,hC,hD,?_⟩
  intro h hh q hImage
  have hhζ : h ∈ Ioc (0 : ℝ) ζ := ⟨hh.1, hh.2.trans hηζ⟩
  have hhε : h ∈ Ioc (0 : ℝ) ε := ⟨hh.1, hhζ.2.trans hζε⟩
  have hs : C * h ≤ 1/8 := by
    have hp₀ : 0 < 8 * (C + 1) := by positivity
    have hupper : h ≤ (8 * (C + 1))⁻¹ := hh.2.trans (min_le_right _ _)
    rw [inv_eq_one_div, le_div_iff₀ hp₀] at hupper
    nlinarith [hh.1.le]
  refine physicalChart_localRescaledDriftBounds (hS h hhε) hR q p h hh.1 (hhε.2.trans hε₁)
    hImage (B h) _ hC hD hs (hB h hhε) (fun i => (hLog h hhε i).1) ?_
    (fun i => (hLog h hhε i).2)
  intro i j n hn x hx
  have he : (fun y => B h y i j - (1 : Mat₂) i j) =ᶠ[𝓝 x] fun y =>
      modulatedPrincipalCoefficient hp (b.curry h) (θ.curry h) (V.curry h) Y
        h (β h) y i j - (1 : Mat₂) i j := by
    filter_upwards [(hS h hhε).mem_nhds hx] with y hy
    rw [hBRead h hhε hy]
  rw [(he.iteratedFDeriv ℝ n).self_of_nhds]
  exact hErr h hhζ i j x hx n hn

/-- A compact set of centers has one wavelength threshold keeping every
radius-`hR` ball in a fixed protected open chart. -/
theorem exists_admissiblePhysicalBall_of_compact {K U : Set E} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {R : ℝ} (hR : 0 < R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h ≤ δ → ∀ q ∈ K,
      MapsTo (affineDilation q h) (ball 0 R) U := by
  obtain ⟨r, hr, hthick⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨r / R, div_pos hr hR, ?_⟩
  intro h hh hhr q hq
  have hr' : h * R ≤ r := (le_div_iff₀ hR).mp hhr
  have hball : ball q (h * R) ⊆ U :=
    (ball_subset_ball hr').trans ((ball_subset_thickening hq r).trans hthick)
  exact (mapsTo_image _ _).mono_right (affineDilation_image_ball_zero q h hh R ▸ hball)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametricPhysicalChart_localRescaledDriftBounds

#print axioms PLaplaceGenus.Wolff.exists_admissiblePhysicalBall_of_compact
