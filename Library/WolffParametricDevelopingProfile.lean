import WolffSmoothPeriodicProfileExtension

noncomputable section
open Function Filter Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The ambient profile pulls back to a protected sheet with a common
compact support for the two chart modulations. The zero-wavelength
profile stays exact everywhere in the chart plane. -/
theorem exists_parametricProfile_on_developingWindow {p : ℝ} (hp : 1 < p)
    (b θ : ℝ × P → ℝ) (V : ℝ × (ℝ × (P × ℝ)) → ℝ)
    (hb : ContDiff ℝ (⊤ : ℕ∞) b) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ)
    (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hV₀ : ∀ t, (V.curry t).curry 0 = modulatedLeadingProfile hp (b.curry t) (θ.curry t))
    (hVper : ∀ t h a, Periodic (fun s => V (t,h,a,s)) (period p))
    (r : E → P) {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (hr : ContDiffOn ℝ ∞ r U) :
    ∃ (L : Set E) (B Θ : ℝ × E → ℝ) (W : ℝ × (ℝ × (E × ℝ)) → ℝ),
      IsCompact L ∧ L ⊆ U ∧
      ContDiff ℝ (⊤ : ℕ∞) B ∧ ContDiff ℝ (⊤ : ℕ∞) Θ ∧ ContDiff ℝ (⊤ : ℕ∞) W ∧
      (∀ t, tsupport (B.curry t) ∪ tsupport (Θ.curry t) ⊆ L) ∧
      (∀ t, (W.curry t).curry 0 = modulatedLeadingProfile hp (B.curry t) (Θ.curry t)) ∧
      (∀ t h q, Periodic (fun s => W (t,h,q,s)) (period p)) ∧
      (∀ z : ℝ × E, z.2 ∈ K →
        (B =ᶠ[𝓝 z] fun w => b (w.1,r w.2)) ∧
        (Θ =ᶠ[𝓝 z] fun w => θ (w.1,r w.2))) ∧
      (∀ z : ℝ × (ℝ × (E × ℝ)), z.2.2.1 ∈ K →
        W =ᶠ[𝓝 z] fun w => V (w.1,w.2.1,r w.2.2.1,w.2.2.2)) := by
  obtain ⟨R,hR,_,_,hRNear⟩ := exists_contDiff_compactSupport_eq_near_compact hK hU hKU hr
  have hRs := hR.of_le (by simp : ((⊤ : ℕ∞) : ℕ∞ω) ≤ ∞)
  let m (z : ℝ × E) : ℝ × P := (z.1,R z.2)
  let b₀ := b ∘ m
  let θ₀ := θ ∘ m
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := contDiff_fst.prodMk (hRs.comp contDiff_snd)
  obtain ⟨L₁,hL₁,hL₁U,B,hB,hBS,hBRead⟩ := exists_parametric_smoothCutoff_eq_near_compact
    b₀ hK hU hKU (hb.comp hm).contDiffOn
  obtain ⟨L₂,hL₂,hL₂U,Θ,hΘ,hΘS,hΘRead⟩ := exists_parametric_smoothCutoff_eq_near_compact
    θ₀ hK hU hKU (hθ.comp hm).contDiffOn
  let u (z : ℝ × (ℝ × (E × ℝ))) : (ℝ × E) × ℝ := ((z.1,z.2.2.1),z.2.2.2)
  let v (z : ℝ × (ℝ × (E × ℝ))) : ℝ × (ℝ × (P × ℝ)) := (z.1,z.2.1,R z.2.2.1,z.2.2.2)
  let I := modulatedLeadingProfile hp b₀ θ₀
  let J := modulatedLeadingProfile hp B Θ
  let W (z : ℝ × (ℝ × (E × ℝ))) := V (v z) - I (u z) + J (u z)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u :=
    (contDiff_fst.prodMk contDiff_snd.snd.fst).prodMk contDiff_snd.snd.snd
  have hv : ContDiff ℝ (⊤ : ℕ∞) v := contDiff_fst.prodMk
    (contDiff_snd.fst.prodMk ((hRs.comp contDiff_snd.snd.fst).prodMk contDiff_snd.snd.snd))
  have hW : ContDiff ℝ (⊤ : ℕ∞) W :=
    ((hV.comp hv).sub ((modulatedLeadingProfile_smooth hp (hb.comp hm) (hθ.comp hm)).comp hu)).add
      ((modulatedLeadingProfile_smooth hp hB hΘ).comp hu)
  refine ⟨L₁ ∪ L₂,B,Θ,W,hL₁.union hL₂,union_subset hL₁U hL₂U,hB,hΘ,hW,
    fun t => union_subset_union (hBS t) (hΘS t),?_,?_,?_,?_⟩
  · intro t
    funext z
    change V (t,0,R z.1,z.2) - I ((t,z.1),z.2) + J ((t,z.1),z.2) = J ((t,z.1),z.2)
    have he : V (t,0,R z.1,z.2) = I ((t,z.1),z.2) :=
      congrFun (hV₀ t) (R z.1,z.2)
    rw [he,sub_self,zero_add]
  · intro t h q s
    change V (t,h,R q,s+period p) - I ((t,q),s+period p) + J ((t,q),s+period p) =
      V (t,h,R q,s) - I ((t,q),s) + J ((t,q),s)
    have hV' : V (t,h,R q,s+period p) = V (t,h,R q,s) := hVper t h (R q) s
    have hI' : I ((t,q),s+period p) = I ((t,q),s) :=
      modulatedLeadingProfile_periodic hp b₀ θ₀ (t,q) s
    have hJ' : J ((t,q),s+period p) = J ((t,q),s) :=
      modulatedLeadingProfile_periodic hp B Θ (t,q) s
    rw [hV',hI',hJ']
  · intro z hz
    have hR' : ∀ᶠ w : ℝ × E in 𝓝 z, R w.2 = r w.2 :=
      continuous_snd.continuousAt.tendsto.eventually (hRNear z.2 hz)
    constructor
    · filter_upwards [hBRead z hz,hR'] with w hw hRw
      simpa only [b₀,comp_apply,m,hRw] using hw
    · filter_upwards [hΘRead z hz,hR'] with w hw hRw
      simpa only [θ₀,comp_apply,m,hRw] using hw
  · intro z hz
    let w₀ (w : ℝ × (ℝ × (E × ℝ))) : ℝ × E := (w.1,w.2.2.1)
    have hw₀ : Tendsto w₀ (𝓝 z) (𝓝 (w₀ z)) :=
      (continuous_fst.prodMk continuous_snd.snd.fst).continuousAt
    have hq : Tendsto (fun w : ℝ × (ℝ × (E × ℝ)) => w.2.2.1) (𝓝 z) (𝓝 z.2.2.1) :=
      continuous_snd.snd.fst.continuousAt
    filter_upwards [hw₀.eventually (hBRead (w₀ z) hz),hw₀.eventually (hΘRead (w₀ z) hz),
      hq.eventually (hRNear z.2.2.1 hz)] with w hBw hΘw hRw
    have he : J (u w) = I (u w) := by
      simp only [J,I,u,modulatedLeadingProfile,show (w.1,w.2.2.1) = w₀ w from rfl,hBw,hΘw]
    change V (v w) - I (u w) + J (u w) = _
    rw [he,sub_add_cancel]
    simp only [v,hRw]

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_parametricProfile_on_developingWindow
