import Proof.WolffModulatedLeadingProfile
import Proof.WolffProfileJetFamilies
import Proof.WolffProfilePeriodicJets
import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Compactness.Compact

noncomputable section
open Filter Function Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The flux extension agrees with the radial flux near the actual
diagonal profile covector for all phases on a compact slow window. -/
theorem eventually_radialFlux_eq_near_diagonalProfileCovector {p : ℝ} (hp : 1 < p)
    (J : E → E) (b θ : P → ℝ) (Y : Fin 3 → (P × ℝ) → P × ℝ)
    (hY : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (Y i))
    (hYfast : ∀ x, Y 2 x = (0,1))
    (hYper : ∀ i q, Periodic (fun s => Y i (q,s)) (period p))
    (V : ℝ × (ℝ × (P × ℝ)) → ℝ) (hV : ContDiff ℝ (⊤ : ℕ∞) V)
    (hV₀ : (V.curry 0).curry 0 = modulatedLeadingProfile hp b θ)
    (hVper : ∀ t h q, Periodic (fun s => V (t,h,q,s)) (period p))
    {K : Set P} (hK : IsCompact K)
    (hJ : ∀ q ∈ K, ∀ s,
      J =ᶠ[𝓝 (Real.exp (b q) • fastProfileVector hp (s + θ q))] radialPFlux p) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ q ∈ K, ∀ s,
      J =ᶠ[𝓝 (profileJetCovector h (profileJetOf Y (fun x => V (h,h,x)) (q,s)))] radialPFlux p := by
  let W (z : ℝ × (P × ℝ)) := V (z.1,z.1,z.2)
  let a (z : ℝ × (P × ℝ)) := profileJetCovector z.1 (profileJetOf Y (W.curry z.1) z.2)
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hV.comp
    (contDiff_fst.prodMk (contDiff_fst.prodMk contDiff_snd))
  have ha : Continuous a := (contDiff_profileJetCovector.comp
    (contDiff_fst.prodMk (contDiff_joint_profileJetOf Y hY W hW))).continuous
  let G : Set E := {v | J =ᶠ[𝓝 v] radialPFlux p}
  have hG : IsOpen G := isOpen_iff_mem_nhds.mpr fun _ hv => eventually_eventually_nhds.mpr hv
  have hZero (q : P) (hq : q ∈ K) (s : ℝ) : a (0,q,s) ∈ G := by
    have hL : ContDiff ℝ (⊤ : ℕ∞) (W.curry 0) :=
      hW.comp (contDiff_const.prodMk contDiff_id)
    have hW₀ : W.curry 0 = modulatedLeadingProfile hp b θ := hV₀
    change profileJetCovector 0 (profileJetOf Y (W.curry 0) (q,s)) ∈ G
    rw [(profileJetCovectors_zero_eq_phase hYfast (W.curry 0) hL q s).1,
      hW₀,phaseCovector_modulatedLeadingProfile]
    exact hJ q hq s
  have hprod : ({0} : Set ℝ) ×ˢ (K ×ˢ Icc 0 (period p)) ⊆ a ⁻¹' G := by
    rintro ⟨h,q,s⟩ ⟨hh,hq,_⟩
    have he : h = 0 := hh
    subst h
    exact hZero q hq s
  obtain ⟨A,B,hA,_,h0,hB,hAB⟩ := generalized_tube_lemma isCompact_singleton
    (hK.prod isCompact_Icc) (hG.preimage ha) hprod
  filter_upwards [hA.mem_nhds (h0 (mem_singleton 0))] with h hh
  intro q hq s
  have hap : Periodic (fun s => a (h,q,s)) (period p) := fun t =>
    congrArg (profileJetCovector h) (profileJetOf_phase_periodic Y hYper (hVper h h) q t)
  obtain ⟨s₀,hs₀,he⟩ := hap.exists_mem_Ico₀ (period_pos hp) s
  change a (h,q,s) ∈ G
  change a (h,q,s) = a (h,q,s₀) at he
  rw [he]
  exact hAB ⟨hh,hB ⟨hq,Ico_subset_Icc_self hs₀⟩⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.eventually_radialFlux_eq_near_diagonalProfileCovector
