import Proof.WolffInverseChartJetBounds
import Proof.WolffUniformFastCoefficient
import Proof.WolffProfilePrincipalDifference

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- From the actual periodic Jacobian read, a single determinant gap
gives uniform scaled first and second derivatives of an adapted inverse. -/
theorem exists_uniform_inverseAdaptedChartJets
    (P : ℝ × (E × ℝ) → E →L[ℝ] E) (hP : ContDiff ℝ (⊤ : ℕ∞) P)
    (Y : E →L[ℝ] ℝ) {T : ℝ} (hT : 0 < T)
    (hper : ∀ h q, Periodic (fun s => P (h,q,s)) T)
    {a : ℝ} (ha : 0 < a) {K : Set E} (hK : IsCompact K)
    {ε : ℝ} (hε : ε ≤ 1)
    (F G : ℝ → E → E) (U V : ℝ → Set E)
    (hOpen : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (U h) ∧ IsOpen (V h))
    (hSmooth : ∀ h ∈ Ioc (0 : ℝ) ε,
      ContDiffOn ℝ 2 (F h) (U h) ∧ ContDiffOn ℝ 2 (G h) (V h))
    (hInv : ∀ h ∈ Ioc (0 : ℝ) ε, EqOn (G h ∘ F h) id (U h) ∧ EqOn (F h ∘ G h) id (V h))
    (hMap : ∀ h ∈ Ioc (0 : ℝ) ε, MapsTo (G h) (V h) (U h ∩ K))
    (hread : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ q ∈ U h,
      fderiv ℝ (F h) q = P (h,fastPhaseGraph Y h q))
    (hgap : ∀ h ∈ Ioc (0 : ℝ) ε, ∀ q ∈ U h ∩ K,
      a ≤ |(euclideanJacobian (P (h,fastPhaseGraph Y h q))).det|) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ x ∈ V h,
      ‖iteratedFDeriv ℝ 1 (G h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (G h) x‖ ≤ A := by
  obtain ⟨C,hC,hBound⟩ := exists_uniform_fastCoefficient_scaledJetBound (ι := Unit)
    (fun _ => P) (fun _ => hP) (fun _ => Y) (fun _ => K) (fun _ => hK)
    hT (fun _ => hper) 1
  let B := 4 * (C/a)
  refine ⟨max 1 (max B (C * B^3)), le_max_left .., fun h hh x hx => ?_⟩
  have hh₁ : h ∈ Ioc (0 : ℝ) 1 := ⟨hh.1,hh.2.trans hε⟩
  let q := G h x
  obtain ⟨hqU,hqK⟩ := hMap h hh hx
  let A := P (h,fastPhaseGraph Y h q)
  have hA : ‖A‖ ≤ C := by
    simpa only [A,Function.comp_apply,pow_zero,one_mul,norm_iteratedFDeriv_zero] using
      hBound h hh₁ () 0 (by decide) q hqK
  have hEntry (i j : Fin 2) : |euclideanJacobian A i j| ≤ C := by
    rw [euclideanJacobian_apply_axis]
    refine (PiLp.norm_apply_le (A (EuclideanSpace.single j 1)) i).trans ?_
    exact (A.le_opNorm _).trans (by simpa using hA)
  have hLoc : (fderiv ℝ (F h)) =ᶠ[𝓝 q]
      (fun y => P (h,fastPhaseGraph Y h y)) := by
    filter_upwards [(hOpen h hh).1.mem_nhds hqU] with y hy
    exact hread h hh y hy
  have hD : h * ‖iteratedFDeriv ℝ 2 (F h) q‖ ≤ C := by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), (hLoc.iteratedFDeriv ℝ 1).self_of_nhds]
    simpa only [Function.comp_def,pow_one] using hBound h hh₁ () 1 le_rfl q hqK
  have hP' : ∀ i j, |euclideanJacobian (fderiv ℝ (F h) q) i j| ≤ C := by
    rw [hread h hh q hqU]
    exact hEntry
  have hdet : a ≤ |(euclideanJacobian (fderiv ℝ (F h) q)).det| := by
    rw [hread h hh q hqU]
    exact hgap h hh q ⟨hqU,hqK⟩
  obtain ⟨h₁,h₂⟩ := inverseChart_scaledJets_le (hOpen h hh).1 (hOpen h hh).2
    (hSmooth h hh).1 (hSmooth h hh).2 (hInv h hh).1 (hInv h hh).2
    ((hMap h hh).mono_right inter_subset_left) hx hh.1 ha hC hP' hdet hD
  exact ⟨h₁.trans ((le_max_left _ _).trans (le_max_right _ _)),
    h₂.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.exists_uniform_inverseAdaptedChartJets
