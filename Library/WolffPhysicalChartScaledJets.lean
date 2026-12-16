import WolffSemiclassicalCoefficientJets
import Proof.WolffPhysicalAdjointCoefficients
import Proof.WolffScaledThirdJetTransfer
import Mathlib.Analysis.Calculus.ContDiff.Bounds

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Function Set Metric Matrix TauCeti TauCeti.PDE
open scoped ContDiff Matrix BigOperators Topology

namespace PLaplaceGenus.Wolff

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "G" => (E →L[ℝ] ℝ)
local notation "axis" => (EuclideanSpace.basisFun (Fin 2) ℝ)

local instance : NormedAddCommGroup (G →L[ℝ] E) := inferInstance
local instance : NormedSpace ℝ (G →L[ℝ] E) := inferInstance

/-- Directional derivative in the standard physical coordinate frame. -/
def physicalChartPartial (i : Fin 2) (f : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ f x (axis i)

private theorem contDiffOn_physicalChartPartial {S : Set E} (hS : IsOpen S)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f S) (i : Fin 2) :
    ContDiffOn ℝ ∞ (physicalChartPartial i f) S :=
  (ContinuousLinearMap.apply ℝ ℝ (axis i)).contDiff.comp_contDiffOn
    (hf.fderiv_of_isOpen hS (by simp))

/-- Norm of a partially differentiated scalar jet, compared with the
full jet one order higher. -/
theorem norm_iteratedFDeriv_physicalChartPartial_le
    {S : Set E} (hS : IsOpen S) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f S)
    (i : Fin 2) (n : ℕ) {x : E} (hx : x ∈ S) :
    ‖iteratedFDeriv ℝ n (physicalChartPartial i f) x‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f x‖ := by
  have hdf : ContDiffAt ℝ ∞ (fderiv ℝ f) x :=
    (hf.fderiv_of_isOpen hS (by simp)).contDiffAt (hS.mem_nhds hx)
  have hb := norm_iteratedFDeriv_clm_apply_const (c := axis i) hdf (n := n) (by simp)
  change ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ f y (axis i)) x‖ ≤ _
  rwa [OrthonormalBasis.norm_eq_one, one_mul, norm_iteratedFDeriv_fderiv] at hb

/-- A bound for all wavelength-scaled jets through the given order. -/
private def JetBound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : Set E) (h : ℝ) (m : ℕ) (F₀ : E → F) (C : ℝ) : Prop :=
  ∀ n ≤ m, ∀ x ∈ S, h^n * ‖iteratedFDeriv ℝ n F₀ x‖ ≤ C

private theorem JetBound.add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {h C D : ℝ} {m : ℕ} (hh : 0 ≤ h) (hS : IsOpen S)
    {f g : E → F} (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (hF : JetBound S h m f C) (hG : JetBound S h m g D) :
    JetBound S h m (fun x => f x + g x) (C + D) := by
  intro n hn x hx
  rw [fun_iteratedFDeriv_add_apply
    ((hf.contDiffAt (hS.mem_nhds hx)).of_le (by simp))
    ((hg.contDiffAt (hS.mem_nhds hx)).of_le (by simp))]
  calc
    _ ≤ h^n * (‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le ..) (pow_nonneg hh _)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hF n hn x hx) (hG n hn x hx)

private theorem JetBound.const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set E} {h C : ℝ} {m : ℕ} (a : ℝ) (hS : IsOpen S)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f S) (hF : JetBound S h m f C) :
    JetBound S h m (fun x => a • f x) (|a| * C) := by
  intro n hn x hx
  rw [iteratedFDeriv_const_smul_apply' ((hf.contDiffAt (hS.mem_nhds hx)).of_le (by simp)),
    norm_smul, Real.norm_eq_abs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hF n hn x hx) (abs_nonneg a)

private theorem JetBound.mul {S : Set E} {h C D : ℝ} (hh : 0 ≤ h) (hS : IsOpen S)
    {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f S) (hg : ContDiffOn ℝ ∞ g S)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hF : JetBound S h 2 f C) (hG : JetBound S h 2 g D) :
    JetBound S h 2 (fun x => f x * g x) (4 * (C * D)) := by
  intro n hn x hx
  have hprod := norm_iteratedFDerivWithin_mul_le hf hg hS.uniqueDiffOn hx
    (n := n) (by simp : (n : ℕ∞ω) ≤ ∞)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx] at hprod
  apply (mul_le_mul_of_nonneg_left hprod (pow_nonneg hh _)).trans
  rw [Finset.mul_sum]
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      h^n * ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (n-i) g x‖) ≤ (n.choose i : ℝ) * (C * D) := by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    calc
      _ = (n.choose i : ℝ) * ((h^i * ‖iteratedFDeriv ℝ i f x‖) *
          (h^(n-i) * ‖iteratedFDeriv ℝ (n-i) g x‖)) := by
            have hp : h^n = h^i * h^(n-i) := by rw [← pow_add, Nat.add_sub_of_le hi']
            rw [hp]
            ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul (hF i (hi'.trans hn) x hx) (hG (n-i) ((Nat.sub_le ..).trans hn) x hx)
          (by positivity) hC) (by positivity)
  apply (Finset.sum_le_sum hterm).trans
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg hC hD)
  interval_cases n <;> norm_num [Finset.sum_range_succ]

private theorem JetBound.scaled_partial {S : Set E} {f : E → ℝ} {h C : ℝ} {m : ℕ}
    (hh : 0 ≤ h) (hS : IsOpen S) (hf : ContDiffOn ℝ ∞ f S) (i : Fin 2)
    (hF : JetBound S h (m+1) f C) :
    JetBound S h m (fun x => h • physicalChartPartial i f x) C := by
  intro n hn x hx
  have hd := contDiffOn_physicalChartPartial hS hf i
  rw [iteratedFDeriv_const_smul_apply' ((hd.contDiffAt (hS.mem_nhds hx)).of_le (by simp)),
    norm_smul, Real.norm_of_nonneg hh, ← mul_assoc, ← pow_succ]
  exact (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_physicalChartPartial_le hS hf i n hx) (pow_nonneg hh _)).trans
    (hF (n+1) (Nat.succ_le_succ hn) x hx)

/-- A smooth slow log-conductivity read on the original chart gives two
uniform jets of its h-scaled differential on the adapted inverse chart. -/
theorem exists_inverseChart_scaledLogDifferential_threeJetBound
    (L : E → ℝ) (hL : ContDiff ℝ ∞ L) {K : Set E} (hK : IsCompact K)
    (β : ℝ → E → E) (S : ℝ → Set E) {ε A : ℝ}
    (hε : ε ≤ 1) (hA : 1 ≤ A)
    (hS : ∀ h ∈ Ioc (0 : ℝ) ε, IsOpen (S h))
    (hβ : ∀ h ∈ Ioc (0 : ℝ) ε, ContDiffOn ℝ ∞ (β h) (S h) ∧
      MapsTo (β h) (S h) K ∧ ∀ x ∈ S h,
        ‖iteratedFDeriv ℝ 1 (β h) x‖ ≤ A ∧ h * ‖iteratedFDeriv ℝ 2 (β h) x‖ ≤ A ∧
        h^2 * ‖iteratedFDeriv ℝ 3 (β h) x‖ ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0 : ℝ) ε, ∀ i : Fin 2,
      let ℓ := physicalChartPartial i (L ∘ β h)
      ContDiffOn ℝ ∞ ℓ (S h) ∧ ∀ n ≤ 2, ∀ x ∈ S h,
        h^(n+1) * ‖iteratedFDeriv ℝ n ℓ x‖ ≤ C := by
  have hbound (i : Fin 4) : ∃ C : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i.val L x‖ ≤ C :=
    hK.exists_bound_of_continuousOn (hL.continuous_iteratedFDeriv (by simp)).continuousOn
  choose C hC using hbound
  let C₀ := ∑ i : Fin 4, max 0 (C i)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ => le_max_left _ _
  refine ⟨C₀ * (A + 3*A^2 + A^3), by positivity, ?_⟩
  intro h hh i
  obtain ⟨hβs, hβK, hJ⟩ := hβ h hh
  have hLβ : ContDiffOn ℝ ∞ (L ∘ β h) (S h) :=
    hL.comp_contDiffOn hβs
  refine ⟨contDiffOn_physicalChartPartial (hS h hh) hLβ i, ?_⟩
  intro n hn x hx
  apply (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_physicalChartPartial_le (hS h hh) hLβ i n hx)
    (pow_nonneg hh.1.le _)).trans
  refine scaled_threeJet_comp_inverseChart_le (hβs.of_le (by simp))
    (hL.contDiffOn.of_le (by simp)) (hS h hh) isOpen_univ (fun _ _ => mem_univ _) hx
    hh.1 hA hC₀ (hJ x hx).1 (hJ x hx).2.1 (hJ x hx).2.2 ?_ (by omega)
  intro j hj
  have hCj := hC ⟨j, by omega⟩ (β h x) (hβK hx)
  have he : C ⟨j, by omega⟩ ≤ C₀ :=
    (le_max_right 0 _).trans (Finset.single_le_sum
      (f := fun i => max 0 (C i)) (fun i _ => le_max_left _ _)
      (Finset.mem_univ (⟨j, by omega⟩ : Fin 4)))
  calc
    _ ≤ 1 * ‖iteratedFDeriv ℝ j L (β h x)‖ :=
      mul_le_mul_of_nonneg_right
        (pow_le_one₀ hh.1.le (hh.2.trans hε)) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hCj.trans he

/-- The actual physical drift with each ordinary principal partial computed
in the same adapted coordinates as the differential of `log γ`. -/
def physicalChartDrift (p h : ℝ) (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ) (x : E) : E :=
  WithLp.toLp 2 (fun j => correctionPhysicalDrift p h (B x)
    (fun k i j => physicalChartPartial k (fun y => B y i j) x) (fun i => ℓ i x) j)

/-- The actual physical mass associated with the same principal and drift. -/
def physicalChartMass (p h : ℝ) (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ) (x : E) : ℝ :=
  correctionPhysicalMass p h (B x)
    (fun k i j => physicalChartPartial k (fun y => B y i j) x) (fun i => ℓ i x)

private def scaledPhysicalColumns (h : ℝ) (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ)
    (j : Fin 2) (x : E) : ℝ :=
  ∑ i, (h * physicalChartPartial i (fun y => B y i j) x + (h * ℓ i x) * B x i j)

theorem scaled_physicalChartDrift (p h : ℝ) (hh : h ≠ 0)
    (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ) (j : Fin 2) :
    (fun x => h * physicalChartDrift p h B ℓ x j) =
      fun x => p * B x 0 j + scaledPhysicalColumns h B ℓ j x := by
  funext x
  change h * correctionPhysicalDrift p h (B x)
    (fun k i j => physicalChartPartial k (fun y => B y i j) x) (fun i => ℓ i x) j = _
  simp only [correctionPhysicalDrift, correctionColumnDivergence, scaledPhysicalColumns,
    Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply]
  by_cases hj : j = 0
  · subst j
    simp only [ite_true]
    field_simp [hh]
    ring
  · simp only [hj, Ne.symm hj, ite_false]
    field_simp [hh]
    ring

theorem scaled_physicalChartMass (p h : ℝ) (hh : h ≠ 0)
    (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ) :
    (fun x => h^2 * physicalChartMass p h B ℓ x) =
      fun x => (p-1) * B x 0 0 + scaledPhysicalColumns h B ℓ 0 x := by
  funext x
  simp only [physicalChartMass, correctionPhysicalMass, correctionColumnDivergence,
    scaledPhysicalColumns, Fin.sum_univ_two, Matrix.sub_apply, Matrix.one_apply, ite_true]
  field_simp [hh]
  ring

private theorem norm_scaledField_jet {S : Set E} (hS : IsOpen S)
    {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f S) (h : ℝ) (hh : 0 < h)
    (k n : ℕ) {x : E} (hx : x ∈ S) :
    h^n * ‖iteratedFDeriv ℝ n (fun y => h^k * f y) x‖ =
      h^(n+k) * ‖iteratedFDeriv ℝ n f x‖ := by
  change h^n * ‖iteratedFDeriv ℝ n (fun y => h^k • f y) x‖ = _
  rw [iteratedFDeriv_const_smul_apply' ((hf.contDiffAt (hS.mem_nhds hx)).of_le (by simp)),
    norm_smul, Real.norm_of_nonneg (pow_nonneg hh.le _), pow_add, mul_assoc]

/-- Uniform semiclassical bounds for the exact physical lower-order
coefficients from the principal through order three and the scaled
logarithmic differential through order two. -/
theorem physicalChartDriftMass_scaledJetBounds
    {S : Set E} (hS : IsOpen S) (p h : ℝ) (hh : 0 < h)
    (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hB : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x => B x i j) S)
    (hℓ : ∀ i, ContDiffOn ℝ ∞ (ℓ i) S)
    (hBJ : ∀ i j n, n ≤ 3 → ∀ x ∈ S,
      h^n * ‖iteratedFDeriv ℝ n (fun y => B y i j) x‖ ≤ C)
    (hℓJ : ∀ i n, n ≤ 2 → ∀ x ∈ S,
      h^(n+1) * ‖iteratedFDeriv ℝ n (ℓ i) x‖ ≤ D) :
    let b := physicalChartDrift p h B ℓ
    let d := physicalChartMass p h B ℓ
    let M := (|p| + |p - 1|) * C + 2 * (C + 4 * (D * C))
    ContDiffOn ℝ ∞ b S ∧ ContDiffOn ℝ ∞ d S ∧
    (∀ i n, n ≤ 2 → ∀ x ∈ S,
      h^(n+1) * ‖iteratedFDeriv ℝ n (fun y => b y i) x‖ ≤ M) ∧
    (∀ n, n ≤ 2 → ∀ x ∈ S, h^(n+2) * ‖iteratedFDeriv ℝ n d x‖ ≤ M) := by
  intro b d M
  let P (i j : Fin 2) (x : E) := h * physicalChartPartial i (fun y => B y i j) x
  let V (i : Fin 2) (x : E) := h * ℓ i x
  have hP (i j : Fin 2) : ContDiffOn ℝ ∞ (P i j) S :=
    (contDiffOn_physicalChartPartial hS (hB i j) i).const_smul h
  have hV (i : Fin 2) : ContDiffOn ℝ ∞ (V i) S := (hℓ i).const_smul h
  have hPJ (i j : Fin 2) : JetBound S h 2 (P i j) C :=
    JetBound.scaled_partial hh.le hS (hB i j) i (hBJ i j)
  have hVJ (i : Fin 2) : JetBound S h 2 (V i) D := by
    intro n hn x hx
    rw [show V i = (fun y => h^1 * ℓ i y) by simp [V],
      norm_scaledField_jet hS (hℓ i) h hh 1 n hx]
    exact hℓJ i n hn x hx
  let F (i j : Fin 2) (x : E) := P i j x + V i x * B x i j
  have hF (i j : Fin 2) : ContDiffOn ℝ ∞ (F i j) S :=
    (hP i j).add ((hV i).mul (hB i j))
  have hFJ (i j : Fin 2) : JetBound S h 2 (F i j) (C + 4 * (D * C)) :=
    JetBound.add hh.le hS (hP i j) ((hV i).mul (hB i j)) (hPJ i j)
      (JetBound.mul hh.le hS (hV i) (hB i j) hD hC (hVJ i)
        (fun n hn => hBJ i j n (hn.trans (by decide))))
  have hTerm (a : ℝ) (j : Fin 2) : ContDiffOn ℝ ∞
      (fun x => a * B x 0 j + scaledPhysicalColumns h B ℓ j x) S := by
    simp only [scaledPhysicalColumns, Fin.sum_univ_two]
    exact ((hB 0 j).const_smul a).add ((hF 0 j).add (hF 1 j))
  have hTJ (a : ℝ) (j : Fin 2) : JetBound S h 2
      (fun x => a * B x 0 j + scaledPhysicalColumns h B ℓ j x)
      (|a| * C + 2 * (C + 4 * (D * C))) := by
    simp only [scaledPhysicalColumns, Fin.sum_univ_two]
    rw [two_mul]
    exact JetBound.add hh.le hS ((hB 0 j).const_smul a) ((hF 0 j).add (hF 1 j))
      (JetBound.const_smul a hS (hB 0 j) (fun n hn => hBJ 0 j n (hn.trans (by decide))))
      (JetBound.add hh.le hS (hF 0 j) (hF 1 j) (hFJ 0 j) (hFJ 1 j))
  have hbs (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => b x j) S := by
    have hs : ContDiffOn ℝ ∞ (fun x => h * b x j) S :=
      (scaled_physicalChartDrift p h hh.ne' B ℓ j).symm ▸ hTerm p j
    have hi : (fun x => h⁻¹ • (h * b x j)) = fun x => b x j := by
      funext x
      simp [smul_eq_mul, hh.ne']
    exact hi ▸ hs.const_smul h⁻¹
  have hd : ContDiffOn ℝ ∞ d S := by
    have hs : ContDiffOn ℝ ∞ (fun x => h^2 * d x) S :=
      (scaled_physicalChartMass p h hh.ne' B ℓ).symm ▸ hTerm (p-1) 0
    have hi : (fun x => (h^2)⁻¹ • (h^2 * d x)) = d := by
      funext x
      simp [smul_eq_mul, pow_ne_zero 2 hh.ne']
    exact hi ▸ hs.const_smul ((h^2)⁻¹)
  have hb : ContDiffOn ℝ ∞ b S := (contDiffOn_piLp 2).2 hbs
  refine ⟨hb, hd, ?_, ?_⟩
  · intro j n hn x hx
    have he : (fun y => h^1 * b y j) = fun y => p * B y 0 j + scaledPhysicalColumns h B ℓ j y := by
      simpa only [pow_one] using scaled_physicalChartDrift p h hh.ne' B ℓ j
    rw [← norm_scaledField_jet hS (hbs j) h hh 1 n hx, he]
    exact (hTJ p j n hn x hx).trans (by dsimp [M]; nlinarith [mul_nonneg (abs_nonneg (p-1)) hC])
  · intro n hn x hx
    rw [← norm_scaledField_jet hS hd h hh 2 n hx]
    change _ * ‖iteratedFDeriv ℝ n (fun y => h^2 * physicalChartMass p h B ℓ y) x‖ ≤ M
    rw [scaled_physicalChartMass p h hh.ne' B ℓ]
    exact (hTJ (p-1) 0 n hn x hx).trans (by dsimp [M]; nlinarith [mul_nonneg (abs_nonneg p) hC])

private def principalRankOne (i j : Fin 2) : G →L[ℝ] E :=
  (ContinuousLinearMap.apply ℝ ℝ (axis i)).smulRight (axis j)

private theorem norm_principalRankOne_le (i j : Fin 2) : ‖principalRankOne i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖f (axis i) • axis j‖ ≤ 1 * ‖f‖
  simpa only [norm_smul, OrthonormalBasis.norm_eq_one, one_mul, mul_one] using f.le_opNorm (axis i)

/-- Principal flux in the adjoint test formula, using the ordinary
coordinate basis on the actual adapted chart. -/
def physicalChartTransposePrincipalL (B : E → Mat₂) (x : E) : G →L[ℝ] E :=
  ∑ i : Fin 2, ∑ j : Fin 2, B x i j • principalRankOne i j

theorem physicalChartTransposePrincipalL_apply (B : E → Mat₂) (x : E) (f : G) :
    physicalChartTransposePrincipalL B x f =
      ∑ i : Fin 2, ∑ j : Fin 2, (B x i j * f (axis i)) • axis j := by
  simp only [physicalChartTransposePrincipalL, sum_apply,
    smul_apply, principalRankOne, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.apply_apply, smul_smul]

theorem transposeTestCoefficient_physicalChart (B : E → Mat₂) (i j : Fin 2) :
    transposeTestCoefficient (physicalChartTransposePrincipalL B) i j = fun x => B x i j := by
  funext x
  rw [transposeTestCoefficient, physicalChartTransposePrincipalL_apply]
  change (EuclideanSpace.proj j) (∑ a : Fin 2, ∑ b : Fin 2,
    (B x a b * (EuclideanSpace.proj i) (axis a)) • axis b) = _
  have hEval (a b : Fin 2) : (EuclideanSpace.proj a) (axis b) = (if a = b then 1 else 0) := by
    change (axis b) a = _
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  simp only [map_sum, map_smul, smul_eq_mul, hEval, mul_ite, mul_one, mul_zero]
  simp

private theorem physicalChartTransposePrincipalL_scaledJets {S : Set E} (hS : IsOpen S)
    (h : ℝ) (hh : 0 ≤ h) (B : E → Mat₂) {C : ℝ}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun x => B x i j) S)
    (hBJ : ∀ i j, JetBound S h 3 (fun x => B x i j) C) :
    ContDiffOn ℝ ∞ (physicalChartTransposePrincipalL B) S ∧
      JetBound S h 3 (physicalChartTransposePrincipalL B) (4 * C) := by
  let F (i j : Fin 2) (x : E) := B x i j • principalRankOne i j
  have hF (i j : Fin 2) : ContDiffOn ℝ ∞ (F i j) S := (hB i j).smul contDiffOn_const
  have hFJ (i j : Fin 2) : JetBound S h 3 (F i j) C := by
    intro n hn x hx
    let L : ℝ →L[ℝ] G →L[ℝ] E :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (principalRankOne i j)
    have hL : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro a
      change ‖a • principalRankOne i j‖ ≤ 1 * ‖a‖
      rw [norm_smul, one_mul]
      exact (mul_le_mul_of_nonneg_left (norm_principalRankOne_le i j)
        (norm_nonneg a)).trans_eq (mul_one _)
    have hLin := L.norm_iteratedFDeriv_comp_left ((hB i j).contDiffAt (hS.mem_nhds hx))
      (show (n : ℕ∞ω) ≤ ∞ by simp)
    change h^n * ‖iteratedFDeriv ℝ n (L ∘ (fun y => B y i j)) x‖ ≤ _
    apply (mul_le_mul_of_nonneg_left hLin (pow_nonneg hh _)).trans
    apply (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))
      (pow_nonneg hh _)).trans
    exact hBJ i j n hn x hx
  have hA : physicalChartTransposePrincipalL B =
      fun x => (F 0 0 x + F 0 1 x) + (F 1 0 x + F 1 1 x) := by
    funext x
    simp only [physicalChartTransposePrincipalL, Fin.sum_univ_two, F]
  rw [hA]
  have hK : (C + C) + (C + C) = 4 * C := by ring
  rw [← hK]
  exact ⟨((hF 0 0).add (hF 0 1)).add ((hF 1 0).add (hF 1 1)),
    JetBound.add hh hS ((hF 0 0).add (hF 0 1)) ((hF 1 0).add (hF 1 1))
      (JetBound.add hh hS (hF 0 0) (hF 0 1) (hFJ 0 0) (hFJ 0 1))
      (JetBound.add hh hS (hF 1 0) (hF 1 1) (hFJ 1 0) (hFJ 1 1))⟩

/-- The normalized principal is uniformly elliptic on its actual chart
once each entry differs from the identity by at most one eighth. -/
theorem physicalChart_elliptic_of_close (B : E → Mat₂) {S : Set E}
    (hB : ∀ x ∈ S, ∀ i j, |(B x - 1) i j| ≤ 1 / 8) :
    UniformlyEllipticOn S B (1 / 2) (3 / 2) := by
  refine ⟨by norm_num, by norm_num, fun x hx => ?_⟩
  let R := B x - 1
  have hsum : (∑ i : Fin 2, ∑ j : Fin 2, |R i j|) ≤ 1 / 2 := by
    simp only [Fin.sum_univ_two]
    linarith only [hB x hx 0 0, hB x hx 0 1, hB x hx 1 0, hB x hx 1 1]
  have hnorm : ‖matrixBilinearForm R‖ ≤ 1 / 2 :=
    (norm_matrixBilinearForm_le_sum_abs R).trans hsum
  have hError (η ξ : E) : |η ⬝ᵥ (R *ᵥ ξ)| ≤ 1 / 2 * ‖η‖ * ‖ξ‖ := by
    rw [← matrixBilinearForm_apply, ← Real.norm_eq_abs]
    exact (matrixBilinearForm R).le_of_opNorm₂_le_of_le hnorm le_rfl le_rfl
  have heq : B x = 1 + R := by dsimp [R]; abel
  constructor
  · intro ξ
    have h := (neg_le_of_abs_le (hError ξ ξ))
    rw [← matrixBilinearForm_apply, matrixBilinearForm_self] at h
    rw [heq, Matrix.toQuadraticForm'_add, _root_.add_apply, toQuadraticForm'_one]
    nlinarith
  · intro η ξ
    rw [heq, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
    refine abs_dotProduct_add_mulVec_le ?_ hError η ξ
    intro v w
    simpa only [one_smul] using
      abs_dotProduct_smul_one_mulVec_le_of_abs_le (c := 1) (Lam := 1) (by norm_num) v w

/-- The primal drift after the principal has been placed in divergence
form. This is the drift used by `divergenceTestExpression`. -/
def physicalChartDivergenceDrift (p h : ℝ) (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ)
    (x : E) : E :=
  physicalChartDrift p h B ℓ x -
    WithLp.toLp 2 (fun j => ∑ i, physicalChartPartial i (fun y => B y i j) x)

private theorem physicalChartDivergenceDrift_scaledJetBounds
    {S : Set E} (hS : IsOpen S) (p h : ℝ) (hh : 0 < h)
    (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hB : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x => B x i j) S)
    (hℓ : ∀ i, ContDiffOn ℝ ∞ (ℓ i) S)
    (hBJ : ∀ i j n, n ≤ 3 → ∀ x ∈ S,
      h^n * ‖iteratedFDeriv ℝ n (fun y => B y i j) x‖ ≤ C)
    (hℓJ : ∀ i n, n ≤ 2 → ∀ x ∈ S,
      h^(n+1) * ‖iteratedFDeriv ℝ n (ℓ i) x‖ ≤ D) :
    let b := physicalChartDivergenceDrift p h B ℓ
    let M := |p| * C + 2 * (4 * (D * C))
    ContDiffOn ℝ ∞ b S ∧
    ∀ i n, n ≤ 2 → ∀ x ∈ S, h^(n+1) * ‖iteratedFDeriv ℝ n (fun y => b y i) x‖ ≤ M := by
  intro b M
  let V (i : Fin 2) (x : E) := h * ℓ i x
  have hV (i : Fin 2) : ContDiffOn ℝ ∞ (V i) S := (hℓ i).const_smul h
  have hVJ (i : Fin 2) : JetBound S h 2 (V i) D := by
    intro n hn x hx
    rw [show V i = (fun y => h^1 * ℓ i y) by simp [V],
      norm_scaledField_jet hS (hℓ i) h hh 1 n hx]
    exact hℓJ i n hn x hx
  let F (i j : Fin 2) (x : E) := V i x * B x i j
  have hF (i j : Fin 2) : ContDiffOn ℝ ∞ (F i j) S := (hV i).mul (hB i j)
  have hFJ (i j : Fin 2) : JetBound S h 2 (F i j) (4 * (D * C)) :=
    JetBound.mul hh.le hS (hV i) (hB i j) hD hC (hVJ i)
      (fun n hn => hBJ i j n (hn.trans (by decide)))
  have hRead (j : Fin 2) :
      (fun x => h * b x j) = fun x => p * B x 0 j + (F 0 j x + F 1 j x) := by
    funext x
    change h * (physicalChartDrift p h B ℓ x j -
      ∑ i, physicalChartPartial i (fun y => B y i j) x) = _
    have he := congrFun (scaled_physicalChartDrift p h hh.ne' B ℓ j) x
    rw [mul_sub, he]
    simp only [scaledPhysicalColumns, Fin.sum_univ_two, F, V]
    ring
  have hbs (j : Fin 2) : ContDiffOn ℝ ∞ (fun x => b x j) S := by
    have hs : ContDiffOn ℝ ∞ (fun x => h * b x j) S := by
      rw [hRead]
      exact ((hB 0 j).const_smul p).add ((hF 0 j).add (hF 1 j))
    have hi : (fun x => h⁻¹ • (h * b x j)) = fun x => b x j := by
      funext x
      simp [smul_eq_mul, hh.ne']
    exact hi ▸ hs.const_smul h⁻¹
  refine ⟨(contDiffOn_piLp 2).2 hbs, ?_⟩
  intro j n hn x hx
  rw [← norm_scaledField_jet hS (hbs j) h hh 1 n hx, pow_one, hRead]
  have hJ := JetBound.add hh.le hS ((hB 0 j).const_smul p) ((hF 0 j).add (hF 1 j))
    (JetBound.const_smul p hS (hB 0 j) (m := 2) (fun k hk => hBJ 0 j k (hk.trans (by decide))))
    (JetBound.add hh.le hS (hF 0 j) (hF 1 j) (hFJ 0 j) (hFJ 1 j)) n hn x hx
  change h^n * ‖iteratedFDeriv ℝ n (fun x => p • B x 0 j + (F 0 j x + F 1 j x)) x‖ ≤ _
  dsimp only [M]
  rw [two_mul]
  exact hJ

/-- The same principal, divergence drift and mass in the rescaled H⁴
equation satisfy the local certificate on every eligible physical ball. -/
theorem physicalChart_localRescaledDriftBounds
    {S : Set E} (hS : IsOpen S) {R : ℝ} (hR : 2 < R) (q : E)
    (p h : ℝ) (hh : 0 < h) (hOne : h ≤ 1)
    (hImage : MapsTo (affineDilation q h) (ball 0 R) S)
    (B : E → Mat₂) (ℓ : Fin 2 → E → ℝ) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hsmall : C * h ≤ 1 / 8)
    (hB : ∀ i j : Fin 2, ContDiffOn ℝ ∞ (fun x => B x i j) S)
    (hℓ : ∀ i, ContDiffOn ℝ ∞ (ℓ i) S)
    (hErr : ∀ i j n, n ≤ 3 → ∀ x ∈ S,
      h^n * ‖iteratedFDeriv ℝ n (fun y => B y i j - (1 : Mat₂) i j) x‖ ≤ C*h)
    (hℓJ : ∀ i n, n ≤ 2 → ∀ x ∈ S,
      h^(n+1) * ‖iteratedFDeriv ℝ n (ℓ i) x‖ ≤ D) :
    let A := physicalChartTransposePrincipalL B
    let b := physicalChartDivergenceDrift p h B ℓ
    let d := physicalChartMass p h B ℓ
    let M := (C+1) + ((|p| + |p-1|) * (C+1) + 2 * ((C+1) + 4 * (D * (C+1))))
    let T := affineDilation q h
    LocalRescaledDriftBounds R (1/2) (3/2) M (3*M) M (4*(C+1)) (4*(C+1))
      (A ∘ T) (fun y => h • b (T y)) (fun y => h^2 * d (T y)) := by
  intro A b d M T
  have hE (i j : Fin 2) : JetBound S h 3 (fun x => B x i j - (1 : Mat₂) i j) C :=
    fun n hn x hx => (hErr i j n hn x hx).trans (mul_le_of_le_one_right hC hOne)
  have hConst (i j : Fin 2) : JetBound S h 3 (fun _ => (1 : Mat₂) i j) 1 := by
    intro n hn x hx
    by_cases hn₀ : n = 0
    · subst n
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    · simp [iteratedFDeriv_const_of_ne hn₀]
  have hBJ (i j : Fin 2) : JetBound S h 3 (fun x => B x i j) (C+1) := by
    simpa only [sub_add_cancel] using JetBound.add hh.le hS
      ((hB i j).sub contDiffOn_const) contDiffOn_const (hE i j) (hConst i j)
  have hA := physicalChartTransposePrincipalL_scaledJets hS h hh.le B hB hBJ
  have hb := physicalChartDivergenceDrift_scaledJetBounds hS p h hh B ℓ
    (by positivity : 0 ≤ C+1) hD hB hℓ hBJ hℓJ
  have hd := physicalChartDriftMass_scaledJetBounds hS p h hh B ℓ
    (by positivity : 0 ≤ C+1) hD hB hℓ hBJ hℓJ
  have hEll : UniformlyEllipticOn S (fun x i j => transposeTestCoefficient A i j x)
      (1/2) (3/2) := by
    simp only [A, transposeTestCoefficient_physicalChart]
    apply physicalChart_elliptic_of_close
    intro x hx i j
    have he := (hErr i j 0 (by decide) x hx).trans hsmall
    change |B x i j - (1 : Mat₂) i j| ≤ 1 / 8
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using he
  apply LocalRescaledDriftBounds.of_semiclassical_coefficients hS hR q h hh hImage
    hA.1 hb.1 hd.2.1 hEll
  · intro x hx
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hA.2 0 (by decide) x hx
  · intro x hx
    simpa only [pow_one, norm_iteratedFDeriv_one] using hA.2 1 (by decide) x hx
  · intro i j n hn x hx
    rw [show transposeTestCoefficient A i j = (fun x => B x i j) from
      transposeTestCoefficient_physicalChart B i j]
    exact (hBJ i j n hn x hx).trans (by dsimp [M]; exact le_add_of_nonneg_right (by positivity))
  · intro i n hn x hx
    exact (hb.2 i n hn x hx).trans (by
      dsimp [M]
      nlinarith [mul_nonneg (abs_nonneg (p-1)) (by linarith : 0 ≤ C+1)])
  · intro n hn x hx
    exact (hd.2.2.2 n hn x hx).trans (by dsimp [M]; linarith)

end PLaplaceGenus.Wolff

#print axioms PLaplaceGenus.Wolff.norm_iteratedFDeriv_physicalChartPartial_le

#print axioms PLaplaceGenus.Wolff.exists_inverseChart_scaledLogDifferential_threeJetBound
#print axioms PLaplaceGenus.Wolff.physicalChartDriftMass_scaledJetBounds

#print axioms PLaplaceGenus.Wolff.physicalChart_localRescaledDriftBounds
