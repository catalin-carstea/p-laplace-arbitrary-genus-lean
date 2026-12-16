import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section

open Filter Set Function
open scoped ContDiff Topology

namespace PLaplaceGenus.SurfaceExtension

open TauCeti.HalfSpaceExtension

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private abbrev Upper := upperHalfSpace E

private def halfDirection (v : ℝ × E) (f : ℝ × E → G) (z : ℝ × E) : G :=
  fderivWithin ℝ f (Upper (E := E)) z v

/-- Repeated normal partial derivatives of a smooth half-space function. -/
def normalTower (m : ℕ) (f : ℝ × E → G) : ℝ × E → G :=
  (halfDirection (1, 0))^[m] f

private theorem smooth_halfDirection {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E))) (v : ℝ × E) :
    ContDiffOn ℝ ∞ (halfDirection v f) (Upper (E := E)) := by
  exact (hf.fderivWithin uniqueDiffOn_upperHalfSpace (by simp)).clm_apply contDiffOn_const

theorem normalTower_smooth {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E))) (m : ℕ) :
    ContDiffOn ℝ ∞ (normalTower m f) (Upper (E := E)) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [normalTower, Function.iterate_succ_apply']
    exact smooth_halfDirection ih _

private theorem halfDirection_congr {f g : ℝ × E → G}
    (h : EqOn f g (Upper (E := E))) (v : ℝ × E) :
    EqOn (halfDirection v f) (halfDirection v g) (Upper (E := E)) := by
  intro z hz
  exact DFunLike.congr_fun (fderivWithin_congr' h hz) v

private theorem halfDirection_evalDerivative {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E))) (v w : ℝ × E)
    {z : ℝ × E} (hz : z ∈ Upper (E := E)) :
    halfDirection w (halfDirection v f) z =
      fderivWithin ℝ (fderivWithin ℝ f (Upper (E := E))) (Upper (E := E)) z w v := by
  let L := ContinuousLinearMap.apply ℝ G v
  have h := ((hf.fderivWithin uniqueDiffOn_upperHalfSpace (by simp)).differentiableOn
    (by simp : (∞ : ℕ∞ω) ≠ 0) z hz).hasFDerivWithinAt
  have hc := L.hasFDerivAt.hasFDerivWithinAt.comp z h (mapsTo_univ _ _)
  exact DFunLike.congr_fun (hc.fderivWithin (uniqueDiffOn_upperHalfSpace z hz)) w

private theorem halfDirection_commute {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E))) (v w : ℝ × E) :
    EqOn (halfDirection w (halfDirection v f)) (halfDirection v (halfDirection w f))
      (Upper (E := E)) := by
  intro z hz
  have hclosure : z ∈ closure (interior (Upper (E := E))) := by
    change z ∈ closure (interior (Ici (0 : ℝ) ×ˢ (univ : Set E)))
    rw [interior_prod_eq, interior_Ici, interior_univ, closure_prod_eq, closure_Ioi, closure_univ]
    exact hz
  have hsym := (hf z hz).isSymmSndFDerivWithinAt (by simp)
    uniqueDiffOn_upperHalfSpace hclosure hz
  rw [halfDirection_evalDerivative hf v w hz, halfDirection_evalDerivative hf w v hz]
  exact hsym w v

private theorem normalTower_halfDirection_commute {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E))) (v : ℝ × E) (m : ℕ) :
    EqOn (normalTower m (halfDirection v f)) (halfDirection v (normalTower m f))
      (Upper (E := E)) := by
  induction m with
  | zero => exact fun _ _ ↦ rfl
  | succ m ih =>
    simp only [normalTower, Function.iterate_succ_apply']
    exact (halfDirection_congr ih (1, 0)).trans
      (halfDirection_commute (normalTower_smooth hf m) v (1, 0))

private theorem halfDirection_tangent_zero {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E))) (hzero : ∀ x, f (0, x) = 0)
    (x u : E) : halfDirection (0, u) f (0, x) = 0 := by
  let L := ContinuousLinearMap.inr ℝ ℝ E
  have hL : MapsTo L univ (Upper (E := E)) := fun _ _ ↦ mem_upperHalfSpace.mpr le_rfl
  have h0 : L x ∈ Upper (E := E) := hL (mem_univ x)
  have hf' := (hf.differentiableOn (by simp) _ h0).hasFDerivWithinAt
  have hc := hf'.comp x L.hasFDerivAt.hasFDerivWithinAt hL
  have hcomp : f ∘ L = Function.const E 0 := funext hzero
  rw [hcomp] at hc
  have hD := hc.fderivWithin (uniqueDiffOn_univ x (mem_univ x))
  rw [fderivWithin_univ, fderiv_const] at hD
  exact DFunLike.congr_fun hD.symm u

private theorem normalFlat_halfDirection {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E)))
    (hflat : ∀ m x, normalTower m f (0, x) = 0) (v : ℝ × E) :
    ∀ m x, normalTower m (halfDirection v f) (0, x) = 0 := by
  intro m x
  have hx : ((0 : ℝ), x) ∈ Upper (E := E) := mem_upperHalfSpace.mpr le_rfl
  rw [normalTower_halfDirection_commute hf v m hx]
  have ht := halfDirection_tangent_zero (normalTower_smooth hf m) (hflat m) x v.2
  have hn : halfDirection (1, 0) (normalTower m f) (0, x) = 0 := by
    simpa only [normalTower, Function.iterate_succ_apply'] using hflat (m + 1) x
  change fderivWithin ℝ (normalTower m f) (Upper (E := E)) (0, x) v = 0
  conv_lhs => rw [show v = v.1 • ((1 : ℝ), (0 : E)) + (0, v.2) by
    apply Prod.ext <;> simp]
  rw [map_add, map_smul]
  change v.1 • halfDirection (1, 0) (normalTower m f) (0, x) +
    halfDirection (0, v.2) (normalTower m f) (0, x) = 0
  simp [hn, ht]

/-- If every normal derivative vanishes along the flat boundary, all mixed
within-half-space derivatives vanish there as well. -/
theorem iteratedFDerivWithin_eq_zero_of_normalFlat (m : ℕ)
    {f : ℝ × E → G} (hf : ContDiffOn ℝ ∞ f (Upper (E := E)))
    (hflat : ∀ m x, normalTower m f (0, x) = 0) (x : E) :
    iteratedFDerivWithin ℝ m f (Upper (E := E)) (0, x) = 0 := by
  induction m generalizing f x with
  | zero =>
    ext v
    simpa only [iteratedFDerivWithin_zero_apply, zero_apply,
      normalTower, Function.iterate_zero_apply] using hflat 0 x
  | succ m ih =>
    ext v
    have hx : ((0 : ℝ), x) ∈ Upper (E := E) := mem_upperHalfSpace.mpr le_rfl
    have hder := hf.fderivWithin uniqueDiffOn_upperHalfSpace (by simp :
      (∞ : ℕ∞ω) + 1 ≤ ∞)
    rw [iteratedFDerivWithin_succ_apply_right uniqueDiffOn_upperHalfSpace hx,
      ← iteratedFDerivWithin_clm_apply_const_apply uniqueDiffOn_upperHalfSpace
        hder (by simp : (m : ℕ∞ω) ≤ ∞) hx]
    change iteratedFDerivWithin ℝ m (halfDirection (v (Fin.last m)) f)
      (Upper (E := E)) (0, x) (Fin.init v) = 0
    rw [ih (smooth_halfDirection hf _) (normalFlat_halfDirection hf hflat _) x]
    rfl

theorem normalTower_eq_iteratedDerivWithin {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E))) (m : ℕ) (x : E) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    normalTower m f (t, x) = iteratedDerivWithin m (fun u ↦ f (u, x)) (Ici 0) t := by
  induction m generalizing t with
  | zero => simp [normalTower]
  | succ m ih =>
    rw [normalTower, Function.iterate_succ_apply', iteratedDerivWithin_succ]
    let g := normalTower m f
    let e : ℝ → ℝ × E := fun u ↦ (u, x)
    have hs : MapsTo e (Ici 0) (Upper (E := E)) :=
      fun y hy ↦ mem_upperHalfSpace.mpr hy
    have he : HasFDerivAt e ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) t :=
      (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
    have hd := ((normalTower_smooth hf m).differentiableOn (by simp) _
      (hs ht)).hasFDerivWithinAt.comp t he.hasFDerivWithinAt hs
    have hd' := congrArg (fun L : ℝ →L[ℝ] G ↦ L 1)
      (hd.fderivWithin (uniqueDiffOn_Ici 0 t ht))
    have hdir : derivWithin (g ∘ e) (Ici 0) t = halfDirection (1, 0) g (t, x) := hd'
    calc
      _ = derivWithin (g ∘ e) (Ici 0) t := hdir.symm
      _ = _ := derivWithin_congr (fun u hu ↦ ih hu) (ih ht)

theorem normalTower_boundary_smooth {f : ℝ × E → G}
    (hf : ContDiffOn ℝ ∞ f (Upper (E := E))) (m : ℕ) :
    ContDiff ℝ ∞ (fun x ↦ normalTower m f (0, x)) := by
  rw [← contDiffOn_univ]
  exact (normalTower_smooth hf m).comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun _ _ ↦ mem_upperHalfSpace.mpr le_rfl)

end PLaplaceGenus.SurfaceExtension

#print axioms PLaplaceGenus.SurfaceExtension.iteratedFDerivWithin_eq_zero_of_normalFlat
