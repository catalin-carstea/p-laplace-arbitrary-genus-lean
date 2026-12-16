import GNComplexAtlasOpens
import SurfaceOrientedPuncturedDouble
import SurfaceDoublePositiveRotation

/-!
# Gunning–Narasimhan E1 on the actual punctured double

Instantiation of the E1 atlas results (`GNComplexAtlas*`, built on the A.1 isothermal
chart closure) on the punctured double `Punctured d b` of `SurfaceDoublePuncture`, with the
smooth positive rotation `J` of `exists_metric_positiveRotation_double`.

* `exists_isothermalCharts_puncturedDouble`: for any smooth `J` with `J² = -1` that is
  positive for an area form `G` of the double (`0 < G z v (J z v)` for `v ≠ 0`), every point
  of `Punctured d b` has a smooth injective plane chart with open image, injective derivative,
  the Cauchy–Riemann equations for `J`, positive coordinate determinant on `(v, J v)`, and
  `G` a positive multiple of the chart area `dx ∧ dy` (the charts are `G`-oriented).
* `exists_isothermalChart_punctured`: the same with `g, G, J` the metric, area form and
  rotation produced by `exists_metric_positiveRotation_double` (their properties restated).
* `puncturedCR`: `Punctured d b` as an open subset of `CRSurface ⟨J, hJ⟩`; it is a complex
  manifold (`IsManifold 𝓘(ℂ) ω`), and `puncturedDiffeo` identifies it smoothly with
  `Punctured d b`. `exists_crSurface_punctured` packages this for the double's `J`.
-/

open Set Function Topology Bundle TopologicalSpace
open scoped Manifold ContDiff Bundle Topology

noncomputable section

namespace PLaplaceGenus.ComplexAtlas.GNDouble

open PLaplaceGenus.SurfaceDouble SurfaceExtension

local notation "HS" => (𝓡∂ 2)
local notation "H" => EuclideanHalfSpace 2
local notation "EM" => EuclideanSpace ℝ (Fin 2)
local notation "I₂" => (𝓡 2)

/-! ### Plane linear algebra: orientation of a Cauchy–Riemann frame -/

/-- The coordinate area `dx ∧ dy` of the plane. -/
def det2 (v w : EM) : ℝ := v 0 * w 1 - v 1 * w 0

theorem eq_single_add (v : EM) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp

theorem det2_map (D : EM →L[ℝ] EM) (v w : EM) :
    det2 (D v) (D w) =
      det2 v w * det2 (D (EuclideanSpace.single 0 1)) (D (EuclideanSpace.single 1 1)) := by
  conv_lhs => rw [eq_single_add v, eq_single_add w]
  simp only [det2, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem skew_eq_det2 (G : EM →L[ℝ] EM →L[ℝ] ℝ) (hG : ∀ v w, G v w = -G w v) (v w : EM) :
    G v w = det2 v w * G (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) := by
  have hdiag : ∀ z, G z z = 0 := fun z => by linarith [hG z z]
  have h10 := hG (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)
  conv_lhs => rw [eq_single_add v, eq_single_add w]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, hdiag, h10, det2]
  ring

/-- If `J` is positive for the skew form `G` and `D` is an injective Cauchy–Riemann map for
`J`, then `G` is a positive multiple of the pulled-back coordinate area `det2 (D ·) (D ·)`. -/
theorem exists_pos_smul_det2 {G : EM →L[ℝ] EM →L[ℝ] ℝ} (hG : ∀ v w, G v w = -G w v)
    {D Jz : EM →L[ℝ] EM} (hD : Injective D)
    (hcr : ∀ v, D (Jz v) 0 = -(D v 1) ∧ D (Jz v) 1 = D v 0)
    (hpos : ∀ v, v ≠ 0 → 0 < G v (Jz v)) :
    ∃ a : ℝ, 0 < a ∧ ∀ v w, G v w = a * det2 (D v) (D w) := by
  set e0 : EM := EuclideanSpace.single 0 1
  set e1 : EM := EuclideanSpace.single 1 1
  have he0 : e0 ≠ 0 := by simp [e0]
  have h1 := hpos e0 he0
  have h2 : 0 < det2 (D e0) (D (Jz e0)) :=
    det_pos_of_cr hD (hcr e0).1 (hcr e0).2 he0
  rw [skew_eq_det2 G hG] at h1
  rw [det2_map] at h2
  set t := det2 e0 (Jz e0)
  set g01 := G e0 e1
  set d01 := det2 (D e0) (D e1)
  have hprod : 0 < g01 * d01 := by nlinarith [mul_pos h1 h2, sq_nonneg t]
  have hd : d01 ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hprod
    exact lt_irrefl _ hprod
  refine ⟨g01 / d01, ?_, fun v w => ?_⟩
  · have : g01 / d01 = (g01 * d01) / d01 ^ 2 := by field_simp
    rw [this]
    exact div_pos hprod (by positivity)
  · rw [skew_eq_det2 G hG, det2_map]
    field_simp
    rfl

/-! ### E1 on the punctured double -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold HS ∞ M] [T2Space M]

/-- **E1 on the punctured double.** For a smooth `J` with `J² = -1` that is positive for an
area form `G` of the double, every point of `Punctured d b` lies in a smooth positive
isothermal chart: injective with open image and injective derivative, Cauchy–Riemann for
`J`, positive on the frames `(v, J v)`, and oriented by `G` (`G = a · dφ^*(dx ∧ dy)`,
`a > 0`). -/
theorem exists_isothermalCharts_puncturedDouble (d : Data M) (b : Boundary M)
    (G : AreaFormOn I₂ (Space d) univ)
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) (hJG : ∀ z v, v ≠ 0 → 0 < G.form z v (J z v))
    (q₀ : Punctured d b) :
    ∃ (V : Set (Punctured d b)) (φ : Punctured d b → EM), IsOpen V ∧ q₀ ∈ V ∧ InjOn φ V ∧
      IsOpen (φ '' V) ∧ ContMDiffOn I₂ I₂ ∞ φ V ∧
      (∀ q ∈ V, Injective (mfderiv I₂ I₂ φ q)) ∧
      (∀ q ∈ V, ∀ v : EM,
        planeDeriv φ q (J q.val v) 0 = -(planeDeriv φ q v 1) ∧
          planeDeriv φ q (J q.val v) 1 = planeDeriv φ q v 0) ∧
      (∀ q ∈ V, ∀ v : EM, v ≠ 0 →
        0 < det2 (planeDeriv φ q v) (planeDeriv φ q (J q.val v))) ∧
      ∀ q ∈ V, ∃ a : ℝ, 0 < a ∧
        ∀ v w : EM, G.form q.val v w = a * det2 (planeDeriv φ q v) (planeDeriv φ q w) := by
  obtain ⟨V, φ, hV, hq₀, hinj, himg, hsmooth, hder, hcr, hdet⟩ :=
    exists_isothermalChart_opens (X := Space d) (J := J) hJ (Punctured d b) q₀
  refine ⟨V, φ, hV, hq₀, hinj, himg, hsmooth, hder, hcr, hdet, fun q hq => ?_⟩
  exact exists_pos_smul_det2 (G := G.form q.val) (fun v w => G.skew q.val (mem_univ _) v w)
    (hder q hq) (hcr q hq) (hJG q.val)

/-! ### The complex structure on the punctured double -/

/-- The almost complex structure of a smooth `J` with `J² = -1` on the double. -/
def doubleACS {d : Data M}
    (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
      (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x))
    (hJ : ∀ z v, J z (J z v) = -v) : AlmostComplexStructure (Space d) :=
  ⟨J, hJ⟩

/-- `Punctured d b` as an open subset of the Riemann surface `CRSurface S` of the double
(maximal atlas of Cauchy–Riemann charts of `S`), with Mathlib's open-subset charts. -/
def puncturedCR {d : Data M} (S : AlmostComplexStructure (Space d)) (b : Boundary M) :
    Opens (CRSurface S) :=
  ⟨(toCRSurface S).symm ⁻¹' (Punctured d b : Set (Space d)),
    (Punctured d b).isOpen.preimage (toCRSurface S).symm.continuous⟩

/-- The punctured double is a complex manifold (holomorphic transition maps). -/
theorem isManifold_puncturedCR {d : Data M} (S : AlmostComplexStructure (Space d))
    (b : Boundary M) : IsManifold 𝓘(ℂ) ω (puncturedCR S b) :=
  inferInstance

/-- The identity of the punctured double, from the real smooth structure to the complex
structure of the Cauchy–Riemann charts, is a smooth diffeomorphism. -/
def puncturedDiffeo {d : Data M} (S : AlmostComplexStructure (Space d)) (b : Boundary M) :
    Punctured d b ≃ₘ⟮I₂, 𝓘(ℝ, ℂ)⟯ puncturedCR S b where
  toFun q := ⟨toCRSurface S q.val, q.2⟩
  invFun p := ⟨(toCRSurface S).symm p.val, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff (puncturedCR S b) _).mp
    ((contMDiff_toCRSurface S).comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (Punctured d b) _).mp
    ((contMDiff_toCRSurface_symm S).comp contMDiff_subtype_val)

theorem puncturedDiffeo_apply {d : Data M} (S : AlmostComplexStructure (Space d))
    (b : Boundary M) (q : Punctured d b) :
    ((puncturedDiffeo S b q : puncturedCR S b) : CRSurface S) = toCRSurface S q.val :=
  rfl

variable [CompactSpace M] [Nonempty (Boundary M)]
  [RiemannianBundle (TangentSpace HS : M → Type _)]
  [IsContMDiffRiemannianBundle HS ∞ EM (TangentSpace HS : M → Type _)]

/-- **E1 on the punctured double, instantiated.** With the extended metric `g`, the area
form `G` and the positive rotation `J` of `exists_metric_positiveRotation_double`, positive
`G`-oriented isothermal charts for `J` cover `Punctured d b`. -/
theorem exists_isothermalChart_punctured (d : Data M) (A : AreaFormOn HS M univ)
    (b : Boundary M) :
    ∃ (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : Space d → Type _))
      (G : AreaFormOn I₂ (Space d) univ)
      (J : ContMDiffSection I₂ (EM →L[ℝ] EM) ∞
        (fun x : Space d ↦ TangentSpace I₂ x →L[ℝ] TangentSpace I₂ x)),
      (∀ x v w, g.inner (front d x) (mfderiv HS I₂ (front d) x v)
          (mfderiv HS I₂ (front d) x w) = inner ℝ v w) ∧
      (∀ i z, z ∈ orientationRegion d i →
        SameOrientation (G.form z) ((orientationRegionArea d A i).form z)) ∧
      (∀ z v, J z (J z v) = -v) ∧
      (∀ z v w, g.inner z (J z v) (J z w) = g.inner z v w) ∧
      (∀ z v w, G.form z (J z v) (J z w) = G.form z v w) ∧
      (∀ z v, v ≠ 0 → 0 < G.form z v (J z v)) ∧
      ∀ q₀ : Punctured d b,
        ∃ (V : Set (Punctured d b)) (φ : Punctured d b → EM), IsOpen V ∧ q₀ ∈ V ∧ InjOn φ V ∧
          IsOpen (φ '' V) ∧ ContMDiffOn I₂ I₂ ∞ φ V ∧
          (∀ q ∈ V, Injective (mfderiv I₂ I₂ φ q)) ∧
          (∀ q ∈ V, ∀ v : EM,
            planeDeriv φ q (J q.val v) 0 = -(planeDeriv φ q v 1) ∧
              planeDeriv φ q (J q.val v) 1 = planeDeriv φ q v 0) ∧
          (∀ q ∈ V, ∀ v : EM, v ≠ 0 →
            0 < det2 (planeDeriv φ q v) (planeDeriv φ q (J q.val v))) ∧
          ∀ q ∈ V, ∃ a : ℝ, 0 < a ∧
            ∀ v w : EM, G.form q.val v w = a * det2 (planeDeriv φ q v) (planeDeriv φ q w) := by
  obtain ⟨g, G, J, hg, hG, hsq, hmetric, hpres, hpos⟩ := exists_metric_positiveRotation_double d A
  exact ⟨g, G, J, hg, hG, hsq, hmetric, hpres, hpos,
    exists_isothermalCharts_puncturedDouble d b G J hsq hpos⟩

/-- **The complex structure of the punctured double.** For the double's metric, area form
and positive rotation `J`, `Punctured d b` carries the Riemann-surface structure of the
Cauchy–Riemann charts of `J` (`puncturedCR`, a complex manifold), smoothly identified with
`Punctured d b` by `puncturedDiffeo`, whose inverse intertwines multiplication by `i` with
`J`; positive `G`-oriented isothermal charts for `J` cover `Punctured d b`. -/
theorem exists_crSurface_punctured (d : Data M) (A : AreaFormOn HS M univ) (b : Boundary M) :
    ∃ (g : ContMDiffRiemannianMetric I₂ ∞ EM (TangentSpace I₂ : Space d → Type _))
      (G : AreaFormOn I₂ (Space d) univ) (S : AlmostComplexStructure (Space d)),
      (∀ x v w, g.inner (front d x) (mfderiv HS I₂ (front d) x v)
          (mfderiv HS I₂ (front d) x w) = inner ℝ v w) ∧
      (∀ i z, z ∈ orientationRegion d i →
        SameOrientation (G.form z) ((orientationRegionArea d A i).form z)) ∧
      (∀ z v w, g.inner z (S.toSection z v) (S.toSection z w) = g.inner z v w) ∧
      (∀ z v, v ≠ 0 → 0 < G.form z v (S.toSection z v)) ∧
      IsManifold 𝓘(ℂ) ω (puncturedCR S b) ∧
      (∀ (p : CRSurface S) (w : ℂ),
        (mfderiv 𝓘(ℝ, ℂ) I₂ (toCRSurface S).symm p : ℂ →L[ℝ] EM) (Complex.I * w) =
          S.toSection p ((mfderiv 𝓘(ℝ, ℂ) I₂ (toCRSurface S).symm p : ℂ →L[ℝ] EM) w)) ∧
      ∀ q₀ : Punctured d b,
        ∃ (V : Set (Punctured d b)) (φ : Punctured d b → EM), IsOpen V ∧ q₀ ∈ V ∧ InjOn φ V ∧
          IsOpen (φ '' V) ∧ ContMDiffOn I₂ I₂ ∞ φ V ∧
          (∀ q ∈ V, Injective (mfderiv I₂ I₂ φ q)) ∧
          (∀ q ∈ V, ∀ v : EM,
            planeDeriv φ q (S.toSection q.val v) 0 = -(planeDeriv φ q v 1) ∧
              planeDeriv φ q (S.toSection q.val v) 1 = planeDeriv φ q v 0) ∧
          ∀ q ∈ V, ∃ a : ℝ, 0 < a ∧
            ∀ v w : EM, G.form q.val v w = a * det2 (planeDeriv φ q v) (planeDeriv φ q w) := by
  obtain ⟨g, G, J, hg, hG, hsq, hmetric, -, hpos⟩ := exists_metric_positiveRotation_double d A
  refine ⟨g, G, doubleACS J hsq, hg, hG, hmetric, hpos, isManifold_puncturedCR _ b,
    mfderiv_toCRSurface_symm_I_mul _, fun q₀ => ?_⟩
  obtain ⟨V, φ, hV, hq₀, hinj, himg, hsmooth, hder, hcr, -, hor⟩ :=
    exists_isothermalCharts_puncturedDouble d b G J hsq hpos q₀
  exact ⟨V, φ, hV, hq₀, hinj, himg, hsmooth, hder, hcr, hor⟩

end PLaplaceGenus.ComplexAtlas.GNDouble
