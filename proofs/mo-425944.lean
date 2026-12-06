import OMAStatements.S_mo_425944
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Euclidean.Triangle

namespace OMA.P_mo_425944

open OMA.S_mo_425944 MeasureTheory

noncomputable def mkP (x y : ℝ) : Plane := WithLp.toLp 2 ![x, y]

noncomputable def e0 : Plane := mkP 1 0

noncomputable def e1 : Plane := mkP 0 1

noncomputable def p0 : Plane := mkP 1 0

noncomputable def p1 : Plane := mkP (-(1 / 2)) (Real.sqrt 3 / 2)

noncomputable def p2 : Plane := mkP (-(1 / 2)) (-(Real.sqrt 3 / 2))

noncomputable def det2 (L : Plane →ₗ[ℝ] Plane) : ℝ :=
  L e0 0 * L e1 1 - L e0 1 * L e1 0

noncomputable def frobSq (L : Plane →ₗ[ℝ] Plane) : ℝ :=
  ‖L e0‖ ^ 2 + ‖L e1‖ ^ 2

noncomputable def triArea (a b c : Plane) : ℝ :=
  |(b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)| / 2

private noncomputable def perpVec (u : Plane) : Plane := mkP (-u 1) (u 0)

noncomputable def bary (u : Plane) : Fin 3 → ℝ
  | 0 => (1 + 2 * u 0) / 3
  | 1 => (1 - u 0 + Real.sqrt 3 * u 1) / 3
  | 2 => (1 - u 0 - Real.sqrt 3 * u 1) / 3

structure SInterval where
  a : ℝ
  b : ℝ
  side : Bool
  hab : a < b

def sOverlap (I J : SInterval) : Prop :=
  I.side ≠ J.side ∧ max I.a J.a < min I.b J.b

def isTight3 {ι : Type*} [DecidableEq ι] (I : ι → SInterval) (K : Finset ι) : Prop :=
  ∃ l s₁ s₂ : ι, K = {l, s₁, s₂} ∧ l ≠ s₁ ∧ l ≠ s₂ ∧ s₁ ≠ s₂ ∧
    (I s₁).side = (I s₂).side ∧ (I l).side ≠ (I s₁).side ∧
    (I l).a = (I s₁).a ∧ (I s₁).b = (I s₂).a ∧ (I s₂).b = (I l).b

noncomputable def vert (A : Placement) (k : Fin 3) : Plane :=
  match k with
  | 0 => A p0
  | 1 => A p1
  | 2 => A p2

def relIntSide (A : Placement) (i : Fin 3) : Set Plane :=
  {x : Plane | bary (A.symm x) i = 0 ∧ 0 < bary (A.symm x) (i + 1) ∧ 0 < bary (A.symm x) (i + 2)}

noncomputable def sideEnd1 (A : Placement) (i : Fin 3) : Plane := vert A (i + 1)

noncomputable def sideEnd2 (A : Placement) (i : Fin 3) : Plane := vert A (i + 2)

noncomputable def sideDir (A : Placement) (i : Fin 3) : Plane :=
  (dist (sideEnd1 A i) (sideEnd2 A i))⁻¹ • (sideEnd2 A i - sideEnd1 A i)

noncomputable def sideNormal (A : Placement) (i : Fin 3) : Plane :=
  if 0 < inner ℝ (vert A i - sideEnd1 A i) (perpVec (sideDir A i))
  then perpVec (sideDir A i) else -perpVec (sideDir A i)

noncomputable def vertAngle (A : Placement) (k : Fin 3) : ℝ :=
  EuclideanGeometry.angle (vert A (k + 1)) (vert A k) (vert A (k + 2))

noncomputable def hemiRay (u n : Plane) (θ : ℝ) : Plane :=
  Real.cos θ • u - Real.sin θ • n

noncomputable def canonDir (w : Plane) : Plane :=
  open scoped Classical in
  if 0 < w 0 ∨ (w 0 = 0 ∧ 0 < w 1) then w else -w

noncomputable def sideU (A : Placement) (i : Fin 3) : Plane := canonDir (sideDir A i)

noncomputable def sideC (A : Placement) (i : Fin 3) : ℝ :=
  inner ℝ (sideEnd1 A i) (perpVec (sideU A i))

noncomputable def sideLine (A : Placement) (i : Fin 3) : Plane × ℝ :=
  (sideU A i, sideC A i)

lemma mkP_apply_zero (x y : ℝ) : mkP x y 0 = x := rfl

lemma mkP_apply_one (x y : ℝ) : mkP x y 1 = y := rfl

lemma plane_ext {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma norm_sq_eq (u : Plane) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma inner_eq (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

lemma dist_sq_eq (u v : Plane) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

lemma placement_apply (A : Placement) (u : Plane) : A u = A 0 + A.linear u := by
  have h := A.map_vadd (0 : Plane) u
  simp only [vadd_eq_add, add_zero] at h
  rw [h, add_comm]

lemma vert_inj (A : Placement) {i j : Fin 3} (h : vert A i = vert A j) : i = j := by
  have hp01 : p0 ≠ p1 := fun h => by
    have := congrArg (fun u : Plane => u 0) h; norm_num [p0, p1, mkP] at this
  have hp12 : p1 ≠ p2 := fun h => by
    have := congrArg (fun u : Plane => u 1) h; simp only [p1, p2, mkP_apply_one] at this
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  have hp20 : p2 ≠ p0 := fun h => by
    have := congrArg (fun u : Plane => u 0) h; norm_num [p0, p2, mkP] at this
  fin_cases i <;> fin_cases j <;> simp only [vert] at h
  · rfl
  · exact absurd (A.injective h) hp01
  · exact absurd (A.injective h) hp20.symm
  · exact absurd (A.injective h) hp01.symm
  · rfl
  · exact absurd (A.injective h) hp12
  · exact absurd (A.injective h) hp20
  · exact absurd (A.injective h) hp12.symm
  · rfl

lemma sideEnd_ne (A : Placement) (i : Fin 3) : sideEnd1 A i ≠ sideEnd2 A i := by
  intro h
  have := vert_inj A h
  fin_cases i <;> simp at this

lemma norm_sideDir (A : Placement) (i : Fin 3) : ‖sideDir A i‖ = 1 := by
  have hd : 0 < dist (sideEnd1 A i) (sideEnd2 A i) := dist_pos.mpr (sideEnd_ne A i)
  rw [sideDir, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm,
    dist_comm (sideEnd2 A i) (sideEnd1 A i), inv_mul_cancel₀ hd.ne']

lemma canonDir_eq_self_or_neg (w : Plane) : canonDir w = w ∨ canonDir w = -w := by
  unfold canonDir
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma norm_canonDir {w : Plane} (hw : ‖w‖ = 1) : ‖canonDir w‖ = 1 := by
  rcases canonDir_eq_self_or_neg w with h | h <;> rw [h]
  · exact hw
  · rw [norm_neg]; exact hw

lemma norm_sideU (A : Placement) (i : Fin 3) : ‖sideU A i‖ = 1 :=
  norm_canonDir (norm_sideDir A i)

lemma sideDir_eq_pm_sideU (A : Placement) (i : Fin 3) :
    sideDir A i = sideU A i ∨ sideDir A i = -sideU A i := by
  rcases canonDir_eq_self_or_neg (sideDir A i) with h | h
  · left; exact h.symm
  · right; rw [sideU, h, neg_neg]

lemma sideEnd_diff_eq (A : Placement) (i : Fin 3) :
    sideEnd2 A i - sideEnd1 A i = dist (sideEnd1 A i) (sideEnd2 A i) • sideDir A i := by
  have hd : 0 < dist (sideEnd1 A i) (sideEnd2 A i) := dist_pos.mpr (sideEnd_ne A i)
  simp only [sideDir, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]

lemma sideEnd_coord_diff (A : Placement) (i : Fin 3) :
    |inner ℝ (sideEnd2 A i) (sideU A i) - inner ℝ (sideEnd1 A i) (sideU A i)| =
      dist (sideEnd1 A i) (sideEnd2 A i) := by
  rw [← inner_sub_left, sideEnd_diff_eq, inner_smul_left]
  simp only [RCLike.conj_to_real]
  have hd : 0 ≤ dist (sideEnd1 A i) (sideEnd2 A i) := dist_nonneg
  rcases sideDir_eq_pm_sideU A i with h | h
  · rw [h, real_inner_self_eq_norm_sq, norm_sideU, one_pow, mul_one, abs_of_nonneg hd]
  · rw [h, inner_neg_left, real_inner_self_eq_norm_sq, norm_sideU, one_pow, mul_neg_one, abs_neg,
      abs_of_nonneg hd]

noncomputable def rotLin (θ : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun u := mkP (Real.cos θ * u 0 - Real.sin θ * u 1) (Real.sin θ * u 0 + Real.cos θ * u 1)
  map_add' u v := by apply plane_ext <;> simp [mkP] <;> ring
  map_smul' r u := by apply plane_ext <;> simp [mkP] <;> ring

noncomputable def rot (θ : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  { toLinearEquiv := LinearEquiv.ofLinearMap (rotLin θ) (rotLin (-θ))
      (by
        ext u i
        have hsc := Real.sin_sq_add_cos_sq θ
        fin_cases i
        · simp [rotLin, mkP, Real.cos_neg, Real.sin_neg]; linear_combination u 0 * hsc
        · simp [rotLin, mkP, Real.cos_neg, Real.sin_neg]; linear_combination u 1 * hsc)
      (by
        ext u i
        have hsc := Real.sin_sq_add_cos_sq θ
        fin_cases i
        · simp [rotLin, mkP, Real.cos_neg, Real.sin_neg]; linear_combination u 0 * hsc
        · simp [rotLin, mkP, Real.cos_neg, Real.sin_neg]; linear_combination u 1 * hsc)
    norm_map' := fun u => by
      change ‖rotLin θ u‖ = ‖u‖
      have hsq : ‖rotLin θ u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [norm_sq_eq, norm_sq_eq]
        simp only [rotLin, LinearMap.coe_mk, AddHom.coe_mk, mkP_apply_zero, mkP_apply_one]
        have hsc := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
      nlinarith [norm_nonneg (rotLin θ u), norm_nonneg u] }

noncomputable def placement_isHomeomorph (A : Placement) : Homeomorph Plane Plane :=
  { toEquiv := A.toEquiv
    continuous_toFun := by
      change Continuous (fun u => A u)
      have : (fun u => A u) = fun u => A 0 + A.linear u := funext (placement_apply A)
      rw [this]
      exact continuous_const.add A.linear.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := by
      change Continuous (fun u => A.symm u)
      have : (fun u => A.symm u) = fun u => A.symm 0 + A.symm.linear u :=
        funext (placement_apply A.symm)
      rw [this]
      exact continuous_const.add A.symm.linear.toLinearMap.continuous_of_finiteDimensional }

noncomputable def sideInterval (A : Placement) (i : Fin 3) : SInterval :=
  open scoped Classical in
  let t1 := inner ℝ (sideEnd1 A i) (sideU A i)
  let t2 := inner ℝ (sideEnd2 A i) (sideU A i)
  { a := min t1 t2
    b := max t1 t2
    side := decide (sideNormal A i = perpVec (sideU A i))
    hab := by
      have hne : t1 ≠ t2 := by
        intro heq
        have h := sideEnd_coord_diff A i
        change |t2 - t1| = _ at h
        rw [heq, sub_self, abs_zero] at h
        linarith [dist_pos.mpr (sideEnd_ne A i)]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h }

def sideAdjIn (A : Region → Placement) (T_all : Finset Region)
    (s₁ s₂ : Region × Fin 3) : Prop :=
  s₁ ∈ T_all ×ˢ (Finset.univ : Finset (Fin 3)) ∧
  s₂ ∈ T_all ×ˢ (Finset.univ : Finset (Fin 3)) ∧
  sideLine (A s₁.1) s₁.2 = sideLine (A s₂.1) s₂.2 ∧
  sOverlap (sideInterval (A s₁.1) s₁.2) (sideInterval (A s₂.1) s₂.2)

noncomputable def sideComp (A : Region → Placement) (T_all : Finset Region)
    (s : Region × Fin 3) : Finset (Region × Fin 3) :=
  open scoped Classical in
  (T_all ×ˢ (Finset.univ : Finset (Fin 3))).filter (fun s' =>
    Relation.ReflTransGen (sideAdjIn A T_all) s s')

def isLongSide (A : Region → Placement) (T_all : Finset Region)
    (s : Region × Fin 3) : Prop :=
  open scoped Classical in
  isTight3 (fun x => sideInterval (A x.1) x.2) (sideComp A T_all s) ∧
  ∀ y ∈ sideComp A T_all s,
    (sideInterval (A y.1) y.2).side = (sideInterval (A s.1) s.2).side → y = s

noncomputable def sideWeight (A : Region → Placement) (T_all : Finset Region)
    (H : ℝ) (s : Region × Fin 3) : ℝ :=
  open scoped Classical in
  if isTight3 (fun x => sideInterval (A x.1) x.2) (sideComp A T_all s) then
    if isLongSide A T_all s then
      2 * H / 3 - ((sideInterval (A s.1) s.2).b - (sideInterval (A s.1) s.2).a)
    else
      ((sideInterval (A s.1) s.2).b - (sideInterval (A s.1) s.2).a) - H / 3
  else 0

noncomputable def bdryTiles (T_all : Finset Region) (R D : ℝ) : Finset Region :=
  open scoped Classical in
  T_all.filter (fun T => ¬ (T ⊆ Metric.closedBall (0 : Plane) (R - D)))

noncomputable def excTiles (A : Region → Placement) (T_all : Finset Region) : Finset Region :=
  open scoped Classical in
  T_all.filter (fun T => ∃ i : Fin 3,
    ¬ isTight3 (fun s : Region × Fin 3 => sideInterval (A s.1) s.2) (sideComp A T_all (T, i)))

noncomputable def sideComps (A : Region → Placement) (T_all : Finset Region) :
    Finset (Finset (Region × Fin 3)) :=
  open scoped Classical in
  (T_all ×ˢ (Finset.univ : Finset (Fin 3))).image (sideComp A T_all)

noncomputable def compSubPts (A : Region → Placement) (K : Finset (Region × Fin 3)) : Finset Plane :=
  open scoped Classical in
  let I : (Region × Fin 3) → SInterval := fun s => sideInterval (A s.1) s.2
  let subR := (K.image (fun i => (I i).a) ∪ K.image (fun i => (I i).b)).filter
    (fun x => ∃ j ∈ K, (I j).a < x ∧ x < (I j).b)
  if h : K.Nonempty then
    let s := h.choose
    subR.image (fun x => x • sideU (A s.1) s.2 + sideC (A s.1) s.2 • perpVec (sideU (A s.1) s.2))
  else ∅

lemma plane_eta (u : Plane) : u = mkP (u 0) (u 1) :=
  plane_ext rfl rfl

lemma refVertices_eq : referenceVertices = {p0, p1, p2} := rfl

lemma norm_p0 : ‖p0‖ = 1 := by
  have h : ‖p0‖ ^ 2 = 1 := by rw [norm_sq_eq]; norm_num [p0, mkP]
  nlinarith [norm_nonneg p0]

lemma norm_p1 : ‖p1‖ = 1 := by
  have h : ‖p1‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp only [p1, mkP_apply_zero, mkP_apply_one]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg p1]

lemma norm_p2 : ‖p2‖ = 1 := by
  have h : ‖p2‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp only [p2, mkP_apply_zero, mkP_apply_one]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  nlinarith [norm_nonneg p2]

lemma mem_convexHull_ref_iff (x : Plane) :
    x ∈ convexHull ℝ referenceVertices ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
        x = a • p0 + b • p1 + c • p2 := by
  rw [refVertices_eq]
  constructor
  · intro hx
    have hsub : convexHull ℝ ({p0, p1, p2} : Set Plane) ⊆
        {y : Plane | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧
          y = a • p0 + b • p1 + c • p2} := by
      apply convexHull_min
      · intro y hy
        rcases hy with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      · rintro y₁ ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hs₁, rfl⟩ y₂ ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hs₂, rfl⟩
          t₁ t₂ ht₁ ht₂ hts
        refine ⟨t₁ * a₁ + t₂ * a₂, t₁ * b₁ + t₂ * b₂, t₁ * c₁ + t₂ * c₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        ext i; simp [smul_add, add_smul, mul_assoc]; ring
    exact hsub hx
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    have h0 : p0 ∈ convexHull ℝ ({p0, p1, p2} : Set Plane) := subset_convexHull _ _ (by simp)
    have h1 : p1 ∈ convexHull ℝ ({p0, p1, p2} : Set Plane) := subset_convexHull _ _ (by simp)
    have h2 : p2 ∈ convexHull ℝ ({p0, p1, p2} : Set Plane) := subset_convexHull _ _ (by simp)
    have hconv := convex_convexHull ℝ ({p0, p1, p2} : Set Plane)
    by_cases hab : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      have hc1 : c = 1 := by linarith
      simp [ha0, hb0, hc1, h2]
    · have habpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
      have h01 : (a / (a + b)) • p0 + (b / (a + b)) • p1 ∈
          convexHull ℝ ({p0, p1, p2} : Set Plane) :=
        hconv h0 h1 (div_nonneg ha habpos.le) (div_nonneg hb habpos.le) (by field_simp)
      have h012 := hconv h01 h2 habpos.le hc hs
      convert h012 using 1
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hab]

lemma norm_eq_one_in_ref_iff (x : Plane) :
    (x ∈ convexHull ℝ referenceVertices ∧ ‖x‖ = 1) ↔ x ∈ referenceVertices := by
  constructor
  · rintro ⟨hx, hnorm⟩
    obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := (mem_convexHull_ref_iff x).mp hx
    have hsq : ‖a • p0 + b • p1 + c • p2‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    rw [norm_sq_eq] at hsq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p0, p1, p2,
      mkP_apply_zero, mkP_apply_one] at hsq
    have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hprod : a * b + b * c + c * a = 0 := by
      have h1 : (a * 1 + b * -(1 / 2) + c * -(1 / 2)) ^ 2 +
          (a * 0 + b * (Real.sqrt 3 / 2) + c * -(Real.sqrt 3 / 2)) ^ 2 =
          (a + b + c) ^ 2 - 3 * (a * b + b * c + c * a) := by
        linear_combination ((b - c) ^ 2 / 4) * hsqrt
      nlinarith only [h1, hsq, hs]
    have hab : a * b = 0 := by nlinarith only [hprod, ha, hb, hc]
    have hbc : b * c = 0 := by nlinarith only [hprod, ha, hb, hc]
    have hca : c * a = 0 := by nlinarith only [hprod, ha, hb, hc]
    rw [refVertices_eq]
    rcases mul_eq_zero.mp hab with rfl | rfl
    · rcases mul_eq_zero.mp hbc with rfl | rfl
      · have hc1 : c = 1 := by linarith
        simp [hc1]
      · have hb1 : b = 1 := by linarith
        simp [hb1]
    · rcases mul_eq_zero.mp hca with rfl | rfl
      · have ha1 : a = 1 := by linarith
        simp [ha1]
      · have hc1 : c = 1 := by linarith
        simp [hc1]
  · intro hx
    refine ⟨subset_convexHull ℝ referenceVertices hx, ?_⟩
    rw [refVertices_eq] at hx
    rcases hx with rfl | rfl | rfl
    · exact norm_p0
    · exact norm_p1
    · exact norm_p2

lemma rot_apply_zero (θ : ℝ) (u : Plane) :
    rot θ u 0 = Real.cos θ * u 0 - Real.sin θ * u 1 := rfl

lemma rot_apply_one (θ : ℝ) (u : Plane) :
    rot θ u 1 = Real.sin θ * u 0 + Real.cos θ * u 1 := rfl

lemma inner_eq_half_outer (A : Placement) :
    S_mo_425944.inner A = (fun x : Plane => A 0 + (1 / 2 : ℝ) • (x - A 0)) '' outer A := by
  ext y
  simp only [S_mo_425944.inner, outer, Set.mem_image, Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨A ((2 : ℝ) • u), ⟨(2 : ℝ) • u, ?_, rfl⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hu]; norm_num
    · rw [placement_apply A ((2 : ℝ) • u), placement_apply A u, add_sub_cancel_left, map_smul, smul_smul]
      norm_num
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hv]; norm_num
    · rw [placement_apply A ((1 / 2 : ℝ) • v), placement_apply A v, add_sub_cancel_left, map_smul]

lemma rot_region_inj {θ₁ θ₂ : ℝ} (h1 : 0 ≤ θ₁) (h1' : θ₁ < Real.pi / 2)
    (h2 : 0 ≤ θ₂) (h2' : θ₂ < Real.pi / 2)
    (heq : rot θ₁ '' convexHull ℝ referenceVertices = rot θ₂ '' convexHull ℝ referenceVertices) :
    θ₁ = θ₂ := by
  have hmem : rot θ₁ p0 ∈ rot θ₂ '' convexHull ℝ referenceVertices := by
    rw [← heq]
    exact ⟨p0, subset_convexHull _ _ (by simp [refVertices_eq]), rfl⟩
  obtain ⟨x, hx, hxeq⟩ := hmem
  have hnx : ‖x‖ = 1 := by
    have := congrArg norm hxeq
    simp only [LinearIsometryEquiv.norm_map, norm_p0] at this
    exact this
  have hxref : x ∈ referenceVertices := (norm_eq_one_in_ref_iff x).mp ⟨hx, hnx⟩
  have hcos1 : 0 < Real.cos θ₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1'⟩
  have hsin1 : 0 ≤ Real.sin θ₁ := Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith [Real.pi_pos])
  have hcos2 : 0 < Real.cos θ₂ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h2'⟩
  have hsin2 : 0 ≤ Real.sin θ₂ := Real.sin_nonneg_of_nonneg_of_le_pi h2 (by linarith [Real.pi_pos])
  have h0 : rot θ₂ x 0 = Real.cos θ₁ := by
    rw [hxeq, rot_apply_zero]; simp [p0, mkP]
  have h1c : rot θ₂ x 1 = Real.sin θ₁ := by
    rw [hxeq, rot_apply_one]; simp [p0, mkP]
  rw [refVertices_eq] at hxref
  rcases hxref with rfl | rfl | rfl
  · simp only [rot_apply_zero, p0, mkP_apply_zero, mkP_apply_one, mul_one, mul_zero, sub_zero] at h0
    exact Real.injOn_cos ⟨h2, by linarith [Real.pi_pos]⟩ ⟨h1, by linarith [Real.pi_pos]⟩ h0 |>.symm
  · simp only [rot_apply_zero, rot_apply_one, p1, mkP_apply_zero, mkP_apply_one] at h0 h1c
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith only [h0, hcos1, hcos2, hsin2, hsqrt]
  · simp only [rot_apply_zero, rot_apply_one, p2, mkP_apply_zero, mkP_apply_one] at h0 h1c
    have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith only [h1c, hsin1, hcos2, hsin2, hsqrt]

lemma part3 :
    ∀ C E : Region,
      ((PrescribedTriangles C E).Nonempty ↔ ConcentricHalf C E) ∧
      ((PrescribedTriangles C E).Infinite ↔ ConcentricHalf C E) := by
  intro C E
  have hmp : (PrescribedTriangles C E).Nonempty → ConcentricHalf C E := by
    rintro ⟨T, A, -, rfl, rfl⟩
    exact ⟨A, rfl, (inner_eq_half_outer A).symm⟩
  have hmpr : ConcentricHalf C E → (PrescribedTriangles C E).Infinite := by
    rintro ⟨A, rfl, rfl⟩
    let f : ℝ → Region := fun θ => region ((rot θ).toLinearEquiv.toAffineEquiv.trans A)
    have hmem : ∀ θ : ℝ, f θ ∈ PrescribedTriangles (outer A)
        ((fun x : Plane => A 0 + (1 / 2 : ℝ) • (x - A 0)) '' outer A) := by
      intro θ
      refine ⟨(rot θ).toLinearEquiv.toAffineEquiv.trans A, rfl, ?_, ?_⟩
      · ext y
        simp only [outer, Set.mem_image, Metric.mem_sphere, dist_zero_right,
          AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨rot θ u, by simpa using hu, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          exact ⟨(rot θ).symm v, by simpa using hv, by simp⟩
      · rw [inner_eq_half_outer]
        have hout : outer ((rot θ).toLinearEquiv.toAffineEquiv.trans A) = outer A := by
          ext y
          simp only [outer, Set.mem_image, Metric.mem_sphere, dist_zero_right,
            AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, LinearIsometryEquiv.coe_toLinearEquiv]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨rot θ u, by simpa using hu, rfl⟩
          · rintro ⟨v, hv, rfl⟩; exact ⟨(rot θ).symm v, by simpa using hv, by simp⟩
        have hzero : ((rot θ).toLinearEquiv.toAffineEquiv.trans A) 0 = A 0 := by simp
        rw [hout, hzero]
    have hinj : Set.InjOn f (Set.Ico 0 (Real.pi / 2)) := by
      intro θ₁ hθ₁ θ₂ hθ₂ heq
      have h1 : A '' (rot θ₁ '' convexHull ℝ referenceVertices) =
          A '' (rot θ₂ '' convexHull ℝ referenceVertices) := by
        simpa [f, region, Set.image_image] using heq
      have h2 := A.injective.image_injective h1
      exact rot_region_inj hθ₁.1 hθ₁.2 hθ₂.1 hθ₂.2 h2
    have hinf : (Set.Ico (0 : ℝ) (Real.pi / 2)).Infinite :=
      Set.Ico_infinite (by linarith [Real.pi_pos])
    exact (hinf.image hinj).mono (by rintro _ ⟨θ, -, rfl⟩; exact hmem θ)
  exact ⟨⟨hmp, fun h => (hmpr h).nonempty⟩, ⟨fun h => hmp h.nonempty, hmpr⟩⟩

lemma part2_of_part1
    (h1 : ∀ E : Region, ¬ ∃ tiles : Set Region,
      Tiling tiles ∧ PairwiseIncongruent tiles ∧ CompatibleTiles outer E tiles) :
    ∀ E : Region, ¬ ∃ tiles : Set Region,
      Tiling tiles ∧ PairwiseIncongruent tiles ∧ CompatibleTiles inner E tiles := by
  rintro E ⟨tiles, htil, hinc, hcomp⟩
  refine h1 ((fun x : Plane => (2 : ℝ) • x) '' E) ⟨tiles, htil, hinc, ?_⟩
  intro T hT
  obtain ⟨A, rfl, f, hf⟩ := hcomp T hT
  refine ⟨A, rfl, ?_⟩
  -- Build isometry g(y) = 2 • f(A 0 + (1/2) • (y - A 0))
  let c : Plane := A 0
  let gFun : Plane → Plane := fun y => (2 : ℝ) • f (c + (1 / 2 : ℝ) • (y - c))
  let gInv : Plane → Plane := fun z => c + (2 : ℝ) • (f.symm ((1 / 2 : ℝ) • z) - c)
  have hleft : Function.LeftInverse gInv gFun := by
    intro y
    simp only [gInv, gFun]
    rw [smul_smul]; norm_num
    simp [smul_smul]
  have hright : Function.RightInverse gInv gFun := by
    intro z
    simp only [gInv, gFun]
    have : c + (1 / 2 : ℝ) • (c + (2 : ℝ) • (f.symm ((1 / 2 : ℝ) • z) - c) - c) =
        f.symm ((1 / 2 : ℝ) • z) := by
      rw [add_sub_cancel_left, smul_smul]; norm_num
    rw [this, f.apply_symm_apply, smul_smul]; norm_num
  have hisom : Isometry gFun := by
    intro x y
    simp only [gFun, edist_dist, dist_eq_norm]
    congr 1
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← dist_eq_norm, f.dist_eq, dist_eq_norm]
    have hsub : (c + (1 / 2 : ℝ) • (x - c)) - (c + (1 / 2 : ℝ) • (y - c)) =
        (1 / 2 : ℝ) • (x - y) := by
      rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    ring
  let g : IsometryEquiv Plane Plane :=
    { toFun := gFun
      invFun := gInv
      left_inv := hleft
      right_inv := hright
      isometry_toFun := hisom }
  refine ⟨g, ?_⟩
  ext z
  simp only [Set.mem_image, g, gFun, c]
  rw [← hf, inner_eq_half_outer]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨f (A 0 + (1 / 2 : ℝ) • (y - A 0)), ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

lemma plane_decomp (u : Plane) : u = (u 0) • e0 + (u 1) • e1 := by
  apply plane_ext <;> simp [e0, e1, mkP]

lemma linear_apply_decomp (L : Plane →ₗ[ℝ] Plane) (u : Plane) :
    L u = (u 0) • L e0 + (u 1) • L e1 := by
  conv_lhs => rw [plane_decomp u]
  rw [map_add, map_smul, map_smul]

lemma det2_comp (L₁ L₂ : Plane →ₗ[ℝ] Plane) :
    det2 (L₁.comp L₂) = det2 L₁ * det2 L₂ := by
  simp only [det2, LinearMap.comp_apply]
  rw [linear_apply_decomp L₁ (L₂ e0), linear_apply_decomp L₁ (L₂ e1)]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma det2_id : det2 (LinearMap.id : Plane →ₗ[ℝ] Plane) = 1 := by
  simp [det2, e0, e1, mkP]

lemma det2_linearEquiv_ne_zero (L : Plane ≃ₗ[ℝ] Plane) : det2 L.toLinearMap ≠ 0 := by
  intro h
  have h1 : det2 (L.toLinearMap.comp L.symm.toLinearMap) = 1 := by
    have hc : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := L.comp_symm
    rw [hc, det2_id]
  rw [det2_comp, h, zero_mul] at h1
  norm_num at h1

lemma abs_det2_isom (O : Plane ≃ₗᵢ[ℝ] Plane) : |det2 O.toLinearMap| = 1 := by
  have h0 : ‖O e0‖ ^ 2 = 1 := by rw [O.norm_map, norm_sq_eq]; norm_num [e0, mkP]
  have h1 : ‖O e1‖ ^ 2 = 1 := by rw [O.norm_map, norm_sq_eq]; norm_num [e1, mkP]
  have h01 : inner ℝ (O e0) (O e1) = 0 := by
    rw [O.inner_map_map, inner_eq]; norm_num [e0, e1, mkP]
  rw [norm_sq_eq] at h0 h1
  rw [inner_eq] at h01
  have hsq : det2 O.toLinearMap ^ 2 = 1 := by
    unfold det2
    change (O e0 0 * O e1 1 - O e0 1 * O e1 0) ^ 2 = 1
    linear_combination (O e1 0 ^ 2 + O e1 1 ^ 2) * h0 + h1 - (O e0 0 * O e1 0 + O e0 1 * O e1 1) * h01
  have hsq' : |det2 O.toLinearMap| ^ 2 = 1 := by rw [sq_abs, hsq]
  nlinarith only [hsq', abs_nonneg (det2 O.toLinearMap)]

lemma frobSq_comp_isom_left (O : Plane ≃ₗᵢ[ℝ] Plane) (L : Plane →ₗ[ℝ] Plane) :
    frobSq (O.toLinearMap.comp L) = frobSq L := by
  change ‖O (L e0)‖ ^ 2 + ‖O (L e1)‖ ^ 2 = ‖L e0‖ ^ 2 + ‖L e1‖ ^ 2
  rw [O.norm_map, O.norm_map]

lemma e0_zero : e0 0 = 1 := rfl

lemma e0_one : e0 1 = 0 := rfl

lemma e1_zero : e1 0 = 0 := rfl

lemma e1_one : e1 1 = 1 := rfl

lemma frobSq_comp_isom_right (L : Plane →ₗ[ℝ] Plane) (O : Plane ≃ₗᵢ[ℝ] Plane) :
    frobSq (L.comp O.toLinearMap) = frobSq L := by
  have h0 : ‖O e0‖ ^ 2 = 1 := by rw [O.norm_map, norm_sq_eq, e0_zero, e0_one]; norm_num
  have h1 : ‖O e1‖ ^ 2 = 1 := by rw [O.norm_map, norm_sq_eq, e1_zero, e1_one]; norm_num
  rw [norm_sq_eq] at h0 h1
  have hse00 : O.symm e0 0 = O e0 0 := by
    have h := O.inner_map_map (O.symm e0) e0
    simp only [LinearIsometryEquiv.apply_symm_apply, inner_eq, e0_zero, e0_one] at h
    linarith
  have hse01 : O.symm e0 1 = O e1 0 := by
    have h := O.inner_map_map (O.symm e0) e1
    simp only [LinearIsometryEquiv.apply_symm_apply, inner_eq, e0_zero, e0_one, e1_zero, e1_one] at h
    linarith
  have hse10 : O.symm e1 0 = O e0 1 := by
    have h := O.inner_map_map (O.symm e1) e0
    simp only [LinearIsometryEquiv.apply_symm_apply, inner_eq, e0_zero, e0_one, e1_zero, e1_one] at h
    linarith
  have hse11 : O.symm e1 1 = O e1 1 := by
    have h := O.inner_map_map (O.symm e1) e1
    simp only [LinearIsometryEquiv.apply_symm_apply, inner_eq, e1_zero, e1_one] at h
    linarith
  have hc0 : (O e0 0) ^ 2 + (O e1 0) ^ 2 = 1 := by
    have hs0 : ‖O.symm e0‖ ^ 2 = 1 := by rw [O.symm.norm_map, norm_sq_eq, e0_zero, e0_one]; norm_num
    rw [norm_sq_eq, hse00, hse01] at hs0
    exact hs0
  have hc1 : (O e0 1) ^ 2 + (O e1 1) ^ 2 = 1 := by linarith
  have hc01 : O e0 0 * O e0 1 + O e1 0 * O e1 1 = 0 := by
    have hsi : inner ℝ (O.symm e0) (O.symm e1) = 0 := by
      rw [O.symm.inner_map_map, inner_eq, e0_zero, e0_one, e1_zero, e1_one]; norm_num
    rw [inner_eq, hse00, hse01, hse10, hse11] at hsi
    exact hsi
  change ‖L (O e0)‖ ^ 2 + ‖L (O e1)‖ ^ 2 = ‖L e0‖ ^ 2 + ‖L e1‖ ^ 2
  rw [linear_apply_decomp L (O e0), linear_apply_decomp L (O e1)]
  rw [norm_sq_eq, norm_sq_eq, norm_sq_eq, norm_sq_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ((L e0 0) ^ 2 + (L e0 1) ^ 2) * hc0 +
    ((L e1 0) ^ 2 + (L e1 1) ^ 2) * hc1 +
    2 * (L e0 0 * L e1 0 + L e0 1 * L e1 1) * hc01

lemma linear_det_eq_det2 (L : Plane →ₗ[ℝ] Plane) : LinearMap.det L = det2 L := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hb0 : b 0 = e0 := by
    apply plane_ext <;> simp [b, e0, mkP, EuclideanSpace.basisFun_apply]
  have hb1 : b 1 = e1 := by
    apply plane_ext <;> simp [b, e1, mkP, EuclideanSpace.basisFun_apply]
  rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
  have hrep : ∀ i j : Fin 2, LinearMap.toMatrix b b L i j = L (b j) i := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    simp [b, EuclideanSpace.basisFun_repr]
  rw [hrep 0 0, hrep 1 1, hrep 0 1, hrep 1 0, hb0, hb1]
  unfold det2
  ring

lemma outer_congruent_invariants {A₁ A₂ : Placement}
    (hcong : Congruent (outer A₁) (outer A₂)) :
    |det2 A₁.linear.toLinearMap| = |det2 A₂.linear.toLinearMap| ∧
    frobSq A₁.linear.toLinearMap = frobSq A₂.linear.toLinearMap := by
  obtain ⟨f, hf⟩ := hcong
  let fa : Plane ≃ᵃⁱ[ℝ] Plane := f.toRealAffineIsometryEquiv
  let O₁ : Plane ≃ₗᵢ[ℝ] Plane := fa.linearIsometryEquiv
  have hfa : ∀ x, f x = f 0 + O₁ x := by
    intro x
    have h := fa.map_vadd (0 : Plane) x
    simp only [vadd_eq_add, add_zero] at h
    change f x = f 0 + O₁ x
    rw [← show fa x = f x from rfl, ← show fa 0 = f 0 from rfl, h, add_comm]
  let M₁ : Plane ≃ₗ[ℝ] Plane := A₁.linear.trans O₁.toLinearEquiv
  let M₂ : Plane ≃ₗ[ℝ] Plane := A₂.linear
  let v₁ : Plane := f (A₁ 0)
  let v₂ : Plane := A₂ 0
  have hset : (fun u => v₁ + M₁ u) '' Metric.sphere 0 1 =
      (fun u => v₂ + M₂ u) '' Metric.sphere 0 1 := by
    have h1 : f '' outer A₁ = (fun u => v₁ + M₁ u) '' Metric.sphere 0 1 := by
      ext y
      simp only [outer, Set.mem_image, exists_exists_and_eq_and]
      have hfm : ∀ u, f (A₁ u) = v₁ + M₁ u := fun u => by
        rw [placement_apply A₁ u, hfa (A₁ 0 + A₁.linear u), map_add, ← add_assoc, ← hfa (A₁ 0)]
        rfl
      constructor <;> rintro ⟨u, hu, rfl⟩ <;> exact ⟨u, hu, by rw [hfm]⟩
    have h2 : outer A₂ = (fun u => v₂ + M₂ u) '' Metric.sphere 0 1 := by
      ext y
      simp only [outer, Set.mem_image]
      constructor <;> rintro ⟨u, hu, rfl⟩ <;> refine ⟨u, hu, ?_⟩
      · exact (placement_apply A₂ u).symm
      · exact placement_apply A₂ u
    rw [← h1, ← h2, hf]
  -- For every unit vector u, M₂⁻¹ (v₁ - v₂ + M₁ u) and M₂⁻¹ (v₁ - v₂ - M₁ u) have norm 1.
  let a : Plane := M₂.symm (v₁ - v₂)
  let T : Plane ≃ₗ[ℝ] Plane := M₁.trans M₂.symm
  have hunit : ∀ u : Plane, ‖u‖ = 1 → ‖a + T u‖ = 1 := by
    intro u hu
    have hmem : v₁ + M₁ u ∈ (fun w => v₂ + M₂ w) '' Metric.sphere 0 1 := by
      rw [← hset]
      exact ⟨u, by simpa [Metric.mem_sphere] using hu, rfl⟩
    obtain ⟨w, hw, hweq⟩ := hmem
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    have hsol : a + T u = w := by
      apply M₂.injective
      simp only [a, T, map_add, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
      have h1 : v₁ - v₂ + M₁ u = (v₁ + M₁ u) - v₂ := by abel
      rw [h1, ← hweq, add_sub_cancel_left]
    rw [hsol, hw]
  have ha0 : a = 0 := by
    have horth : ∀ u : Plane, ‖u‖ = 1 → inner ℝ a (T u) = 0 := by
      intro u hu
      have hp : ‖a + T u‖ ^ 2 = 1 := by rw [hunit u hu]; norm_num
      have hm : ‖a - T u‖ ^ 2 = 1 := by
        have hneg : ‖-u‖ = 1 := by simpa using hu
        have h := hunit (-u) hneg
        rw [map_neg, ← sub_eq_add_neg] at h
        rw [h]; norm_num
      rw [norm_add_sq_real] at hp
      rw [norm_sub_sq_real] at hm
      linarith
    have hall : ∀ w : Plane, inner ℝ a w = 0 := by
      intro w
      by_cases hw : w = 0
      · simp [hw]
      · let u₀ := T.symm w
        have hu₀ : u₀ ≠ 0 := by
          intro h
          have := congrArg T h
          simp [u₀] at this
          exact hw this
        have hnu : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀
        have hu1 : ‖(‖u₀‖⁻¹ : ℝ) • u₀‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hnu]
        have h0 := horth _ hu1
        rw [map_smul, inner_smul_right] at h0
        have hTu : T u₀ = w := T.apply_symm_apply w
        rw [hTu] at h0
        exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hnu)
    have hnorm := hall a
    rw [real_inner_self_eq_norm_sq] at hnorm
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hTnorm : ∀ u : Plane, ‖T u‖ = ‖u‖ := by
    intro u
    by_cases hu : u = 0
    · simp [hu]
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have h1 : ‖(‖u‖⁻¹ : ℝ) • u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnu.le), inv_mul_cancel₀ hnu.ne']
      have h2 := hunit _ h1
      rw [ha0, zero_add, map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hnu.le)] at h2
      have h3 : ‖T u‖ = ‖u‖ * (‖u‖⁻¹ * ‖T u‖) := by field_simp [hnu.ne']
      rw [h2, mul_one] at h3
      exact h3
  let O₂ : Plane ≃ₗᵢ[ℝ] Plane := { toLinearEquiv := T, norm_map' := hTnorm }
  have hcomp : O₁.toLinearMap.comp A₁.linear.toLinearMap =
      A₂.linear.toLinearMap.comp O₂.toLinearMap := by
    apply LinearMap.ext
    intro u
    change O₁ (A₁.linear u) = A₂.linear (T u)
    simp only [T, M₁, M₂, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  constructor
  · have hdet := congrArg (fun L => |det2 L|) hcomp
    rw [det2_comp, det2_comp, abs_mul, abs_mul, abs_det2_isom O₁, abs_det2_isom O₂,
      one_mul, mul_one] at hdet
    exact hdet
  · have hfrob := congrArg frobSq hcomp
    rw [frobSq_comp_isom_left, frobSq_comp_isom_right] at hfrob
    exact hfrob

lemma side_sq_sum_eq (A : Placement) :
    dist (A p1) (A p2) ^ 2 + dist (A p2) (A p0) ^ 2 + dist (A p0) (A p1) ^ 2 =
      (9 / 2 : ℝ) * frobSq A.linear.toLinearMap := by
  have hsub : ∀ u v : Plane, dist (A u) (A v) ^ 2 = ‖A.linear (u - v)‖ ^ 2 := by
    intro u v
    rw [dist_eq_norm, placement_apply A u, placement_apply A v, add_sub_add_left_eq_sub, ← map_sub]
  rw [hsub, hsub, hsub]
  have hv0 : A.linear (p1 - p2) = (Real.sqrt 3) • A.linear e1 := by
    rw [← map_smul]; congr 1; apply plane_ext <;> simp [p1, p2, e1, mkP]
  have hv1 : A.linear (p2 - p0) = (-(3 / 2 : ℝ)) • A.linear e0 + (-(Real.sqrt 3 / 2)) • A.linear e1 := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply plane_ext
    · simp [p0, p2, e0, e1, mkP]; ring
    · simp [p0, p2, e0, e1, mkP]
  have hv2 : A.linear (p0 - p1) = (3 / 2 : ℝ) • A.linear e0 + (-(Real.sqrt 3 / 2)) • A.linear e1 := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply plane_ext
    · simp [p0, p1, e0, e1, mkP]; ring
    · simp [p0, p1, e0, e1, mkP]
  rw [hv0, hv1, hv2, norm_sq_eq, norm_sq_eq, norm_sq_eq]
  unfold frobSq
  simp only [LinearEquiv.coe_toLinearMap, norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination ((3 / 2 : ℝ) * (A.linear e1 0 ^ 2 + A.linear e1 1 ^ 2)) * hs

lemma triArea_region_eq (A : Placement) :
    triArea (A p0) (A p1) (A p2) = (3 * Real.sqrt 3 / 4) * |det2 A.linear.toLinearMap| := by
  unfold triArea det2
  have h1 : A p1 - A p0 = A.linear (p1 - p0) := by
    rw [placement_apply A p1, placement_apply A p0, add_sub_add_left_eq_sub, ← map_sub]
  have h2 : A p2 - A p0 = A.linear (p2 - p0) := by
    rw [placement_apply A p2, placement_apply A p0, add_sub_add_left_eq_sub, ← map_sub]
  have hp1 : A.linear (p1 - p0) = (-(3 / 2 : ℝ)) • A.linear e0 + (Real.sqrt 3 / 2) • A.linear e1 := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply plane_ext
    · simp [p0, p1, e0, e1, mkP]; ring
    · simp [p0, p1, e0, e1, mkP]
  have hp2 : A.linear (p2 - p0) = (-(3 / 2 : ℝ)) • A.linear e0 + (-(Real.sqrt 3 / 2)) • A.linear e1 := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; apply plane_ext
    · simp [p0, p2, e0, e1, mkP]; ring
    · simp [p0, p2, e0, e1, mkP]
  have h10 : A p1 0 - A p0 0 = (A p1 - A p0) 0 := rfl
  have h11 : A p1 1 - A p0 1 = (A p1 - A p0) 1 := rfl
  have h20 : A p2 0 - A p0 0 = (A p2 - A p0) 0 := rfl
  have h21 : A p2 1 - A p0 1 = (A p2 - A p0) 1 := rfl
  rw [h10, h11, h20, h21, h1, h2, hp1, hp2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, LinearEquiv.coe_toLinearMap]
  have hlin : (-(3 / 2 : ℝ) * A.linear e0 0 + Real.sqrt 3 / 2 * A.linear e1 0) *
      (-(3 / 2) * A.linear e0 1 + -(Real.sqrt 3 / 2) * A.linear e1 1) -
      (-(3 / 2) * A.linear e0 1 + Real.sqrt 3 / 2 * A.linear e1 1) *
      (-(3 / 2) * A.linear e0 0 + -(Real.sqrt 3 / 2) * A.linear e1 0) =
      (3 * Real.sqrt 3 / 2) * (A.linear e0 0 * A.linear e1 1 - A.linear e0 1 * A.linear e1 0) := by
    ring
  rw [hlin, abs_mul, abs_of_pos (by positivity)]
  ring

lemma heron_ident (a b c : Plane) :
    16 * triArea a b c ^ 2 =
      4 * dist b c ^ 2 * dist c a ^ 2 - (dist b c ^ 2 + dist c a ^ 2 - dist a b ^ 2) ^ 2 := by
  unfold triArea
  rw [div_pow, sq_abs, dist_sq_eq, dist_sq_eq, dist_sq_eq]
  ring

lemma heron_factored (x y z Ar : ℝ)
    (h : 16 * Ar ^ 2 = 4 * x ^ 2 * y ^ 2 - (x ^ 2 + y ^ 2 - z ^ 2) ^ 2) :
    16 * Ar ^ 2 = (x + y + z) * (x + y - z) * (y + z - x) * (z + x - y) := by
  linarith [show 4 * x ^ 2 * y ^ 2 - (x ^ 2 + y ^ 2 - z ^ 2) ^ 2 =
    (x + y + z) * (x + y - z) * (y + z - x) * (z + x - y) by ring]

private lemma frame_isometry (a₀ b₀ u₁ w₁ : Plane) (s : ℝ)
    (hu₁ : (u₁ 0) ^ 2 + (u₁ 1) ^ 2 = 1)
    (hw₁ : (w₁ 0) ^ 2 + (w₁ 1) ^ 2 = 1)
    (hs : s ^ 2 = 1) :
    ∃ f : IsometryEquiv Plane Plane,
      ∀ x : Plane, f x = b₀ + (inner ℝ (x - a₀) u₁) • w₁ + (s * inner ℝ (x - a₀) (perpVec u₁)) • perpVec w₁ := by
  let u₂ := perpVec u₁
  let w₂ := perpVec w₁
  let fFun : Plane → Plane := fun x =>
    b₀ + (inner ℝ (x - a₀) u₁) • w₁ + (s * inner ℝ (x - a₀) u₂) • w₂
  let fInv : Plane → Plane := fun y =>
    a₀ + (inner ℝ (y - b₀) w₁) • u₁ + (s * inner ℝ (y - b₀) w₂) • u₂
  have hinner_w : ∀ x y : ℝ, inner ℝ (x • w₁ + y • w₂) w₁ = x ∧ inner ℝ (x • w₁ + y • w₂) w₂ = y := by
    intro x y
    constructor <;> simp only [inner_eq, w₂, perpVec, mkP_apply_zero, mkP_apply_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    · linear_combination x * hw₁
    · linear_combination y * hw₁
  have hinner_u : ∀ x y : ℝ, inner ℝ (x • u₁ + y • u₂) u₁ = x ∧ inner ℝ (x • u₁ + y • u₂) u₂ = y := by
    intro x y
    constructor <;> simp only [inner_eq, u₂, perpVec, mkP_apply_zero, mkP_apply_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    · linear_combination x * hu₁
    · linear_combination y * hu₁
  have hdecomp_u : ∀ v : Plane, (inner ℝ v u₁) • u₁ + (inner ℝ v u₂) • u₂ = v := by
    intro v
    apply plane_ext <;> simp only [inner_eq, u₂, perpVec, mkP_apply_zero, mkP_apply_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    · linear_combination v 0 * hu₁
    · linear_combination v 1 * hu₁
  have hdecomp_w : ∀ v : Plane, (inner ℝ v w₁) • w₁ + (inner ℝ v w₂) • w₂ = v := by
    intro v
    apply plane_ext <;> simp only [inner_eq, w₂, perpVec, mkP_apply_zero, mkP_apply_one, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    · linear_combination v 0 * hw₁
    · linear_combination v 1 * hw₁
  have hleft : Function.LeftInverse fInv fFun := by
    intro x
    simp only [fInv, fFun]
    have hsub : b₀ + inner ℝ (x - a₀) u₁ • w₁ + (s * inner ℝ (x - a₀) u₂) • w₂ - b₀ =
        inner ℝ (x - a₀) u₁ • w₁ + (s * inner ℝ (x - a₀) u₂) • w₂ := by abel
    rw [hsub, (hinner_w _ _).1, (hinner_w _ _).2, ← mul_assoc, show s * s = 1 by nlinarith, one_mul,
      add_assoc, hdecomp_u]
    abel
  have hright : Function.RightInverse fInv fFun := by
    intro y
    simp only [fInv, fFun]
    have hsub : a₀ + inner ℝ (y - b₀) w₁ • u₁ + (s * inner ℝ (y - b₀) w₂) • u₂ - a₀ =
        inner ℝ (y - b₀) w₁ • u₁ + (s * inner ℝ (y - b₀) w₂) • u₂ := by abel
    rw [hsub, (hinner_u _ _).1, (hinner_u _ _).2, ← mul_assoc, show s * s = 1 by nlinarith, one_mul,
      add_assoc, hdecomp_w]
    abel
  have hisom : Isometry fFun := by
    intro x y
    simp only [edist_dist, dist_eq_norm]
    congr 1
    have hdiff : fFun x - fFun y =
        (inner ℝ (x - y) u₁) • w₁ + (s * inner ℝ (x - y) u₂) • w₂ := by
      simp only [fFun]
      have h1 : inner ℝ (x - a₀) u₁ - inner ℝ (y - a₀) u₁ = inner ℝ (x - y) u₁ := by
        rw [← inner_sub_left]; congr 1; abel
      have h2 : inner ℝ (x - a₀) u₂ - inner ℝ (y - a₀) u₂ = inner ℝ (x - y) u₂ := by
        rw [← inner_sub_left]; congr 1; abel
      rw [← h1, ← h2, sub_smul, mul_sub, sub_smul]
      abel
    have hsq : ‖fFun x - fFun y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      let c1 : ℝ := inner ℝ (x - y) u₁
      let c2 : ℝ := inner ℝ (x - y) u₂
      have h1 : ‖fFun x - fFun y‖ ^ 2 = c1 ^ 2 + (s * c2) ^ 2 := by
        rw [hdiff, norm_sq_eq]
        change (c1 * w₁ 0 + (s * c2) * (-w₁ 1)) ^ 2 + (c1 * w₁ 1 + (s * c2) * w₁ 0) ^ 2 =
          c1 ^ 2 + (s * c2) ^ 2
        linear_combination (c1 ^ 2 + (s * c2) ^ 2) * hw₁
      have h2 : ‖x - y‖ ^ 2 = c1 ^ 2 + c2 ^ 2 := by
        have hxy_dec : x - y = c1 • u₁ + c2 • u₂ := (hdecomp_u (x - y)).symm
        rw [hxy_dec, norm_sq_eq]
        change (c1 * u₁ 0 + c2 * (-u₁ 1)) ^ 2 + (c1 * u₁ 1 + c2 * u₁ 0) ^ 2 = c1 ^ 2 + c2 ^ 2
        linear_combination (c1 ^ 2 + c2 ^ 2) * hu₁
      rw [h1, h2]
      linear_combination c2 ^ 2 * hs
    nlinarith [norm_nonneg (fFun x - fFun y), norm_nonneg (x - y)]
  exact ⟨⟨⟨fFun, fInv, hleft, hright⟩, hisom⟩, fun _ => rfl⟩

lemma triangle_congruent_of_sides {a₀ a₁ a₂ b₀ b₁ b₂ : Plane}
    (ha : a₀ ≠ a₁)
    (h01 : dist a₀ a₁ = dist b₀ b₁)
    (h12 : dist a₁ a₂ = dist b₁ b₂)
    (h20 : dist a₂ a₀ = dist b₂ b₀) :
    ∃ f : IsometryEquiv Plane Plane, f a₀ = b₀ ∧ f a₁ = b₁ ∧ f a₂ = b₂ := by
  have hd : 0 < dist a₀ a₁ := dist_pos.mpr ha
  set L := dist a₀ a₁
  set u₁ : Plane := L⁻¹ • (a₁ - a₀)
  set w₁ : Plane := L⁻¹ • (b₁ - b₀)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm a₁ a₀]
    exact inv_mul_cancel₀ hd.ne'
  have hw₁ : ‖w₁‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm b₁ b₀, ← h01]
    exact inv_mul_cancel₀ hd.ne'
  have hu₁_sq : (u₁ 0) ^ 2 + (u₁ 1) ^ 2 = 1 := by rw [← norm_sq_eq, hu₁]; norm_num
  have hw₁_sq : (w₁ 0) ^ 2 + (w₁ 1) ^ 2 = 1 := by rw [← norm_sq_eq, hw₁]; norm_num
  have ha1_eq : a₁ - a₀ = L • u₁ := by
    change a₁ - a₀ = L • (L⁻¹ • (a₁ - a₀))
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  have hb1_eq : b₁ - b₀ = L • w₁ := by
    change b₁ - b₀ = L • (L⁻¹ • (b₁ - b₀))
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  set α : ℝ := inner ℝ (a₂ - a₀) u₁
  set β : ℝ := inner ℝ (a₂ - a₀) (perpVec u₁)
  set α' : ℝ := inner ℝ (b₂ - b₀) w₁
  set β' : ℝ := inner ℝ (b₂ - b₀) (perpVec w₁)
  have ha2_eq : a₂ - a₀ = α • u₁ + β • perpVec u₁ := by
    apply plane_ext <;> simp only [α, β, inner_eq, perpVec, mkP_apply_zero, mkP_apply_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linear_combination -(a₂ - a₀) 0 * hu₁_sq
    · linear_combination -(a₂ - a₀) 1 * hu₁_sq
  have hb2_eq : b₂ - b₀ = α' • w₁ + β' • perpVec w₁ := by
    apply plane_ext <;> simp only [α', β', inner_eq, perpVec, mkP_apply_zero, mkP_apply_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linear_combination -(b₂ - b₀) 0 * hw₁_sq
    · linear_combination -(b₂ - b₀) 1 * hw₁_sq
  have hnorm_a : ‖a₂ - a₀‖ ^ 2 = α ^ 2 + β ^ 2 := by
    rw [ha2_eq, norm_sq_eq]
    simp only [perpVec, mkP_apply_zero, mkP_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (α ^ 2 + β ^ 2) * hu₁_sq
  have hnorm_b : ‖b₂ - b₀‖ ^ 2 = α' ^ 2 + β' ^ 2 := by
    rw [hb2_eq, norm_sq_eq]
    simp only [perpVec, mkP_apply_zero, mkP_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (α' ^ 2 + β' ^ 2) * hw₁_sq
  have h20' : ‖a₂ - a₀‖ ^ 2 = ‖b₂ - b₀‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, h20]
  have hα_eq : α = α' := by
    have ha12 : ‖a₂ - a₁‖ ^ 2 = (α - L) ^ 2 + β ^ 2 := by
      have : a₂ - a₁ = (α - L) • u₁ + β • perpVec u₁ := by
        rw [show a₂ - a₁ = (a₂ - a₀) - (a₁ - a₀) by abel, ha2_eq, ha1_eq, sub_smul]; abel
      rw [this, norm_sq_eq]
      simp only [perpVec, mkP_apply_zero, mkP_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination ((α - L) ^ 2 + β ^ 2) * hu₁_sq
    have hb12 : ‖b₂ - b₁‖ ^ 2 = (α' - L) ^ 2 + β' ^ 2 := by
      have : b₂ - b₁ = (α' - L) • w₁ + β' • perpVec w₁ := by
        rw [show b₂ - b₁ = (b₂ - b₀) - (b₁ - b₀) by abel, hb2_eq, hb1_eq, sub_smul]; abel
      rw [this, norm_sq_eq]
      simp only [perpVec, mkP_apply_zero, mkP_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination ((α' - L) ^ 2 + β' ^ 2) * hw₁_sq
    have h12' : ‖a₂ - a₁‖ ^ 2 = ‖b₂ - b₁‖ ^ 2 := by
      rw [← dist_eq_norm, ← dist_eq_norm, dist_comm a₂ a₁, dist_comm b₂ b₁, h12]
    have hL : 0 < L := hd
    nlinarith only [ha12, hb12, h12', hnorm_a, hnorm_b, h20', hL]
  have hβ_sq : β ^ 2 = β' ^ 2 := by
    rw [hα_eq] at hnorm_a; linarith
  obtain ⟨s, hs, hβs⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ β' = s * β := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ_sq with h | h
    · exact ⟨1, by norm_num, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  obtain ⟨f, hf⟩ := frame_isometry a₀ b₀ u₁ w₁ s hu₁_sq hw₁_sq hs
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [hf a₀]; simp
  · rw [hf a₁, ha1_eq]
    have h1 : inner ℝ (L • u₁) u₁ = L := by
      rw [inner_smul_left, real_inner_self_eq_norm_sq, hu₁]; norm_num
    have h2 : inner ℝ (L • u₁) (perpVec u₁) = 0 := by
      rw [inner_smul_left, inner_eq]
      simp only [perpVec, mkP_apply_zero, mkP_apply_one]
      ring
    rw [h1, h2, mul_zero, zero_smul, add_zero, ← hb1_eq]
    abel
  · rw [hf a₂]
    change b₀ + α • w₁ + (s * β) • perpVec w₁ = b₂
    rw [hα_eq, ← hβs, add_assoc, ← hb2_eq]
    abel

private lemma congruent_hull_of_inv {x₁ y₁ z₁ x₂ y₂ z₂ : Plane}
    (hne : x₁ ≠ y₁) (hxy : dist x₁ y₁ = dist x₂ y₂)
    (hsum : dist y₁ z₁ ^ 2 + dist z₁ x₁ ^ 2 + dist x₁ y₁ ^ 2 =
      dist y₂ z₂ ^ 2 + dist z₂ x₂ ^ 2 + dist x₂ y₂ ^ 2)
    (harea : triArea x₁ y₁ z₁ = triArea x₂ y₂ z₂) :
    Congruent (convexHull ℝ ({x₁, y₁, z₁} : Set Plane))
      (convexHull ℝ ({x₂, y₂, z₂} : Set Plane)) := by
  have hsum' : dist y₁ z₁ ^ 2 + dist z₁ x₁ ^ 2 = dist y₂ z₂ ^ 2 + dist z₂ x₂ ^ 2 := by
    rw [hxy] at hsum; linarith
  have hh1 := heron_ident x₁ y₁ z₁
  have hh2 := heron_ident x₂ y₂ z₂
  have hprod : dist y₁ z₁ ^ 2 * dist z₁ x₁ ^ 2 = dist y₂ z₂ ^ 2 * dist z₂ x₂ ^ 2 := by
    rw [harea, hxy, hsum'] at hh1; linarith
  have hdiff_sq : (dist y₁ z₁ ^ 2 - dist z₁ x₁ ^ 2) ^ 2 = (dist y₂ z₂ ^ 2 - dist z₂ x₂ ^ 2) ^ 2 := by
    linear_combination (dist y₁ z₁ ^ 2 + dist z₁ x₁ ^ 2 + dist y₂ z₂ ^ 2 + dist z₂ x₂ ^ 2) * hsum' - 4 * hprod
  have hcases : (dist y₁ z₁ = dist y₂ z₂ ∧ dist z₁ x₁ = dist z₂ x₂) ∨
      (dist y₁ z₁ = dist z₂ x₂ ∧ dist z₁ x₁ = dist y₂ z₂) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff_sq with h | h
    · left
      have h1 : dist y₁ z₁ ^ 2 = dist y₂ z₂ ^ 2 := by linarith
      have h2 : dist z₁ x₁ ^ 2 = dist z₂ x₂ ^ 2 := by linarith
      exact ⟨by nlinarith only [h1, dist_nonneg (x := y₁) (y := z₁), dist_nonneg (x := y₂) (y := z₂)],
             by nlinarith only [h2, dist_nonneg (x := z₁) (y := x₁), dist_nonneg (x := z₂) (y := x₂)]⟩
    · right
      have h1 : dist y₁ z₁ ^ 2 = dist z₂ x₂ ^ 2 := by linarith
      have h2 : dist z₁ x₁ ^ 2 = dist y₂ z₂ ^ 2 := by linarith
      exact ⟨by nlinarith only [h1, dist_nonneg (x := y₁) (y := z₁), dist_nonneg (x := z₂) (y := x₂)],
             by nlinarith only [h2, dist_nonneg (x := z₁) (y := x₁), dist_nonneg (x := y₂) (y := z₂)]⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨f, hf0, hf1, hf2⟩ := triangle_congruent_of_sides hne hxy h1 h2
    refine ⟨f, ?_⟩
    change f.toRealAffineIsometryEquiv.toAffineMap '' convexHull ℝ {x₁, y₁, z₁} = _
    rw [AffineMap.image_convexHull]
    change convexHull ℝ (f '' {x₁, y₁, z₁}) = convexHull ℝ {x₂, y₂, z₂}
    simp [Set.image_insert_eq, hf0, hf1, hf2]
  · obtain ⟨f, hf0, hf1, hf2⟩ := triangle_congruent_of_sides (b₀ := y₂) (b₁ := x₂) (b₂ := z₂) hne
      (by rw [hxy, dist_comm]) (by rw [h1, dist_comm]) (by rw [h2, dist_comm])
    refine ⟨f, ?_⟩
    change f.toRealAffineIsometryEquiv.toAffineMap '' convexHull ℝ {x₁, y₁, z₁} = _
    rw [AffineMap.image_convexHull]
    change convexHull ℝ (f '' {x₁, y₁, z₁}) = convexHull ℝ {x₂, y₂, z₂}
    simp only [Set.image_insert_eq, Set.image_singleton, hf0, hf1, hf2]
    congr 1; ext w; simp [or_left_comm]

lemma congruent_of_shared_side {A₁ A₂ : Placement}
    (hcong : Congruent (outer A₁) (outer A₂))
    (hside : ∃ i j : Fin 3,
      let v₁ : Fin 3 → Plane := ![A₁ p0, A₁ p1, A₁ p2]
      let v₂ : Fin 3 → Plane := ![A₂ p0, A₂ p1, A₂ p2]
      dist (v₁ i) (v₁ (i + 1)) = dist (v₂ j) (v₂ (j + 1))) :
    Congruent (region A₁) (region A₂) := by
  obtain ⟨hdet, hfrob⟩ := outer_congruent_invariants hcong
  have hS : dist (A₁ p1) (A₁ p2) ^ 2 + dist (A₁ p2) (A₁ p0) ^ 2 + dist (A₁ p0) (A₁ p1) ^ 2 =
      dist (A₂ p1) (A₂ p2) ^ 2 + dist (A₂ p2) (A₂ p0) ^ 2 + dist (A₂ p0) (A₂ p1) ^ 2 := by
    rw [side_sq_sum_eq, side_sq_sum_eq, hfrob]
  have hAr : triArea (A₁ p0) (A₁ p1) (A₁ p2) = triArea (A₂ p0) (A₂ p1) (A₂ p2) := by
    rw [triArea_region_eq, triArea_region_eq, hdet]
  have hregion : ∀ (A : Placement), region A = convexHull ℝ {A p0, A p1, A p2} := by
    intro A
    change A.toAffineMap '' convexHull ℝ {p0, p1, p2} = _
    rw [AffineMap.image_convexHull]
    simp [Set.image_insert_eq]
  have hAr_perm : ∀ a b c : Plane, triArea b c a = triArea a b c ∧ triArea c a b = triArea a b c := by
    intro a b c
    constructor <;> (unfold triArea; congr 1; congr 1; ring)
  have hp01 : A₁ p0 ≠ A₁ p1 := fun h => by
    have := congrArg (fun u : Plane => u 0) (A₁.injective h)
    norm_num [p0, p1, mkP] at this
  have hp12 : A₁ p1 ≠ A₁ p2 := fun h => by
    have := congrArg (fun u : Plane => u 1) (A₁.injective h)
    simp only [p1, p2, mkP_apply_one] at this
    linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num)]
  have hp20 : A₁ p2 ≠ A₁ p0 := fun h => by
    have := congrArg (fun u : Plane => u 0) (A₁.injective h)
    norm_num [p0, p2, mkP] at this
  obtain ⟨i, j, hij⟩ := hside
  rw [hregion A₁, hregion A₂]
  have hset_rot : ∀ (a b c : Plane), ({a, b, c} : Set Plane) = {b, c, a} ∧
      ({a, b, c} : Set Plane) = {c, a, b} := by
    intro a b c; constructor <;> (ext w; simp [or_comm, or_left_comm])
  have hA1_1 := (hAr_perm (A₁ p0) (A₁ p1) (A₁ p2)).1
  have hA1_2 := (hAr_perm (A₁ p0) (A₁ p1) (A₁ p2)).2
  have hA2_1 := (hAr_perm (A₂ p0) (A₂ p1) (A₂ p2)).1
  have hA2_2 := (hAr_perm (A₂ p0) (A₂ p1) (A₂ p2)).2
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.reduceAdd] at hij
  · exact congruent_hull_of_inv hp01 hij hS hAr
  · rw [(hset_rot (A₂ p0) (A₂ p1) (A₂ p2)).1]
    exact congruent_hull_of_inv hp01 hij (by linarith) (by rw [hA2_1, hAr])
  · rw [(hset_rot (A₂ p0) (A₂ p1) (A₂ p2)).2]
    exact congruent_hull_of_inv hp01 hij (by linarith) (by rw [hA2_2, hAr])
  · rw [(hset_rot (A₁ p0) (A₁ p1) (A₁ p2)).1]
    exact congruent_hull_of_inv hp12 hij (by linarith) (by rw [hA1_1, hAr])
  · rw [(hset_rot (A₁ p0) (A₁ p1) (A₁ p2)).1, (hset_rot (A₂ p0) (A₂ p1) (A₂ p2)).1]
    exact congruent_hull_of_inv hp12 hij (by linarith) (by rw [hA1_1, hA2_1, hAr])
  · rw [(hset_rot (A₁ p0) (A₁ p1) (A₁ p2)).1, (hset_rot (A₂ p0) (A₂ p1) (A₂ p2)).2]
    exact congruent_hull_of_inv hp12 hij (by linarith) (by rw [hA1_1, hA2_2, hAr])
  · rw [(hset_rot (A₁ p0) (A₁ p1) (A₁ p2)).2]
    exact congruent_hull_of_inv hp20 hij (by linarith) (by rw [hA1_2, hAr])
  · rw [(hset_rot (A₁ p0) (A₁ p1) (A₁ p2)).2, (hset_rot (A₂ p0) (A₂ p1) (A₂ p2)).1]
    exact congruent_hull_of_inv hp20 hij (by linarith) (by rw [hA1_2, hA2_1, hAr])
  · rw [(hset_rot (A₁ p0) (A₁ p1) (A₁ p2)).2, (hset_rot (A₂ p0) (A₂ p1) (A₂ p2)).2]
    exact congruent_hull_of_inv hp20 hij (by linarith) (by rw [hA1_2, hA2_2, hAr])

lemma bary_sum (u : Plane) : bary u 0 + bary u 1 + bary u 2 = 1 := by
  simp only [bary]; ring

lemma bary_reconstruct (u : Plane) :
    bary u 0 • p0 + bary u 1 • p1 + bary u 2 • p2 = u := by
  apply plane_ext
  · simp only [bary, p0, p1, p2, mkP_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp only [bary, p0, p1, p2, mkP_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (u 1 / 3) * hs

lemma bary_unique {u : Plane} {a b c : ℝ} (hs : a + b + c = 1)
    (heq : a • p0 + b • p1 + c • p2 = u) :
    a = bary u 0 ∧ b = bary u 1 ∧ c = bary u 2 := by
  have h0 : u 0 = a - b / 2 - c / 2 := by
    rw [← heq]; simp only [p0, p1, p2, mkP_apply_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h1 : u 1 = (b - c) * (Real.sqrt 3 / 2) := by
    rw [← heq]; simp only [p0, p1, p2, mkP_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [bary, h0]; linarith
  · simp only [bary, h0, h1]
    linear_combination (-(b - c) / 6) * hsq + (1 / 3) * hs
  · simp only [bary, h0, h1]
    linear_combination ((b - c) / 6) * hsq + (1 / 3) * hs

lemma bary_continuous (i : Fin 3) : Continuous (fun u : Plane => bary u i) := by
  have hc0 : Continuous (fun u : Plane => u 0) := PiLp.continuous_apply 2 (fun _ => ℝ) 0
  have hc1 : Continuous (fun u : Plane => u 1) := PiLp.continuous_apply 2 (fun _ => ℝ) 1
  fin_cases i <;> unfold bary <;> fun_prop

lemma mem_refHull_iff_bary (u : Plane) :
    u ∈ convexHull ℝ referenceVertices ↔ ∀ i : Fin 3, 0 ≤ bary u i := by
  rw [mem_convexHull_ref_iff]
  constructor
  · rintro ⟨a, b, c, ha, hb, hc, hs, rfl⟩
    obtain ⟨ha0, hb0, hc0⟩ := bary_unique hs rfl
    intro i; fin_cases i
    · change 0 ≤ bary _ 0; linarith
    · change 0 ≤ bary _ 1; linarith
    · change 0 ≤ bary _ 2; linarith
  · intro h
    exact ⟨bary u 0, bary u 1, bary u 2, h 0, h 1, h 2, bary_sum u, (bary_reconstruct u).symm⟩

lemma isClosed_refHull : IsClosed (convexHull ℝ referenceVertices) := by
  have heq : convexHull ℝ referenceVertices = ⋂ i : Fin 3, {u : Plane | 0 ≤ bary u i} := by
    ext u; simp [mem_refHull_iff_bary]
  rw [heq]
  exact isClosed_iInter fun i => isClosed_le continuous_const (bary_continuous i)

lemma mem_interior_refHull_iff_bary (u : Plane) :
    u ∈ interior (convexHull ℝ referenceVertices) ↔ ∀ i : Fin 3, 0 < bary u i := by
  constructor
  · intro hu i
    have hmem : u ∈ convexHull ℝ referenceVertices := interior_subset hu
    have hge : 0 ≤ bary u i := (mem_refHull_iff_bary u).mp hmem i
    by_contra hle
    have h0 : bary u i = 0 := le_antisymm (not_lt.mp hle) hge
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
    let dir : Plane := match i with
      | 0 => p0
      | 1 => p1
      | 2 => p2
    have hndir : ‖dir‖ = 1 := by
      fin_cases i
      · exact norm_p0
      · exact norm_p1
      · exact norm_p2
    let w : Plane := u - (ε / 2) • dir
    have hw_ball : w ∈ Metric.ball u ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : w - u = -(ε / 2) • dir := by simp [w]
      rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), hndir, mul_one]
      linarith
    have hw_ge := (mem_refHull_iff_bary w).mp (hball hw_ball) i
    have hneg : bary w i = bary u i - ε / 3 := by
      fin_cases i <;> simp only [bary, w, dir, p0, p1, p2, mkP_apply_zero, mkP_apply_one,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      · ring
      · have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        linear_combination -(ε / 12) * hs
      · have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        linear_combination -(ε / 12) * hs
    linarith
  · intro h
    let U : Set Plane := ⋂ i : Fin 3, {x : Plane | 0 < bary x i}
    have hUopen : IsOpen U := isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (bary_continuous i)
    have hUsub : U ⊆ convexHull ℝ referenceVertices := by
      intro x hx
      rw [mem_refHull_iff_bary]
      intro i
      exact (Set.mem_iInter.mp hx i).le
    exact (interior_maximal hUsub hUopen) (Set.mem_iInter.mpr h)

lemma mem_region_iff_bary (A : Placement) (x : Plane) :
    x ∈ region A ↔ ∀ i : Fin 3, 0 ≤ bary (A.symm x) i := by
  rw [region, ← mem_refHull_iff_bary]
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨A.symm x, h, A.apply_symm_apply x⟩

lemma interior_region_eq (A : Placement) :
    interior (region A) = A '' interior (convexHull ℝ referenceVertices) :=
  ((placement_isHomeomorph A).image_interior (convexHull ℝ referenceVertices)).symm

lemma isClosed_region (A : Placement) : IsClosed (region A) :=
  (placement_isHomeomorph A).isClosed_image.mpr isClosed_refHull

lemma mem_interior_region_iff_bary (A : Placement) (x : Plane) :
    x ∈ interior (region A) ↔ ∀ i : Fin 3, 0 < bary (A.symm x) i := by
  rw [interior_region_eq, ← mem_interior_refHull_iff_bary]
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro h; exact ⟨A.symm x, h, A.apply_symm_apply x⟩

lemma bary_affine (A : Placement) (x y : Plane) (t : ℝ) (i : Fin 3) :
    bary (A.symm (x + t • y)) i =
      bary (A.symm x) i + t * (bary (A.symm (x + y)) i - bary (A.symm x) i) := by
  have hsymm : ∀ z : Plane, A.symm (x + z) = A.symm x + A.symm.linear z := by
    intro z
    rw [placement_apply A.symm (x + z), placement_apply A.symm x, map_add]; abel
  rw [hsymm (t • y), hsymm y, map_smul]
  fin_cases i <;> simp only [bary, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

lemma bary_ref_verts :
    (bary p0 0 = 1 ∧ bary p0 1 = 0 ∧ bary p0 2 = 0) ∧
    (bary p1 0 = 0 ∧ bary p1 1 = 1 ∧ bary p1 2 = 0) ∧
    (bary p2 0 = 0 ∧ bary p2 1 = 0 ∧ bary p2 2 = 1) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [bary, p0, p1, p2, mkP_apply_zero, mkP_apply_one] <;>
    nlinarith [hs]

lemma region_diam_le (A : Placement) {x y : Plane} (hx : x ∈ region A) (hy : y ∈ region A) :
    dist x y ≤ Real.sqrt (dist (A p1) (A p2) ^ 2 + dist (A p2) (A p0) ^ 2 + dist (A p0) (A p1) ^ 2) := by
  let S := dist (A p1) (A p2) ^ 2 + dist (A p2) (A p0) ^ 2 + dist (A p0) (A p1) ^ 2
  have hS : 0 ≤ S := by positivity
  let M := Real.sqrt S
  have h01 : dist (A p0) (A p1) ≤ M :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (dist (A p1) (A p2)), sq_nonneg (dist (A p2) (A p0))])
  have h12 : dist (A p1) (A p2) ≤ M :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (dist (A p2) (A p0)), sq_nonneg (dist (A p0) (A p1))])
  have h20 : dist (A p2) (A p0) ≤ M :=
    Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (dist (A p1) (A p2)), sq_nonneg (dist (A p0) (A p1))])
  have hM0 : 0 ≤ M := Real.sqrt_nonneg S
  have hA_comb : ∀ a b c : ℝ, a + b + c = 1 →
      A (a • p0 + b • p1 + c • p2) = a • A p0 + b • A p1 + c • A p2 := by
    intro a b c hs
    rw [placement_apply A (a • p0 + b • p1 + c • p2), placement_apply A p0,
      placement_apply A p1, placement_apply A p2, map_add, map_add, map_smul, map_smul, map_smul,
      smul_add, smul_add, smul_add]
    have h00 : A 0 = (a + b + c) • A 0 := by rw [hs, one_smul]
    conv_lhs => rw [h00]
    rw [add_smul, add_smul]
    abel
  have hdist_vert : ∀ v ∈ ({A p0, A p1, A p2} : Set Plane), ∀ z ∈ region A, dist v z ≤ M := by
    intro v hv z hz
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := (mem_convexHull_ref_iff u).mp hu
    have hAz : A (a • p0 + b • p1 + c • p2) - v =
        a • (A p0 - v) + b • (A p1 - v) + c • (A p2 - v) := by
      rw [hA_comb a b c hs]
      have hv0 : v = (a + b + c) • v := by rw [hs, one_smul]
      conv_lhs => rw [hv0]
      rw [add_smul, add_smul, smul_sub, smul_sub, smul_sub]; abel
    rw [dist_comm, dist_eq_norm, hAz]
    have htri : ‖a • (A p0 - v) + b • (A p1 - v) + c • (A p2 - v)‖ ≤
        a * dist (A p0) v + b * dist (A p1) v + c * dist (A p2) v := by
      calc ‖a • (A p0 - v) + b • (A p1 - v) + c • (A p2 - v)‖
          ≤ ‖a • (A p0 - v) + b • (A p1 - v)‖ + ‖c • (A p2 - v)‖ := norm_add_le _ _
        _ ≤ ‖a • (A p0 - v)‖ + ‖b • (A p1 - v)‖ + ‖c • (A p2 - v)‖ := by linarith [norm_add_le (a • (A p0 - v)) (b • (A p1 - v))]
        _ = a * dist (A p0) v + b * dist (A p1) v + c * dist (A p2) v := by
            simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
              Real.norm_of_nonneg hc, dist_eq_norm]
    have hle : dist (A p0) v ≤ M ∧ dist (A p1) v ≤ M ∧ dist (A p2) v ≤ M := by
      rcases hv with rfl | rfl | rfl
      · exact ⟨by simpa using hM0, by rw [dist_comm]; exact h01, h20⟩
      · exact ⟨h01, by simpa using hM0, by rw [dist_comm]; exact h12⟩
      · exact ⟨by rw [dist_comm]; exact h20, h12, by simpa using hM0⟩
    have h1 := mul_le_mul_of_nonneg_left hle.1 ha
    have h2 := mul_le_mul_of_nonneg_left hle.2.1 hb
    have h3 := mul_le_mul_of_nonneg_left hle.2.2 hc
    have hMsum : a * M + b * M + c * M = M := by rw [← add_mul, ← add_mul, hs, one_mul]
    linarith only [htri, h1, h2, h3, hMsum]
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := (mem_convexHull_ref_iff u).mp hu
  have hAx : A (a • p0 + b • p1 + c • p2) - y =
      a • (A p0 - y) + b • (A p1 - y) + c • (A p2 - y) := by
    rw [hA_comb a b c hs]
    have hy0 : y = (a + b + c) • y := by rw [hs, one_smul]
    conv_lhs => rw [hy0]
    rw [add_smul, add_smul, smul_sub, smul_sub, smul_sub]; abel
  rw [dist_eq_norm, hAx]
  have htri : ‖a • (A p0 - y) + b • (A p1 - y) + c • (A p2 - y)‖ ≤
      a * dist (A p0) y + b * dist (A p1) y + c * dist (A p2) y := by
    calc ‖a • (A p0 - y) + b • (A p1 - y) + c • (A p2 - y)‖
        ≤ ‖a • (A p0 - y) + b • (A p1 - y)‖ + ‖c • (A p2 - y)‖ := norm_add_le _ _
      _ ≤ ‖a • (A p0 - y)‖ + ‖b • (A p1 - y)‖ + ‖c • (A p2 - y)‖ := by linarith [norm_add_le (a • (A p0 - y)) (b • (A p1 - y))]
      _ = a * dist (A p0) y + b * dist (A p1) y + c * dist (A p2) y := by
          simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            Real.norm_of_nonneg hc, dist_eq_norm]
  have h0 := mul_le_mul_of_nonneg_left (hdist_vert (A p0) (by simp) y hy) ha
  have h1 := mul_le_mul_of_nonneg_left (hdist_vert (A p1) (by simp) y hy) hb
  have h2 := mul_le_mul_of_nonneg_left (hdist_vert (A p2) (by simp) y hy) hc
  have hMsum : a * M + b * M + c * M = M := by rw [← add_mul, ← add_mul, hs, one_mul]
  change ‖a • (A p0 - y) + b • (A p1 - y) + c • (A p2 - y)‖ ≤ M
  linarith only [htri, h0, h1, h2, hMsum]

lemma volume_interior_refHull_pos :
    0 < volume (interior (convexHull ℝ referenceVertices)) := by
  have hsub : Metric.ball (0 : Plane) (1 / 4) ⊆ interior (convexHull ℝ referenceVertices) := by
    intro u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    have h0 : |u 0| < 1 / 4 := lt_of_le_of_lt (by
      have hsq := norm_sq_eq u; nlinarith only [hsq, sq_abs (u 0), sq_nonneg (u 1), norm_nonneg u, abs_nonneg (u 0)]) hu
    have h1 : |u 1| < 1 / 4 := lt_of_le_of_lt (by
      have hsq := norm_sq_eq u; nlinarith only [hsq, sq_abs (u 1), sq_nonneg (u 0), norm_nonneg u, abs_nonneg (u 1)]) hu
    have h0' := abs_lt.mp h0
    have h1' := abs_lt.mp h1
    have hsqrt : Real.sqrt 3 < 2 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [hsq, Real.sqrt_nonneg 3]
    rw [mem_interior_refHull_iff_bary]
    intro i; fin_cases i <;> unfold bary <;> nlinarith only [h0'.1, h0'.2, h1'.1, h1'.2, hsqrt, Real.sqrt_nonneg 3]
  exact lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num)))
    (measure_mono hsub)

lemma volume_refHull_lt_top : volume (convexHull ℝ referenceVertices) < ⊤ := by
  have hsub : convexHull ℝ referenceVertices ⊆ Metric.closedBall (0 : Plane) 1 := by
    intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨a, b, c, ha, hb, hc, hs, rfl⟩ := (mem_convexHull_ref_iff u).mp hu
    calc ‖a • p0 + b • p1 + c • p2‖
        ≤ ‖a • p0 + b • p1‖ + ‖c • p2‖ := norm_add_le _ _
      _ ≤ ‖a • p0‖ + ‖b • p1‖ + ‖c • p2‖ := by linarith [norm_add_le (a • p0) (b • p1)]
      _ = a + b + c := by
          simp only [norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
            Real.norm_of_nonneg hc, norm_p0, norm_p1, norm_p2, mul_one]
      _ = 1 := hs
  exact lt_of_le_of_lt (measure_mono hsub) (isCompact_closedBall (0 : Plane) 1).measure_lt_top

lemma volume_region_eq (A : Placement) (s : Set Plane) :
    volume (A '' s) = ENNReal.ofReal |det2 A.linear.toLinearMap| * volume s := by
  have himg : A '' s = (fun y => -A 0 + y) ⁻¹' (A.linear.toLinearMap '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, hu, by rw [placement_apply A u]; abel⟩
    · rintro ⟨u, hu, h⟩
      refine ⟨u, hu, ?_⟩
      rw [placement_apply A u]
      have h1 : A 0 + (-A 0 + y) = A 0 + A.linear u := congrArg (fun z => A 0 + z) h.symm
      simpa [add_neg_cancel_left] using h1.symm
  rw [himg, measure_preimage_add, Measure.addHaar_image_linearMap, linear_det_eq_det2]

lemma volume_closedBall_scale {r : ℝ} (hr : 0 < r) :
    volume (Metric.closedBall (0 : Plane) r) =
      ENNReal.ofReal (r ^ 2) * volume (Metric.closedBall (0 : Plane) 1) := by
  let f : Plane →ₗ[ℝ] Plane := r • LinearMap.id
  have himg : Metric.closedBall (0 : Plane) r = f '' Metric.closedBall (0 : Plane) 1 := by
    ext y
    simp only [f, Set.mem_image, LinearMap.smul_apply, LinearMap.id_apply, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · intro hy
      refine ⟨r⁻¹ • y, ?_, by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_iff₀ hr).mpr (by linarith)
    · rintro ⟨u, hu, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      nlinarith
  rw [himg, Measure.addHaar_image_linearMap, linear_det_eq_det2]
  have hdet : det2 f = r ^ 2 := by
    simp only [det2, f, LinearMap.smul_apply, LinearMap.id_apply, PiLp.smul_apply, smul_eq_mul,
      e0_zero, e0_one, e1_zero, e1_one]
    ring
  rw [hdet, abs_of_pos (sq_pos_of_pos hr)]

lemma interval_cover_sum_le {ι : Type*} (F : Finset ι) (a b : ι → ℝ)
    (hab : ∀ i ∈ F, a i ≤ b i) :
    ∀ A B : ℝ, A ≤ B →
      (Set.Ioo A B ⊆ ⋃ i ∈ F, Set.Icc (a i) (b i)) →
      B - A ≤ ∑ i ∈ F, (b i - a i) := by
  classical
  induction hcard : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    intro A B hAB hcov
    by_cases hlt : A < B
    · let S_gt := F.filter (fun i => A < a i)
      obtain ⟨ε, hεpos, hεltB, hεlta⟩ : ∃ ε : ℝ, 0 < ε ∧ A + ε < B ∧
          ∀ i ∈ F, A < a i → A + ε < a i := by
        by_cases hne : S_gt.Nonempty
        · set m := (S_gt.image a).min' (hne.image a)
          have hm : A < m := by
            obtain ⟨i, hi, him⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image a))
            have hlt_i : A < a i := (Finset.mem_filter.mp hi).2
            change A < (S_gt.image a).min' (hne.image a)
            linarith
          refine ⟨min (B - A) (m - A) / 2, by positivity [sub_pos.mpr hlt, sub_pos.mpr hm], ?_, ?_⟩
          · linarith [min_le_left (B - A) (m - A), sub_pos.mpr hlt, sub_pos.mpr hm]
          · intro i hi hai
            have hmle : m ≤ a i := Finset.min'_le _ _ (Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨hi, hai⟩))
            linarith [min_le_right (B - A) (m - A), sub_pos.mpr hlt, sub_pos.mpr hm]
        · refine ⟨(B - A) / 2, by linarith, by linarith, ?_⟩
          intro i hi hai
          exact False.elim (hne ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩)
      have hxmem : A + ε ∈ ⋃ i ∈ F, Set.Icc (a i) (b i) := hcov ⟨by linarith, hεltB⟩
      simp only [Set.mem_iUnion, Set.mem_Icc] at hxmem
      obtain ⟨i, hiF, hai, hbi⟩ := hxmem
      have haiA : a i ≤ A := by
        by_contra hgt
        exact absurd hai (not_le.mpr (hεlta i hiF (not_le.mp hgt)))
      have hcard' : (F.erase i).card < n := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hiF
      have hrec := ih (F.erase i).card hcard' (F.erase i)
        (fun j hj => hab j (Finset.mem_of_mem_erase hj)) rfl (min B (b i)) B (min_le_left _ _) (by
          intro y hy
          have hyAB : y ∈ Set.Ioo A B := ⟨by linarith [hy.1, le_min hεltB.le hbi], hy.2⟩
          have hycov := hcov hyAB
          simp only [Set.mem_iUnion, Set.mem_Icc] at hycov ⊢
          obtain ⟨j, hjF, hj1, hj2⟩ := hycov
          refine ⟨j, Finset.mem_erase.mpr ⟨?_, hjF⟩, hj1, hj2⟩
          intro hji
          subst hji
          have : y ≤ min B (b j) := le_min hy.2.le hj2
          linarith [hy.1])
      rw [← Finset.add_sum_erase _ _ hiF]
      have hstep : min B (b i) - A ≤ b i - a i := by
        linarith [min_le_right B (b i)]
      linarith
    · have hBA : B - A = 0 := by linarith
      rw [hBA]
      exact Finset.sum_nonneg fun i hi => sub_nonneg.mpr (hab i hi)

lemma sOverlap_symm {I J : SInterval} (h : sOverlap I J) : sOverlap J I :=
  ⟨h.1.symm, by rw [max_comm, min_comm]; exact h.2⟩

lemma comp_sub_card_ge {ι : Type*} [DecidableEq ι] (I : ι → SInterval)
    (K : Finset ι) (hne : K.Nonempty)
    (hsame : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (I i).side = (I j).side →
      (I i).b ≤ (I j).a ∨ (I j).b ≤ (I i).a)
    (hconn : ∀ A B : Finset ι, A.Nonempty → B.Nonempty → A ∪ B = K → Disjoint A B →
      ∃ i ∈ A, ∃ j ∈ B, sOverlap (I i) (I j)) :
    K.card ≤ ((K.image (fun i => (I i).a) ∪ K.image (fun i => (I i).b)).filter
      (fun x => ∃ j ∈ K, (I j).a < x ∧ x < (I j).b)).card + 2 := by
  classical
  let Sub : Finset ℝ := (K.image (fun i => (I i).a) ∪ K.image (fun i => (I i).b)).filter
    (fun x => ∃ j ∈ K, (I j).a < x ∧ x < (I j).b)
  let xmin : ℝ := (K.image (fun i => (I i).a)).min' (hne.image (fun i => (I i).a))
  obtain ⟨imin, himinK, himin_eq⟩ :=
    Finset.mem_image.mp (Finset.min'_mem _ (hne.image (fun i => (I i).a)))
  have hxmin_le : ∀ i ∈ K, xmin ≤ (I i).a := fun i hi =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
  let K_min := K.filter (fun i => (I i).a = xmin)
  let K_gt := K.filter (fun i => xmin < (I i).a)
  have hpart : K.card = K_min.card + K_gt.card := by
    have hdisj : Disjoint K_min K_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by linarith
    have hunion : K_min ∪ K_gt = K := by
      ext i; simp only [K_min, K_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        rcases eq_or_lt_of_le (hxmin_le i hi) with h | h
        · exact Or.inl ⟨hi, h.symm⟩
        · exact Or.inr ⟨hi, h⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hmin_le2 : K_min.card ≤ 2 := by
    have hinj : Set.InjOn (fun i => (I i).side) (K_min : Set ι) := by
      intro i hi j hj hside
      by_contra hne_ij
      have hi' := Finset.mem_filter.mp hi
      have hj' := Finset.mem_filter.mp hj
      have hd := hsame i hi'.1 j hj'.1 hne_ij hside
      rcases hd with hd | hd <;> linarith [(I i).hab, (I j).hab, hi'.2, hj'.2]
    calc K_min.card = (K_min.image (fun i => (I i).side)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by decide
  have hgt_mem : ∀ i ∈ K_gt, (I i).a ∈ Sub := by
    intro i hi
    obtain ⟨hiK, higt⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hiK), ?_⟩
    by_contra hno
    push Not at hno
    let A := K.filter (fun j => (I j).b ≤ (I i).a)
    let B := K.filter (fun j => (I i).a ≤ (I j).a)
    have hA : A.Nonempty := by
      refine ⟨imin, Finset.mem_filter.mpr ⟨himinK, ?_⟩⟩
      by_contra hlt
      exact absurd (not_le.mp hlt) (not_lt.mpr (hno imin himinK (by linarith)))
    have hB : B.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hiK, le_rfl⟩⟩
    have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun j _ h1 h2 => by
      linarith [(I j).hab]
    have hAB_union : A ∪ B = K := by
      ext j; simp only [A, B, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hj
        by_cases hja : (I j).a < (I i).a
        · exact Or.inl ⟨hj, hno j hj hja⟩
        · exact Or.inr ⟨hj, not_lt.mp hja⟩
    obtain ⟨u, huA, v, hvB, huv⟩ := hconn A B hA hB hAB_union hAB_disj
    have hu := (Finset.mem_filter.mp huA).2
    have hv := (Finset.mem_filter.mp hvB).2
    have := huv.2
    have hmax : (I v).a ≤ max (I u).a (I v).a := le_max_right _ _
    have hmin : min (I u).b (I v).b ≤ (I u).b := min_le_left _ _
    linarith
  have hgt_inj : Set.InjOn (fun i => (I i).a) (K_gt : Set ι) := by
    intro i hi j hj heq
    by_contra hne_ij
    obtain ⟨hiK, _⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjK, _⟩ := Finset.mem_filter.mp hj
    have hside_ne : (I i).side ≠ (I j).side := by
      intro hs
      have hd := hsame i hiK j hjK hne_ij hs
      rcases hd with hd | hd <;> linarith [(I i).hab, (I j).hab]
    obtain ⟨k, hkK, hka, hkb⟩ := (Finset.mem_filter.mp (hgt_mem i hi)).2
    have hki : k ≠ i := fun h => by subst h; linarith
    have hkj : k ≠ j := fun h => by subst h; linarith
    by_cases hks : (I k).side = (I i).side
    · have hd := hsame k hkK i hiK hki hks
      rcases hd with hd | hd <;> linarith [(I i).hab]
    · have hks' : (I k).side = (I j).side := by
        cases h1 : (I k).side <;> cases h2 : (I i).side <;> cases h3 : (I j).side <;> simp_all
      have hd := hsame k hkK j hjK hkj hks'
      rcases hd with hd | hd <;> linarith [(I j).hab]
  have hgt_le : K_gt.card ≤ Sub.card := by
    calc K_gt.card = (K_gt.image (fun i => (I i).a)).card := (Finset.card_image_of_injOn hgt_inj).symm
      _ ≤ Sub.card := Finset.card_le_card (by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
          exact hgt_mem i hi)
  change K.card ≤ Sub.card + 2
  omega

lemma comp_uncovered_of_not_tight3 {ι : Type*} [DecidableEq ι] (I : ι → SInterval)
    (S K : Finset ι) (hKS : K ⊆ S) (hne : K.Nonempty)
    (hclosed : ∀ i ∈ K, ∀ j ∈ S, sOverlap (I i) (I j) → j ∈ K)
    (hsame : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (I i).side = (I j).side →
      (I i).b ≤ (I j).a ∨ (I j).b ≤ (I i).a)
    (hnoeq : ∀ i ∈ S, ∀ j ∈ S, (I i).side ≠ (I j).side → ¬ ((I i).a = (I j).a ∧ (I i).b = (I j).b))
    (hconn : ∀ A B : Finset ι, A.Nonempty → B.Nonempty → A ∪ B = K → Disjoint A B →
      ∃ i ∈ A, ∃ j ∈ B, sOverlap (I i) (I j))
    (hcard : K.card ≤ 3) (hnt : ¬ isTight3 I K) :
    ∃ i ∈ K, ∃ c d : ℝ, (I i).a ≤ c ∧ c < d ∧ d ≤ (I i).b ∧
      ∀ j ∈ S, (I j).side ≠ (I i).side → (I j).b ≤ c ∨ d ≤ (I j).a := by
  have hKcard_pos : 1 ≤ K.card := Finset.one_le_card.mpr hne
  have hcases : K.card = 1 ∨ K.card = 2 ∨ K.card = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    refine ⟨i, by simp, (I i).a, (I i).b, le_rfl, (I i).hab, le_rfl, ?_⟩
    intro j hjS hside
    by_contra hnot
    push Not at hnot
    have hov : sOverlap (I i) (I j) := ⟨hside.symm, lt_min (max_lt (I i).hab hnot.2) (max_lt hnot.1 (I j).hab)⟩
    have hjK : j ∈ ({i} : Finset ι) := hclosed i (by simp) j hjS hov
    rw [Finset.mem_singleton] at hjK
    exact hside (by rw [hjK])
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp h2
    have hov_ij : sOverlap (I i) (I j) := by
      obtain ⟨u, hu, v, hv, huv⟩ := hconn {i} {j} (by simp) (by simp) (by ext x; simp) (by simp [hij])
      rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; exact huv
    have hne_end : (I i).a ≠ (I j).a ∨ (I i).b ≠ (I j).b := by
      by_contra h; push Not at h
      exact hnoeq i (hKS (by simp)) j (hKS (by simp)) hov_ij.1 h
    have hnone_other_i : ∀ k ∈ S, (I k).side ≠ (I i).side → k ≠ j →
        (I k).b ≤ (I i).a ∨ (I i).b ≤ (I k).a := by
      intro k hkS hks hkj
      by_contra hnot; push Not at hnot
      have hov : sOverlap (I i) (I k) := ⟨hks.symm, lt_min (max_lt (I i).hab hnot.2) (max_lt hnot.1 (I k).hab)⟩
      have hkK : k ∈ ({i, j} : Finset ι) := hclosed i (by simp) k hkS hov
      rcases Finset.mem_insert.mp hkK with rfl | hk2
      · exact hks rfl
      · exact hkj (Finset.mem_singleton.mp hk2)
    have hnone_other_j : ∀ k ∈ S, (I k).side ≠ (I j).side → k ≠ i →
        (I k).b ≤ (I j).a ∨ (I j).b ≤ (I k).a := by
      intro k hkS hks hki
      by_contra hnot; push Not at hnot
      have hov : sOverlap (I j) (I k) := ⟨hks.symm, lt_min (max_lt (I j).hab hnot.2) (max_lt hnot.1 (I k).hab)⟩
      have hkK : k ∈ ({i, j} : Finset ι) := hclosed j (by simp) k hkS hov
      rcases Finset.mem_insert.mp hkK with rfl | hk2
      · exact hki rfl
      · exact hks (by rw [Finset.mem_singleton.mp hk2])
    rcases hne_end with ha | hb
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · refine ⟨i, by simp, (I i).a, min (I j).a (I i).b, le_rfl, lt_min hlt (I i).hab, min_le_right _ _, ?_⟩
        intro k hkS hks
        by_cases hkj : k = j
        · subst hkj; exact Or.inr (min_le_left _ _)
        · rcases hnone_other_i k hkS hks hkj with h | h
          · exact Or.inl h
          · exact Or.inr (le_trans (min_le_right _ _) h)
      · refine ⟨j, by simp, (I j).a, min (I i).a (I j).b, le_rfl, lt_min hgt (I j).hab, min_le_right _ _, ?_⟩
        intro k hkS hks
        by_cases hki : k = i
        · subst hki; exact Or.inr (min_le_left _ _)
        · rcases hnone_other_j k hkS hks hki with h | h
          · exact Or.inl h
          · exact Or.inr (le_trans (min_le_right _ _) h)
    · rcases lt_or_gt_of_ne hb with hlt | hgt
      · refine ⟨j, by simp, max (I j).a (I i).b, (I j).b, le_max_left _ _, max_lt (I j).hab hlt, le_rfl, ?_⟩
        intro k hkS hks
        by_cases hki : k = i
        · subst hki; exact Or.inl (le_max_right _ _)
        · rcases hnone_other_j k hkS hks hki with h | h
          · exact Or.inl (le_trans h (le_max_left _ _))
          · exact Or.inr h
      · refine ⟨i, by simp, max (I i).a (I j).b, (I i).b, le_max_left _ _, max_lt (I i).hab hgt, le_rfl, ?_⟩
        intro k hkS hks
        by_cases hkj : k = j
        · subst hkj; exact Or.inl (le_max_right _ _)
        · rcases hnone_other_i k hkS hks hkj with h | h
          · exact Or.inl (le_trans h (le_max_left _ _))
          · exact Or.inr h
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
    -- Two of x, y, z share a side and the third has the opposite side (by connectedness)
    obtain ⟨l, s₁, s₂, hKeq, hl1, hl2, h12, hs12, hls1, hord⟩ :
        ∃ l s₁ s₂ : ι, ({x, y, z} : Finset ι) = {l, s₁, s₂} ∧
          l ≠ s₁ ∧ l ≠ s₂ ∧ s₁ ≠ s₂ ∧
          (I s₁).side = (I s₂).side ∧ (I l).side ≠ (I s₁).side ∧
          (I s₁).b ≤ (I s₂).a := by
      have hall_same : ¬ ((I x).side = (I y).side ∧ (I y).side = (I z).side) := by
        rintro ⟨h1, h2⟩
        obtain ⟨u, hu, v, hv, huv⟩ := hconn {x} {y, z} (by simp) (by simp) (by ext w; simp [or_left_comm])
          (by simp [hxy, hxz])
        rw [Finset.mem_singleton] at hu; subst hu
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact huv.1 h1
        · rw [Finset.mem_singleton.mp hv2] at huv; exact huv.1 (h1.trans h2)
      have mk_ord : ∀ (l a b : ι), ({x, y, z} : Finset ι) = {l, a, b} →
          l ≠ a → l ≠ b → a ≠ b → (I a).side = (I b).side → (I l).side ≠ (I a).side →
          ∃ s₁ s₂ : ι, ({x, y, z} : Finset ι) = {l, s₁, s₂} ∧
            l ≠ s₁ ∧ l ≠ s₂ ∧ s₁ ≠ s₂ ∧ (I s₁).side = (I s₂).side ∧ (I l).side ≠ (I s₁).side ∧
            (I s₁).b ≤ (I s₂).a := by
        intro l a b heq hla hlb hab hsab hlsa
        rcases hsame a (hKS (heq ▸ by simp)) b (hKS (heq ▸ by simp)) hab hsab with h | h
        · exact ⟨a, b, heq, hla, hlb, hab, hsab, hlsa, h⟩
        · exact ⟨b, a, heq.trans (by ext w; simp [or_comm]), hlb, hla, hab.symm,
            hsab.symm, hsab ▸ hlsa, h⟩
      by_cases h1 : (I y).side = (I z).side
      · have h2 : (I x).side ≠ (I y).side := fun h => hall_same ⟨h, h1⟩
        obtain ⟨s₁, s₂, hr⟩ := mk_ord x y z rfl hxy hxz hyz h1 h2
        exact ⟨x, s₁, s₂, hr⟩
      · by_cases h2 : (I x).side = (I z).side
        · have h3' : (I y).side ≠ (I x).side := fun h => h1 (h.trans h2)
          obtain ⟨s₁, s₂, hr⟩ := mk_ord y x z (by ext w; simp [or_left_comm]) hxy.symm hyz hxz h2 h3'
          exact ⟨y, s₁, s₂, hr⟩
        · have h3' : (I x).side = (I y).side := by
            cases hx : (I x).side <;> cases hy : (I y).side <;> cases hz : (I z).side <;> simp_all
          have h4' : (I z).side ≠ (I x).side := fun h => h2 h.symm
          obtain ⟨s₁, s₂, hr⟩ := mk_ord z x y (by ext w; simp [or_left_comm, or_comm]) hxz.symm hyz.symm hxy h3' h4'
          exact ⟨z, s₁, s₂, hr⟩
    rw [hKeq] at hKS hclosed hconn hnt ⊢
    -- Both s₁ and s₂ must overlap l by connectedness
    have hov1 : sOverlap (I l) (I s₁) := by
      obtain ⟨u, hu, v, hv, huv⟩ := hconn {s₁} {l, s₂} (by simp) (by simp)
        (by ext w; simp) (by simp [hl1.symm, h12])
      rw [Finset.mem_singleton] at hu; subst hu
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact sOverlap_symm huv
      · rw [Finset.mem_singleton.mp hv2] at huv; exact False.elim (huv.1 hs12)
    have hov2 : sOverlap (I l) (I s₂) := by
      obtain ⟨u, hu, v, hv, huv⟩ := hconn {s₂} {l, s₁} (by simp) (by simp)
        (by ext w; simp [or_comm]) (by simp [hl2.symm, h12.symm])
      rw [Finset.mem_singleton] at hu; subst hu
      rcases Finset.mem_insert.mp hv with rfl | hv2
      · exact sOverlap_symm huv
      · rw [Finset.mem_singleton.mp hv2] at huv; exact False.elim (huv.1 hs12.symm)
    have hnone_l : ∀ k ∈ S, (I k).side ≠ (I l).side → k ≠ s₁ → k ≠ s₂ →
        (I k).b ≤ (I l).a ∨ (I l).b ≤ (I k).a := by
      intro k hkS hks hk1 hk2
      by_contra hnot; push Not at hnot
      have hov : sOverlap (I l) (I k) := ⟨hks.symm, lt_min (max_lt (I l).hab hnot.2) (max_lt hnot.1 (I k).hab)⟩
      have hkK : k ∈ ({l, s₁, s₂} : Finset ι) := hclosed l (by simp) k hkS hov
      rcases Finset.mem_insert.mp hkK with rfl | hk'
      · exact hks rfl
      · rcases Finset.mem_insert.mp hk' with rfl | hk''
        · exact hk1 rfl
        · exact hk2 (Finset.mem_singleton.mp hk'')
    have hnone_s : ∀ s ∈ ({s₁, s₂} : Finset ι), ∀ k ∈ S, (I k).side ≠ (I s).side → k ≠ l →
        (I k).b ≤ (I s).a ∨ (I s).b ≤ (I k).a := by
      intro s hs k hkS hks hkl
      have hsK : s ∈ ({l, s₁, s₂} : Finset ι) := by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · simp
        · rw [Finset.mem_singleton.mp hs']; simp
      by_contra hnot; push Not at hnot
      have hov : sOverlap (I s) (I k) := ⟨hks.symm, lt_min (max_lt (I s).hab hnot.2) (max_lt hnot.1 (I k).hab)⟩
      have hkK : k ∈ ({l, s₁, s₂} : Finset ι) := hclosed s hsK k hkS hov
      have hss : (I s).side = (I s₁).side := by
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · rfl
        · rw [Finset.mem_singleton.mp hs']; exact hs12.symm
      rcases Finset.mem_insert.mp hkK with rfl | hk'
      · exact hkl rfl
      · rcases Finset.mem_insert.mp hk' with rfl | hk''
        · exact hks hss.symm
        · rw [Finset.mem_singleton.mp hk''] at hks; exact hks (hs12.symm.trans hss.symm)
    have hbad : (I l).a ≠ (I s₁).a ∨ (I s₁).b < (I s₂).a ∨ (I s₂).b ≠ (I l).b := by
      by_contra h; push Not at h
      exact hnt ⟨l, s₁, s₂, rfl, hl1, hl2, h12, hs12, hls1, h.1, le_antisymm hord h.2.1, h.2.2⟩
    rcases hbad with ha | hgap | hb
    · rcases lt_or_gt_of_ne ha with hlt | hgt
      · refine ⟨l, by simp, (I l).a, min (I s₁).a (I l).b, le_rfl, lt_min hlt (I l).hab, min_le_right _ _, ?_⟩
        intro k hkS hks
        by_cases hk1 : k = s₁
        · subst hk1; exact Or.inr (min_le_left _ _)
        · by_cases hk2 : k = s₂
          · subst hk2; exact Or.inr (le_trans (min_le_left _ _) (le_trans (I s₁).hab.le hord))
          · rcases hnone_l k hkS hks hk1 hk2 with h | h
            · exact Or.inl h
            · exact Or.inr (le_trans (min_le_right _ _) h)
      · refine ⟨s₁, by simp, (I s₁).a, min (I l).a (I s₁).b, le_rfl, lt_min hgt (I s₁).hab, min_le_right _ _, ?_⟩
        intro k hkS hks
        by_cases hkl : k = l
        · subst hkl; exact Or.inr (min_le_left _ _)
        · rcases hnone_s s₁ (by simp) k hkS hks hkl with h | h
          · exact Or.inl h
          · exact Or.inr (le_trans (min_le_right _ _) h)
    · have hla_lt : (I l).a < (I s₁).b := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hov1.2 (min_le_right _ _))
      have hlb_gt : (I s₂).a < (I l).b := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hov2.2 (min_le_left _ _))
      refine ⟨l, by simp, (I s₁).b, (I s₂).a, hla_lt.le, hgap, hlb_gt.le, ?_⟩
      intro k hkS hks
      by_cases hk1 : k = s₁
      · subst hk1; exact Or.inl le_rfl
      · by_cases hk2 : k = s₂
        · subst hk2; exact Or.inr le_rfl
        · rcases hnone_l k hkS hks hk1 hk2 with h | h
          · exact Or.inl (le_trans h hla_lt.le)
          · exact Or.inr (le_trans hlb_gt.le h)
    · rcases lt_or_gt_of_ne hb with hlt | hgt
      · refine ⟨l, by simp, max (I l).a (I s₂).b, (I l).b, le_max_left _ _, max_lt (I l).hab hlt, le_rfl, ?_⟩
        intro k hkS hks
        by_cases hk1 : k = s₁
        · subst hk1; exact Or.inl (le_trans (le_trans hord (I s₂).hab.le) (le_max_right _ _))
        · by_cases hk2 : k = s₂
          · subst hk2; exact Or.inl (le_max_right _ _)
          · rcases hnone_l k hkS hks hk1 hk2 with h | h
            · exact Or.inl (le_trans h (le_max_left _ _))
            · exact Or.inr h
      · refine ⟨s₂, by simp, max (I s₂).a (I l).b, (I s₂).b, le_max_left _ _, max_lt (I s₂).hab hgt, le_rfl, ?_⟩
        intro k hkS hks
        by_cases hkl : k = l
        · subst hkl; exact Or.inl (le_max_right _ _)
        · rcases hnone_s s₂ (by simp) k hkS hks hkl with h | h
          · exact Or.inl (le_trans h (le_max_left _ _))
          · exact Or.inr h

lemma vert_mem_region (A : Placement) (k : Fin 3) : vert A k ∈ region A := by
  fin_cases k <;> exact ⟨_, subset_convexHull _ _ (by simp [refVertices_eq]), rfl⟩

lemma bary_vert (A : Placement) (i j : Fin 3) :
    bary (A.symm (vert A i)) j = if i = j then 1 else 0 := by
  have h := bary_ref_verts
  fin_cases i <;> fin_cases j <;> simp [vert, h]

lemma bary_eq_one_iff_vert (A : Placement) (x : Plane) (i : Fin 3)
    (hx : x ∈ region A) : bary (A.symm x) i = 1 ↔ x = vert A i := by
  constructor
  · intro h1
    have hb := (mem_region_iff_bary A x).mp hx
    have hsum := bary_sum (A.symm x)
    have hrec := bary_reconstruct (A.symm x)
    fin_cases i
    · have h0 : bary (A.symm x) 0 = 1 := h1
      have h10 : bary (A.symm x) 1 = 0 := by linarith [hb 1, hb 2]
      have h20 : bary (A.symm x) 2 = 0 := by linarith [hb 1, hb 2]
      have hs : A.symm x = p0 := by rw [← hrec, h0, h10, h20]; simp
      have := congrArg A hs; rw [A.apply_symm_apply] at this; exact this
    · have h0 : bary (A.symm x) 1 = 1 := h1
      have h10 : bary (A.symm x) 0 = 0 := by linarith [hb 0, hb 2]
      have h20 : bary (A.symm x) 2 = 0 := by linarith [hb 0, hb 2]
      have hs : A.symm x = p1 := by rw [← hrec, h0, h10, h20]; simp
      have := congrArg A hs; rw [A.apply_symm_apply] at this; exact this
    · have h0 : bary (A.symm x) 2 = 1 := h1
      have h10 : bary (A.symm x) 0 = 0 := by linarith [hb 0, hb 1]
      have h20 : bary (A.symm x) 1 = 0 := by linarith [hb 0, hb 1]
      have hs : A.symm x = p2 := by rw [← hrec, h0, h10, h20]; simp
      have := congrArg A hs; rw [A.apply_symm_apply] at this; exact this
  · rintro rfl; simp [bary_vert]

lemma relIntSide_subset_region (A : Placement) (i : Fin 3) : relIntSide A i ⊆ region A := by
  intro x ⟨h0, h1, h2⟩
  rw [mem_region_iff_bary]
  intro j
  fin_cases i <;> fin_cases j <;> first | exact h0.ge | exact h1.le | exact h2.le

lemma region_trichotomy (A : Placement) {x : Plane} (hx : x ∈ region A) :
    x ∈ interior (region A) ∨ (∃ i : Fin 3, x ∈ relIntSide A i) ∨ (∃ i : Fin 3, x = vert A i) := by
  have hb := (mem_region_iff_bary A x).mp hx
  have hsum := bary_sum (A.symm x)
  by_cases h0 : 0 < bary (A.symm x) 0
  · by_cases h1 : 0 < bary (A.symm x) 1
    · by_cases h2 : 0 < bary (A.symm x) 2
      · left; rw [mem_interior_region_iff_bary]; intro j; fin_cases j <;> assumption
      · right; left; exact ⟨2, le_antisymm (not_lt.mp h2) (hb 2), h0, h1⟩
    · have hb1 : bary (A.symm x) 1 = 0 := le_antisymm (not_lt.mp h1) (hb 1)
      by_cases h2 : 0 < bary (A.symm x) 2
      · right; left; exact ⟨1, hb1, h2, h0⟩
      · have hb2 : bary (A.symm x) 2 = 0 := le_antisymm (not_lt.mp h2) (hb 2)
        right; right; exact ⟨0, (bary_eq_one_iff_vert A x 0 hx).mp (by linarith)⟩
  · have hb0 : bary (A.symm x) 0 = 0 := le_antisymm (not_lt.mp h0) (hb 0)
    by_cases h1 : 0 < bary (A.symm x) 1
    · by_cases h2 : 0 < bary (A.symm x) 2
      · right; left; exact ⟨0, hb0, h1, h2⟩
      · have hb2 : bary (A.symm x) 2 = 0 := le_antisymm (not_lt.mp h2) (hb 2)
        right; right; exact ⟨1, (bary_eq_one_iff_vert A x 1 hx).mp (by linarith)⟩
    · have hb1 : bary (A.symm x) 1 = 0 := le_antisymm (not_lt.mp h1) (hb 1)
      right; right; exact ⟨2, (bary_eq_one_iff_vert A x 2 hx).mp (by linarith)⟩

lemma fin3_cyc (i : Fin 3) :
    (i = 0 ∧ i + 1 = 1 ∧ i + 2 = 2) ∨
    (i = 1 ∧ i + 1 = 2 ∧ i + 2 = 0) ∨
    (i = 2 ∧ i + 1 = 0 ∧ i + 2 = 1) := by
  fin_cases i <;> decide

lemma sideNormal_dot_ne_zero (A : Placement) (i : Fin 3) :
    inner ℝ (vert A i - sideEnd1 A i) (perpVec (sideDir A i)) ≠ 0 := by
  intro h
  have hd : 0 < dist (sideEnd1 A i) (sideEnd2 A i) := dist_pos.mpr (sideEnd_ne A i)
  have h1 : inner ℝ (vert A i - sideEnd1 A i) (perpVec (sideEnd2 A i - sideEnd1 A i)) = 0 := by
    have hsc : perpVec (sideDir A i) = (dist (sideEnd1 A i) (sideEnd2 A i))⁻¹ •
        perpVec (sideEnd2 A i - sideEnd1 A i) := by
      apply plane_ext
      · simp only [perpVec, sideDir, mkP_apply_zero, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      · simp only [perpVec, sideDir, mkP_apply_one, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hsc, inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hd.ne')
  have hdet : triArea (sideEnd1 A i) (sideEnd2 A i) (vert A i) = 0 := by
    unfold triArea
    rw [inner_eq] at h1
    simp only [perpVec, mkP_apply_zero, mkP_apply_one, PiLp.sub_apply] at h1
    have h2 : (sideEnd2 A i 0 - sideEnd1 A i 0) * (vert A i 1 - sideEnd1 A i 1) -
        (sideEnd2 A i 1 - sideEnd1 A i 1) * (vert A i 0 - sideEnd1 A i 0) = 0 := by linarith
    rw [h2]; simp
  have hpos : 0 < triArea (A p0) (A p1) (A p2) := by
    rw [triArea_region_eq]
    exact mul_pos (by positivity) (abs_pos.mpr (det2_linearEquiv_ne_zero A.linear))
  have hperm : triArea (sideEnd1 A i) (sideEnd2 A i) (vert A i) = triArea (A p0) (A p1) (A p2) := by
    rcases fin3_cyc i with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    · simp only [sideEnd1, sideEnd2, h1, h2, vert, triArea]; try (congr 1; congr 1; ring)
  linarith

lemma norm_sideNormal (A : Placement) (i : Fin 3) : ‖sideNormal A i‖ = 1 := by
  have hp : ‖perpVec (sideDir A i)‖ = 1 := by
    have h1 := norm_sideDir A i
    have hsq : ‖perpVec (sideDir A i)‖ ^ 2 = ‖sideDir A i‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq]; simp only [perpVec, mkP_apply_zero, mkP_apply_one]; ring
    rw [h1] at hsq
    nlinarith [norm_nonneg (perpVec (sideDir A i))]
  unfold sideNormal
  split_ifs
  · exact hp
  · rw [norm_neg]; exact hp

lemma inner_sideDir_sideNormal (A : Placement) (i : Fin 3) :
    inner ℝ (sideDir A i) (sideNormal A i) = 0 := by
  have hp : inner ℝ (sideDir A i) (perpVec (sideDir A i)) = 0 := by
    rw [inner_eq]; simp only [perpVec, mkP_apply_zero, mkP_apply_one]; ring
  unfold sideNormal
  split_ifs
  · exact hp
  · rw [inner_neg_right, hp, neg_zero]

lemma sideNormal_pos (A : Placement) (i : Fin 3) :
    0 < inner ℝ (vert A i - sideEnd1 A i) (sideNormal A i) := by
  have hne := sideNormal_dot_ne_zero A i
  unfold sideNormal
  split_ifs with h
  · exact h
  · rw [inner_neg_right]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hne)

lemma placement_bary_eq (A : Placement) (x : Plane) :
    x = bary (A.symm x) 0 • A p0 + bary (A.symm x) 1 • A p1 + bary (A.symm x) 2 • A p2 := by
  set a := bary (A.symm x) 0
  set b := bary (A.symm x) 1
  set c := bary (A.symm x) 2
  have hsum : a + b + c = 1 := bary_sum (A.symm x)
  have h1 : A (a • p0 + b • p1 + c • p2) = x := by
    rw [bary_reconstruct (A.symm x), A.apply_symm_apply]
  rw [← h1, placement_apply A (a • p0 + b • p1 + c • p2), placement_apply A p0,
    placement_apply A p1, placement_apply A p2, map_add, map_add, map_smul, map_smul, map_smul,
    smul_add, smul_add, smul_add]
  have h00 : A 0 = (a + b + c) • A 0 := by rw [hsum, one_smul]
  conv_lhs => rw [h00]
  rw [add_smul, add_smul]
  abel

lemma bary_eq_inner_normal (A : Placement) (i : Fin 3) (x : Plane) :
    bary (A.symm x) i =
      inner ℝ (x - sideEnd1 A i) (sideNormal A i) /
        inner ℝ (vert A i - sideEnd1 A i) (sideNormal A i) := by
  have hpos := sideNormal_pos A i
  have hsum := bary_sum (A.symm x)
  have hx_eq := placement_bary_eq A x
  have hx_sub : x - sideEnd1 A i =
      bary (A.symm x) i • (vert A i - sideEnd1 A i) +
      bary (A.symm x) (i + 2) • (sideEnd2 A i - sideEnd1 A i) := by
    have hs1 : sideEnd1 A i = (bary (A.symm x) 0 + bary (A.symm x) 1 + bary (A.symm x) 2) • sideEnd1 A i := by
      rw [hsum, one_smul]
    conv_lhs => rw [hx_eq, hs1]
    rcases fin3_cyc i with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
    · simp only [sideEnd1, sideEnd2, h1, h2, vert]
      module
  have hperp : inner ℝ (sideEnd2 A i - sideEnd1 A i) (sideNormal A i) = 0 := by
    have hd : 0 < dist (sideEnd1 A i) (sideEnd2 A i) := dist_pos.mpr (sideEnd_ne A i)
    have heq : sideEnd2 A i - sideEnd1 A i = dist (sideEnd1 A i) (sideEnd2 A i) • sideDir A i := by
      simp only [sideDir, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    rw [heq, inner_smul_left, inner_sideDir_sideNormal, mul_zero]
  rw [hx_sub, inner_add_left, inner_smul_left, inner_smul_left, hperp, mul_zero, add_zero]
  simp only [RCLike.conj_to_real]
  field_simp [hpos.ne']

lemma bary_eq_inner_normal_from (A : Placement) (i : Fin 3) {v : Plane}
    (hv : bary (A.symm v) i = 0) (x : Plane) :
    bary (A.symm x) i =
      inner ℝ (x - v) (sideNormal A i) /
        inner ℝ (vert A i - sideEnd1 A i) (sideNormal A i) := by
  have hpos := sideNormal_pos A i
  have hv0 := bary_eq_inner_normal A i v
  rw [hv, eq_comm, div_eq_zero_iff] at hv0
  have hv_inner : inner ℝ (v - sideEnd1 A i) (sideNormal A i) = 0 := hv0.resolve_right hpos.ne'
  rw [bary_eq_inner_normal A i x]
  congr 1
  have : x - sideEnd1 A i = (x - v) + (v - sideEnd1 A i) := by abel
  rw [this, inner_add_left, hv_inner, add_zero]

lemma relIntSide_halfDisk (A : Placement) (i : Fin 3) {v : Plane} (hv : v ∈ relIntSide A i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y : Plane, dist y v < δ →
      0 < inner ℝ (y - v) (sideNormal A i) → y ∈ interior (region A) := by
  have hcont : ∀ j : Fin 3, Continuous (fun y : Plane => bary (A.symm y) j) := fun j =>
    (bary_continuous j).comp (placement_isHomeomorph A).continuous_invFun
  have hU : IsOpen ({y : Plane | 0 < bary (A.symm y) (i + 1)} ∩
      {y : Plane | 0 < bary (A.symm y) (i + 2)}) :=
    (isOpen_lt continuous_const (hcont (i + 1))).inter (isOpen_lt continuous_const (hcont (i + 2)))
  have hvU : v ∈ ({y : Plane | 0 < bary (A.symm y) (i + 1)} ∩
      {y : Plane | 0 < bary (A.symm y) (i + 2)}) := ⟨hv.2.1, hv.2.2⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU v hvU
  refine ⟨δ, hδ, fun y hy hpos => ?_⟩
  have hyU := hball hy
  have hyi : 0 < bary (A.symm y) i := by
    rw [bary_eq_inner_normal_from A i hv.1 y]
    exact div_pos hpos (sideNormal_pos A i)
  rw [mem_interior_region_iff_bary]
  intro j
  fin_cases i <;> fin_cases j <;> first | exact hyi | exact hyU.1 | exact hyU.2

lemma not_mem_interior_of_disjoint {A B : Placement}
    (hdisj : Disjoint (interior (region A)) (interior (region B)))
    {x : Plane} (hxB : x ∈ region B) : x ∉ interior (region A) := by
  intro hxA
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hxA
  have hB0 : B 0 ∈ interior (region B) := by
    rw [mem_interior_region_iff_bary]
    intro j
    rw [B.symm_apply_apply]
    fin_cases j <;> norm_num [bary]
  have hB0_bary : ∀ j : Fin 3, bary (B.symm (B 0)) j = 1 / 3 := by
    intro j; rw [B.symm_apply_apply]; fin_cases j <;> norm_num [bary]
  have hx_bary := (mem_region_iff_bary B x).mp hxB
  let t : ℝ := min (1 / 2) (δ / (2 * (dist (B 0) x + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith [dist_nonneg (x := B 0) (y := x)]))
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let z : Plane := x + t • (B 0 - x)
  have hzB : z ∈ interior (region B) := by
    rw [mem_interior_region_iff_bary]
    intro j
    have haff := bary_affine B x (B 0 - x) t j
    rw [show x + (B 0 - x) = B 0 by abel] at haff
    change 0 < bary (B.symm (x + t • (B 0 - x))) j
    rw [haff, hB0_bary j]
    nlinarith only [ht0, ht1, hx_bary j]
  have hzA : z ∈ interior (region A) := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have : z - x = t • (B 0 - x) := by simp [z]
    rw [this, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
    have htle : t ≤ δ / (2 * (dist (B 0) x + 1)) := min_le_right _ _
    have hd1 : 0 < dist (B 0) x + 1 := by linarith only [dist_nonneg (x := B 0) (y := x)]
    have hmul := mul_le_mul_of_nonneg_right htle (dist_nonneg (x := B 0) (y := x))
    have hfrac : δ / (2 * (dist (B 0) x + 1)) * dist (B 0) x < δ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [hd1])]
      nlinarith only [hδ, dist_nonneg (x := B 0) (y := x)]
    linarith only [hmul, hfrac]
  exact Set.disjoint_left.mp hdisj hzA hzB

lemma relIntSide_other_le_zero {A B : Placement} {i : Fin 3} {v : Plane}
    (hdisj : Disjoint (interior (region A)) (interior (region B)))
    (hvA : v ∈ relIntSide A i) (hvB : v ∈ region B) :
    ∀ y ∈ region B, inner ℝ (y - v) (sideNormal A i) ≤ 0 := by
  intro y hyB
  by_contra hgt
  push Not at hgt
  obtain ⟨δ, hδ, hhalf⟩ := relIntSide_halfDisk A i hvA
  let t : ℝ := min (1 / 2) (δ / (2 * (dist y v + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ (by linarith [dist_nonneg (x := y) (y := v)]))
  have ht1 : t ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  let z : Plane := v + t • (y - v)
  have hzB : z ∈ region B := by
    rw [mem_region_iff_bary]
    intro j
    have haff := bary_affine B v (y - v) t j
    rw [show v + (y - v) = y by abel] at haff
    change 0 ≤ bary (B.symm (v + t • (y - v))) j
    rw [haff]
    nlinarith only [ht0, ht1, (mem_region_iff_bary B v).mp hvB j, (mem_region_iff_bary B y).mp hyB j]
  have hzA : z ∈ interior (region A) := by
    apply hhalf z
    · rw [dist_eq_norm]
      have : z - v = t • (y - v) := by simp [z]
      rw [this, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm]
      have htle : t ≤ δ / (2 * (dist y v + 1)) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right htle (dist_nonneg (x := y) (y := v))
      have hfrac : δ / (2 * (dist y v + 1)) * dist y v < δ := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [dist_nonneg (x := y) (y := v)])]
        nlinarith only [hδ, dist_nonneg (x := y) (y := v)]
      linarith only [hmul, hfrac]
    · have : z - v = t • (y - v) := by simp [z]
      rw [this, inner_smul_left]; simp only [RCLike.conj_to_real]
      exact mul_pos ht0 hgt
  exact not_mem_interior_of_disjoint hdisj hzB hzA

lemma ortho_unit_decomp {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : inner ℝ u n = 0) :
    (n = perpVec u ∨ n = -perpVec u) ∧ ∀ w : Plane, w = inner ℝ w u • u + inner ℝ w n • n := by
  have hu' : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by rw [← norm_sq_eq, hu]; norm_num
  have hn' : (n 0) ^ 2 + (n 1) ^ 2 = 1 := by rw [← norm_sq_eq, hn]; norm_num
  rw [inner_eq] at hun
  have hdet_sq : (u 0 * n 1 - u 1 * n 0) ^ 2 = 1 := by
    linear_combination ((n 0) ^ 2 + (n 1) ^ 2) * hu' + hn' - (u 0 * n 0 + u 1 * n 1) * hun
  have hpm : n = perpVec u ∨ n = -perpVec u := by
    rcases sq_eq_one_iff.mp hdet_sq with h1 | hm1
    · left; apply plane_ext
      · change n 0 = -u 1
        linear_combination -n 0 * hu' + u 0 * hun - u 1 * h1
      · change n 1 = u 0
        linear_combination -n 1 * hu' + u 1 * hun + u 0 * h1
    · right; apply plane_ext
      · change n 0 = -(-u 1)
        linear_combination -n 0 * hu' + u 0 * hun - u 1 * hm1
      · change n 1 = -u 0
        linear_combination -n 1 * hu' + u 1 * hun + u 0 * hm1
  refine ⟨hpm, fun w => ?_⟩
  rcases hpm with rfl | rfl
  · apply plane_ext <;> simp only [inner_eq, perpVec, mkP_apply_zero, mkP_apply_one,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linear_combination -(w 0) * hu'
    · linear_combination -(w 1) * hu'
  · apply plane_ext <;> simp only [inner_eq, perpVec, mkP_apply_zero, mkP_apply_one,
      PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    · linear_combination -(w 0) * hu'
    · linear_combination -(w 1) * hu'

lemma two_relIntSide_opposite_normals {A B : Placement} {i j : Fin 3} {v : Plane}
    (hdisj : Disjoint (interior (region A)) (interior (region B)))
    (hvA : v ∈ relIntSide A i) (hvB : v ∈ relIntSide B j) :
    sideNormal B j = -sideNormal A i := by
  have hle := relIntSide_other_le_zero hdisj hvA (relIntSide_subset_region B j hvB)
  obtain ⟨δ, hδ, hhalfB⟩ := relIntSide_halfDisk B j hvB
  have himp : ∀ w : Plane, 0 < inner ℝ w (sideNormal B j) → inner ℝ w (sideNormal A i) ≤ 0 := by
    intro w hw
    let t : ℝ := δ / (2 * (‖w‖ + 1))
    have ht : 0 < t := div_pos hδ (by linarith [norm_nonneg w])
    have hyB : v + t • w ∈ interior (region B) := by
      apply hhalfB (v + t • w)
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
        have : δ / (2 * (‖w‖ + 1)) * ‖w‖ < δ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [norm_nonneg w])]
          nlinarith only [hδ, norm_nonneg w]
        exact this
      · rw [add_sub_cancel_left, inner_smul_left]; simp only [RCLike.conj_to_real]
        exact mul_pos ht hw
    have h1 := hle (v + t • w) (interior_subset hyB)
    rw [add_sub_cancel_left, inner_smul_left] at h1
    simp only [RCLike.conj_to_real] at h1
    exact nonpos_of_mul_nonpos_right h1 ht
  have horth : inner ℝ (sideDir B j) (sideNormal A i) = 0 := by
    by_contra hne
    let c := inner ℝ (sideDir B j) (sideNormal A i)
    let r : ℝ := (|inner ℝ (sideNormal B j) (sideNormal A i)| + 1) / c
    let w : Plane := sideNormal B j + r • sideDir B j
    have hwB : 0 < inner ℝ w (sideNormal B j) := by
      rw [inner_add_left, inner_smul_left, inner_sideDir_sideNormal, real_inner_self_eq_norm_sq,
        norm_sideNormal]
      norm_num
    have hwA := himp w hwB
    rw [inner_add_left, inner_smul_left] at hwA
    simp only [RCLike.conj_to_real] at hwA
    have hrc : r * c = |inner ℝ (sideNormal B j) (sideNormal A i)| + 1 := div_mul_cancel₀ _ hne
    change inner ℝ (sideNormal B j) (sideNormal A i) + r * c ≤ 0 at hwA
    rw [hrc] at hwA
    linarith [neg_abs_le (inner ℝ (sideNormal B j) (sideNormal A i))]
  have hneg : inner ℝ (sideNormal B j) (sideNormal A i) ≤ 0 := by
    apply himp (sideNormal B j)
    rw [real_inner_self_eq_norm_sq, norm_sideNormal]; norm_num
  have hdec := (ortho_unit_decomp (norm_sideDir B j) (norm_sideNormal B j)
    (inner_sideDir_sideNormal B j)).2 (sideNormal A i)
  rw [real_inner_comm] at horth
  rw [horth, zero_smul, zero_add] at hdec
  have hsq : inner ℝ (sideNormal A i) (sideNormal B j) ^ 2 = 1 := by
    have h1 : ‖inner ℝ (sideNormal A i) (sideNormal B j) • sideNormal B j‖ = 1 := by
      rw [← hdec, norm_sideNormal]
    rw [norm_smul, norm_sideNormal, mul_one, Real.norm_eq_abs] at h1
    rw [← sq_abs, h1]; norm_num
  rw [real_inner_comm] at hneg
  have hdot : inner ℝ (sideNormal A i) (sideNormal B j) = -1 := by nlinarith only [hsq, hneg]
  rw [hdot, neg_one_smul] at hdec
  rw [hdec, neg_neg]

lemma subdividing_forces_vertex {A B C : Placement} {i k : Fin 3} {v : Plane}
    (hAB : Disjoint (interior (region A)) (interior (region B)))
    (hBC : B = C ∨ Disjoint (interior (region B)) (interior (region C)))
    (hAC : Disjoint (interior (region A)) (interior (region C)))
    (hvA : v ∈ relIntSide A i) (hvC : v = vert C k) (hvB : v ∈ region B) :
    ∃ m : Fin 3, v = vert B m := by
  rcases region_trichotomy B hvB with hint | ⟨j, hside⟩ | hv
  · exact False.elim (not_mem_interior_of_disjoint hAB.symm (relIntSide_subset_region A i hvA) hint)
  · rcases hBC with rfl | hBC'
    · have hk1 := (bary_eq_one_iff_vert B v k hvB).mpr hvC
      have h0 := hside.1; have h1 := hside.2.1; have h2 := hside.2.2
      have hsum := bary_sum (B.symm v)
      rcases fin3_cyc j with ⟨rfl, hj1, hj2⟩ | ⟨rfl, hj1, hj2⟩ | ⟨rfl, hj1, hj2⟩ <;>
      · rw [hj1] at h1; rw [hj2] at h2
        rcases fin3_cyc k with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> linarith
    · have hopp := two_relIntSide_opposite_normals hAB hvA hside
      have hC_leA := relIntSide_other_le_zero hAC hvA (hvC ▸ vert_mem_region C k)
      have hC_leB := relIntSide_other_le_zero hBC' hside (hvC ▸ vert_mem_region C k)
      -- All points of region C have inner (y - v) (sideNormal A i) = 0!
      have hC_zero : ∀ y ∈ region C, inner ℝ (y - v) (sideNormal A i) = 0 := by
        intro y hy
        have h1 := hC_leA y hy
        have h2 := hC_leB y hy
        rw [hopp, inner_neg_right] at h2
        linarith
      -- Contradiction: C 0 ∈ interior (region C) has a ball inside region C!
      have hC0 : C 0 ∈ interior (region C) := by
        rw [mem_interior_region_iff_bary]; intro m; rw [C.symm_apply_apply]; fin_cases m <;> norm_num [bary]
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hC0)
      have hmem1 : C 0 ∈ region C := interior_subset hC0
      have hmem2 : C 0 + (δ / 2) • sideNormal A i ∈ region C := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith), norm_sideNormal, mul_one]
        linarith
      have hz1 := hC_zero _ hmem1
      have hz2 := hC_zero _ hmem2
      have hdiff : C 0 + (δ / 2) • sideNormal A i - v = (C 0 - v) + (δ / 2) • sideNormal A i := by abel
      rw [hdiff, inner_add_left, hz1, zero_add, inner_smul_left, real_inner_self_eq_norm_sq,
        norm_sideNormal] at hz2
      simp only [RCLike.conj_to_real] at hz2
      linarith
  · exact hv

lemma vertAngle_sum_eq_pi (A : Placement) :
    vertAngle A 0 + vertAngle A 1 + vertAngle A 2 = Real.pi := by
  have hne : vert A 1 ≠ vert A 0 := fun h => by have := vert_inj A h; simp at this
  have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (vert A 2) hne
  have hsymm0 : EuclideanGeometry.angle (vert A 2) (vert A 0) (vert A 1) = vertAngle A 0 := by
    unfold vertAngle; rw [EuclideanGeometry.angle_comm]; rfl
  have hsymm1 : EuclideanGeometry.angle (vert A 0) (vert A 1) (vert A 2) = vertAngle A 1 := by
    unfold vertAngle; rw [EuclideanGeometry.angle_comm]; rfl
  have hsymm2 : EuclideanGeometry.angle (vert A 1) (vert A 2) (vert A 0) = vertAngle A 2 := by
    unfold vertAngle; rw [EuclideanGeometry.angle_comm]; rfl
  linarith

lemma norm_hemiRay {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : inner ℝ u n = 0) (θ : ℝ) :
    ‖hemiRay u n θ‖ = 1 := by
  have hsq : ‖hemiRay u n θ‖ ^ 2 = 1 := by
    rw [hemiRay, norm_sub_sq_real, norm_smul, norm_smul, hu, hn, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      hun, mul_zero, mul_zero]
    simp only [mul_zero, sub_zero]
    linarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (hemiRay u n θ)]

lemma hemiRay_repr {u n w : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : inner ℝ u n = 0)
    (hw : ‖w‖ = 1) (hwn : inner ℝ w n ≤ 0) :
    let θ := Real.arccos (inner ℝ w u)
    0 ≤ θ ∧ θ ≤ Real.pi ∧ w = hemiRay u n θ := by
  have hc_abs : |inner ℝ w u| ≤ 1 := by
    have h := abs_real_inner_le_norm w u; rw [hw, hu, mul_one] at h; exact h
  have hc_le : -1 ≤ inner ℝ w u ∧ inner ℝ w u ≤ 1 := abs_le.mp hc_abs
  refine ⟨Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
  have hcos : Real.cos (Real.arccos (inner ℝ w u)) = inner ℝ w u :=
    Real.cos_arccos hc_le.1 hc_le.2
  have hsin_nonneg : 0 ≤ Real.sin (Real.arccos (inner ℝ w u)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
  have hdecomp : w = (inner ℝ w u) • u + (inner ℝ w n) • n := (ortho_unit_decomp hu hn hun).2 w
  have hpyth : (inner ℝ w u) ^ 2 + (inner ℝ w n) ^ 2 = 1 := by
    have h1 : ‖(inner ℝ w u) • u + (inner ℝ w n) • n‖ ^ 2 = 1 := by rw [← hdecomp, hw]; norm_num
    rw [norm_add_sq_real, norm_smul, norm_smul, hu, hn, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, inner_smul_left, inner_smul_right,
      hun, mul_zero, mul_zero] at h1
    linarith
  have hsin_sq : Real.sin (Real.arccos (inner ℝ w u)) ^ 2 = (inner ℝ w n) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (Real.arccos (inner ℝ w u))
    rw [hcos] at this; linarith
  have hsin_eq : Real.sin (Real.arccos (inner ℝ w u)) = -inner ℝ w n := by
    nlinarith
  rw [hemiRay, hcos, hsin_eq, neg_smul, sub_neg_eq_add]
  exact hdecomp

lemma inner_hemiRay {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : inner ℝ u n = 0) (α β : ℝ) :
    inner ℝ (hemiRay u n α) (hemiRay u n β) = Real.cos (α - β) := by
  have hnu : inner ℝ n u = 0 := by rw [real_inner_comm]; exact hun
  rw [hemiRay, hemiRay, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hn, hun, hnu]
  simp only [RCLike.conj_to_real, one_pow, mul_one, mul_zero, sub_zero, zero_sub, sub_neg_eq_add]
  rw [Real.cos_sub]

lemma hemiRay_cone_mem {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : inner ℝ u n = 0)
    {a b θ c₁ c₂ r : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbπ : b ≤ Real.pi)
    (hθ0 : 0 < θ) (hθπ : θ < Real.pi) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hr : 0 < r)
    (heq : r • hemiRay u n θ = c₁ • hemiRay u n a + c₂ • hemiRay u n b) :
    a ≤ θ ∧ θ ≤ b := by
  have hnu : inner ℝ n u = 0 := by rw [real_inner_comm]; exact hun
  have hcross : ∀ α β : ℝ,
      inner ℝ (hemiRay u n β) (Real.sin α • u + Real.cos α • n) = Real.sin (α - β) := by
    intro α β
    rw [hemiRay, inner_sub_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu, hn, hun, hnu]
    simp only [RCLike.conj_to_real, one_pow, mul_one, mul_zero, add_zero, zero_add]
    rw [Real.sin_sub]; ring
  constructor
  · have h1 := congrArg (fun x => inner ℝ x (Real.sin a • u + Real.cos a • n)) heq
    rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
      hcross a θ, hcross a a, hcross a b] at h1
    simp only [RCLike.conj_to_real, sub_self, Real.sin_zero, mul_zero, zero_add] at h1
    have hsin_ba : 0 ≤ Real.sin (b - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hsin_ab : Real.sin (a - b) ≤ 0 := by rw [show a - b = -(b - a) by ring, Real.sin_neg]; linarith
    have hle0 : r * Real.sin (a - θ) ≤ 0 := by rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos hc₂ hsin_ab
    have hsin_ge : 0 ≤ Real.sin (θ - a) := by
      have : Real.sin (a - θ) ≤ 0 := nonpos_of_mul_nonpos_right hle0 hr
      rw [show θ - a = -(a - θ) by ring, Real.sin_neg]; linarith
    by_contra hlt
    have hneg : Real.sin (a - θ) > 0 :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show θ - a = -(a - θ) by ring, Real.sin_neg] at hsin_ge
    linarith
  · have h1 := congrArg (fun x => inner ℝ x (Real.sin b • u + Real.cos b • n)) heq
    rw [inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left,
      hcross b θ, hcross b a, hcross b b] at h1
    simp only [RCLike.conj_to_real, sub_self, Real.sin_zero, mul_zero, add_zero] at h1
    have hsin_ba : 0 ≤ Real.sin (b - a) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hge0 : 0 ≤ r * Real.sin (b - θ) := by rw [h1]; exact mul_nonneg hc₁ hsin_ba
    have hsin_ge : 0 ≤ Real.sin (b - θ) := nonneg_of_mul_nonneg_right hge0 hr
    by_contra hlt
    have hpos : 0 < Real.sin (θ - b) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show b - θ = -(θ - b) by ring, Real.sin_neg] at hsin_ge
    linarith

lemma vertex_sector_interval {A : Placement} {k : Fin 3} {u n : Plane}
    (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : inner ℝ u n = 0)
    (hle : ∀ y ∈ region A, inner ℝ (y - vert A k) n ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ Real.pi ∧
      b - a = vertAngle A k ∧
      (∀ θ r : ℝ, 0 < θ → θ < Real.pi → 0 < r →
        vert A k + r • hemiRay u n θ ∈ region A → a ≤ θ ∧ θ ≤ b) ∧
      (a = 0 → ∃ d : ℝ, 0 < d ∧
        (vert A (k + 1) = vert A k + d • u ∨ vert A (k + 2) = vert A k + d • u)) := by
  have hd1 : 0 < dist (vert A (k + 1)) (vert A k) :=
    dist_pos.mpr (fun h => by have := vert_inj A h; fin_cases k <;> simp at this)
  have hd2 : 0 < dist (vert A (k + 2)) (vert A k) :=
    dist_pos.mpr (fun h => by have := vert_inj A h; fin_cases k <;> simp at this)
  set d1 := dist (vert A (k + 1)) (vert A k)
  set d2 := dist (vert A (k + 2)) (vert A k)
  set w1 : Plane := d1⁻¹ • (vert A (k + 1) - vert A k)
  set w2 : Plane := d2⁻¹ • (vert A (k + 2) - vert A k)
  have hw1 : ‖w1‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd1.le), ← dist_eq_norm, inv_mul_cancel₀ hd1.ne']
  have hw2 : ‖w2‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd2.le), ← dist_eq_norm, inv_mul_cancel₀ hd2.ne']
  have hv1_eq : vert A (k + 1) - vert A k = d1 • w1 := by
    change vert A (k + 1) - vert A k = d1 • (d1⁻¹ • (vert A (k + 1) - vert A k))
    rw [smul_smul, mul_inv_cancel₀ hd1.ne', one_smul]
  have hv2_eq : vert A (k + 2) - vert A k = d2 • w2 := by
    change vert A (k + 2) - vert A k = d2 • (d2⁻¹ • (vert A (k + 2) - vert A k))
    rw [smul_smul, mul_inv_cancel₀ hd2.ne', one_smul]
  have hw1n : inner ℝ w1 n ≤ 0 := by
    rw [inner_smul_left]; simp only [RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd1.le) (hle _ (vert_mem_region A (k + 1)))
  have hw2n : inner ℝ w2 n ≤ 0 := by
    rw [inner_smul_left]; simp only [RCLike.conj_to_real]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hd2.le) (hle _ (vert_mem_region A (k + 2)))
  obtain ⟨hθ1_0, hθ1_π, hw1_eq⟩ := hemiRay_repr hu hn hun hw1 hw1n
  obtain ⟨hθ2_0, hθ2_π, hw2_eq⟩ := hemiRay_repr hu hn hun hw2 hw2n
  set θ1 := Real.arccos (inner ℝ w1 u)
  set θ2 := Real.arccos (inner ℝ w2 u)
  refine ⟨min θ1 θ2, max θ1 θ2, le_min hθ1_0 hθ2_0, min_le_max, max_le hθ1_π hθ2_π, ?_, ?_, ?_⟩
  · -- max θ1 θ2 - min θ1 θ2 = vertAngle A k
    unfold vertAngle EuclideanGeometry.angle InnerProductGeometry.angle
    simp only [vsub_eq_sub]
    have hinner : inner ℝ (vert A (k + 1) - vert A k) (vert A (k + 2) - vert A k) /
        (‖vert A (k + 1) - vert A k‖ * ‖vert A (k + 2) - vert A k‖) =
        Real.cos (max θ1 θ2 - min θ1 θ2) := by
      have hnd1 : ‖vert A (k + 1) - vert A k‖ = d1 := (dist_eq_norm _ _).symm
      have hnd2 : ‖vert A (k + 2) - vert A k‖ = d2 := (dist_eq_norm _ _).symm
      rw [hnd1, hnd2, hv1_eq, hv2_eq, inner_smul_left, inner_smul_right]
      simp only [RCLike.conj_to_real]
      have hdiv : d1 * (d2 * inner ℝ w1 w2) / (d1 * d2) = inner ℝ w1 w2 := by
        field_simp [hd1.ne', hd2.ne']
      rw [hdiv, hw1_eq, hw2_eq, inner_hemiRay hu hn hun θ1 θ2]
      rcases le_total θ1 θ2 with hle12 | hle21
      · rw [max_eq_right hle12, min_eq_left hle12, ← Real.cos_neg (θ1 - θ2)]; ring_nf
      · rw [max_eq_left hle21, min_eq_right hle21]
    rw [hinner, Real.arccos_cos (sub_nonneg.mpr min_le_max) (by linarith [max_le hθ1_π hθ2_π, le_min hθ1_0 hθ2_0])]
  · intro θ r hθ0 hθπ hr hmem
    let y := vert A k + r • hemiRay u n θ
    have hb := (mem_region_iff_bary A y).mp hmem
    have hsum := bary_sum (A.symm y)
    have hy_eq := placement_bary_eq A y
    have hy_sub : r • hemiRay u n θ =
        (bary (A.symm y) (k + 1) * d1) • w1 + (bary (A.symm y) (k + 2) * d2) • w2 := by
      rw [mul_smul, mul_smul, ← hv1_eq, ← hv2_eq]
      have hvk : vert A k = (bary (A.symm y) 0 + bary (A.symm y) 1 + bary (A.symm y) 2) • vert A k := by
        rw [hsum, one_smul]
      have hlhs : r • hemiRay u n θ = y - vert A k := by simp [y]
      rw [hlhs]
      conv_lhs => rw [hy_eq, hvk]
      rcases fin3_cyc k with ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk1, hk2⟩ <;>
      · simp only [hk1, hk2, vert]
        module
    rcases le_total θ1 θ2 with hle12 | hle21
    · rw [min_eq_left hle12, max_eq_right hle12]
      exact hemiRay_cone_mem hu hn hun hθ1_0 hle12 hθ2_π hθ0 hθπ
        (mul_nonneg (hb (k + 1)) hd1.le) (mul_nonneg (hb (k + 2)) hd2.le) hr
        (by rw [← hw1_eq, ← hw2_eq]; exact hy_sub)
    · rw [min_eq_right hle21, max_eq_left hle21]
      exact hemiRay_cone_mem hu hn hun hθ2_0 hle21 hθ1_π hθ0 hθπ
        (mul_nonneg (hb (k + 2)) hd2.le) (mul_nonneg (hb (k + 1)) hd1.le) hr
        (by rw [← hw1_eq, ← hw2_eq, add_comm]; exact hy_sub)
  · intro hmin0
    rcases min_eq_iff.mp hmin0 with ⟨h1, _⟩ | ⟨h2, _⟩
    · refine ⟨d1, hd1, Or.inl ?_⟩
      have hw1u : w1 = u := by rw [hw1_eq, h1, hemiRay, Real.cos_zero, Real.sin_zero]; simp
      have hv1 : vert A (k + 1) - vert A k = d1 • u := by rw [hv1_eq, hw1u]
      rw [← hv1]; abel
    · refine ⟨d2, hd2, Or.inr ?_⟩
      have hw2u : w2 = u := by rw [hw2_eq, h2, hemiRay, Real.cos_zero, Real.sin_zero]; simp
      have hv2 : vert A (k + 2) - vert A k = d2 • u := by rw [hv2_eq, hw2u]
      rw [← hv2]; abel

lemma relIntSide_ne_vert (A : Placement) {i k : Fin 3} {v : Plane}
    (hv : v ∈ relIntSide A i) : v ≠ vert A k := by
  intro heq
  have h1 := (bary_eq_one_iff_vert A v k (relIntSide_subset_region A i hv)).mpr heq
  have hsum := bary_sum (A.symm v)
  have h0 := hv.1; have h2 := hv.2.1; have h3 := hv.2.2
  rcases fin3_cyc i with ⟨rfl, hi1, hi2⟩ | ⟨rfl, hi1, hi2⟩ | ⟨rfl, hi1, hi2⟩ <;>
  · rw [hi1] at h2; rw [hi2] at h3
    rcases fin3_cyc k with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> linarith

lemma relIntSide_unique_idx (A : Placement) {i j : Fin 3} {v : Plane}
    (hi : v ∈ relIntSide A i) (hj : v ∈ relIntSide A j) : i = j := by
  have hi0 := hi.1; have hi1 := hi.2.1; have hi2 := hi.2.2
  have hj0 := hj.1
  rcases fin3_cyc i with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;>
  · rw [h1] at hi1; rw [h2] at hi2
    rcases fin3_cyc j with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> first | rfl | linarith

lemma isClosed_biUnion_finset_aux {α : Type*} (S : Finset α) (f : α → Set Plane)
    (hf : ∀ a ∈ S, IsClosed (f a)) : IsClosed (⋃ a ∈ S, f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
      ext y; simp
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).union
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

lemma exists_avoid_dist {T_all : Finset Region} {A : Region → Placement}
    (hA : ∀ T ∈ T_all, region (A T) = T) {v : Plane} {D : ℝ} (hD : 0 < D) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ D ∧
      ∀ T ∈ T_all, v ∉ T → ∀ y : Plane, dist y v < ε → y ∉ T := by
  classical
  let Away := T_all.filter (fun T => v ∉ T)
  have hcl : IsClosed (⋃ T ∈ Away, T) :=
    isClosed_biUnion_finset_aux Away id fun T hT => by
      have hTT := (Finset.mem_filter.mp hT).1
      rw [← hA T hTT]
      exact isClosed_region (A T)
  have hv_mem : v ∈ (⋃ T ∈ Away, T)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro T hT
    exact (Finset.mem_filter.mp hT).2
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl v hv_mem
  refine ⟨min D δ, lt_min hD hδ, min_le_left _ _, ?_⟩
  intro T hT hvT y hy hyT
  have hy_in : y ∈ Metric.ball v δ := lt_of_lt_of_le hy (min_le_right _ _)
  have hy_compl := hball hy_in
  simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hy_compl
  exact hy_compl T (Finset.mem_filter.mpr ⟨hT, hvT⟩) hyT

lemma card_Vsub_le_card_T {tiles : Set Region} (hTile : Tiling tiles)
    {A : Region → Placement} (hA : ∀ T ∈ tiles, region (A T) = T)
    {D R : ℝ} (hD : 0 < D)
    {T_all : Finset Region}
    (hT_mem : ∀ T, T ∈ T_all ↔ T ∈ tiles ∧ (T ∩ Metric.closedBall (0 : Plane) R).Nonempty)
    {V_sub : Finset Plane}
    (hV_sub : ∀ v ∈ V_sub,
      v ∈ Metric.closedBall (0 : Plane) (R - D) ∧
      (∃ T₁ ∈ T_all, ∃ k₁ : Fin 3, v = vert (A T₁) k₁) ∧
      (∃ T₀ ∈ T_all, ∃ i₀ : Fin 3, v ∈ relIntSide (A T₀) i₀)) :
    V_sub.card ≤ T_all.card := by
  classical
  have hT_sub : ∀ T ∈ T_all, T ∈ tiles := fun T hT => ((hT_mem T).mp hT).1
  have hT_A : ∀ T ∈ T_all, region (A T) = T := fun T hT => hA T (hT_sub T hT)
  have hpi_v : ∀ v ∈ V_sub,
      Real.pi ≤ ∑ T ∈ T_all, ∑ k : Fin 3, if vert (A T) k = v then vertAngle (A T) k else 0 := by
    intro v hv
    obtain ⟨hv_ball, ⟨T₁, hT₁, k₁, hv_vert⟩, ⟨T₀, hT₀, i₀, hv_side⟩⟩ := hV_sub v hv
    have hT1_ne : T₁ ≠ T₀ := by
      intro heq; subst heq
      exact relIntSide_ne_vert (A T₁) hv_side hv_vert
    let F := T_all.filter (fun T => T ≠ T₀ ∧ v ∈ T)
    have hF_vert : ∀ T ∈ F, ∃ k : Fin 3, v = vert (A T) k ∧
        ∀ y ∈ region (A T), inner ℝ (y - v) (sideNormal (A T₀) i₀) ≤ 0 := by
      intro T hT
      obtain ⟨hTT, hTne, hvT⟩ := Finset.mem_filter.mp hT
      have hdisj0T : Disjoint (interior (region (A T₀))) (interior (region (A T))) := by
        rw [hT_A T₀ hT₀, hT_A T hTT]; exact hTile.2.2 T₀ (hT_sub T₀ hT₀) T (hT_sub T hTT) hTne.symm
      have hdisj01 : Disjoint (interior (region (A T₀))) (interior (region (A T₁))) := by
        rw [hT_A T₀ hT₀, hT_A T₁ hT₁]; exact hTile.2.2 T₀ (hT_sub T₀ hT₀) T₁ (hT_sub T₁ hT₁) hT1_ne.symm
      have hT1_or : A T = A T₁ ∨ Disjoint (interior (region (A T))) (interior (region (A T₁))) := by
        by_cases heq : T = T₁
        · left; rw [heq]
        · right; rw [hT_A T hTT, hT_A T₁ hT₁]
          exact hTile.2.2 T (hT_sub T hTT) T₁ (hT_sub T₁ hT₁) heq
      have hvT' : v ∈ region (A T) := by rw [hT_A T hTT]; exact hvT
      obtain ⟨k, hk⟩ := subdividing_forces_vertex hdisj0T hT1_or hdisj01 hv_side hv_vert hvT'
      exact ⟨k, hk, relIntSide_other_le_zero hdisj0T hv_side hvT'⟩
    have hF_sec : ∀ T ∈ F, ∃ k : Fin 3, v = vert (A T) k ∧ ∃ a b : ℝ,
        a ≤ b ∧ b - a = vertAngle (A T) k ∧
        ∀ θ r : ℝ, 0 < θ → θ < Real.pi → 0 < r →
          v + r • hemiRay (sideDir (A T₀) i₀) (sideNormal (A T₀) i₀) θ ∈ region (A T) →
          a ≤ θ ∧ θ ≤ b := by
      intro T hT
      obtain ⟨k, hk, hle⟩ := hF_vert T hT
      have hle' : ∀ y ∈ region (A T), inner ℝ (y - vert (A T) k) (sideNormal (A T₀) i₀) ≤ 0 := by
        rw [← hk]; exact hle
      obtain ⟨a, b, _, hab, _, hlen, hcov, _⟩ := vertex_sector_interval
        (norm_sideDir (A T₀) i₀) (norm_sideNormal (A T₀) i₀)
        (inner_sideDir_sideNormal (A T₀) i₀) hle'
      refine ⟨k, hk, a, b, hab, hlen, ?_⟩
      intro θ r hθ0 hθπ hr hmem
      rw [hk] at hmem
      exact hcov θ r hθ0 hθπ hr hmem
    choose kF hkF aF bF habF hlenF hcovF using hF_sec
    obtain ⟨ε, hεpos, hεD, havoid⟩ := exists_avoid_dist hT_A hD
    have hcover : Set.Ioo (0 : ℝ) Real.pi ⊆ ⋃ T ∈ F, Set.Icc (if h : T ∈ F then aF T h else 0)
        (if h : T ∈ F then bF T h else 0) := by
      intro θ hθ
      let y : Plane := v + (ε / 2) • hemiRay (sideDir (A T₀) i₀) (sideNormal (A T₀) i₀) θ
      have hdy : dist y v = ε / 2 := by
        rw [dist_eq_norm]
        have : y - v = (ε / 2) • hemiRay (sideDir (A T₀) i₀) (sideNormal (A T₀) i₀) θ := by simp [y]
        rw [this, norm_smul, Real.norm_of_nonneg (by linarith),
          norm_hemiRay (norm_sideDir (A T₀) i₀) (norm_sideNormal (A T₀) i₀)
            (inner_sideDir_sideNormal (A T₀) i₀) θ, mul_one]
      have hy_ball : y ∈ Metric.closedBall (0 : Plane) R := by
        rw [Metric.mem_closedBall] at hv_ball ⊢
        have := dist_triangle y v 0
        linarith
      obtain ⟨T, hTtile, hyT⟩ := hTile.1 y
      have hTT : T ∈ T_all := (hT_mem T).mpr ⟨hTtile, ⟨y, hyT, hy_ball⟩⟩
      have hTne : T ≠ T₀ := by
        intro heq; subst heq
        have hy0 : y ∈ region (A T) := by rw [hT_A T hTT]; exact hyT
        have hb0 : 0 ≤ bary ((A T).symm y) i₀ := (mem_region_iff_bary (A T) y).mp hy0 i₀
        rw [bary_eq_inner_normal_from (A T) i₀ hv_side.1 y] at hb0
        have hdot : inner ℝ (y - v) (sideNormal (A T) i₀) = -(ε / 2) * Real.sin θ := by
          have : y - v = (ε / 2) • hemiRay (sideDir (A T) i₀) (sideNormal (A T) i₀) θ := by simp [y]
          rw [this, hemiRay, inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
            inner_sideDir_sideNormal, real_inner_self_eq_norm_sq, norm_sideNormal]
          simp only [RCLike.conj_to_real]; ring
        rw [hdot] at hb0
        have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
        have hneg : -(ε / 2) * Real.sin θ < 0 := mul_neg_of_neg_of_pos (by linarith only [hεpos]) hsin
        have hdiv : -(ε / 2) * Real.sin θ /
            inner ℝ (vert (A T) i₀ - sideEnd1 (A T) i₀) (sideNormal (A T) i₀) < 0 :=
          div_neg_of_neg_of_pos hneg (sideNormal_pos (A T) i₀)
        linarith
      have hvT : v ∈ T := by
        by_contra hnot
        exact havoid T hTT hnot y (by linarith) hyT
      have hTF : T ∈ F := Finset.mem_filter.mpr ⟨hTT, hTne, hvT⟩
      simp only [Set.mem_iUnion, Set.mem_Icc]
      refine ⟨T, hTF, ?_⟩
      simp only [dif_pos hTF]
      exact hcovF T hTF θ (ε / 2) hθ.1 hθ.2 (by linarith) (by rw [hT_A T hTT]; exact hyT)
    have hsum_le := interval_cover_sum_le F
      (fun T => if h : T ∈ F then aF T h else 0)
      (fun T => if h : T ∈ F then bF T h else 0)
      (fun T hT => by simp only [dif_pos hT]; exact habF T hT)
      0 Real.pi Real.pi_pos.le hcover
    rw [sub_zero] at hsum_le
    calc Real.pi
        ≤ ∑ T ∈ F, ((if h : T ∈ F then bF T h else 0) - (if h : T ∈ F then aF T h else 0)) := hsum_le
      _ ≤ ∑ T ∈ T_all, ∑ k : Fin 3, if vert (A T) k = v then vertAngle (A T) k else 0 := by
        calc ∑ T ∈ F, ((if h : T ∈ F then bF T h else 0) - (if h : T ∈ F then aF T h else 0))
            ≤ ∑ T ∈ F, ∑ k : Fin 3, if vert (A T) k = v then vertAngle (A T) k else 0 := by
              apply Finset.sum_le_sum
              intro T hT
              simp only [dif_pos hT, hlenF T hT]
              have hterm : vertAngle (A T) (kF T hT) =
                  (if vert (A T) (kF T hT) = v then vertAngle (A T) (kF T hT) else 0) := by
                rw [if_pos (hkF T hT).symm]
              rw [hterm]
              exact Finset.single_le_sum (f := fun k : Fin 3 =>
                  if vert (A T) k = v then vertAngle (A T) k else 0)
                (fun k _ => by split_ifs <;> [exact EuclideanGeometry.angle_nonneg _ _ _; exact le_rfl])
                (Finset.mem_univ (kF T hT))
          _ ≤ ∑ T ∈ T_all, ∑ k : Fin 3, if vert (A T) k = v then vertAngle (A T) k else 0 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ =>
                Finset.sum_nonneg fun k _ => by
                  split_ifs <;> [exact EuclideanGeometry.angle_nonneg _ _ _; exact le_rfl]
  have htotal : (V_sub.card : ℝ) * Real.pi ≤ (T_all.card : ℝ) * Real.pi := by
    calc (V_sub.card : ℝ) * Real.pi
        = ∑ _v ∈ V_sub, Real.pi := by simp
      _ ≤ ∑ v ∈ V_sub, ∑ T ∈ T_all, ∑ k : Fin 3,
            if vert (A T) k = v then vertAngle (A T) k else 0 := Finset.sum_le_sum hpi_v
      _ = ∑ T ∈ T_all, ∑ v ∈ V_sub, ∑ k : Fin 3,
            if vert (A T) k = v then vertAngle (A T) k else 0 := Finset.sum_comm
      _ = ∑ T ∈ T_all, ∑ k : Fin 3, ∑ v ∈ V_sub,
            if vert (A T) k = v then vertAngle (A T) k else 0 := by
          apply Finset.sum_congr rfl; intro T _; exact Finset.sum_comm
      _ ≤ ∑ T ∈ T_all, ∑ k : Fin 3, vertAngle (A T) k := by
          apply Finset.sum_le_sum; intro T _
          apply Finset.sum_le_sum; intro k _
          rw [Finset.sum_ite_eq]
          split_ifs
          · exact le_rfl
          · exact EuclideanGeometry.angle_nonneg _ _ _
      _ = ∑ _T ∈ T_all, Real.pi := by
          apply Finset.sum_congr rfl; intro T _
          rw [Fin.sum_univ_three, vertAngle_sum_eq_pi]
      _ = (T_all.card : ℝ) * Real.pi := by simp
  have hcast : (V_sub.card : ℝ) ≤ (T_all.card : ℝ) := le_of_mul_le_mul_right htotal Real.pi_pos
  exact_mod_cast hcast

lemma canonDir_neg {w : Plane} (hw : ‖w‖ = 1) : canonDir (-w) = canonDir w := by
  have hsq : (w 0) ^ 2 + (w 1) ^ 2 = 1 := by rw [← norm_sq_eq, hw]; norm_num
  unfold canonDir
  by_cases h1 : 0 < w 0 ∨ (w 0 = 0 ∧ 0 < w 1)
  · have h2 : ¬ (0 < (-w) 0 ∨ ((-w) 0 = 0 ∧ 0 < (-w) 1)) := by
      simp only [PiLp.neg_apply]
      rcases h1 with h | ⟨h0, h1⟩ <;> [push Not; push Not]
      · exact ⟨by linarith, fun h0 => by linarith⟩
      · exact ⟨by linarith, fun _ => by linarith⟩
    rw [if_pos h1, if_neg h2, neg_neg]
  · have h2 : 0 < (-w) 0 ∨ ((-w) 0 = 0 ∧ 0 < (-w) 1) := by
      simp only [PiLp.neg_apply]
      push Not at h1
      rcases lt_or_eq_of_le h1.1 with hlt | heq
      · exact Or.inl (by linarith)
      · right; refine ⟨by linarith, ?_⟩
        have h1' : w 1 ≤ 0 := h1.2 heq
        have h1ne : w 1 ≠ 0 := by intro hz; rw [heq, hz] at hsq; norm_num at hsq
        linarith [lt_of_le_of_ne h1' h1ne]
    rw [if_neg h1, if_pos h2]

lemma canonDir_eq_of_pm {u v : Plane} (hu : ‖u‖ = 1) (h : u = v ∨ u = -v) :
    canonDir u = canonDir v := by
  rcases h with rfl | rfl
  · rfl
  · have hv : ‖v‖ = 1 := by simpa [norm_neg] using hu
    exact canonDir_neg hv

lemma norm_perpVec {u : Plane} (hu : ‖u‖ = 1) : ‖perpVec u‖ = 1 := by
  have hsq : ‖perpVec u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_eq, norm_sq_eq]; simp only [perpVec, mkP_apply_zero, mkP_apply_one]; ring
  rw [hu] at hsq
  nlinarith [norm_nonneg (perpVec u)]

lemma inner_self_perpVec (u : Plane) : inner ℝ u (perpVec u) = 0 := by
  rw [inner_eq]; simp only [perpVec, mkP_apply_zero, mkP_apply_one]; ring

lemma sideNormal_eq_pm_perpU (A : Placement) (i : Fin 3) :
    sideNormal A i = perpVec (sideU A i) ∨ sideNormal A i = -perpVec (sideU A i) := by
  have horth : inner ℝ (sideU A i) (sideNormal A i) = 0 := by
    rcases sideDir_eq_pm_sideU A i with h | h
    · rw [← h]; exact inner_sideDir_sideNormal A i
    · have := inner_sideDir_sideNormal A i
      rw [h, inner_neg_left] at this; linarith
  exact (ortho_unit_decomp (norm_sideU A i) (norm_sideNormal A i) horth).1

lemma inner_sideEnd2_perpU (A : Placement) (i : Fin 3) :
    inner ℝ (sideEnd2 A i) (perpVec (sideU A i)) = sideC A i := by
  have h1 : sideEnd2 A i = sideEnd1 A i + dist (sideEnd1 A i) (sideEnd2 A i) • sideDir A i := by
    rw [← sideEnd_diff_eq]; abel
  rw [h1, inner_add_left, inner_smul_left]
  have hp : inner ℝ (sideDir A i) (perpVec (sideU A i)) = 0 := by
    rcases sideDir_eq_pm_sideU A i with h | h
    · rw [h]; exact inner_self_perpVec (sideU A i)
    · rw [h, inner_neg_left, inner_self_perpVec, neg_zero]
  rw [hp, mul_zero, add_zero]; rfl

lemma sideInterval_len (A : Placement) (i : Fin 3) :
    (sideInterval A i).b - (sideInterval A i).a = dist (sideEnd1 A i) (sideEnd2 A i) := by
  simp only [sideInterval]
  have h := sideEnd_coord_diff A i
  rcases le_total (inner ℝ (sideEnd1 A i) (sideU A i)) (inner ℝ (sideEnd2 A i) (sideU A i)) with hle | hle
  · rw [max_eq_right hle, min_eq_left hle, ← abs_of_nonneg (sub_nonneg.mpr hle)]; exact h
  · rw [max_eq_left hle, min_eq_right hle, ← abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm]; exact h

lemma sideInterval_side_eq_iff {A B : Placement} {i j : Fin 3}
    (hU : sideU A i = sideU B j) :
    (sideInterval A i).side = (sideInterval B j).side ↔ sideNormal A i = sideNormal B j := by
  classical
  simp only [sideInterval, hU, decide_eq_decide]
  rcases sideNormal_eq_pm_perpU A i with hA | hA <;> rcases sideNormal_eq_pm_perpU B j with hB | hB
  · rw [hU] at hA; simp [hA, hB]
  · rw [hU] at hA
    have hne : perpVec (sideU B j) ≠ -perpVec (sideU B j) := by
      intro h
      have h0 : perpVec (sideU B j) = 0 := by
        have := congrArg (fun x => x + perpVec (sideU B j)) h
        simp only [neg_add_cancel] at this
        have h2 : (2 : ℝ) • perpVec (sideU B j) = 0 := by rw [two_smul]; exact this
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hn := norm_perpVec (norm_sideU B j)
      rw [h0, norm_zero] at hn; norm_num at hn
    simp [hA, hB, hne, hne.symm]
  · rw [hU] at hA
    have hne : perpVec (sideU B j) ≠ -perpVec (sideU B j) := by
      intro h
      have h0 : perpVec (sideU B j) = 0 := by
        have := congrArg (fun x => x + perpVec (sideU B j)) h
        simp only [neg_add_cancel] at this
        have h2 : (2 : ℝ) • perpVec (sideU B j) = 0 := by rw [two_smul]; exact this
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hn := norm_perpVec (norm_sideU B j)
      rw [h0, norm_zero] at hn; norm_num at hn
    simp [hA, hB, hne.symm]
  · rw [hU] at hA
    have hne : perpVec (sideU B j) ≠ -perpVec (sideU B j) := by
      intro h
      have h0 : perpVec (sideU B j) = 0 := by
        have := congrArg (fun x => x + perpVec (sideU B j)) h
        simp only [neg_add_cancel] at this
        have h2 : (2 : ℝ) • perpVec (sideU B j) = 0 := by rw [two_smul]; exact this
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hn := norm_perpVec (norm_sideU B j)
      rw [h0, norm_zero] at hn; norm_num at hn
    simp [hA, hB, hne.symm]

lemma sideInterval_side_ne_iff {A B : Placement} {i j : Fin 3}
    (hU : sideU A i = sideU B j) :
    (sideInterval A i).side ≠ (sideInterval B j).side ↔ sideNormal A i = -sideNormal B j := by
  rw [ne_eq, sideInterval_side_eq_iff hU]
  rcases sideNormal_eq_pm_perpU A i with hA | hA <;> rcases sideNormal_eq_pm_perpU B j with hB | hB <;>
    rw [hU] at hA
  all_goals
    have hne : perpVec (sideU B j) ≠ -perpVec (sideU B j) := by
      intro h
      have h0 : perpVec (sideU B j) = 0 := by
        have := congrArg (fun x => x + perpVec (sideU B j)) h
        simp only [neg_add_cancel] at this
        have h2 : (2 : ℝ) • perpVec (sideU B j) = 0 := by rw [two_smul]; exact this
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      have hn := norm_perpVec (norm_sideU B j)
      rw [h0, norm_zero] at hn; norm_num at hn
    simp [hA, hB, hne, hne.symm]

lemma linePt_mem_relIntSide_iff (A : Placement) (i : Fin 3) (t : ℝ) :
    t • sideU A i + sideC A i • perpVec (sideU A i) ∈ relIntSide A i ↔
      (sideInterval A i).a < t ∧ t < (sideInterval A i).b := by
  set u := sideU A i
  set m := perpVec u
  have hu : ‖u‖ = 1 := norm_sideU A i
  have hm : ‖m‖ = 1 := norm_perpVec hu
  have hum : inner ℝ u m = 0 := inner_self_perpVec u
  set t1 := inner ℝ (sideEnd1 A i) u
  set t2 := inner ℝ (sideEnd2 A i) u
  have hde1 : sideEnd1 A i = t1 • u + sideC A i • m := (ortho_unit_decomp hu hm hum).2 (sideEnd1 A i)
  have hde2 : sideEnd2 A i = t2 • u + sideC A i • m := by
    have := (ortho_unit_decomp hu hm hum).2 (sideEnd2 A i)
    rw [inner_sideEnd2_perpU] at this; exact this
  have htne : t1 ≠ t2 := by
    intro heq
    have h := sideEnd_coord_diff A i
    change |t2 - t1| = _ at h
    rw [heq, sub_self, abs_zero] at h
    linarith [dist_pos.mpr (sideEnd_ne A i)]
  set lam : ℝ := (t - t1) / (t2 - t1)
  have hx : t • u + sideC A i • m = sideEnd1 A i + lam • (sideEnd2 A i - sideEnd1 A i) := by
    rw [hde1, hde2]
    have hsub : t2 • u + sideC A i • m - (t1 • u + sideC A i • m) = (t2 - t1) • u := by module
    rw [hsub, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.mpr htne.symm)]
    module
  have hb : ∀ j : Fin 3, bary (A.symm (t • u + sideC A i • m)) j =
      (1 - lam) * bary (A.symm (sideEnd1 A i)) j + lam * bary (A.symm (sideEnd2 A i)) j := by
    intro j
    rw [hx, bary_affine A (sideEnd1 A i) (sideEnd2 A i - sideEnd1 A i) lam j,
      show sideEnd1 A i + (sideEnd2 A i - sideEnd1 A i) = sideEnd2 A i by abel]
    ring
  have hbi : bary (A.symm (t • u + sideC A i • m)) i = 0 := by
    rw [hb i]; unfold sideEnd1 sideEnd2
    rw [bary_vert, bary_vert]
    rcases fin3_cyc i with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> simp [h1, h2]
  have hbi1 : bary (A.symm (t • u + sideC A i • m)) (i + 1) = 1 - lam := by
    rw [hb (i + 1)]; unfold sideEnd1 sideEnd2
    rw [bary_vert, bary_vert]
    rcases fin3_cyc i with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> simp [h1, h2]
  have hbi2 : bary (A.symm (t • u + sideC A i • m)) (i + 2) = lam := by
    rw [hb (i + 2)]; unfold sideEnd1 sideEnd2
    rw [bary_vert, bary_vert]
    rcases fin3_cyc i with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ <;> simp [h1, h2]
  simp only [relIntSide, Set.mem_ofPred_eq, hbi, hbi1, hbi2, true_and, sub_pos]
  change (lam < 1 ∧ 0 < lam) ↔ min t1 t2 < t ∧ t < max t1 t2
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · rw [min_eq_left hlt.le, max_eq_right hlt.le]
    have hpos : 0 < t2 - t1 := sub_pos.mpr hlt
    rw [show lam = (t - t1) / (t2 - t1) from rfl, div_lt_one hpos, div_pos_iff_of_pos_right hpos]
    constructor <;> intro h <;> constructor <;> linarith
  · rw [min_eq_right hgt.le, max_eq_left hgt.le]
    have hneg : t2 - t1 < 0 := sub_neg.mpr hgt
    have hpos : 0 < t1 - t2 := sub_pos.mpr hgt
    have hlam : lam = (t1 - t) / (t1 - t2) := by
      dsimp only [lam]; rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [hlam, div_lt_one hpos, div_pos_iff_of_pos_right hpos]
    constructor <;> intro h <;> constructor <;> linarith

lemma relIntSide_line_coords (A : Placement) (i : Fin 3) {x : Plane} (hx : x ∈ relIntSide A i) :
    inner ℝ x (perpVec (sideU A i)) = sideC A i ∧
    x = inner ℝ x (sideU A i) • sideU A i + sideC A i • perpVec (sideU A i) ∧
    (sideInterval A i).a < inner ℝ x (sideU A i) ∧ inner ℝ x (sideU A i) < (sideInterval A i).b := by
  have hnorm0 : inner ℝ (x - sideEnd1 A i) (sideNormal A i) = 0 := by
    have h := bary_eq_inner_normal A i x
    rw [hx.1, eq_comm, div_eq_zero_iff] at h
    exact h.resolve_right (sideNormal_pos A i).ne'
  have hperp0 : inner ℝ (x - sideEnd1 A i) (perpVec (sideU A i)) = 0 := by
    rcases sideNormal_eq_pm_perpU A i with h | h
    · rw [← h]; exact hnorm0
    · rw [h, inner_neg_right] at hnorm0; linarith
  have hc : inner ℝ x (perpVec (sideU A i)) = sideC A i := by
    rw [inner_sub_left] at hperp0; unfold sideC; linarith
  have hdec : x = inner ℝ x (sideU A i) • sideU A i + sideC A i • perpVec (sideU A i) := by
    have := (ortho_unit_decomp (norm_sideU A i) (norm_perpVec (norm_sideU A i))
      (inner_self_perpVec (sideU A i))).2 x
    rw [hc] at this; exact this
  have hmem := (linePt_mem_relIntSide_iff A i (inner ℝ x (sideU A i))).mp (by rw [← hdec]; exact hx)
  exact ⟨hc, hdec, hmem.1, hmem.2⟩

lemma sideEnd_line_coords (A : Placement) (i : Fin 3) :
    ((sideInterval A i).a • sideU A i + sideC A i • perpVec (sideU A i) = sideEnd1 A i ∨
     (sideInterval A i).a • sideU A i + sideC A i • perpVec (sideU A i) = sideEnd2 A i) ∧
    ((sideInterval A i).b • sideU A i + sideC A i • perpVec (sideU A i) = sideEnd1 A i ∨
     (sideInterval A i).b • sideU A i + sideC A i • perpVec (sideU A i) = sideEnd2 A i) := by
  set u := sideU A i
  have hde1 : sideEnd1 A i = inner ℝ (sideEnd1 A i) u • u + sideC A i • perpVec u :=
    (ortho_unit_decomp (norm_sideU A i) (norm_perpVec (norm_sideU A i)) (inner_self_perpVec u)).2 _
  have hde2 : sideEnd2 A i = inner ℝ (sideEnd2 A i) u • u + sideC A i • perpVec u := by
    have := (ortho_unit_decomp (norm_sideU A i) (norm_perpVec (norm_sideU A i)) (inner_self_perpVec u)).2 (sideEnd2 A i)
    rw [inner_sideEnd2_perpU] at this; exact this
  simp only [sideInterval]
  rcases le_total (inner ℝ (sideEnd1 A i) u) (inner ℝ (sideEnd2 A i) u) with h | h
  · rw [min_eq_left h, max_eq_right h]; exact ⟨Or.inl hde1.symm, Or.inr hde2.symm⟩
  · rw [min_eq_right h, max_eq_left h]; exact ⟨Or.inr hde2.symm, Or.inl hde1.symm⟩

lemma sideLine_eq_of_unit_dir {A : Placement} {i : Fin 3} {u : Plane}
    (hpm : sideDir A i = u ∨ sideDir A i = -u) : sideU A i = canonDir u :=
  canonDir_eq_of_pm (norm_sideDir A i) hpm

lemma sideLine_eq_of_same_normal {A B : Placement} {i j : Fin 3} {v : Plane}
    (hnorm : sideNormal B j = sideNormal A i ∨ sideNormal B j = -sideNormal A i)
    (hvA : inner ℝ v (perpVec (sideU A i)) = sideC A i)
    (hvB : inner ℝ v (perpVec (sideU B j)) = sideC B j) :
    sideLine A i = sideLine B j := by
  have hU : sideU A i = sideU B j := by
    have horth : inner ℝ (sideDir B j) (sideNormal A i) = 0 := by
      rcases hnorm with h | h
      · rw [← h]; exact inner_sideDir_sideNormal B j
      · have := inner_sideDir_sideNormal B j; rw [h, inner_neg_right] at this; linarith
    have hdec := (ortho_unit_decomp (norm_sideDir A i) (norm_sideNormal A i)
      (inner_sideDir_sideNormal A i)).2 (sideDir B j)
    rw [horth, zero_smul, add_zero] at hdec
    have hsq : inner ℝ (sideDir B j) (sideDir A i) ^ 2 = 1 := by
      have h1 : ‖inner ℝ (sideDir B j) (sideDir A i) • sideDir A i‖ = 1 := by
        rw [← hdec, norm_sideDir]
      rw [norm_smul, norm_sideDir, mul_one, Real.norm_eq_abs] at h1
      rw [← sq_abs, h1]; norm_num
    have hpm : sideDir B j = sideDir A i ∨ sideDir B j = -sideDir A i := by
      rcases sq_eq_one_iff.mp hsq with h1 | hm1
      · left; rw [h1, one_smul] at hdec; exact hdec
      · right; rw [hm1, neg_one_smul] at hdec; exact hdec
    exact (canonDir_eq_of_pm (norm_sideDir B j) hpm).symm
  ext
  · exact congrArg (fun x => x) (by simp [sideLine, hU])
  · simp only [sideLine]
    rw [← hvA, ← hvB, hU]

lemma uncovered_side_forces_boundary {tiles : Set Region} (hTile : Tiling tiles)
    {A : Region → Placement} (hA : ∀ T ∈ tiles, region (A T) = T)
    {D R : ℝ} (hD : 0 < D)
    {T_all : Finset Region}
    (hT_mem : ∀ T, T ∈ T_all ↔ T ∈ tiles ∧ (T ∩ Metric.closedBall (0 : Plane) R).Nonempty)
    {T : Region} (hT : T ∈ T_all) (i : Fin 3) {c₀ d₀ : ℝ}
    (hc₀ : (sideInterval (A T) i).a ≤ c₀) (hcd : c₀ < d₀) (hd₀ : d₀ ≤ (sideInterval (A T) i).b)
    (huncov : ∀ T' ∈ T_all, ∀ j : Fin 3,
      sideLine (A T') j = sideLine (A T) i →
      (sideInterval (A T') j).side ≠ (sideInterval (A T) i).side →
      (sideInterval (A T') j).b ≤ c₀ ∨ d₀ ≤ (sideInterval (A T') j).a) :
    ¬ (T ⊆ Metric.closedBall (0 : Plane) (R - D)) := by
  classical
  intro hTsub
  have hT_sub : ∀ S ∈ T_all, S ∈ tiles := fun S hS => ((hT_mem S).mp hS).1
  have hT_A : ∀ S ∈ T_all, region (A S) = S := fun S hS => hA S (hT_sub S hS)
  set u := sideU (A T) i
  set m := perpVec u
  set c := sideC (A T) i
  set n := sideNormal (A T) i
  have hu : ‖u‖ = 1 := norm_sideU (A T) i
  have hn : ‖n‖ = 1 := norm_sideNormal (A T) i
  have hun : inner ℝ u n = 0 := by
    rcases sideNormal_eq_pm_perpU (A T) i with h | h
    · change inner ℝ u (sideNormal (A T) i) = 0; rw [h]; exact inner_self_perpVec u
    · change inner ℝ u (sideNormal (A T) i) = 0; rw [h, inner_neg_right, inner_self_perpVec, neg_zero]
  have hmu : inner ℝ m u = 0 := by rw [real_inner_comm]; exact inner_self_perpVec u
  set tv : ℝ := (c₀ + d₀) / 2
  have htv_def : tv = (c₀ + d₀) / 2 := rfl
  set v : Plane := tv • u + c • m
  have hv_side : v ∈ relIntSide (A T) i :=
    (linePt_mem_relIntSide_iff (A T) i tv).mpr ⟨by linarith, by linarith⟩
  have hv_ball : v ∈ Metric.closedBall (0 : Plane) (R - D) :=
    hTsub (by rw [← hT_A T hT]; exact relIntSide_subset_region (A T) i hv_side)
  let F := T_all.filter (fun T' => T' ≠ T ∧ v ∈ T')
  have hF_sec : ∀ T' ∈ F, ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ θ r : ℝ, 0 < θ → θ < Real.pi → 0 < r →
        v + r • hemiRay u n θ ∈ region (A T') → a ≤ θ ∧ θ ≤ b := by
    intro T' hT'
    obtain ⟨hT'all, hT'ne, hvT'⟩ := Finset.mem_filter.mp hT'
    have hdisj : Disjoint (interior (region (A T))) (interior (region (A T'))) := by
      rw [hT_A T hT, hT_A T' hT'all]
      exact hTile.2.2 T (hT_sub T hT) T' (hT_sub T' hT'all) hT'ne.symm
    have hvT'_reg : v ∈ region (A T') := by rw [hT_A T' hT'all]; exact hvT'
    have hT'_vert : ∃ k : Fin 3, v = vert (A T') k := by
      rcases region_trichotomy (A T') hvT'_reg with hint | ⟨j, hside'⟩ | hv
      · exact False.elim (not_mem_interior_of_disjoint hdisj.symm
          (relIntSide_subset_region (A T) i hv_side) hint)
      · exfalso
        have hopp := two_relIntSide_opposite_normals hdisj hv_side hside'
        have hvA_c := (relIntSide_line_coords (A T) i hv_side).1
        have hvB_c := (relIntSide_line_coords (A T') j hside')
        have hline : sideLine (A T') j = sideLine (A T) i :=
          (sideLine_eq_of_same_normal (Or.inr hopp) hvA_c hvB_c.1).symm
        have hUeq : sideU (A T') j = sideU (A T) i := congrArg Prod.fst hline
        have hsne : (sideInterval (A T') j).side ≠ (sideInterval (A T) i).side :=
          (sideInterval_side_ne_iff hUeq).mpr hopp
        have htv_eq : inner ℝ v (sideU (A T') j) = tv := by
          rw [hUeq]; change inner ℝ (tv • u + c • m) u = tv
          rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, hmu]
          simp
        have ha' : (sideInterval (A T') j).a < tv := htv_eq ▸ hvB_c.2.2.1
        have hb' : tv < (sideInterval (A T') j).b := htv_eq ▸ hvB_c.2.2.2
        rcases huncov T' hT'all j hline hsne with hle | hge <;> linarith
      · exact hv
    obtain ⟨k, hk⟩ := hT'_vert
    have hle : ∀ y ∈ region (A T'), inner ℝ (y - vert (A T') k) n ≤ 0 := by
      rw [← hk]; exact relIntSide_other_le_zero hdisj hv_side hvT'_reg
    obtain ⟨a, b, ha0, hab, _, _, hcov, ha_zero⟩ := vertex_sector_interval hu hn hun hle
    have ha_pos : 0 < a := by
      refine lt_of_le_of_ne ha0 (Ne.symm fun ha_eq => ?_)
      obtain ⟨d, hd, hray⟩ := ha_zero ha_eq
      -- Build the side j of T' with endpoints v and v + d • u
      obtain ⟨j, hends⟩ : ∃ j : Fin 3,
          (sideEnd1 (A T') j = v ∧ sideEnd2 (A T') j = v + d • u) ∨
          (sideEnd1 (A T') j = v + d • u ∧ sideEnd2 (A T') j = v) := by
        rcases hray with h1 | h2
        · refine ⟨k + 2, Or.inl ?_⟩
          rcases fin3_cyc k with ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk1, hk2⟩ <;>
            simp only [sideEnd1, sideEnd2, hk1, hk2] at h1 ⊢ <;>
            exact ⟨hk.symm, hk ▸ h1⟩
        · refine ⟨k + 1, Or.inr ?_⟩
          rcases fin3_cyc k with ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk1, hk2⟩ | ⟨rfl, hk1, hk2⟩ <;>
            simp only [sideEnd1, sideEnd2, hk1, hk2] at h2 ⊢ <;>
            exact ⟨hk ▸ h2, hk.symm⟩
      have hdir_pm : sideDir (A T') j = u ∨ sideDir (A T') j = -u := by
        rcases hends with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · left
          unfold sideDir
          rw [he1, he2, add_sub_cancel_left, dist_comm, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg hd.le, hu, mul_one, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
        · right
          unfold sideDir
          have hsub : v - (v + d • u) = -(d • u) := by abel
          rw [he1, he2, hsub, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hd.le, hu, mul_one, smul_neg, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
      have hU' : sideU (A T') j = u := by
        have h1 : sideU (A T') j = canonDir u := sideLine_eq_of_unit_dir hdir_pm
        have h2 : canonDir u = u := by
          rcases canonDir_eq_self_or_neg (sideDir (A T) i) with hc1 | hc1
          · unfold u sideU; rw [hc1]; exact hc1
          · unfold u sideU; rw [hc1]; exact canonDir_neg (norm_sideDir (A T) i) |>.trans hc1
        exact h1.trans h2
      have hC' : sideC (A T') j = c := by
        unfold sideC; rw [hU']
        rcases hends with ⟨he1, _⟩ | ⟨he1, _⟩
        · rw [he1]; change inner ℝ (tv • u + c • m) m = c
          rw [inner_add_left, inner_smul_left, inner_smul_left, inner_self_perpVec,
            real_inner_self_eq_norm_sq, norm_perpVec hu]
          simp
        · rw [he1]; change inner ℝ ((tv • u + c • m) + d • u) m = c
          rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
            inner_self_perpVec, real_inner_self_eq_norm_sq, norm_perpVec hu]
          simp
      have hline : sideLine (A T') j = sideLine (A T) i := Prod.ext hU' hC'
      have hnorm_opp : sideNormal (A T') j = -n := by
        have horth' : inner ℝ u (sideNormal (A T') j) = 0 := by
          rw [← hU']
          rcases sideDir_eq_pm_sideU (A T') j with h | h
          · rw [← h]; exact inner_sideDir_sideNormal (A T') j
          · have := inner_sideDir_sideNormal (A T') j; rw [h, inner_neg_left] at this; linarith
        have hdec := (ortho_unit_decomp hu hn hun).2 (sideNormal (A T') j)
        rw [real_inner_comm] at horth'
        rw [horth', zero_smul, zero_add] at hdec
        have hsq : inner ℝ (sideNormal (A T') j) n ^ 2 = 1 := by
          have h1 : ‖inner ℝ (sideNormal (A T') j) n • n‖ = 1 := by rw [← hdec, norm_sideNormal]
          rw [norm_smul, hn, mul_one, Real.norm_eq_abs] at h1
          rw [← sq_abs, h1]; norm_num
        rcases sq_eq_one_iff.mp hsq with h1 | hm1
        · exfalso
          have hneq : sideNormal (A T') j = n := by rw [h1, one_smul] at hdec; exact hdec
          have hpos := sideNormal_pos (A T') j
          rw [hneq] at hpos
          have hle_j := hle (vert (A T') j) (vert_mem_region (A T') j)
          rw [← hk] at hle_j
          have hdiff : inner ℝ (vert (A T') j - sideEnd1 (A T') j) n = inner ℝ (vert (A T') j - v) n := by
            rcases hends with ⟨he1, _⟩ | ⟨he1, _⟩
            · rw [he1]
            · rw [he1, show vert (A T') j - (v + d • u) = (vert (A T') j - v) - d • u by abel,
                inner_sub_left, inner_smul_left, hun, mul_zero, sub_zero]
          linarith
        · rw [hm1, neg_one_smul] at hdec; exact hdec
      have hsne : (sideInterval (A T') j).side ≠ (sideInterval (A T) i).side :=
        (sideInterval_side_ne_iff hU').mpr hnorm_opp
      have ha_eq' : (sideInterval (A T') j).a = tv := by
        simp only [sideInterval, hU']
        have ht_v : inner ℝ v u = tv := by
          change inner ℝ (tv • u + c • m) u = tv
          rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, hmu]; simp
        have ht_vd : inner ℝ (v + d • u) u = tv + d := by
          rw [inner_add_left, ht_v, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
        rcases hends with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> rw [he1, he2, ht_v, ht_vd]
        · exact min_eq_left (by linarith)
        · exact min_eq_right (by linarith)
      have hb_eq' : (sideInterval (A T') j).b = tv + d := by
        simp only [sideInterval, hU']
        have ht_v : inner ℝ v u = tv := by
          change inner ℝ (tv • u + c • m) u = tv
          rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, hu, hmu]; simp
        have ht_vd : inner ℝ (v + d • u) u = tv + d := by
          rw [inner_add_left, ht_v, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
        rcases hends with ⟨he1, he2⟩ | ⟨he1, he2⟩ <;> rw [he1, he2, ht_v, ht_vd]
        · exact max_eq_right (by linarith)
        · exact max_eq_left (by linarith)
      rcases huncov T' hT'all j hline hsne with hle' | hge' <;> linarith
    refine ⟨a, b, ha_pos, hab, ?_⟩
    intro θ r hθ0 hθπ hr hmem
    rw [hk] at hmem
    exact hcov θ r hθ0 hθπ hr hmem
  choose aF bF haF _ hcovF using hF_sec
  obtain ⟨θ, hθ0, hθπ, hθlt⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi ∧
      ∀ (T' : Region) (h : T' ∈ F), θ < aF T' h := by
    by_cases hne : F.Nonempty
    · let g : Region → ℝ := fun T' => if h : T' ∈ F then aF T' h else 1
      set amin := (F.image g).min' (hne.image g)
      have hamin_pos : 0 < amin := by
        obtain ⟨T', hT', heq⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image g))
        have hg : g T' = aF T' hT' := dif_pos hT'
        change 0 < (F.image g).min' (hne.image g)
        rw [← heq, hg]; exact haF T' hT'
      refine ⟨min (Real.pi / 2) (amin / 2), lt_min (by linarith [Real.pi_pos]) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos]), ?_⟩
      intro T' hT'
      have hle : amin ≤ g T' := Finset.min'_le _ _ (Finset.mem_image_of_mem g hT')
      have hg : g T' = aF T' hT' := dif_pos hT'
      linarith [min_le_right (Real.pi / 2) (amin / 2)]
    · refine ⟨Real.pi / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos], ?_⟩
      intro T' hT'; exact False.elim (hne ⟨T', hT'⟩)
  obtain ⟨ε, hεpos, hεD, havoid⟩ := exists_avoid_dist hT_A hD
  let y : Plane := v + (ε / 2) • hemiRay u n θ
  have hdy : dist y v = ε / 2 := by
    rw [dist_eq_norm]
    have : y - v = (ε / 2) • hemiRay u n θ := by simp [y]
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith), norm_hemiRay hu hn hun θ, mul_one]
  have hy_ball : y ∈ Metric.closedBall (0 : Plane) R := by
    rw [Metric.mem_closedBall] at hv_ball ⊢
    have := dist_triangle y v 0
    linarith
  obtain ⟨T', hT'tile, hyT'⟩ := hTile.1 y
  have hT'all : T' ∈ T_all := (hT_mem T').mpr ⟨hT'tile, ⟨y, hyT', hy_ball⟩⟩
  have hT'ne : T' ≠ T := by
    intro heq; subst heq
    have hy0 : y ∈ region (A T') := by rw [hT_A T' hT'all]; exact hyT'
    have hb0 : 0 ≤ bary ((A T').symm y) i := (mem_region_iff_bary (A T') y).mp hy0 i
    rw [bary_eq_inner_normal_from (A T') i hv_side.1 y] at hb0
    have hdot : inner ℝ (y - v) n = -(ε / 2) * Real.sin θ := by
      have : y - v = (ε / 2) • hemiRay u n θ := by simp [y]
      rw [this, hemiRay, inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
        hun, real_inner_self_eq_norm_sq, hn]
      simp only [RCLike.conj_to_real]; ring
    change 0 ≤ inner ℝ (y - v) n / inner ℝ (vert (A T') i - sideEnd1 (A T') i) n at hb0
    rw [hdot] at hb0
    have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
    have hneg : -(ε / 2) * Real.sin θ < 0 := mul_neg_of_neg_of_pos (by linarith only [hεpos]) hsin
    have hdiv : -(ε / 2) * Real.sin θ / inner ℝ (vert (A T') i - sideEnd1 (A T') i) n < 0 :=
      div_neg_of_neg_of_pos hneg (sideNormal_pos (A T') i)
    linarith
  have hvT' : v ∈ T' := by
    by_contra hnot
    exact havoid T' hT'all hnot y (by linarith) hyT'
  have hT'F : T' ∈ F := Finset.mem_filter.mpr ⟨hT'all, hT'ne, hvT'⟩
  have hmem' : v + (ε / 2) • hemiRay u n θ ∈ region (A T') := by rw [hT_A T' hT'all]; exact hyT'
  have hge := (hcovF T' hT'F θ (ε / 2) hθ0 hθπ (by linarith) hmem').1
  linarith [hθlt T' hT'F]

lemma vert_eq_vec (A : Placement) (k : Fin 3) : (![A p0, A p1, A p2] : Fin 3 → Plane) k = vert A k := by
  fin_cases k <;> rfl

lemma congruent_symm {S T : Region} (h : Congruent S T) : Congruent T S := by
  obtain ⟨f, rfl⟩ := h
  refine ⟨f.symm, ?_⟩
  ext x; simp [Set.mem_image]

lemma congruent_trans {S T U : Region} (h1 : Congruent S T) (h2 : Congruent T U) : Congruent S U := by
  obtain ⟨f, rfl⟩ := h1
  obtain ⟨g, rfl⟩ := h2
  refine ⟨f.trans g, ?_⟩
  ext x; simp [Set.mem_image]

lemma sideAdj_symm {A : Region → Placement} {S : Finset (Region × Fin 3)}
    {x y : Region × Fin 3}
    (h : x ∈ S ∧ y ∈ S ∧ sideLine (A x.1) x.2 = sideLine (A y.1) y.2 ∧
      sOverlap (sideInterval (A x.1) x.2) (sideInterval (A y.1) y.2)) :
    y ∈ S ∧ x ∈ S ∧ sideLine (A y.1) y.2 = sideLine (A x.1) x.2 ∧
      sOverlap (sideInterval (A y.1) y.2) (sideInterval (A x.1) x.2) :=
  ⟨h.2.1, h.1, h.2.2.1.symm, sOverlap_symm h.2.2.2⟩

lemma reflTransGen_symm {α : Type*} {r : α → α → Prop}
    (hsym : ∀ {a b}, r a b → r b a) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (hsym hbc)) ih

lemma reflTransGen_cross {α : Type*} {r : α → α → Prop} {P : α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) (ha : P a) (hb : ¬ P b) :
    ∃ u v, P u ∧ ¬ P v ∧ r u v := by
  induction h with
  | refl => exact False.elim (hb ha)
  | @tail y z hxy hyz ih =>
    by_cases hy : P y
    · exact ⟨y, z, hy, hb, hyz⟩
    · exact ih hy

lemma reflTransGen_const {α β : Type*} {r : α → α → Prop} {f : α → β}
    (hf : ∀ {a b}, r a b → f a = f b) {a b : α} (h : Relation.ReflTransGen r a b) :
    f a = f b := by
  induction h with
  | refl => rfl
  | tail _ hbc ih => exact ih.trans (hf hbc)

lemma tight_triangle_weight_bound {a b c S Ar : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hS : 0 < S) (hAr : 0 < Ar)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 = S)
    (hheron : 16 * Ar ^ 2 = (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b)) :
    let H := Real.sqrt (2 * S)
    let η := 16 * Ar ^ 2 / (Real.sqrt (3 * S)) ^ 3
    let δ := min (η / 4) (min (2 * Ar / Real.sqrt S) (Real.sqrt S))
    0 < δ ∧
    ∀ l0 l1 l2 : Bool,
      δ ≤ (if l0 then 2 * H / 3 - a else a - H / 3) +
          (if l1 then 2 * H / 3 - b else b - H / 3) +
          (if l2 then 2 * H / 3 - c else c - H / 3) := by
  set H := Real.sqrt (2 * S)
  set η := 16 * Ar ^ 2 / (Real.sqrt (3 * S)) ^ 3
  set δ := min (η / 4) (min (2 * Ar / Real.sqrt S) (Real.sqrt S))
  have hsqS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS
  have hsq3S : 0 < Real.sqrt (3 * S) := Real.sqrt_pos.mpr (by linarith)
  have hsq2S : 0 < H := Real.sqrt_pos.mpr (by linarith)
  have hη : 0 < η := div_pos (by positivity) (by positivity)
  have hδ : 0 < δ := lt_min (by linarith) (lt_min (div_pos (by linarith) hsqS) hsqS)
  have hδ1 : δ ≤ η / 4 := min_le_left _ _
  have hδ2 : δ ≤ 2 * Ar / Real.sqrt S := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ ≤ Real.sqrt S := le_trans (min_le_right _ _) (min_le_right _ _)
  have hp_pos : 0 < a + b + c := by linarith
  have hp_sq_le : (a + b + c) ^ 2 ≤ 3 * S := by
    have hnn : 0 ≤ (a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2 := by positivity
    nlinarith only [hnn, hsum]
  have hp_le : a + b + c ≤ Real.sqrt (3 * S) := Real.le_sqrt_of_sq_le hp_sq_le
  have hp_gt : Real.sqrt S < a + b + c := by
    have h1 : S < (a + b + c) ^ 2 := by nlinarith only [hsum, ha, hb, hc]
    have h2 : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
    nlinarith only [h1, h2, hp_pos, Real.sqrt_nonneg S]
  -- Positivity of the three triangle-inequality factors
  have habc_pos : 0 < a + b - c ∧ 0 < b + c - a ∧ 0 < c + a - b := by
    have hprod : 0 < (a + b - c) * (b + c - a) * (c + a - b) := by
      have : 0 < (a + b + c) * ((a + b - c) * (b + c - a) * (c + a - b)) := by linarith [sq_pos_of_pos hAr]
      exact pos_of_mul_pos_right this hp_pos.le
    by_contra hnot
    have h1 : a + b - c ≤ 0 ∨ b + c - a ≤ 0 ∨ c + a - b ≤ 0 := by
      push Not at hnot
      by_cases h1 : 0 < a + b - c
      · by_cases h2 : 0 < b + c - a
        · exact Or.inr (Or.inr (hnot h1 h2))
        · exact Or.inr (Or.inl (not_lt.mp h2))
      · exact Or.inl (not_lt.mp h1)
    rcases h1 with h | h | h
    · have h2 : 0 < b + c - a := by linarith
      have h3 : 0 < c + a - b := by linarith
      have : (a + b - c) * (b + c - a) * (c + a - b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h h2.le) h3.le
      linarith
    · have h2 : 0 < a + b - c := by linarith
      have h3 : 0 < c + a - b := by linarith
      have : (a + b - c) * (b + c - a) * (c + a - b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h2.le h) h3.le
      linarith
    · have h2 : 0 < a + b - c := by linarith
      have h3 : 0 < b + c - a := by linarith
      have : (a + b - c) * (b + c - a) * (c + a - b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h2.le h3.le) h
      linarith
  have hη_c : η ≤ a + b - c := by
    rw [show η = 16 * Ar ^ 2 / (Real.sqrt (3 * S)) ^ 3 from rfl, div_le_iff₀ (by positivity)]
    have h1 : a + b + c ≤ Real.sqrt (3 * S) := hp_le
    have h2 : b + c - a ≤ Real.sqrt (3 * S) := by linarith
    have h3 : c + a - b ≤ Real.sqrt (3 * S) := by linarith
    have hmul : (a + b + c) * (b + c - a) * (c + a - b) ≤ (Real.sqrt (3 * S)) ^ 3 := by
      calc (a + b + c) * (b + c - a) * (c + a - b)
          ≤ Real.sqrt (3 * S) * Real.sqrt (3 * S) * Real.sqrt (3 * S) :=
            mul_le_mul (mul_le_mul h1 h2 habc_pos.2.1.le hsq3S.le) h3 habc_pos.2.2.le (by positivity)
        _ = (Real.sqrt (3 * S)) ^ 3 := by ring
    have hmul' := mul_le_mul_of_nonneg_right hmul habc_pos.1.le
    linarith
  have hη_a : η ≤ b + c - a := by
    rw [show η = 16 * Ar ^ 2 / (Real.sqrt (3 * S)) ^ 3 from rfl, div_le_iff₀ (by positivity)]
    have h1 : a + b + c ≤ Real.sqrt (3 * S) := hp_le
    have h2 : a + b - c ≤ Real.sqrt (3 * S) := by linarith
    have h3 : c + a - b ≤ Real.sqrt (3 * S) := by linarith
    have hmul : (a + b + c) * (a + b - c) * (c + a - b) ≤ (Real.sqrt (3 * S)) ^ 3 := by
      calc (a + b + c) * (a + b - c) * (c + a - b)
          ≤ Real.sqrt (3 * S) * Real.sqrt (3 * S) * Real.sqrt (3 * S) :=
            mul_le_mul (mul_le_mul h1 h2 habc_pos.1.le hsq3S.le) h3 habc_pos.2.2.le (by positivity)
        _ = (Real.sqrt (3 * S)) ^ 3 := by ring
    have hmul' := mul_le_mul_of_nonneg_right hmul habc_pos.2.1.le
    linarith
  have hη_b : η ≤ c + a - b := by
    rw [show η = 16 * Ar ^ 2 / (Real.sqrt (3 * S)) ^ 3 from rfl, div_le_iff₀ (by positivity)]
    have h1 : a + b + c ≤ Real.sqrt (3 * S) := hp_le
    have h2 : a + b - c ≤ Real.sqrt (3 * S) := by linarith
    have h3 : b + c - a ≤ Real.sqrt (3 * S) := by linarith
    have hmul : (a + b + c) * (a + b - c) * (b + c - a) ≤ (Real.sqrt (3 * S)) ^ 3 := by
      calc (a + b + c) * (a + b - c) * (b + c - a)
          ≤ Real.sqrt (3 * S) * Real.sqrt (3 * S) * Real.sqrt (3 * S) :=
            mul_le_mul (mul_le_mul h1 h2 habc_pos.1.le hsq3S.le) h3 habc_pos.2.1.le (by positivity)
        _ = (Real.sqrt (3 * S)) ^ 3 := by ring
    have hmul' := mul_le_mul_of_nonneg_right hmul habc_pos.2.2.le
    linarith
  have hheron_sym : ∀ x y z : ℝ,
      (x + y + z) * (x + y - z) * (y + z - x) * (z + x - y) =
      4 * x ^ 2 * y ^ 2 - (x ^ 2 + y ^ 2 - z ^ 2) ^ 2 := fun x y z => by ring
  have hside_lb : ∀ x y z : ℝ, 0 < x → 0 < y → 0 < z → x ^ 2 + y ^ 2 + z ^ 2 = S →
      16 * Ar ^ 2 = (x + y + z) * (x + y - z) * (y + z - x) * (z + x - y) →
      2 * Ar / Real.sqrt S ≤ x := by
    intro x y z hx hy hz hxyz hh
    rw [hheron_sym] at hh
    have hle1 : 16 * Ar ^ 2 ≤ 4 * x ^ 2 * y ^ 2 := by
      nlinarith only [hh, sq_nonneg (x ^ 2 + y ^ 2 - z ^ 2)]
    have hy2 : y ^ 2 ≤ S := by nlinarith only [hxyz, sq_nonneg x, sq_nonneg z]
    have hle2 : 4 * Ar ^ 2 ≤ x ^ 2 * S := by nlinarith only [hle1, hy2, sq_nonneg x]
    rw [div_le_iff₀ hsqS]
    have hsq : (2 * Ar) ^ 2 ≤ (x * Real.sqrt S) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hS.le]; linarith only [hle2]
    nlinarith only [hsq, hAr, mul_pos hx hsqS]
  have hlb_a : 2 * Ar / Real.sqrt S ≤ a := hside_lb a b c ha hb hc hsum hheron
  have hlb_b : 2 * Ar / Real.sqrt S ≤ b := hside_lb b c a hb hc ha (by linarith only [hsum]) (by linarith only [hheron])
  have hlb_c : 2 * Ar / Real.sqrt S ≤ c := hside_lb c a b hc ha hb (by linarith only [hsum]) (by linarith only [hheron])
  have hpair_H : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ S → x + y ≤ H := by
    intro x y hxy
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hxy, sq_nonneg (x - y)]
  have hcase0 : δ ≤ (a + b + c) - H := by
    have hHsq : H ^ 2 = 2 * S := Real.sq_sqrt (by linarith only [hS])
    have hdiff : ((a + b + c) - H) * ((a + b + c) + H) =
        a * (b + c - a) + b * (c + a - b) + c * (a + b - c) := by
      have h1 : ((a + b + c) - H) * ((a + b + c) + H) = (a + b + c) ^ 2 - H ^ 2 := by ring
      rw [h1, hHsq, ← hsum]; ring
    have hnum : (a + b + c) * η ≤ a * (b + c - a) + b * (c + a - b) + c * (a + b - c) := by
      nlinarith only [ha, hb, hc, hη_a, hη_b, hη_c]
    have hden_le : (a + b + c) + H ≤ 4 * Real.sqrt S := by
      have h3 : Real.sqrt (3 * S) ≤ 2 * Real.sqrt S := by
        have hsq : Real.sqrt (3 * S) ^ 2 ≤ (2 * Real.sqrt S) ^ 2 := by
          rw [Real.sq_sqrt (by linarith only [hS]), mul_pow, Real.sq_sqrt hS.le]; linarith only [hS]
        nlinarith only [hsq, Real.sqrt_nonneg (3 * S), Real.sqrt_nonneg S]
      have h2 : H ≤ 2 * Real.sqrt S := by
        have hsq : H ^ 2 ≤ (2 * Real.sqrt S) ^ 2 := by
          rw [hHsq, mul_pow, Real.sq_sqrt hS.le]; linarith only [hS]
        nlinarith only [hsq, hsq2S, hsqS]
      linarith only [hp_le, h3, h2]
    have hmul1 : (η / 4) * ((a + b + c) + H) ≤ ((a + b + c) - H) * ((a + b + c) + H) := by
      rw [hdiff]
      have hstep1 : (η / 4) * ((a + b + c) + H) ≤ (η / 4) * (4 * Real.sqrt S) :=
        mul_le_mul_of_nonneg_left hden_le (by linarith only [hη])
      have hstep2 : (η / 4) * (4 * Real.sqrt S) = Real.sqrt S * η := by ring
      have hstep3 : Real.sqrt S * η ≤ (a + b + c) * η := mul_le_mul_of_nonneg_right hp_gt.le hη.le
      linarith only [hstep1, hstep2, hstep3, hnum]
    have hden_pos : 0 < (a + b + c) + H := by linarith only [hp_pos, hsq2S]
    have : η / 4 ≤ (a + b + c) - H := le_of_mul_le_mul_right hmul1 hden_pos
    linarith only [this, hδ1]
  have hcase3 : δ ≤ 2 * H - (a + b + c) := by
    have hHsq : H ^ 2 = 2 * S := Real.sq_sqrt (by linarith only [hS])
    have h3sq : Real.sqrt (3 * S) ^ 2 = 3 * S := Real.sq_sqrt (by linarith only [hS])
    have hSsq : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS.le
    have hprod : Real.sqrt (3 * S) * Real.sqrt S < 2 * S := by
      have hsq : (Real.sqrt (3 * S) * Real.sqrt S) ^ 2 < (2 * S) ^ 2 := by
        rw [mul_pow, h3sq, hSsq]; nlinarith only [hS]
      nlinarith only [hsq, mul_pos hsq3S hsqS, hS]
    have hlt : (Real.sqrt (3 * S) + Real.sqrt S) ^ 2 < (2 * H) ^ 2 := by
      have : (2 * H) ^ 2 = 8 * S := by nlinarith only [hHsq]
      nlinarith only [this, h3sq, hSsq, hprod]
    have hle : Real.sqrt (3 * S) + Real.sqrt S ≤ 2 * H := by nlinarith only [hlt, hsq3S, hsqS, hsq2S]
    linarith only [hle, hp_le, hδ3]
  refine ⟨hδ, fun l0 l1 l2 => ?_⟩
  cases l0 <;> cases l1 <;> cases l2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · linarith only [hcase0]
  · linarith only [hη_c, hδ1, hη]
  · linarith only [hη_b, hδ1, hη]
  · have := hpair_H b c (by nlinarith only [hsum, sq_nonneg a]); linarith only [this, hlb_a, hδ2]
  · linarith only [hη_a, hδ1, hη]
  · have := hpair_H a c (by nlinarith only [hsum, sq_nonneg b]); linarith only [this, hlb_b, hδ2]
  · have := hpair_H a b (by nlinarith only [hsum, sq_nonneg c]); linarith only [this, hlb_c, hδ2]
  · linarith only [hcase3]

lemma volume_biUnion_finset_le {α : Type*} (S : Finset α) (f : α → Set Plane) :
    volume (⋃ a ∈ S, f a) ≤ ∑ a ∈ S, volume (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by ext y; simp
    rw [h1, Finset.sum_insert ha]
    exact le_trans (measure_union_le _ _) (add_le_add le_rfl ih)

lemma volume_biUnion_finset_eq {α : Type*} (S : Finset α) (f : α → Set Plane)
    (hm : ∀ a ∈ S, MeasurableSet (f a))
    (hd : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (f a) (f b)) :
    volume (⋃ a ∈ S, f a) = ∑ a ∈ S, volume (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by ext y; simp
    have hms : MeasurableSet (⋃ x ∈ s, f x) :=
      Finset.measurableSet_biUnion s fun x hx => hm x (Finset.mem_insert_of_mem hx)
    have hdisj : Disjoint (f a) (⋃ x ∈ s, f x) := by
      rw [Set.disjoint_iUnion_right]
      intro x; rw [Set.disjoint_iUnion_right]; intro hx
      exact hd a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun heq => ha (heq ▸ hx))
    rw [h1, Finset.sum_insert ha, measure_union hdisj hms,
      ih (fun x hx => hm x (Finset.mem_insert_of_mem hx))
         (fun x hx y hy hxy => hd x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)]

private lemma part1_same_noeq_line {tiles : Set Region} (hTile : Tiling tiles)
    (hIncong : PairwiseIncongruent tiles) {A : Region → Placement} {A₀ : Placement}
    (hA : ∀ T ∈ tiles, region (A T) = T)
    (hA_out : ∀ T ∈ tiles, Congruent (outer (A T)) (outer A₀))
    {T_all : Finset Region} (hT_sub : ∀ T ∈ T_all, T ∈ tiles) :
    let Sides := T_all ×ˢ (Finset.univ : Finset (Fin 3))
    let I : (Region × Fin 3) → SInterval := fun s => sideInterval (A s.1) s.2
    (∀ s₁ ∈ Sides, ∀ s₂ ∈ Sides, s₁ ≠ s₂ →
      sideLine (A s₁.1) s₁.2 = sideLine (A s₂.1) s₂.2 → (I s₁).side = (I s₂).side →
      (I s₁).b ≤ (I s₂).a ∨ (I s₂).b ≤ (I s₁).a) ∧
    (∀ s₁ ∈ Sides, ∀ s₂ ∈ Sides,
      sideLine (A s₁.1) s₁.2 = sideLine (A s₂.1) s₂.2 → (I s₁).side ≠ (I s₂).side →
      ¬ ((I s₁).a = (I s₂).a ∧ (I s₁).b = (I s₂).b)) := by
  have hT_A : ∀ T ∈ T_all, region (A T) = T := fun T hT => hA T (hT_sub T hT)
  constructor
  · intro s₁ hs₁ s₂ hs₂ hne hline hside
    by_contra hnot; push Not at hnot
    set t := (max (sideInterval (A s₁.1) s₁.2).a (sideInterval (A s₂.1) s₂.2).a +
      min (sideInterval (A s₁.1) s₁.2).b (sideInterval (A s₂.1) s₂.2).b) / 2
    have ht_def : t = (max (sideInterval (A s₁.1) s₁.2).a (sideInterval (A s₂.1) s₂.2).a +
      min (sideInterval (A s₁.1) s₁.2).b (sideInterval (A s₂.1) s₂.2).b) / 2 := rfl
    have ht_lt : max (sideInterval (A s₁.1) s₁.2).a (sideInterval (A s₂.1) s₂.2).a <
        min (sideInterval (A s₁.1) s₁.2).b (sideInterval (A s₂.1) s₂.2).b :=
      lt_min (max_lt (sideInterval (A s₁.1) s₁.2).hab hnot.1)
        (max_lt hnot.2 (sideInterval (A s₂.1) s₂.2).hab)
    have ht1 : (sideInterval (A s₁.1) s₁.2).a < t ∧ t < (sideInterval (A s₁.1) s₁.2).b :=
      ⟨lt_of_le_of_lt (le_max_left _ _) (by linarith),
       lt_of_lt_of_le (by linarith) (min_le_left _ _)⟩
    have ht2 : (sideInterval (A s₂.1) s₂.2).a < t ∧ t < (sideInterval (A s₂.1) s₂.2).b :=
      ⟨lt_of_le_of_lt (le_max_right _ _) (by linarith),
       lt_of_lt_of_le (by linarith) (min_le_right _ _)⟩
    set v : Plane := t • sideU (A s₁.1) s₁.2 + sideC (A s₁.1) s₁.2 • perpVec (sideU (A s₁.1) s₁.2)
    have hv1 : v ∈ relIntSide (A s₁.1) s₁.2 := (linePt_mem_relIntSide_iff (A s₁.1) s₁.2 t).mpr ht1
    have hU : sideU (A s₁.1) s₁.2 = sideU (A s₂.1) s₂.2 := congrArg Prod.fst hline
    have hC : sideC (A s₁.1) s₁.2 = sideC (A s₂.1) s₂.2 := congrArg Prod.snd hline
    have hv2 : v ∈ relIntSide (A s₂.1) s₂.2 := by
      have hv_eq : v = t • sideU (A s₂.1) s₂.2 + sideC (A s₂.1) s₂.2 • perpVec (sideU (A s₂.1) s₂.2) := by
        simp only [v, hU, hC]
      rw [hv_eq]
      exact (linePt_mem_relIntSide_iff (A s₂.1) s₂.2 t).mpr ht2
    by_cases hT : s₁.1 = s₂.1
    · have hi : s₁.2 = s₂.2 := relIntSide_unique_idx (A s₁.1) hv1 (hT ▸ hv2)
      exact hne (Prod.ext hT hi)
    · have hT1 : s₁.1 ∈ T_all := (Finset.mem_product.mp hs₁).1
      have hT2 : s₂.1 ∈ T_all := (Finset.mem_product.mp hs₂).1
      have hdisj : Disjoint (interior (region (A s₁.1))) (interior (region (A s₂.1))) := by
        rw [hT_A s₁.1 hT1, hT_A s₂.1 hT2]
        exact hTile.2.2 s₁.1 (hT_sub s₁.1 hT1) s₂.1 (hT_sub s₂.1 hT2) hT
      have hopp := two_relIntSide_opposite_normals hdisj hv1 hv2
      have heq := (sideInterval_side_eq_iff hU).mp hside
      have h0 : sideNormal (A s₁.1) s₁.2 = 0 := by
        have h1 : sideNormal (A s₁.1) s₁.2 = -sideNormal (A s₁.1) s₁.2 := heq.trans hopp
        have h2 := congrArg (fun x => x + sideNormal (A s₁.1) s₁.2) h1
        simp only [neg_add_cancel] at h2
        have h3 : (2 : ℝ) • sideNormal (A s₁.1) s₁.2 = 0 := by rw [two_smul]; exact h2
        exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
      have hn := norm_sideNormal (A s₁.1) s₁.2
      rw [h0, norm_zero] at hn; norm_num at hn
  · intro s₁ hs₁ s₂ hs₂ hline hsne ⟨ha_eq, hb_eq⟩
    have hT1 : s₁.1 ∈ T_all := (Finset.mem_product.mp hs₁).1
    have hT2 : s₂.1 ∈ T_all := (Finset.mem_product.mp hs₂).1
    have hTne : s₁.1 ≠ s₂.1 := by
      intro heq
      set t := ((sideInterval (A s₁.1) s₁.2).a + (sideInterval (A s₁.1) s₁.2).b) / 2
      have ht_def : t = ((sideInterval (A s₁.1) s₁.2).a + (sideInterval (A s₁.1) s₁.2).b) / 2 := rfl
      have hU : sideU (A s₁.1) s₁.2 = sideU (A s₂.1) s₂.2 := congrArg Prod.fst hline
      have hC : sideC (A s₁.1) s₁.2 = sideC (A s₂.1) s₂.2 := congrArg Prod.snd hline
      set v : Plane := t • sideU (A s₁.1) s₁.2 + sideC (A s₁.1) s₁.2 • perpVec (sideU (A s₁.1) s₁.2)
      have hv1 : v ∈ relIntSide (A s₁.1) s₁.2 :=
        (linePt_mem_relIntSide_iff (A s₁.1) s₁.2 t).mpr
          ⟨by linarith [(sideInterval (A s₁.1) s₁.2).hab], by linarith [(sideInterval (A s₁.1) s₁.2).hab]⟩
      have hv2 : v ∈ relIntSide (A s₂.1) s₂.2 := by
        have hv_eq : v = t • sideU (A s₂.1) s₂.2 + sideC (A s₂.1) s₂.2 • perpVec (sideU (A s₂.1) s₂.2) := by
          simp only [v, hU, hC]
        rw [hv_eq]
        exact (linePt_mem_relIntSide_iff (A s₂.1) s₂.2 t).mpr
          ⟨by linarith [(sideInterval (A s₁.1) s₁.2).hab, ha_eq, hb_eq],
           by linarith [(sideInterval (A s₁.1) s₁.2).hab, ha_eq, hb_eq]⟩
      have hi : s₁.2 = s₂.2 := relIntSide_unique_idx (A s₁.1) hv1 (heq ▸ hv2)
      have hpeq : s₁ = s₂ := Prod.ext heq hi
      exact hsne (by rw [hpeq])
    have hlen : dist (sideEnd1 (A s₁.1) s₁.2) (sideEnd2 (A s₁.1) s₁.2) =
        dist (sideEnd1 (A s₂.1) s₂.2) (sideEnd2 (A s₂.1) s₂.2) := by
      rw [← sideInterval_len, ← sideInterval_len, ha_eq, hb_eq]
    have hcong : Congruent (region (A s₁.1)) (region (A s₂.1)) := by
      apply congruent_of_shared_side (congruent_trans (hA_out s₁.1 (hT_sub s₁.1 hT1))
        (congruent_symm (hA_out s₂.1 (hT_sub s₂.1 hT2))))
      refine ⟨s₁.2 + 1, s₂.2 + 1, ?_⟩
      dsimp only
      rw [vert_eq_vec, vert_eq_vec, vert_eq_vec, vert_eq_vec]
      have ha1 : (s₁.2 + 1) + 1 = s₁.2 + 2 := by rw [add_assoc]; rfl
      have ha2 : (s₂.2 + 1) + 1 = s₂.2 + 2 := by rw [add_assoc]; rfl
      rw [ha1, ha2]; exact hlen
    rw [hT_A s₁.1 hT1, hT_A s₂.1 hT2] at hcong
    exact hIncong s₁.1 (hT_sub s₁.1 hT1) s₂.1 (hT_sub s₂.1 hT2) hTne hcong

private lemma sideAdjIn_symm {A : Region → Placement} {T_all : Finset Region}
    {x y : Region × Fin 3} (h : sideAdjIn A T_all x y) : sideAdjIn A T_all y x :=
  ⟨h.2.1, h.1, h.2.2.1.symm, sOverlap_symm h.2.2.2⟩

private lemma mem_sideComp_iff (A : Region → Placement) (T_all : Finset Region)
    (s t : Region × Fin 3) :
    t ∈ sideComp A T_all s ↔
      t ∈ T_all ×ˢ (Finset.univ : Finset (Fin 3)) ∧
      Relation.ReflTransGen (sideAdjIn A T_all) s t := by
  classical
  unfold sideComp; exact Finset.mem_filter

private lemma mem_sideComps_iff (A : Region → Placement) (T_all : Finset Region)
    (K : Finset (Region × Fin 3)) :
    K ∈ sideComps A T_all ↔
      ∃ s ∈ T_all ×ˢ (Finset.univ : Finset (Fin 3)), sideComp A T_all s = K := by
  classical
  unfold sideComps; exact Finset.mem_image

private lemma mem_bdryTiles_iff (T_all : Finset Region) (R D : ℝ) (T : Region) :
    T ∈ bdryTiles T_all R D ↔ T ∈ T_all ∧ ¬ (T ⊆ Metric.closedBall (0 : Plane) (R - D)) := by
  classical
  unfold bdryTiles; exact Finset.mem_filter

private lemma mem_excTiles_iff (A : Region → Placement) (T_all : Finset Region) (T : Region) :
    T ∈ excTiles A T_all ↔ T ∈ T_all ∧ ∃ i : Fin 3,
      ¬ isTight3 (fun s : Region × Fin 3 => sideInterval (A s.1) s.2) (sideComp A T_all (T, i)) := by
  classical
  unfold excTiles; exact Finset.mem_filter

private lemma sideComp_self (A : Region → Placement) (T_all : Finset Region)
    {s : Region × Fin 3} (hs : s ∈ T_all ×ˢ (Finset.univ : Finset (Fin 3))) :
    s ∈ sideComp A T_all s :=
  (mem_sideComp_iff A T_all s s).mpr ⟨hs, Relation.ReflTransGen.refl⟩

private lemma sideComp_eq_of_mem (A : Region → Placement) (T_all : Finset Region)
    {s t : Region × Fin 3} (ht : t ∈ sideComp A T_all s) :
    sideComp A T_all t = sideComp A T_all s := by
  have hst : Relation.ReflTransGen (sideAdjIn A T_all) s t := ((mem_sideComp_iff A T_all s t).mp ht).2
  have hts : Relation.ReflTransGen (sideAdjIn A T_all) t s :=
    reflTransGen_symm sideAdjIn_symm hst
  ext x
  rw [mem_sideComp_iff, mem_sideComp_iff]
  exact ⟨fun ⟨hx, htx⟩ => ⟨hx, Relation.ReflTransGen.trans hst htx⟩,
         fun ⟨hx, hsx⟩ => ⟨hx, Relation.ReflTransGen.trans hts hsx⟩⟩

private lemma sideComps_props (A : Region → Placement) (T_all : Finset Region) :
    let Sides := T_all ×ˢ (Finset.univ : Finset (Fin 3))
    let Comps := sideComps A T_all
    (∀ K ∈ Comps, K ⊆ Sides) ∧
    (∀ K ∈ Comps, K.Nonempty) ∧
    (∀ K₁ ∈ Comps, ∀ K₂ ∈ Comps, K₁ ≠ K₂ → Disjoint K₁ K₂) ∧
    (Comps.biUnion id = Sides) ∧
    (∀ K ∈ Comps, ∀ x ∈ K, ∀ y ∈ K, sideLine (A x.1) x.2 = sideLine (A y.1) y.2) ∧
    (∀ K ∈ Comps, ∀ X Y : Finset (Region × Fin 3),
      X.Nonempty → Y.Nonempty → X ∪ Y = K → Disjoint X Y →
      ∃ i ∈ X, ∃ j ∈ Y, sOverlap (sideInterval (A i.1) i.2) (sideInterval (A j.1) j.2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    obtain ⟨s, _, rfl⟩ := (mem_sideComps_iff A T_all K).mp hK
    intro x hx; exact ((mem_sideComp_iff A T_all s x).mp hx).1
  · intro K hK
    obtain ⟨s, hs, rfl⟩ := (mem_sideComps_iff A T_all K).mp hK
    exact ⟨s, sideComp_self A T_all hs⟩
  · intro K₁ hK₁ K₂ hK₂ hne
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨s₁, _, rfl⟩ := (mem_sideComps_iff A T_all K₁).mp hK₁
    obtain ⟨s₂, _, rfl⟩ := (mem_sideComps_iff A T_all K₂).mp hK₂
    exact hne ((sideComp_eq_of_mem A T_all hx1).symm.trans (sideComp_eq_of_mem A T_all hx2))
  · ext x; simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨K, hK, hxK⟩
      obtain ⟨s, _, rfl⟩ := (mem_sideComps_iff A T_all K).mp hK
      exact ((mem_sideComp_iff A T_all s x).mp hxK).1
    · intro hx
      exact ⟨sideComp A T_all x, (mem_sideComps_iff A T_all _).mpr ⟨x, hx, rfl⟩, sideComp_self A T_all hx⟩
  · intro K hK x hx y hy
    obtain ⟨s, _, rfl⟩ := (mem_sideComps_iff A T_all K).mp hK
    have hxy := Relation.ReflTransGen.trans
      (reflTransGen_symm sideAdjIn_symm ((mem_sideComp_iff A T_all s x).mp hx).2)
      ((mem_sideComp_iff A T_all s y).mp hy).2
    exact reflTransGen_const (f := fun z : Region × Fin 3 => sideLine (A z.1) z.2)
      (fun h => h.2.2.1) hxy
  · intro K hK X Y ⟨x, hx⟩ ⟨y, hy⟩ hXY hdisj
    obtain ⟨s, _, rfl⟩ := (mem_sideComps_iff A T_all K).mp hK
    have hxK : x ∈ sideComp A T_all s := hXY ▸ Finset.mem_union_left Y hx
    have hyK : y ∈ sideComp A T_all s := hXY ▸ Finset.mem_union_right X hy
    have hxy := Relation.ReflTransGen.trans
      (reflTransGen_symm sideAdjIn_symm ((mem_sideComp_iff A T_all s x).mp hxK).2)
      ((mem_sideComp_iff A T_all s y).mp hyK).2
    have hy_notX : y ∉ X := fun h => Finset.disjoint_left.mp hdisj h hy
    obtain ⟨u, v, huX, hvnotX, huv⟩ := reflTransGen_cross (P := fun z => z ∈ X) hxy hx hy_notX
    have huK : u ∈ sideComp A T_all s := hXY ▸ Finset.mem_union_left Y huX
    have hvK : v ∈ sideComp A T_all s := (mem_sideComp_iff A T_all s v).mpr ⟨huv.2.1,
      Relation.ReflTransGen.trans ((mem_sideComp_iff A T_all s u).mp huK).2 (Relation.ReflTransGen.single huv)⟩
    have hvY : v ∈ Y := by
      rcases Finset.mem_union.mp (hXY.symm ▸ hvK) with h | h
      · exact False.elim (hvnotX h)
      · exact h
    exact ⟨u, huX, v, hvY, huv.2.2.2⟩

private lemma part1_comp_zero_sum (A : Region → Placement) (T_all : Finset Region) (H : ℝ) :
    ∑ T ∈ T_all, ∑ i : Fin 3, sideWeight A T_all H (T, i) = 0 := by
  classical
  obtain ⟨_, _, hComps_disj, hComps_union, _, _⟩ := sideComps_props A T_all
  let I : (Region × Fin 3) → SInterval := fun s => sideInterval (A s.1) s.2
  have hw_comp_zero : ∀ K ∈ sideComps A T_all, ∑ s ∈ K, sideWeight A T_all H s = 0 := by
    intro K hK
    have hcomp_s : ∀ s ∈ K, sideComp A T_all s = K := fun s hs => by
      obtain ⟨r, _, rfl⟩ := (mem_sideComps_iff A T_all K).mp hK
      exact sideComp_eq_of_mem A T_all hs
    by_cases ht : isTight3 I K
    · have ⟨l, s₁, s₂, hKeq, hl1, hl2, h12, hs12, hls1, hla, hmid, hlb⟩ := ht
      have hlK : l ∈ K := hKeq ▸ by simp
      have hs1K : s₁ ∈ K := hKeq ▸ by simp
      have hs2K : s₂ ∈ K := hKeq ▸ by simp
      have hlong_l : isLongSide A T_all l := by
        refine ⟨hcomp_s l hlK ▸ ht, fun y hy hys => ?_⟩
        rw [hcomp_s l hlK, hKeq] at hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · rfl
        · rcases Finset.mem_insert.mp hy' with rfl | hy''
          · exact False.elim (hls1 hys.symm)
          · rw [Finset.mem_singleton.mp hy''] at hys
            exact False.elim (hls1 (hs12.trans hys).symm)
      have hnot_s1 : ¬ isLongSide A T_all s₁ :=
        fun h => h12.symm (h.2 s₂ (hcomp_s s₁ hs1K ▸ hs2K) hs12.symm)
      have hnot_s2 : ¬ isLongSide A T_all s₂ :=
        fun h => h12 (h.2 s₁ (hcomp_s s₂ hs2K ▸ hs1K) hs12)
      have hwl : sideWeight A T_all H l = 2 * H / 3 - ((I l).b - (I l).a) := by
        simp only [sideWeight, I, hcomp_s l hlK, if_pos ht, if_pos hlong_l]
      have hws1 : sideWeight A T_all H s₁ = ((I s₁).b - (I s₁).a) - H / 3 := by
        simp only [sideWeight, I, hcomp_s s₁ hs1K, if_pos ht, if_neg hnot_s1]
      have hws2 : sideWeight A T_all H s₂ = ((I s₂).b - (I s₂).a) - H / 3 := by
        simp only [sideWeight, I, hcomp_s s₂ hs2K, if_pos ht, if_neg hnot_s2]
      rw [hKeq, Finset.sum_insert (by simp [hl1, hl2]), Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton, hwl, hws1, hws2]
      linarith
    · apply Finset.sum_eq_zero
      intro s hs
      simp only [sideWeight, I, hcomp_s s hs, if_neg ht]
  have h1 : ∑ T ∈ T_all, ∑ i : Fin 3, sideWeight A T_all H (T, i) =
      ∑ s ∈ T_all ×ˢ (Finset.univ : Finset (Fin 3)), sideWeight A T_all H s :=
    (Finset.sum_product _ _ _).symm
  rw [h1, ← hComps_union, Finset.sum_biUnion (t := id)
    (fun K₁ hK₁ K₂ hK₂ hne => hComps_disj K₁ hK₁ K₂ hK₂ hne)]
  exact Finset.sum_eq_zero hw_comp_zero

private lemma compSubPts_props {tiles : Set Region} (hTile : Tiling tiles)
    {A : Region → Placement} (hA : ∀ T ∈ tiles, region (A T) = T)
    {T_all : Finset Region} (hT_sub : ∀ T ∈ T_all, T ∈ tiles) :
    let I : (Region × Fin 3) → SInterval := fun s => sideInterval (A s.1) s.2
    let Comps := sideComps A T_all
    (∀ K ∈ Comps, (compSubPts A K).card =
      ((K.image (fun i => (I i).a) ∪ K.image (fun i => (I i).b)).filter
        (fun x => ∃ j ∈ K, (I j).a < x ∧ x < (I j).b)).card) ∧
    (∀ K ∈ Comps, ∀ p ∈ compSubPts A K,
      (∃ s₁ ∈ K, ∃ k₁ : Fin 3, p = vert (A s₁.1) k₁) ∧
      (∃ s₀ ∈ K, p ∈ relIntSide (A s₀.1) s₀.2)) ∧
    (∀ K₁ ∈ Comps, ∀ K₂ ∈ Comps, K₁ ≠ K₂ → Disjoint (compSubPts A K₁) (compSubPts A K₂)) := by
  classical
  have hT_A : ∀ T ∈ T_all, region (A T) = T := fun T hT => hA T (hT_sub T hT)
  obtain ⟨hComps_sub, hComps_ne, hComps_disj, _, hComps_line, _⟩ := sideComps_props A T_all
  have hcard : ∀ K ∈ sideComps A T_all, (compSubPts A K).card =
      ((K.image (fun i => (sideInterval (A i.1) i.2).a) ∪ K.image (fun i => (sideInterval (A i.1) i.2).b)).filter
        (fun x => ∃ j ∈ K, (sideInterval (A j.1) j.2).a < x ∧ x < (sideInterval (A j.1) j.2).b)).card := by
    intro K hK
    have hne := hComps_ne K hK
    simp only [compSubPts, dif_pos hne]
    apply Finset.card_image_of_injOn
    intro x₁ _ x₂ _ heq
    set s := hne.choose
    have hmu : inner ℝ (perpVec (sideU (A s.1) s.2)) (sideU (A s.1) s.2) = 0 := by
      rw [real_inner_comm]; exact inner_self_perpVec _
    have h1 := congrArg (fun p => inner ℝ p (sideU (A s.1) s.2)) heq
    simp only [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, norm_sideU, hmu] at h1
    simpa using h1
  have hmem : ∀ K ∈ sideComps A T_all, ∀ p ∈ compSubPts A K,
      (∃ s₁ ∈ K, ∃ k₁ : Fin 3, p = vert (A s₁.1) k₁) ∧
      (∃ s₀ ∈ K, p ∈ relIntSide (A s₀.1) s₀.2) := by
    intro K hK p hp
    have hne := hComps_ne K hK
    simp only [compSubPts, dif_pos hne] at hp
    set s_rep := hne.choose
    have hs_rep : s_rep ∈ K := hne.choose_spec
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx_end, s₀, hs₀, hxa, hxb⟩ := Finset.mem_filter.mp hx
    have hpt_eq : ∀ s ∈ K,
        x • sideU (A s_rep.1) s_rep.2 + sideC (A s_rep.1) s_rep.2 • perpVec (sideU (A s_rep.1) s_rep.2) =
        x • sideU (A s.1) s.2 + sideC (A s.1) s.2 • perpVec (sideU (A s.1) s.2) := by
      intro s hs
      have hl := hComps_line K hK s_rep hs_rep s hs
      have hU : sideU (A s_rep.1) s_rep.2 = sideU (A s.1) s.2 := congrArg Prod.fst hl
      have hC : sideC (A s_rep.1) s_rep.2 = sideC (A s.1) s.2 := congrArg Prod.snd hl
      rw [hU, hC]
    constructor
    · rcases Finset.mem_union.mp hx_end with h | h
      · obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp h
        rw [hpt_eq s₁ hs₁]
        rcases (sideEnd_line_coords (A s₁.1) s₁.2).1 with he | he
        · exact ⟨s₁, hs₁, s₁.2 + 1, he⟩
        · exact ⟨s₁, hs₁, s₁.2 + 2, he⟩
      · obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp h
        rw [hpt_eq s₁ hs₁]
        rcases (sideEnd_line_coords (A s₁.1) s₁.2).2 with he | he
        · exact ⟨s₁, hs₁, s₁.2 + 1, he⟩
        · exact ⟨s₁, hs₁, s₁.2 + 2, he⟩
    · refine ⟨s₀, hs₀, ?_⟩
      rw [hpt_eq s₀ hs₀]
      exact (linePt_mem_relIntSide_iff (A s₀.1) s₀.2 x).mpr ⟨hxa, hxb⟩
  refine ⟨hcard, hmem, ?_⟩
  intro K₁ hK₁ K₂ hK₂ hne
  rw [Finset.disjoint_left]; intro p hp1 hp2
  obtain ⟨⟨s₁, hs₁, k₁, hpv⟩, ⟨s₀, hs₀, hps₀⟩⟩ := hmem K₁ hK₁ p hp1
  obtain ⟨_, ⟨t₀, ht₀, hpt₀⟩⟩ := hmem K₂ hK₂ p hp2
  have hst : s₀ = t₀ := by
    by_cases hT : s₀.1 = t₀.1
    · exact Prod.ext hT (relIntSide_unique_idx (A s₀.1) hps₀ (hT ▸ hpt₀))
    · exfalso
      have hs0T := (Finset.mem_product.mp (hComps_sub K₁ hK₁ hs₀)).1
      have ht0T := (Finset.mem_product.mp (hComps_sub K₂ hK₂ ht₀)).1
      have hs1T := (Finset.mem_product.mp (hComps_sub K₁ hK₁ hs₁)).1
      have hs01 : s₀.1 ≠ s₁.1 := fun heq => relIntSide_ne_vert (A s₀.1) hps₀ (heq ▸ hpv)
      have hAB : Disjoint (interior (region (A s₀.1))) (interior (region (A t₀.1))) := by
        rw [hT_A s₀.1 hs0T, hT_A t₀.1 ht0T]
        exact hTile.2.2 s₀.1 (hT_sub s₀.1 hs0T) t₀.1 (hT_sub t₀.1 ht0T) hT
      have hAC : Disjoint (interior (region (A s₀.1))) (interior (region (A s₁.1))) := by
        rw [hT_A s₀.1 hs0T, hT_A s₁.1 hs1T]
        exact hTile.2.2 s₀.1 (hT_sub s₀.1 hs0T) s₁.1 (hT_sub s₁.1 hs1T) hs01
      have hBC : A t₀.1 = A s₁.1 ∨ Disjoint (interior (region (A t₀.1))) (interior (region (A s₁.1))) := by
        by_cases heq : t₀.1 = s₁.1
        · left; rw [heq]
        · right; rw [hT_A t₀.1 ht0T, hT_A s₁.1 hs1T]
          exact hTile.2.2 t₀.1 (hT_sub t₀.1 ht0T) s₁.1 (hT_sub s₁.1 hs1T) heq
      obtain ⟨m, hm⟩ := subdividing_forces_vertex hAB hBC hAC hps₀ hpv
        (relIntSide_subset_region (A t₀.1) t₀.2 hpt₀)
      exact relIntSide_ne_vert (A t₀.1) hpt₀ hm
  rw [hst] at hs₀
  exact Finset.disjoint_left.mp (hComps_disj K₁ hK₁ K₂ hK₂ hne) hs₀ ht₀

private lemma part1_comp_exc_bound {tiles : Set Region} (hTile : Tiling tiles)
    (hIncong : PairwiseIncongruent tiles) {A : Region → Placement} {A₀ : Placement}
    (hA : ∀ T ∈ tiles, region (A T) = T)
    (hA_out : ∀ T ∈ tiles, Congruent (outer (A T)) (outer A₀))
    {D R : ℝ} (hD_pos : 0 < D) {T_all : Finset Region} (T₀ : Region)
    (hT_mem : ∀ T, T ∈ T_all ↔ T ∈ tiles ∧ (T ∩ Metric.closedBall (0 : Plane) R).Nonempty) :
    (excTiles A T_all).card ≤ 45 * (bdryTiles T_all R D).card := by
  classical
  have hT_sub : ∀ T ∈ T_all, T ∈ tiles := fun T hT => ((hT_mem T).mp hT).1
  have hT_A : ∀ T ∈ T_all, region (A T) = T := fun T hT => hA T (hT_sub T hT)
  let B := bdryTiles T_all R D
  let Sides := T_all ×ˢ (Finset.univ : Finset (Fin 3))
  let I : (Region × Fin 3) → SInterval := fun s => sideInterval (A s.1) s.2
  let Comps := sideComps A T_all
  obtain ⟨hComps_sub, hComps_ne, hComps_disj, hComps_union, hComps_line, hComps_conn⟩ :=
    sideComps_props A T_all
  obtain ⟨hsame_line, hnoeq_line⟩ := part1_same_noeq_line hTile hIncong hA hA_out hT_sub
  obtain ⟨hsubPts_card, hsubPts_props, hsubPts_disj⟩ := compSubPts_props hTile hA hT_sub
  let AllVerts : Finset Plane :=
    T_all.biUnion (fun T => {vert (A T) 0, vert (A T) 1, vert (A T) 2})
  let V_sub : Finset Plane := AllVerts.filter (fun v =>
    v ∈ Metric.closedBall (0 : Plane) (R - D) ∧
    ∃ T₀ ∈ T_all, ∃ i₀ : Fin 3, v ∈ relIntSide (A T₀) i₀)
  have hV_sub_le : V_sub.card ≤ T_all.card := by
    apply card_Vsub_le_card_T hTile hA hD_pos hT_mem
    intro v hv
    obtain ⟨hv_av, hv_ball, hv_ex⟩ := Finset.mem_filter.mp hv
    obtain ⟨T₁, hT₁, hvT₁⟩ := Finset.mem_biUnion.mp hv_av
    have hk₁ : ∃ k₁ : Fin 3, v = vert (A T₁) k₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT₁
      rcases hvT₁ with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    exact ⟨hv_ball, ⟨T₁, hT₁, hk₁⟩, hv_ex⟩
  let C_tight := Comps.filter (fun K => isTight3 I K)
  let C_loose := Comps.filter (fun K => 4 ≤ K.card)
  let C_bad := Comps.filter (fun K => K.card ≤ 3 ∧ ¬ isTight3 I K)
  have htight_card : ∀ K ∈ C_tight, K.card = 3 := by
    intro K hK
    obtain ⟨l, s₁, s₂, rfl, hl1, hl2, h12, _⟩ := (Finset.mem_filter.mp hK).2
    rw [Finset.card_insert_of_notMem (by simp [hl1, hl2]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hC_disj_tl : Disjoint C_tight C_loose :=
    Finset.disjoint_filter.mpr fun K hK h1 h2 => by
      have hc := htight_card K (Finset.mem_filter.mpr ⟨hK, h1⟩); omega
  have hC_disj_tb : Disjoint C_tight C_bad :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1
  have hC_disj_lb : Disjoint C_loose C_bad :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hC_union : C_tight ∪ C_loose ∪ C_bad = Comps := by
    ext K; simp only [C_tight, C_loose, C_bad, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hK
      by_cases ht : isTight3 I K
      · exact Or.inl (Or.inl ⟨hK, ht⟩)
      · by_cases hl : 4 ≤ K.card
        · exact Or.inl (Or.inr ⟨hK, hl⟩)
        · exact Or.inr ⟨hK, by omega, ht⟩
  have hbad_has_B : ∀ K ∈ C_bad, ∃ s ∈ K, s.1 ∈ B := by
    intro K hK
    obtain ⟨hKC, hK3, hKnt⟩ := Finset.mem_filter.mp hK
    obtain ⟨s₀, hs₀⟩ := hComps_ne K hKC
    let S_line := Sides.filter (fun s => sideLine (A s.1) s.2 = sideLine (A s₀.1) s₀.2)
    have hKS : K ⊆ S_line := fun s hs => Finset.mem_filter.mpr
      ⟨hComps_sub K hKC hs, hComps_line K hKC s hs s₀ hs₀⟩
    have hclosed : ∀ i ∈ K, ∀ j ∈ S_line, sOverlap (I i) (I j) → j ∈ K := by
      intro i hi j hj hov
      obtain ⟨s, _, rfl⟩ := (mem_sideComps_iff A T_all K).mp hKC
      have hi' := (mem_sideComp_iff A T_all s i).mp hi
      have hjS := (Finset.mem_filter.mp hj).1
      have hline : sideLine (A i.1) i.2 = sideLine (A j.1) j.2 :=
        (hComps_line (sideComp A T_all s) hKC i hi s₀ hs₀).trans (Finset.mem_filter.mp hj).2.symm
      exact (mem_sideComp_iff A T_all s j).mpr ⟨hjS, Relation.ReflTransGen.tail hi'.2
        ⟨hi'.1, hjS, hline, hov⟩⟩
    obtain ⟨s, hsK, c₀, d₀, hc₀, hcd, hd₀, hunc⟩ := comp_uncovered_of_not_tight3 I S_line K hKS
      (hComps_ne K hKC) hclosed
      (fun i hi j hj hij hs => hsame_line i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hs)
      (fun i hi j hj hs => hnoeq_line i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hs)
      (hComps_conn K hKC) hK3 hKnt
    have hsT : s.1 ∈ T_all := (Finset.mem_product.mp (hComps_sub K hKC hsK)).1
    have hnotSub : ¬ (s.1 ⊆ Metric.closedBall (0 : Plane) (R - D)) := by
      apply uncovered_side_forces_boundary hTile hA hD_pos hT_mem hsT s.2 hc₀ hcd hd₀
      intro T' hT' j hline' hsne'
      have hjS : (T', j) ∈ S_line := Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hT', Finset.mem_univ j⟩,
         hline'.trans (hComps_line K hKC s hsK s₀ hs₀)⟩
      exact hunc (T', j) hjS hsne'
    exact ⟨s, hsK, (mem_bdryTiles_iff T_all R D s.1).mpr ⟨hsT, hnotSub⟩⟩
  have hC_bad_le : C_bad.card ≤ 3 * B.card := by
    choose f hfK hfB using hbad_has_B
    let g : Finset (Region × Fin 3) → Region × Fin 3 := fun K => if h : K ∈ C_bad then f K h else (T₀, 0)
    have hinj : Set.InjOn g (C_bad : Set (Finset (Region × Fin 3))) := by
      intro K₁ hK₁ K₂ hK₂ heq
      have hK₁' : K₁ ∈ C_bad := hK₁
      have hK₂' : K₂ ∈ C_bad := hK₂
      by_contra hne
      have h1 : g K₁ ∈ K₁ := by dsimp only [g]; rw [dif_pos hK₁']; exact hfK K₁ hK₁'
      have h2 : g K₂ ∈ K₂ := by dsimp only [g]; rw [dif_pos hK₂']; exact hfK K₂ hK₂'
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hComps_disj K₁ (Finset.mem_filter.mp hK₁').1
        K₂ (Finset.mem_filter.mp hK₂').1 hne) h1 h2
    calc C_bad.card = (C_bad.image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (B ×ˢ (Finset.univ : Finset (Fin 3))).card := Finset.card_le_card (by
          intro s hs; obtain ⟨K, hK, rfl⟩ := Finset.mem_image.mp hs
          dsimp only [g]; rw [dif_pos hK]
          exact Finset.mem_product.mpr ⟨hfB K hK, Finset.mem_univ _⟩)
      _ = 3 * B.card := by simp [Finset.card_product, mul_comm]
  have hU_le : ∑ K ∈ C_bad, K.card ≤ 9 * B.card := by
    calc ∑ K ∈ C_bad, K.card
        ≤ ∑ _K ∈ C_bad, 3 := Finset.sum_le_sum fun K hK => (Finset.mem_filter.mp hK).2.1
      _ = 3 * C_bad.card := by simp [mul_comm]
      _ ≤ 9 * B.card := by omega
  have htight_sub_pos : ∀ K ∈ C_tight, 1 ≤ (compSubPts A K).card := by
    intro K hK
    rw [hsubPts_card K (Finset.mem_filter.mp hK).1]
    obtain ⟨l, s₁, s₂, hKeq, _, _, _, _, _, hla, hmid, hlb⟩ := (Finset.mem_filter.mp hK).2
    refine Finset.card_pos.mpr ⟨(I s₁).b, Finset.mem_filter.mpr ⟨?_, l, hKeq ▸ by simp, ?_, ?_⟩⟩
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hKeq ▸ by simp))
    · linarith [(I s₁).hab]
    · linarith [(I s₂).hab]
  have hloose_sub : ∀ K ∈ C_loose, K.card ≤ 2 * (compSubPts A K).card := by
    intro K hK
    obtain ⟨hKC, hK4⟩ := Finset.mem_filter.mp hK
    rw [hsubPts_card K hKC]
    have hge := comp_sub_card_ge I K (hComps_ne K hKC)
      (fun i hi j hj hij hs => hsame_line i (hComps_sub K hKC hi) j (hComps_sub K hKC hj) hij
        (hComps_line K hKC i hi j hj) hs)
      (hComps_conn K hKC)
    dsimp only [I] at hge ⊢
    omega
  let VertB : Finset Plane := B.biUnion (fun T => {vert (A T) 0, vert (A T) 1, vert (A T) 2})
  have hVertB_card : VertB.card ≤ 3 * B.card := by
    calc VertB.card
        ≤ ∑ T ∈ B, ({vert (A T) 0, vert (A T) 1, vert (A T) 2} : Finset Plane).card := Finset.card_biUnion_le
      _ ≤ ∑ _T ∈ B, 3 := Finset.sum_le_sum fun T _ => by
          calc ({vert (A T) 0, vert (A T) 1, vert (A T) 2} : Finset Plane).card
              ≤ ({vert (A T) 1, vert (A T) 2} : Finset Plane).card + 1 := Finset.card_insert_le _ _
            _ ≤ ({vert (A T) 2} : Finset Plane).card + 1 + 1 := by
                linarith [Finset.card_insert_le (vert (A T) 1) {vert (A T) 2}]
            _ = 3 := by simp
      _ = 3 * B.card := by simp [mul_comm]
  have hAllSub_le : ((C_tight ∪ C_loose).biUnion (compSubPts A)).card ≤ T_all.card + 3 * B.card := by
    have hsub : (C_tight ∪ C_loose).biUnion (compSubPts A) ⊆ V_sub ∪ VertB := by
      intro p hp
      obtain ⟨K, hK, hpK⟩ := Finset.mem_biUnion.mp hp
      have hKC : K ∈ Comps := by
        rcases Finset.mem_union.mp hK with h | h <;> exact (Finset.mem_filter.mp h).1
      obtain ⟨⟨s₁, hs₁, k₁, rfl⟩, ⟨s₀, hs₀, hps₀⟩⟩ := hsubPts_props K hKC p hpK
      have hs₁T := (Finset.mem_product.mp (hComps_sub K hKC hs₁)).1
      have hs₀T := (Finset.mem_product.mp (hComps_sub K hKC hs₀)).1
      by_cases hB1 : s₁.1 ∈ B
      · apply Finset.mem_union_right
        refine Finset.mem_biUnion.mpr ⟨s₁.1, hB1, ?_⟩; fin_cases k₁ <;> simp
      · apply Finset.mem_union_left
        have hsub1 : s₁.1 ⊆ Metric.closedBall (0 : Plane) (R - D) := by
          by_contra hnot; exact hB1 ((mem_bdryTiles_iff T_all R D s₁.1).mpr ⟨hs₁T, hnot⟩)
        have hv_mem_ball : vert (A s₁.1) k₁ ∈ Metric.closedBall (0 : Plane) (R - D) := by
          have hm := vert_mem_region (A s₁.1) k₁
          rw [hT_A s₁.1 hs₁T] at hm
          exact hsub1 hm
        have hv_av : vert (A s₁.1) k₁ ∈ AllVerts := by
          refine Finset.mem_biUnion.mpr ⟨s₁.1, hs₁T, ?_⟩; fin_cases k₁ <;> simp
        exact Finset.mem_filter.mpr ⟨hv_av, hv_mem_ball, s₀.1, hs₀T, s₀.2, hps₀⟩
    calc ((C_tight ∪ C_loose).biUnion (compSubPts A)).card
        ≤ (V_sub ∪ VertB).card := Finset.card_le_card hsub
      _ ≤ V_sub.card + VertB.card := Finset.card_union_le _ _
      _ ≤ T_all.card + 3 * B.card := by omega
  have hSub_eq : ((C_tight ∪ C_loose).biUnion (compSubPts A)).card =
      ∑ K ∈ C_tight, (compSubPts A K).card + ∑ K ∈ C_loose, (compSubPts A K).card := by
    rw [Finset.card_biUnion (fun K₁ hK₁ K₂ hK₂ hne => by
          have h1 : K₁ ∈ Comps := by
            rcases Finset.mem_union.mp hK₁ with h | h <;> exact (Finset.mem_filter.mp h).1
          have h2 : K₂ ∈ Comps := by
            rcases Finset.mem_union.mp hK₂ with h | h <;> exact (Finset.mem_filter.mp h).1
          exact hsubPts_disj K₁ h1 K₂ h2 hne),
        Finset.sum_union hC_disj_tl]
  have hkl_bound : 2 * C_tight.card + ∑ K ∈ C_loose, K.card ≤ 2 * (T_all.card + 3 * B.card) := by
    have h1 : C_tight.card ≤ ∑ K ∈ C_tight, (compSubPts A K).card := by
      calc C_tight.card = ∑ _K ∈ C_tight, 1 := by simp
        _ ≤ ∑ K ∈ C_tight, (compSubPts A K).card := Finset.sum_le_sum htight_sub_pos
    have h2 : ∑ K ∈ C_loose, K.card ≤ 2 * ∑ K ∈ C_loose, (compSubPts A K).card := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hloose_sub
    omega
  have hSides_sum : 3 * T_all.card =
      3 * C_tight.card + ∑ K ∈ C_loose, K.card + ∑ K ∈ C_bad, K.card := by
    have h1 : Sides.card = ∑ K ∈ Comps, K.card := by
      dsimp only [Sides, Comps]
      rw [← hComps_union, Finset.card_biUnion (t := id)
        (fun K₁ hK₁ K₂ hK₂ hne => hComps_disj K₁ hK₁ K₂ hK₂ hne)]
      rfl
    have h2 : Sides.card = 3 * T_all.card := by simp [Sides, Finset.card_product, mul_comm]
    rw [← hC_union, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hC_disj_tb, hC_disj_lb⟩),
        Finset.sum_union hC_disj_tl] at h1
    have h3 : ∑ K ∈ C_tight, K.card = 3 * C_tight.card := by
      calc ∑ K ∈ C_tight, K.card = ∑ _K ∈ C_tight, 3 := Finset.sum_congr rfl htight_card
        _ = 3 * C_tight.card := by simp [mul_comm]
    omega
  have hLU_le : ∑ K ∈ C_loose, K.card + ∑ K ∈ C_bad, K.card ≤ 45 * B.card := by omega
  have hbad_side : ∀ T ∈ excTiles A T_all, ∃ i : Fin 3, (T, i) ∈ (C_loose ∪ C_bad).biUnion id := by
    intro T hT
    obtain ⟨hTT, i, hnt⟩ := (mem_excTiles_iff A T_all T).mp hT
    have hsS : (T, i) ∈ Sides := Finset.mem_product.mpr ⟨hTT, Finset.mem_univ i⟩
    have hKC : sideComp A T_all (T, i) ∈ Comps := (mem_sideComps_iff A T_all _).mpr ⟨(T, i), hsS, rfl⟩
    have hK_lb : sideComp A T_all (T, i) ∈ C_loose ∪ C_bad := by
      rw [← hC_union] at hKC
      rcases Finset.mem_union.mp hKC with h1 | h2
      · rcases Finset.mem_union.mp h1 with ht | hl
        · exact False.elim (hnt (Finset.mem_filter.mp ht).2)
        · exact Finset.mem_union_left _ hl
      · exact Finset.mem_union_right _ h2
    exact ⟨i, Finset.mem_biUnion.mpr ⟨sideComp A T_all (T, i), hK_lb, sideComp_self A T_all hsS⟩⟩
  choose idx hidx using hbad_side
  let f : Region → Region × Fin 3 := fun T => if h : T ∈ excTiles A T_all then (T, idx T h) else (T, 0)
  have hinj : Set.InjOn f (excTiles A T_all : Set Region) := by
    intro T₁ hT₁ T₂ hT₂ heq
    have hT₁' : T₁ ∈ excTiles A T_all := hT₁
    have hT₂' : T₂ ∈ excTiles A T_all := hT₂
    dsimp only [f] at heq
    rw [dif_pos hT₁', dif_pos hT₂'] at heq
    exact congrArg Prod.fst heq
  have hbi_card : ((C_loose ∪ C_bad).biUnion id).card =
      ∑ K ∈ C_loose, K.card + ∑ K ∈ C_bad, K.card := by
    rw [Finset.card_biUnion (t := id) (fun K₁ hK₁ K₂ hK₂ hne => by
          have h1 : K₁ ∈ Comps := by
            rcases Finset.mem_union.mp hK₁ with h | h <;> exact (Finset.mem_filter.mp h).1
          have h2 : K₂ ∈ Comps := by
            rcases Finset.mem_union.mp hK₂ with h | h <;> exact (Finset.mem_filter.mp h).1
          exact hComps_disj K₁ h1 K₂ h2 hne),
        Finset.sum_union hC_disj_lb]
    rfl
  calc (excTiles A T_all).card
      = ((excTiles A T_all).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((C_loose ∪ C_bad).biUnion id).card := Finset.card_le_card (by
        intro s hs; obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hs
        dsimp only [f]; rw [dif_pos hT]; exact hidx T hT)
    _ ≤ 45 * B.card := by omega

private lemma part1_disch_ineq {tiles : Set Region} {A : Region → Placement}
    {S Ar D R : ℝ} (hS_pos : 0 < S) (hAr_pos : 0 < Ar) (hD_eq : D = Real.sqrt S)
    (hA : ∀ T ∈ tiles, region (A T) = T)
    (hTile_S : ∀ T ∈ tiles,
      dist (A T p1) (A T p2) ^ 2 + dist (A T p2) (A T p0) ^ 2 + dist (A T p0) (A T p1) ^ 2 = S)
    (hTile_Ar : ∀ T ∈ tiles, triArea (A T p0) (A T p1) (A T p2) = Ar)
    (hTile_diam : ∀ T ∈ tiles, ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D)
    {T_all : Finset Region} (hT_sub : ∀ T ∈ T_all, T ∈ tiles)
    (hT_exc_le : (excTiles A T_all).card ≤ 45 * (bdryTiles T_all R D).card)
    (hw_zero : ∑ T ∈ T_all, ∑ i : Fin 3, sideWeight A T_all (Real.sqrt (2 * S)) (T, i) = 0) :
    let H := Real.sqrt (2 * S)
    let η := 16 * Ar ^ 2 / (Real.sqrt (3 * S)) ^ 3
    let δ := min (η / 4) (min (2 * Ar / Real.sqrt S) (Real.sqrt S))
    let M := 3 * (H + D)
    (T_all.card : ℝ) * δ ≤ 45 * (δ + M) * ((bdryTiles T_all R D).card : ℝ) := by
  classical
  set H := Real.sqrt (2 * S)
  set η := 16 * Ar ^ 2 / (Real.sqrt (3 * S)) ^ 3
  set δ := min (η / 4) (min (2 * Ar / Real.sqrt S) (Real.sqrt S))
  set M := 3 * (H + D)
  let B := bdryTiles T_all R D
  let T_exc := excTiles A T_all
  let T_good := T_all.filter (fun T => ∀ i : Fin 3,
    isTight3 (fun s : Region × Fin 3 => sideInterval (A s.1) s.2) (sideComp A T_all (T, i)))
  have hδ_pos : 0 < δ := by
    have hsqS : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    have hsq3S : 0 < Real.sqrt (3 * S) := Real.sqrt_pos.mpr (by linarith)
    have hη : 0 < η := div_pos (by positivity) (by positivity)
    exact lt_min (by linarith) (lt_min (div_pos (by linarith) hsqS) hsqS)
  have hM_pos : 0 < M := by
    have : 0 < D := hD_eq ▸ Real.sqrt_pos.mpr hS_pos
    have : 0 < H := Real.sqrt_pos.mpr (by linarith)
    linarith
  have hT_good_w : ∀ T ∈ T_good, δ ≤ ∑ i : Fin 3, sideWeight A T_all H (T, i) := by
    intro T hT
    obtain ⟨hTT, hall⟩ := Finset.mem_filter.mp hT
    have hTtile := hT_sub T hTT
    set a := dist (A T p1) (A T p2)
    set b := dist (A T p2) (A T p0)
    set c := dist (A T p0) (A T p1)
    have hlen0 : (sideInterval (A T) 0).b - (sideInterval (A T) 0).a = a := by rw [sideInterval_len]; rfl
    have hlen1 : (sideInterval (A T) 1).b - (sideInterval (A T) 1).a = b := by rw [sideInterval_len]; rfl
    have hlen2 : (sideInterval (A T) 2).b - (sideInterval (A T) 2).a = c := by rw [sideInterval_len]; rfl
    have ha : 0 < a := by rw [← hlen0]; linarith [(sideInterval (A T) 0).hab]
    have hb : 0 < b := by rw [← hlen1]; linarith [(sideInterval (A T) 1).hab]
    have hc : 0 < c := by rw [← hlen2]; linarith [(sideInterval (A T) 2).hab]
    have hher : 16 * Ar ^ 2 = (a + b + c) * (a + b - c) * (b + c - a) * (c + a - b) := by
      apply heron_factored; rw [← hTile_Ar T hTtile]; exact heron_ident (A T p0) (A T p1) (A T p2)
    have hbound := (tight_triangle_weight_bound ha hb hc hS_pos hAr_pos (hTile_S T hTtile) hher).2
      (decide (isLongSide A T_all (T, 0)))
      (decide (isLongSide A T_all (T, 1)))
      (decide (isLongSide A T_all (T, 2)))
    rw [Fin.sum_univ_three]
    have hw0 : sideWeight A T_all H (T, 0) =
        if decide (isLongSide A T_all (T, 0)) then 2 * H / 3 - a else a - H / 3 := by
      simp only [sideWeight, if_pos (hall 0), hlen0, decide_eq_true_eq]
    have hw1 : sideWeight A T_all H (T, 1) =
        if decide (isLongSide A T_all (T, 1)) then 2 * H / 3 - b else b - H / 3 := by
      simp only [sideWeight, if_pos (hall 1), hlen1, decide_eq_true_eq]
    have hw2 : sideWeight A T_all H (T, 2) =
        if decide (isLongSide A T_all (T, 2)) then 2 * H / 3 - c else c - H / 3 := by
      simp only [sideWeight, if_pos (hall 2), hlen2, decide_eq_true_eq]
    rw [hw0, hw1, hw2]; exact hbound
  have hT_exc_w : ∀ T ∈ T_exc, -M ≤ ∑ i : Fin 3, sideWeight A T_all H (T, i) := by
    intro T hT
    have hTtile := hT_sub T ((mem_excTiles_iff A T_all T).mp hT).1
    have hside_ge : ∀ i : Fin 3, -(H + D) ≤ sideWeight A T_all H (T, i) := by
      intro i
      have hlen_le : (sideInterval (A T) i).b - (sideInterval (A T) i).a ≤ D := by
        rw [sideInterval_len]
        have hv1 := vert_mem_region (A T) (i + 1)
        rw [hA T hTtile] at hv1
        have hv2 := vert_mem_region (A T) (i + 2)
        rw [hA T hTtile] at hv2
        exact hTile_diam T hTtile _ hv1 _ hv2
      have hlen_pos : 0 < (sideInterval (A T) i).b - (sideInterval (A T) i).a :=
        sub_pos.mpr (sideInterval (A T) i).hab
      have hH_nonneg : 0 ≤ H := Real.sqrt_nonneg _
      have hD_nonneg : 0 ≤ D := hD_eq ▸ Real.sqrt_nonneg _
      simp only [sideWeight]
      split_ifs <;> linarith only [hlen_le, hlen_pos, hH_nonneg, hD_nonneg]
    rw [Fin.sum_univ_three]
    linarith only [hside_ge 0, hside_ge 1, hside_ge 2, show M = 3 * (H + D) from rfl]
  have hdisj_ge : Disjoint T_good T_exc := by
    rw [Finset.disjoint_left]; intro T h1 h2
    obtain ⟨_, hall⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, i, hi⟩ := (mem_excTiles_iff A T_all T).mp h2
    exact hi (hall i)
  have hunion_ge : T_good ∪ T_exc = T_all := by
    ext T; simp only [T_good, T_exc, Finset.mem_union, Finset.mem_filter, mem_excTiles_iff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hT
      by_cases hall : ∀ i : Fin 3,
          isTight3 (fun s : Region × Fin 3 => sideInterval (A s.1) s.2) (sideComp A T_all (T, i))
      · exact Or.inl ⟨hT, hall⟩
      · push Not at hall; exact Or.inr ⟨hT, hall⟩
  have hcard_ge : T_good.card + T_exc.card = T_all.card := by
    rw [← Finset.card_union_of_disjoint hdisj_ge, hunion_ge]
  have hsum_split : (0 : ℝ) = ∑ T ∈ T_good, ∑ i : Fin 3, sideWeight A T_all H (T, i) +
      ∑ T ∈ T_exc, ∑ i : Fin 3, sideWeight A T_all H (T, i) := by
    rw [← Finset.sum_union hdisj_ge, hunion_ge]; exact hw_zero.symm
  have hg : (T_good.card : ℝ) * δ ≤ ∑ T ∈ T_good, ∑ i : Fin 3, sideWeight A T_all H (T, i) := by
    calc (T_good.card : ℝ) * δ = ∑ _T ∈ T_good, δ := by simp
      _ ≤ ∑ T ∈ T_good, ∑ i : Fin 3, sideWeight A T_all H (T, i) := Finset.sum_le_sum hT_good_w
  have he : (T_exc.card : ℝ) * (-M) ≤ ∑ T ∈ T_exc, ∑ i : Fin 3, sideWeight A T_all H (T, i) := by
    calc (T_exc.card : ℝ) * (-M) = ∑ _T ∈ T_exc, (-M) := by simp
      _ ≤ ∑ T ∈ T_exc, ∑ i : Fin 3, sideWeight A T_all H (T, i) := Finset.sum_le_sum hT_exc_w
  have hcard_real : (T_good.card : ℝ) + (T_exc.card : ℝ) = (T_all.card : ℝ) := by exact_mod_cast hcard_ge
  have hexc_real : (T_exc.card : ℝ) ≤ 45 * (B.card : ℝ) := by exact_mod_cast hT_exc_le
  nlinarith only [hsum_split, hg, he, hcard_real, hexc_real, hδ_pos, hM_pos]

private lemma part1_vol_T_lb {tiles : Set Region} (hTile : Tiling tiles)
    {A : Region → Placement} (hA : ∀ T ∈ tiles, region (A T) = T)
    {d0 R : ℝ} (hd0_pos : 0 < d0) (hR_pos : 0 < R)
    (hTile_det : ∀ T ∈ tiles, |det2 (A T).linear.toLinearMap| = d0)
    {T_all : Finset Region}
    (hT_mem : ∀ T, T ∈ T_all ↔ T ∈ tiles ∧ (T ∩ Metric.closedBall (0 : Plane) R).Nonempty) :
    R ^ 2 * (volume (Metric.closedBall (0 : Plane) 1)).toReal ≤
      (T_all.card : ℝ) * (d0 * (volume (convexHull ℝ referenceVertices)).toReal) := by
  have hT_sub : ∀ T ∈ T_all, T ∈ tiles := fun T hT => ((hT_mem T).mp hT).1
  have hcov : Metric.closedBall (0 : Plane) R ⊆ ⋃ T ∈ T_all, T := by
    intro x hx
    obtain ⟨T, hTtile, hxT⟩ := hTile.1 x
    exact Set.mem_biUnion ((hT_mem T).mpr ⟨hTtile, ⟨x, hxT, hx⟩⟩) hxT
  have hvol_le : volume (Metric.closedBall (0 : Plane) R) ≤ ∑ T ∈ T_all, volume T :=
    le_trans (measure_mono hcov) (volume_biUnion_finset_le T_all id)
  have hvol_T : ∀ T ∈ T_all, volume T = ENNReal.ofReal d0 * volume (convexHull ℝ referenceVertices) := by
    intro T hT
    rw [← hA T (hT_sub T hT), region, volume_region_eq, hTile_det T (hT_sub T hT)]
  rw [Finset.sum_congr rfl hvol_T, Finset.sum_const, nsmul_eq_mul, volume_closedBall_scale hR_pos] at hvol_le
  have hfin_rhs : (T_all.card : ENNReal) * (ENNReal.ofReal d0 * volume (convexHull ℝ referenceVertices)) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top volume_refHull_lt_top.ne)
  have hreal := ENNReal.toReal_mono hfin_rhs hvol_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg R),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hd0_pos.le] at hreal
  exact hreal

private lemma part1_vol_B_ub {tiles : Set Region} (hTile : Tiling tiles)
    {A : Region → Placement} (hA : ∀ T ∈ tiles, region (A T) = T)
    {d0 D R : ℝ} (hd0_pos : 0 < d0) (hD_pos : 0 < D) (hR_gt_2D : 2 * D < R)
    (hTile_det : ∀ T ∈ tiles, |det2 (A T).linear.toLinearMap| = d0)
    (hTile_diam : ∀ T ∈ tiles, ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D)
    {T_all : Finset Region}
    (hT_mem : ∀ T, T ∈ T_all ↔ T ∈ tiles ∧ (T ∩ Metric.closedBall (0 : Plane) R).Nonempty) :
    ((bdryTiles T_all R D).card : ℝ) * (d0 * (volume (interior (convexHull ℝ referenceVertices))).toReal) ≤
      6 * D * R * (volume (Metric.closedBall (0 : Plane) 1)).toReal := by
  classical
  have hT_sub : ∀ T ∈ T_all, T ∈ tiles := fun T hT => ((hT_mem T).mp hT).1
  let B := bdryTiles T_all R D
  have hvInt_lt : volume (interior (convexHull ℝ referenceVertices)) < ⊤ :=
    lt_of_le_of_lt (measure_mono interior_subset) volume_refHull_lt_top
  have hvBall_lt : volume (Metric.closedBall (0 : Plane) 1) < ⊤ :=
    (isCompact_closedBall (0 : Plane) 1).measure_lt_top
  have hB_ann : ∀ T ∈ B, interior T ⊆ Metric.closedBall (0 : Plane) (R + D) ∧
      Disjoint (interior T) (Metric.closedBall (0 : Plane) (R - 2 * D)) := by
    intro T hT
    obtain ⟨hTT, hnotSub⟩ := (mem_bdryTiles_iff T_all R D T).mp hT
    obtain ⟨z, hzT, hzR⟩ := ((hT_mem T).mp hTT).2
    rw [Metric.mem_closedBall, dist_zero_right] at hzR
    have hex : ∃ x ∈ T, R - D < ‖x‖ := by
      by_contra h; push Not at h
      exact hnotSub fun x hx => by rw [Metric.mem_closedBall, dist_zero_right]; exact h x hx
    obtain ⟨x, hxT, hxgt⟩ := hex
    constructor
    · intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : dist y z ≤ D := hTile_diam T (hT_sub T hTT) y (interior_subset hy) z hzT
      have h2 : ‖y‖ ≤ dist y z + ‖z‖ := by simpa [dist_zero_right] using dist_triangle y z 0
      linarith only [h1, h2, hzR]
    · rw [Set.disjoint_left]
      intro y hy hyball
      rw [Metric.mem_closedBall, dist_zero_right] at hyball
      have h1 : dist x y ≤ D := hTile_diam T (hT_sub T hTT) x hxT y (interior_subset hy)
      have h2 : ‖x‖ ≤ dist x y + ‖y‖ := by simpa [dist_zero_right] using dist_triangle x y 0
      linarith only [h1, h2, hyball, hxgt]
  have hdisj_ball : Disjoint (⋃ T ∈ B, interior T) (Metric.closedBall (0 : Plane) (R - 2 * D)) := by
    rw [Set.disjoint_iUnion_left]; intro T; rw [Set.disjoint_iUnion_left]; intro hT
    exact (hB_ann T hT).2
  have hunion_sub : (⋃ T ∈ B, interior T) ∪ Metric.closedBall (0 : Plane) (R - 2 * D) ⊆
      Metric.closedBall (0 : Plane) (R + D) := by
    intro y hy
    rcases hy with hy1 | hy2
    · simp only [Set.mem_iUnion] at hy1
      obtain ⟨T, hT, hyT⟩ := hy1; exact (hB_ann T hT).1 hyT
    · rw [Metric.mem_closedBall] at hy2 ⊢; linarith only [hy2, hD_pos]
  have hvol_add : volume (⋃ T ∈ B, interior T) + volume (Metric.closedBall (0 : Plane) (R - 2 * D)) ≤
      volume (Metric.closedBall (0 : Plane) (R + D)) := by
    rw [← measure_union hdisj_ball Metric.isClosed_closedBall.measurableSet]
    exact measure_mono hunion_sub
  have hvol_B : volume (⋃ T ∈ B, interior T) =
      (B.card : ENNReal) * (ENNReal.ofReal d0 * volume (interior (convexHull ℝ referenceVertices))) := by
    rw [volume_biUnion_finset_eq B (fun T => interior T)
          (fun _ _ => isOpen_interior.measurableSet)
          (fun S hS T hT hne => hTile.2.2 S (hT_sub S ((mem_bdryTiles_iff T_all R D S).mp hS).1)
            T (hT_sub T ((mem_bdryTiles_iff T_all R D T).mp hT).1) hne)]
    have hvol_Ti : ∀ T ∈ B, volume (interior T) =
        ENNReal.ofReal d0 * volume (interior (convexHull ℝ referenceVertices)) := by
      intro T hT
      have hTT := ((mem_bdryTiles_iff T_all R D T).mp hT).1
      rw [← hA T (hT_sub T hTT), interior_region_eq, volume_region_eq, hTile_det T (hT_sub T hTT)]
    rw [Finset.sum_congr rfl hvol_Ti, Finset.sum_const, nsmul_eq_mul]
  rw [hvol_B, volume_closedBall_scale (by linarith only [hR_gt_2D] : 0 < R - 2 * D),
      volume_closedBall_scale (by linarith only [hR_gt_2D, hD_pos] : 0 < R + D)] at hvol_add
  have hfin_rhs : ENNReal.ofReal ((R + D) ^ 2) * volume (Metric.closedBall (0 : Plane) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvBall_lt.ne
  have hfin_1 : (B.card : ENNReal) * (ENNReal.ofReal d0 * volume (interior (convexHull ℝ referenceVertices))) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvInt_lt.ne)
  have hfin_2 : ENNReal.ofReal ((R - 2 * D) ^ 2) * volume (Metric.closedBall (0 : Plane) 1) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvBall_lt.ne
  have hreal := ENNReal.toReal_mono hfin_rhs hvol_add
  rw [ENNReal.toReal_add hfin_1 hfin_2, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hd0_pos.le,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
  have hvBall_nn : 0 ≤ (volume (Metric.closedBall (0 : Plane) 1)).toReal := ENNReal.toReal_nonneg
  have halg : ((R + D) ^ 2 - (R - 2 * D) ^ 2) * (volume (Metric.closedBall (0 : Plane) 1)).toReal ≤
      6 * D * R * (volume (Metric.closedBall (0 : Plane) 1)).toReal := by
    have : (R + D) ^ 2 - (R - 2 * D) ^ 2 = 6 * D * R - 3 * D ^ 2 := by ring
    rw [this]; nlinarith only [sq_nonneg D, hvBall_nn]
  linarith only [hreal, halg]

theorem part1 :
    ∀ E : Region, ¬ ∃ tiles : Set Region,
      Tiling tiles ∧ PairwiseIncongruent tiles ∧ CompatibleTiles outer E tiles := by
  classical
  rintro E ⟨tiles, hTile, hIncong, hCompat⟩
  obtain ⟨T₀, hT₀, _⟩ := hTile.1 0
  obtain ⟨A₀, _, hA₀_out⟩ := hCompat T₀ hT₀
  have hChoice : ∀ T : Region, ∃ A : Placement, T ∈ tiles → region A = T ∧ Congruent (outer A) E := by
    intro T
    by_cases hT : T ∈ tiles
    · obtain ⟨A, h1, h2⟩ := hCompat T hT; exact ⟨A, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨A₀, fun h => False.elim (hT h)⟩
  choose A hA_spec using hChoice
  have hA : ∀ T ∈ tiles, region (A T) = T := fun T hT => (hA_spec T hT).1
  have hA_out : ∀ T ∈ tiles, Congruent (outer (A T)) (outer A₀) := fun T hT =>
    congruent_trans (hA_spec T hT).2 (congruent_symm hA₀_out)
  set d0 : ℝ := |det2 A₀.linear.toLinearMap|
  set f0 : ℝ := frobSq A₀.linear.toLinearMap
  set S : ℝ := 9 / 2 * f0
  set Ar : ℝ := 3 * Real.sqrt 3 / 4 * d0
  have hd0_pos : 0 < d0 := abs_pos.mpr (det2_linearEquiv_ne_zero A₀.linear)
  have hf0_pos : 0 < f0 := by
    have hne : A₀.linear e0 ≠ 0 := by
      intro h; have := A₀.linear.injective (h.trans (map_zero A₀.linear).symm)
      have := congrArg (fun u : Plane => u 0) this; norm_num [e0, mkP] at this
    have h0 : 0 < ‖A₀.linear e0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    change 0 < ‖A₀.linear e0‖ ^ 2 + ‖A₀.linear e1‖ ^ 2
    linarith [sq_nonneg ‖A₀.linear e1‖]
  have hS_pos : 0 < S := by positivity
  have hAr_pos : 0 < Ar := by positivity
  set D : ℝ := Real.sqrt S
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hS_pos
  have hTile_inv : ∀ T ∈ tiles, |det2 (A T).linear.toLinearMap| = d0 ∧ frobSq (A T).linear.toLinearMap = f0 :=
    fun T hT => outer_congruent_invariants (hA_out T hT)
  have hTile_S : ∀ T ∈ tiles,
      dist (A T p1) (A T p2) ^ 2 + dist (A T p2) (A T p0) ^ 2 + dist (A T p0) (A T p1) ^ 2 = S := by
    intro T hT; rw [side_sq_sum_eq, (hTile_inv T hT).2]
  have hTile_Ar : ∀ T ∈ tiles, triArea (A T p0) (A T p1) (A T p2) = Ar := by
    intro T hT; rw [triArea_region_eq, (hTile_inv T hT).1]
  have hTile_diam : ∀ T ∈ tiles, ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D := by
    intro T hT x hx y hy
    rw [← hA T hT] at hx hy
    have := region_diam_le (A T) hx hy
    rw [hTile_S T hT] at this; exact this
  set H : ℝ := Real.sqrt (2 * S)
  set η : ℝ := 16 * Ar ^ 2 / (Real.sqrt (3 * S)) ^ 3
  set δ : ℝ := min (η / 4) (min (2 * Ar / Real.sqrt S) (Real.sqrt S))
  set M : ℝ := 3 * (H + D)
  have hδ_pos : 0 < δ := by
    have hsq3S : 0 < Real.sqrt (3 * S) := Real.sqrt_pos.mpr (by linarith)
    have hη : 0 < η := div_pos (by positivity) (by positivity)
    exact lt_min (by linarith) (lt_min (div_pos (by linarith) hD_pos) hD_pos)
  have hM_pos : 0 < M := by positivity
  set v0 : ℝ := (volume (convexHull ℝ referenceVertices)).toReal
  set vInt : ℝ := (volume (interior (convexHull ℝ referenceVertices))).toReal
  set vBall : ℝ := (volume (Metric.closedBall (0 : Plane) 1)).toReal
  have hvInt_lt : volume (interior (convexHull ℝ referenceVertices)) < ⊤ :=
    lt_of_le_of_lt (measure_mono interior_subset) volume_refHull_lt_top
  have hvInt_pos : 0 < vInt := ENNReal.toReal_pos volume_interior_refHull_pos.ne' hvInt_lt.ne
  have hv0_pos : 0 < v0 := ENNReal.toReal_pos
    (lt_of_lt_of_le volume_interior_refHull_pos (measure_mono interior_subset)).ne' volume_refHull_lt_top.ne
  have hvBall_lt : volume (Metric.closedBall (0 : Plane) 1) < ⊤ :=
    (isCompact_closedBall (0 : Plane) 1).measure_lt_top
  have hvBall_pos : 0 < vBall := ENNReal.toReal_pos
    (lt_of_lt_of_le (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num)))
      (measure_mono Metric.ball_subset_closedBall)).ne' hvBall_lt.ne
  set R : ℝ := max (3 * D) (270 * (δ + M) * D * v0 / (δ * vInt) + 1)
  have hR_ge_3D : 3 * D ≤ R := le_max_left _ _
  have hR_gt_2D : 2 * D < R := by linarith only [hR_ge_3D, hD_pos]
  have hR_pos : 0 < R := by linarith only [hR_gt_2D, hD_pos]
  have hR_big : 270 * (δ + M) * D * v0 / (δ * vInt) < R :=
    lt_of_lt_of_le (by linarith) (le_max_right _ _)
  let T_all : Finset Region := (hTile.2.1 R).toFinset
  have hT_mem : ∀ T, T ∈ T_all ↔ T ∈ tiles ∧ (T ∩ Metric.closedBall (0 : Plane) R).Nonempty :=
    fun T => Set.Finite.mem_toFinset _
  have hT_sub : ∀ T ∈ T_all, T ∈ tiles := fun T hT => ((hT_mem T).mp hT).1
  have hExc := part1_comp_exc_bound hTile hIncong hA hA_out hD_pos T₀ hT_mem
  have hZero := part1_comp_zero_sum A T_all H
  have hdisch := part1_disch_ineq hS_pos hAr_pos rfl hA hTile_S hTile_Ar hTile_diam hT_sub hExc hZero
  have hT_lb := part1_vol_T_lb hTile hA hd0_pos hR_pos (fun T hT => (hTile_inv T hT).1) hT_mem
  have hB_ub := part1_vol_B_ub hTile hA hd0_pos hD_pos hR_gt_2D
    (fun T hT => (hTile_inv T hT).1) hTile_diam hT_mem
  let B := bdryTiles T_all R D
  have h1 : R ^ 2 * vBall * δ ≤ (T_all.card : ℝ) * δ * (d0 * v0) := by
    have := mul_le_mul_of_nonneg_right hT_lb hδ_pos.le; linarith only [this]
  have h2 : (T_all.card : ℝ) * δ * (d0 * v0) ≤ 45 * (δ + M) * (B.card : ℝ) * (d0 * v0) := by
    have := mul_le_mul_of_nonneg_right hdisch (mul_pos hd0_pos hv0_pos).le; linarith only [this]
  have h3 : 45 * (δ + M) * (B.card : ℝ) * (d0 * v0) * vInt ≤
      45 * (δ + M) * (6 * D * R * vBall) * v0 := by
    have hmul := mul_le_mul_of_nonneg_left hB_ub (by positivity : 0 ≤ 45 * (δ + M) * v0)
    linarith only [hmul]
  have hcomb : R ^ 2 * vBall * δ * vInt ≤ 270 * (δ + M) * D * R * vBall * v0 := by
    have h12 := mul_le_mul_of_nonneg_right (le_trans h1 h2) hvInt_pos.le
    linarith only [h12, h3]
  have hcancel : R * (δ * vInt) ≤ 270 * (δ + M) * D * v0 := by
    have hpos : 0 < R * vBall := mul_pos hR_pos hvBall_pos
    nlinarith only [hcomb, hpos]
  have hcontra : 270 * (δ + M) * D * v0 < R * (δ * vInt) :=
    (div_lt_iff₀ (mul_pos hδ_pos hvInt_pos)).mp hR_big
  linarith only [hcancel, hcontra]

end OMA.P_mo_425944

theorem OMA.solution : type_of% @OMA.S_mo_425944.main :=
  ⟨OMA.P_mo_425944.part1,
   OMA.P_mo_425944.part2_of_part1 OMA.P_mo_425944.part1,
   OMA.P_mo_425944.part3⟩
