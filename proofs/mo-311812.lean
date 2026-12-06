import OMAStatements.S_mo_311812

noncomputable section

open Coalgebra TensorProduct WithConv Module OMA.S_mo_311812
open scoped TensorProduct Kronecker

namespace Mo311812

universe u
variable {A : Type u} [CommRing A] [HopfAlgebra ℂ A]

abbrev blk (D : CoordinateDecomposition A) (b : D.Block) : Corep A where
  Index := Fin (D.size b)
  coeff i j := D.basis ⟨b, i, j⟩
  counit_coeff := D.counit_basis b
  comul_coeff := D.comul_basis b

def diffLie : Dual A →ₗ⁅ℂ⁆ Family A where
  toLinearMap := differentiate.toLinearMap
  map_lie' {d e} := by
    change differentiate (d * e - e * d) =
      differentiate d * differentiate e - differentiate e * differentiate d
    simp only [map_sub, map_mul]

lemma mem_iff (D : CoordinateDecomposition A) (d : Dual A) :
    IsTensorDerivation (differentiate d) ↔ IsIdentityDerivation d := by
  refine ⟨fun hE a b => ?_, fun hd => ⟨fun {V W} f hf => ?_, fun V W => ?_⟩⟩
  · let L : A →ₗ[ℂ] A →ₗ[ℂ] ℂ :=
      LinearMap.mk₂ ℂ (fun a b => d.ofConv (a * b) - d.ofConv a * counit (R := ℂ) b -
        counit (R := ℂ) a * d.ofConv b)
        (fun _ _ _ => by simp [add_mul]; ring) (fun _ _ _ => by simp; ring)
        (fun _ _ _ => by simp [mul_add]; ring) (fun _ _ _ => by simp; ring)
    have h0 : L = 0 := D.basis.ext fun x => D.basis.ext fun y => by
      have h := congrFun (congrFun (hE.2 (blk D x.1) (blk D y.1)) (x.2.1, y.2.1)) (x.2.2, y.2.2)
      change d.ofConv (D.basis x * D.basis y) =
        d.ofConv (D.basis x) * (1 : Matrix _ _ ℂ) y.2.1 y.2.2 +
        (1 : Matrix _ _ ℂ) x.2.1 x.2.2 * d.ofConv (D.basis y) at h
      simp only [L, LinearMap.mk₂_apply, LinearMap.zero_apply, ← D.counit_basis] at h ⊢
      rw [h]; ring
    have hab := congrArg (fun f : A →ₗ[ℂ] A →ₗ[ℂ] ℂ => f a b) h0
    simp only [L, LinearMap.mk₂_apply, LinearMap.zero_apply] at hab
    linear_combination hab
  · ext i j
    have h := congrArg d.ofConv (congrFun (congrFun hf i) j)
    change ∑ k, d.ofConv (W.coeff i k) * f k j = ∑ k, f i k * d.ofConv (V.coeff k j)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, mul_smul_comm, mul_one, map_smul, smul_eq_mul] at h
    simpa only [mul_comm] using h.symm
  · ext ⟨i, k⟩ ⟨j, l⟩
    change d.ofConv (V.coeff i j * W.coeff k l) =
      d.ofConv (V.coeff i j) * (1 : Matrix _ _ ℂ) k l +
      (1 : Matrix _ _ ℂ) i j * d.ofConv (W.coeff k l)
    rw [← V.counit_coeff, ← W.counit_coeff, hd]

lemma diff_surj (D : CoordinateDecomposition A) {E : Family A} (hE : IsTensorDerivation E) :
    ∃ d : Dual A, differentiate d = E := by
  classical
  let d : Dual A := toConv (D.basis.constr ℂ fun x => E (blk D x.1) x.2.1 x.2.2)
  have hd : ∀ (b : D.Block) (p r : Fin (D.size b)), d.ofConv (D.basis ⟨b, p, r⟩) = E (blk D b) p r :=
    fun b p r => D.basis.constr_basis ℂ (fun x => E (blk D x.1) x.2.1 x.2.2) ⟨b, p, r⟩
  refine ⟨d, funext fun V => ?_⟩
  ext i j
  let F : ∀ b, Fin (D.size b) → Matrix (Fin (D.size b)) V.Index ℂ :=
    fun b p r k => D.basis.repr (V.coeff i k) ⟨b, p, r⟩
  have hcomp : ∀ b p, Intertwines (V := V) (W := blk D b) (F b p) := by
    intro b p
    ext r j'
    let φ : A ⊗[ℂ] A →ₗ[ℂ] A :=
      (TensorProduct.lid ℂ A).toLinearMap.comp (LinearMap.rTensor A (D.basis.coord ⟨b, p, r⟩))
    let ψ : A →ₗ[ℂ] A :=
      ∑ q, (D.basis.coord ⟨b, p, q⟩).smulRight (D.basis ⟨b, r, q⟩)
    have hφψ : φ.comp (comul : A →ₗ[ℂ] A ⊗[ℂ] A) = ψ := D.basis.ext fun ⟨xb, xp, xq⟩ => by
      simp [D.comul_basis, φ, ψ, Finsupp.single_apply]
      by_cases hb : xb = b
      · subst hb
        by_cases hp : xp = p
        · subst hp
          rw [Finset.sum_eq_single r (fun k _ hk => by simp [hk]) (by simp),
            Finset.sum_eq_single xq (fun q _ hq => by simp [hq.symm]) (by simp)]
          simp
        · rw [Finset.sum_eq_zero fun k _ => by simp [hp], Finset.sum_eq_zero fun q _ => by simp [hp]]
      · rw [Finset.sum_eq_zero fun k _ => by simp [hb], Finset.sum_eq_zero fun q _ => by simp [hb]]
    have h1 := congrArg φ (V.comul_coeff i j')
    rw [show φ (comul (R := ℂ) (V.coeff i j')) = ψ (V.coeff i j') from
      congrArg (fun f : A →ₗ[ℂ] A => f (V.coeff i j')) hφψ] at h1
    change ∑ x, algebraMap ℂ A (F b p r x) * V.coeff x j' =
      ∑ q, D.basis ⟨b, r, q⟩ * algebraMap ℂ A (F b p q j')
    simpa [φ, ψ, F, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm] using h1.symm
  let S : Finset (Σ b, Fin (D.size b)) :=
    Finset.univ.biUnion fun k => (D.basis.repr (V.coeff i k)).support.image fun x => ⟨x.1, x.2.1⟩
  have hS : ∀ k, ∑ bp ∈ S, ∑ r, F bp.1 bp.2 r k • D.basis ⟨bp.1, bp.2, r⟩ = V.coeff i k :=
    fun k => D.basis.repr.injective <| Finsupp.ext fun ⟨xb, xp, xq⟩ => by
      simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hm : (⟨xb, xp⟩ : Σ b, Fin (D.size b)) ∈ S
      · rw [Finset.sum_eq_single ⟨xb, xp⟩ (fun ⟨b1, p1⟩ _ hbp => Finset.sum_eq_zero fun r _ => by
              simp; rintro rfl h; cases eq_of_heq h; exact absurd rfl hbp) (fun h => absurd hm h),
          Finset.sum_eq_single xq (fun r _ hr => by simp [hr]) (by simp)]
        simp [F]
      · rw [Finset.sum_eq_zero fun ⟨b1, p1⟩ hbp => Finset.sum_eq_zero fun r _ => by
          simp; rintro rfl h; cases eq_of_heq h; exact absurd hbp hm]
        symm; rw [← Finsupp.notMem_support_iff]
        exact fun hs => hm (Finset.mem_biUnion.mpr
          ⟨k, Finset.mem_univ k, Finset.mem_image.mpr ⟨⟨xb, xp, xq⟩, hs, rfl⟩⟩)
  have hmain : ∑ bp ∈ S, ∑ r, E (blk D bp.1) bp.2 r * F bp.1 bp.2 r j =
      ∑ bp ∈ S, ∑ k, F bp.1 bp.2 bp.2 k * E V k j :=
    Finset.sum_congr rfl fun bp _ => by
      simpa only [Matrix.mul_apply] using
        congrFun (congrFun (hE.1 (V := V) (W := blk D bp.1) (F bp.1 bp.2) (hcomp bp.1 bp.2)) bp.2) j
  have hlhs : d.ofConv (V.coeff i j) = ∑ bp ∈ S, ∑ r, E (blk D bp.1) bp.2 r * F bp.1 bp.2 r j := by
    conv_lhs => rw [← hS j]
    simp only [map_sum, map_smul, smul_eq_mul, hd, mul_comm]
  have hrhs : ∑ bp ∈ S, ∑ k, F bp.1 bp.2 bp.2 k * E V k j = E V i j := by
    rw [Finset.sum_comm]
    have hc : ∀ k, ∑ bp ∈ S, F bp.1 bp.2 bp.2 k = (1 : Matrix V.Index V.Index ℂ) i k := fun k => by
      conv_rhs => rw [← V.counit_coeff i k, ← hS k]
      simp [D.counit_basis, Matrix.one_apply]
    simp [← Finset.sum_mul, hc, Matrix.one_apply]
  exact hlhs.trans (hmain.trans hrhs)

end Mo311812

open Mo311812 in
theorem OMA.solution : type_of% @OMA.S_mo_311812.main := by
  intro A _ _ _ _ ⟨D⟩
  let g : LieSubalgebra ℂ (Dual A) := (TensorDerivations A).comap diffLie
  let f : g →ₗ⁅ℂ⁆ TensorDerivations A :=
    ⟨⟨⟨fun d => ⟨differentiate d.1, d.2⟩, fun _ _ => Subtype.ext (map_add differentiate _ _)⟩,
      fun _ _ => Subtype.ext (map_smul differentiate _ _)⟩,
     fun {d e} => Subtype.ext (diffLie.map_lie' (x := d.1) (y := e.1))⟩
  refine ⟨g, LieEquiv.ofBijective f ⟨fun d e h => Subtype.ext <| WithConv.ofConv_injective <|
    D.basis.ext fun x => congrFun (congrFun (congrFun (congrArg Subtype.val h) (blk D x.1))
      x.2.1) x.2.2, fun ⟨E, hE⟩ => by
    obtain ⟨d, hd⟩ := diff_surj D hE
    exact ⟨⟨d, by change IsTensorDerivation (differentiate d); rw [hd]; exact hE⟩, Subtype.ext hd⟩⟩,
    mem_iff D, fun _ => rfl⟩
