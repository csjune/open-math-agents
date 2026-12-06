import OMAStatements.S_mo_300755

-- Problem: Extending vector bundles over a regular divisor in a regular affine scheme
-- Upstream: formal-conjectures statements/mo-300755.lean:0 (declaration OMA.S_mo_300755.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace MO300755Disproof

open scoped TensorProduct Matrix Topology Pointwise

abbrev A0 := MvPolynomial (Fin 3) ℝ

noncomputable def f0 : A0 :=
  MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 - MvPolynomial.X 0

abbrev R0 := Localization.Away f0

noncomputable def aToR : A0 →+* R0 := algebraMap A0 R0

noncomputable def invF0 : R0 := IsLocalization.Away.invSelf (S := R0) f0

noncomputable def rowVec0 : Fin 3 → R0 := fun i => aToR (MvPolynomial.X i)

noncomputable def secVec0 : Fin 3 → R0
  | 0 => aToR (MvPolynomial.X 0 - 1) * invF0
  | 1 => aToR (MvPolynomial.X 1) * invF0
  | 2 => aToR (MvPolynomial.X 2) * invF0

noncomputable def row0 : (Fin 3 → R0) →ₗ[R0] R0 where
  toFun v := ∑ i : Fin 3, rowVec0 i * v i
  map_add' u v := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

noncomputable def sec0 : R0 →ₗ[R0] (Fin 3 → R0) where
  toFun r := fun i => r * secVec0 i
  map_add' r s := by ext i; simp [add_mul]
  map_smul' c r := by ext i; simp [smul_eq_mul, mul_assoc]

noncomputable abbrev N0 := LinearMap.ker row0

noncomputable def inclN0 : N0 →ₗ[R0] (Fin 3 → R0) := Submodule.subtype N0

noncomputable def projN0 : (Fin 3 → R0) →ₗ[R0] N0 where
  toFun v := ⟨v - sec0 (row0 v), by
    rw [LinearMap.mem_ker, map_sub]
    have hdot : ∑ i : Fin 3, rowVec0 i * secVec0 i = 1 := by
      rw [Fin.sum_univ_three]
      simp only [rowVec0, secVec0]
      have h : aToR (MvPolynomial.X 0) * (aToR (MvPolynomial.X 0 - 1) * invF0) +
          aToR (MvPolynomial.X 1) * (aToR (MvPolynomial.X 1) * invF0) +
          aToR (MvPolynomial.X 2) * (aToR (MvPolynomial.X 2) * invF0) =
          aToR f0 * invF0 := by
        simp only [f0, map_sub, map_add, map_pow, map_one]
        ring
      rw [h]
      exact IsLocalization.Away.mul_invSelf (S := R0) f0
    have hrs : row0 (sec0 (row0 v)) = row0 v := by
      simp only [row0, sec0, LinearMap.coe_mk, AddHom.coe_mk]
      have h : (∑ i : Fin 3, rowVec0 i * ((∑ j : Fin 3, rowVec0 j * v j) * secVec0 i)) =
          (∑ j : Fin 3, rowVec0 j * v j) * ∑ i : Fin 3, rowVec0 i * secVec0 i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h, hdot, mul_one]
    rw [hrs, sub_self]⟩
  map_add' u v := by
    ext i
    simp only [map_add, Submodule.coe_add, Pi.add_apply, Pi.sub_apply]
    ring
  map_smul' r v := by
    ext i
    simp only [map_smul, RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, sec0, LinearMap.coe_mk, AddHom.coe_mk]
    ring

noncomputable def Q_R : Matrix (Fin 3) (Fin 3) R0 :=
  Matrix.of fun i j => (if i = j then 1 else 0) - secVec0 i * rowVec0 j

def A_u.{u} : Type u := ULift.{u} A0

noncomputable instance instCommRingAu.{u} : CommRing A_u.{u} :=
  inferInstanceAs (CommRing (ULift.{u} A0))

noncomputable def eA_u.{u} : A_u.{u} ≃+* A0 := ULift.ringEquiv

noncomputable def f_u.{u} : A_u.{u} := ULift.up f0

abbrev R_u.{u} := Localization.Away f_u.{u}

noncomputable def eR_u.{u} : R_u.{u} ≃+* R0 :=
  IsLocalization.ringEquivOfRingEquiv R_u.{u} R0 eA_u.{u}
    (show (Submonoid.powers f_u.{u}).map eA_u.{u}.toMonoidHom = Submonoid.powers f0 from
      Submonoid.map_powers eA_u.{u} f_u.{u})

structure N_uv.{v} : Type v where
  val : ULift.{v} N0

noncomputable instance instAddCommGroupNuv.{v} : AddCommGroup (N_uv.{v}) where
  add x y := ⟨ULift.up (x.val.down + y.val.down)⟩
  zero := ⟨ULift.up 0⟩
  neg x := ⟨ULift.up (-x.val.down)⟩
  sub x y := ⟨ULift.up (x.val.down - y.val.down)⟩
  nsmul n x := ⟨ULift.up (n • x.val.down)⟩
  zsmul z x := ⟨ULift.up (z • x.val.down)⟩
  add_assoc := fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ ⟨⟨c⟩⟩ => by
    show (⟨ULift.up (a + b + c)⟩ : N_uv.{v}) = ⟨ULift.up (a + (b + c))⟩
    rw [add_assoc]
  zero_add := fun ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (0 + a)⟩ : N_uv.{v}) = ⟨ULift.up a⟩
    rw [zero_add]
  add_zero := fun ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (a + 0)⟩ : N_uv.{v}) = ⟨ULift.up a⟩
    rw [add_zero]
  neg_add_cancel := fun ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (-a + a)⟩ : N_uv.{v}) = ⟨ULift.up 0⟩
    rw [neg_add_cancel]
  add_comm := fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ => by
    show (⟨ULift.up (a + b)⟩ : N_uv.{v}) = ⟨ULift.up (b + a)⟩
    rw [add_comm]
  sub_eq_add_neg := fun ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ => by
    show (⟨ULift.up (a - b)⟩ : N_uv.{v}) = ⟨ULift.up (a + -b)⟩
    rw [sub_eq_add_neg]
  nsmul_zero := fun ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (0 • a)⟩ : N_uv.{v}) = ⟨ULift.up 0⟩
    rw [zero_nsmul]
  nsmul_succ := fun n ⟨⟨a⟩⟩ => by
    show (⟨ULift.up ((n + 1) • a)⟩ : N_uv.{v}) = ⟨ULift.up (n • a + a)⟩
    rw [succ_nsmul]
  zsmul_zero' := fun ⟨⟨a⟩⟩ => by
    show (⟨ULift.up ((0 : ℤ) • a)⟩ : N_uv.{v}) = ⟨ULift.up 0⟩
    rw [zero_zsmul]
  zsmul_succ' := fun n ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (((n.succ : ℕ) : ℤ) • a)⟩ : N_uv.{v}) = ⟨ULift.up (((n : ℕ) : ℤ) • a + a)⟩
    rw [SubNegMonoid.zsmul_succ']
  zsmul_neg' := fun n ⟨⟨a⟩⟩ => by
    show (⟨ULift.up ((Int.negSucc n) • a)⟩ : N_uv.{v}) = ⟨ULift.up (-(((n.succ : ℕ) : ℤ) • a))⟩
    rw [SubNegMonoid.zsmul_neg']

noncomputable instance instModuleNuv.{u, v} : Module (R_u.{u}) (N_uv.{v}) where
  smul r x := ⟨ULift.up (eR_u.{u} r • x.val.down)⟩
  one_smul := fun ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (eR_u.{u} 1 • a)⟩ : N_uv.{v}) = ⟨ULift.up a⟩
    rw [map_one, one_smul]
  mul_smul := fun r s ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (eR_u.{u} (r * s) • a)⟩ : N_uv.{v}) = ⟨ULift.up (eR_u.{u} r • (eR_u.{u} s • a))⟩
    rw [map_mul, mul_smul]
  smul_zero := fun r => by
    show (⟨ULift.up (eR_u.{u} r • (0 : N0))⟩ : N_uv.{v}) = ⟨ULift.up 0⟩
    rw [smul_zero]
  smul_add := fun r ⟨⟨a⟩⟩ ⟨⟨b⟩⟩ => by
    show (⟨ULift.up (eR_u.{u} r • (a + b))⟩ : N_uv.{v}) =
      ⟨ULift.up (eR_u.{u} r • a + eR_u.{u} r • b)⟩
    rw [smul_add]
  add_smul := fun r s ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (eR_u.{u} (r + s) • a)⟩ : N_uv.{v}) =
      ⟨ULift.up (eR_u.{u} r • a + eR_u.{u} s • a)⟩
    rw [map_add, add_smul]
  zero_smul := fun ⟨⟨a⟩⟩ => by
    show (⟨ULift.up (eR_u.{u} 0 • a)⟩ : N_uv.{v}) = ⟨ULift.up 0⟩
    rw [map_zero, zero_smul]

noncomputable def inclNuv.{u, v} : N_uv.{v} →ₗ[R_u.{u}] (Fin 3 → R_u.{u}) where
  toFun x i := eR_u.{u}.symm (inclN0 x.val.down i)
  map_add' x y := by
    ext i
    change eR_u.{u}.symm (inclN0 (x.val.down + y.val.down) i) =
      eR_u.{u}.symm (inclN0 x.val.down i) + eR_u.{u}.symm (inclN0 y.val.down i)
    rw [map_add, Pi.add_apply, map_add]
  map_smul' r x := by
    ext i
    change eR_u.{u}.symm (inclN0 (eR_u.{u} r • x.val.down) i) =
      r * eR_u.{u}.symm (inclN0 x.val.down i)
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply]

noncomputable def projNuv.{u, v} : (Fin 3 → R_u.{u}) →ₗ[R_u.{u}] N_uv.{v} where
  toFun v := ⟨ULift.up (projN0 (fun i => eR_u.{u} (v i)))⟩
  map_add' u v := by
    change (⟨ULift.up (projN0 (fun i => eR_u.{u} (u i + v i)))⟩ : N_uv.{v}) =
      ⟨ULift.up (projN0 (fun i => eR_u.{u} (u i)) + projN0 (fun i => eR_u.{u} (v i)))⟩
    congr 2
    rw [← map_add]
    congr 1
    ext i
    exact map_add _ _ _
  map_smul' r v := by
    change (⟨ULift.up (projN0 (fun i => eR_u.{u} (r * v i)))⟩ : N_uv.{v}) =
      ⟨ULift.up (eR_u.{u} r • projN0 (fun i => eR_u.{u} (v i)))⟩
    congr 2
    rw [← map_smul]
    congr 1
    ext i
    exact map_mul _ _ _

noncomputable def evalA (p : Fin 3 → ℝ) : A0 →+* ℝ := MvPolynomial.eval p

noncomputable def evalR (p : Fin 3 → ℝ) (hp : evalA p f0 ≠ 0) : R0 →+* ℝ :=
  IsLocalization.lift (M := Submonoid.powers f0) (g := evalA p) (by
    rintro ⟨x, ⟨n, rfl⟩⟩
    simp only [map_pow]
    exact (isUnit_iff_ne_zero.mpr hp).pow n)

noncomputable def matNorm {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, |M i j|

abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable def hballDir (x : E3) : E3 := ‖x‖⁻¹ • x

noncomputable def hballW (V : E3 → E3) (x : E3) : E3 :=
  ‖x‖ • (‖V (hballDir x)‖⁻¹ • V (hballDir x))

def hballKbig : Set E3 := {x | (1 / 4 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 4}
def hballK : Set E3 := {x | (1 / 2 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 3}
def hballA : Set E3 := {x | (1 : ℝ) ≤ ‖x‖ ∧ ‖x‖ ≤ 2}

noncomputable def hballB : OrthonormalBasis (Fin 3) ℝ E3 :=
  EuclideanSpace.basisFun (Fin 3) ℝ

noncomputable def hballM (V : E3 → E3) (i j : Fin 3) (x : E3) : ℝ :=
  (fderiv ℝ (hballW V) x (hballB j)) i

noncomputable def hballC1 (V : E3 → E3) (x : E3) : ℝ :=
  hballM V 0 0 x + hballM V 1 1 x + hballM V 2 2 x

noncomputable def hballC2 (V : E3 → E3) (x : E3) : ℝ :=
  (hballM V 0 0 x * hballM V 1 1 x - hballM V 0 1 x * hballM V 1 0 x) +
  (hballM V 0 0 x * hballM V 2 2 x - hballM V 0 2 x * hballM V 2 0 x) +
  (hballM V 1 1 x * hballM V 2 2 x - hballM V 1 2 x * hballM V 2 1 x)

noncomputable def hballC3 (V : E3 → E3) (x : E3) : ℝ :=
  hballM V 0 0 x * hballM V 1 1 x * hballM V 2 2 x -
  hballM V 0 0 x * hballM V 1 2 x * hballM V 2 1 x -
  hballM V 0 1 x * hballM V 1 0 x * hballM V 2 2 x +
  hballM V 0 1 x * hballM V 1 2 x * hballM V 2 0 x +
  hballM V 0 2 x * hballM V 1 0 x * hballM V 2 1 x -
  hballM V 0 2 x * hballM V 1 1 x * hballM V 2 0 x

noncomputable def hballF (V : E3 → E3) (t : ℝ) (x : E3) : E3 :=
  x + t • hballW V x

-- Part 1: Regularity of A_u and A_u / (f_u)

private lemma f0_ne_zero : f0 ≠ 0 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval (![1, 1, 0] : Fin 3 → ℝ)) h
  simp [f0] at h1

private lemma f0_jacobi_id :
    (MvPolynomial.pderiv 0 f0) ^ 2 + (MvPolynomial.pderiv 1 f0) ^ 2 +
      (MvPolynomial.pderiv 2 f0) ^ 2 - 4 * f0 = 1 := by
  have hp0 : MvPolynomial.pderiv 0 f0 = 2 * MvPolynomial.X 0 - 1 := by
    simp only [f0, pow_two, map_sub, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      smul_eq_mul, Fin.isValue, Pi.single_eq_same]
    have h01 : (1 : Fin 3) ≠ 0 := by decide
    have h02 : (2 : Fin 3) ≠ 0 := by decide
    simp only [Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02]
    ring
  have hp1 : MvPolynomial.pderiv 1 f0 = 2 * MvPolynomial.X 1 := by
    simp only [f0, pow_two, map_sub, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      smul_eq_mul, Fin.isValue, Pi.single_eq_same]
    have h10 : (0 : Fin 3) ≠ 1 := by decide
    have h12 : (2 : Fin 3) ≠ 1 := by decide
    simp only [Pi.single_eq_of_ne h10, Pi.single_eq_of_ne h12]
    ring
  have hp2 : MvPolynomial.pderiv 2 f0 = 2 * MvPolynomial.X 2 := by
    simp only [f0, pow_two, map_sub, map_add, Derivation.leibniz, MvPolynomial.pderiv_X,
      smul_eq_mul, Fin.isValue, Pi.single_eq_same]
    have h20 : (0 : Fin 3) ≠ 2 := by decide
    have h21 : (1 : Fin 3) ≠ 2 := by decide
    simp only [Pi.single_eq_of_ne h20, Pi.single_eq_of_ne h21]
    ring
  rw [hp0, hp1, hp2, f0]
  ring

private lemma pderiv_mem_of_mem_sq {P : Ideal A0} (i : Fin 3) {g : A0} (hg : g ∈ P ^ 2) :
    MvPolynomial.pderiv i g ∈ P := by
  rw [pow_two] at hg
  refine Submodule.mul_induction_on hg ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact P.add_mem (P.mul_mem_right _ ha) (P.mul_mem_right _ hb)
  · intro x y hx hy
    rw [map_add]
    exact P.add_mem hx hy

private lemma f0_notMem_maximalIdeal_sq (P : Ideal A0) [P.IsPrime] (hfP : f0 ∈ P) :
    algebraMap A0 (Localization.AtPrime P) f0 ∉
      (IsLocalRing.maximalIdeal (Localization.AtPrime P)) ^ 2 := by
  intro hmem
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P), ← Ideal.map_pow] at hmem
  rw [IsLocalization.mem_map_algebraMap_iff P.primeCompl] at hmem
  obtain ⟨⟨⟨x, hxP2⟩, ⟨s, hsP⟩⟩, heq⟩ := hmem
  have heq' : algebraMap A0 (Localization.AtPrime P) (s * f0) =
      algebraMap A0 (Localization.AtPrime P) x := by
    rw [map_mul, ← heq, mul_comm]
  have hsf : s * f0 = x :=
    IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors heq'
  have hsfP2 : s * f0 ∈ P ^ 2 := hsf ▸ hxP2
  have hpd : ∀ i : Fin 3, MvPolynomial.pderiv i f0 ∈ P := by
    intro i
    have h1 : MvPolynomial.pderiv i (s * f0) ∈ P := pderiv_mem_of_mem_sq i hsfP2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : f0 * MvPolynomial.pderiv i s ∈ P := P.mul_mem_right _ hfP
    have h3 : s * MvPolynomial.pderiv i f0 ∈ P := by
      have := P.sub_mem h1 h2
      simpa [add_sub_cancel_right] using this
    rcases (inferInstance : P.IsPrime).mem_or_mem h3 with hs | hp
    · exact (hsP hs).elim
    · exact hp
  have hone : (1 : A0) ∈ P := by
    rw [← f0_jacobi_id]
    refine P.sub_mem (P.add_mem (P.add_mem ?_ ?_) ?_) (P.mul_mem_left 4 hfP)
    · rw [pow_two]; exact P.mul_mem_left _ (hpd 0)
    · rw [pow_two]; exact P.mul_mem_left _ (hpd 1)
    · rw [pow_two]; exact P.mul_mem_left _ (hpd 2)
  exact (inferInstance : P.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem P hone isUnit_one)

private lemma isRegularLocalRing_quotient_of_notMem_sq {R : Type*} [CommRing R] [IsDomain R]
    [IsRegularLocalRing R] {x : R} (hx0 : x ≠ 0) (hxm : x ∈ IsLocalRing.maximalIdeal R)
    (hx2 : x ∉ (IsLocalRing.maximalIdeal R) ^ 2) :
    IsRegularLocalRing (R ⧸ Ideal.span ({x} : Set R)) := by
  let I : Ideal R := Ideal.span ({x} : Set R)
  have hIle : I ≤ IsLocalRing.maximalIdeal R := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
  have hIne : I ≠ ⊤ := ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top hIle
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIne
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hreg : IsSMulRegular R x := IsSMulRegular.of_right_eq_zero_of_smul fun a ha =>
    (mul_eq_zero.mp (by simpa [smul_eq_mul] using ha)).resolve_left hx0
  have hxjac : x ∈ Ring.jacobson R := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact hxm
  have hdim : ringKrullDim (R ⧸ I) + 1 = ringKrullDim R :=
    ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson hreg hxjac
  have hregR : ((IsLocalRing.maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  let k := IsLocalRing.ResidueField R
  let V := IsLocalRing.CotangentSpace R
  have hfin : Module.finrank k V = (IsLocalRing.maximalIdeal R).spanFinrank :=
    (IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace (R := R)).symm
  let v0 : V := (IsLocalRing.maximalIdeal R).toCotangent ⟨x, hxm⟩
  have hv0 : v0 ≠ 0 := by
    intro h0
    have := (Ideal.toCotangent_eq_zero (IsLocalRing.maximalIdeal R) ⟨x, hxm⟩).mp h0
    exact hx2 this
  let L : Submodule k V := Submodule.span k {v0}
  have hLdim : Module.finrank k L = 1 := finrank_span_singleton hv0
  have hQdim : Module.finrank k (V ⧸ L) + 1 = (IsLocalRing.maximalIdeal R).spanFinrank := by
    rw [← hLdim, Submodule.finrank_quotient_add_finrank L, hfin]
  let m := Module.finrank k (V ⧸ L)
  let b : Module.Basis (Fin m) k (V ⧸ L) := Module.finBasis k (V ⧸ L)
  have hw : ∀ j : Fin m, ∃ y : IsLocalRing.maximalIdeal R,
      Submodule.mkQ L ((IsLocalRing.maximalIdeal R).toCotangent y) = b j := by
    intro j
    obtain ⟨w, hw⟩ := Submodule.mkQ_surjective L (b j)
    obtain ⟨y, hy⟩ := Ideal.toCotangent_surjective (IsLocalRing.maximalIdeal R) w
    exact ⟨y, by rw [hy, hw]⟩
  choose y hy using hw
  have hspanV : Submodule.span k
      ((IsLocalRing.maximalIdeal R).toCotangent '' (insert ⟨x, hxm⟩ (Set.range y))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let c := b.repr (Submodule.mkQ L v)
    have hdiff : Submodule.mkQ L (v - ∑ j : Fin m, c j • (IsLocalRing.maximalIdeal R).toCotangent (y j)) = 0 := by
      rw [map_sub, map_sum]
      simp_rw [map_smul, hy]
      rw [b.sum_repr (Submodule.mkQ L v), sub_self]
    have hmemL : v - ∑ j : Fin m, c j • (IsLocalRing.maximalIdeal R).toCotangent (y j) ∈ L :=
      (Submodule.Quotient.mk_eq_zero L).mp hdiff
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmemL
    have hv_eq : v = a • v0 + ∑ j : Fin m, c j • (IsLocalRing.maximalIdeal R).toCotangent (y j) := by
      rw [ha]; abel
    rw [hv_eq]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
    · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨⟨x, hxm⟩, Set.mem_insert _ _, rfl⟩)
    · exact Submodule.smul_mem _ (c j)
        (Submodule.subset_span ⟨y j, Set.mem_insert_of_mem _ ⟨j, rfl⟩, rfl⟩)
  have hspanM : Submodule.span R (insert (⟨x, hxm⟩ : IsLocalRing.maximalIdeal R) (Set.range y)) = ⊤ :=
    (IsLocalRing.CotangentSpace.span_image_eq_top_iff).mp hspanV
  let ys : Fin m → R := fun j => (y j : R)
  have hspanIdeal : Ideal.span (insert x (Set.range ys)) = IsLocalRing.maximalIdeal R := by
    have hmap := congrArg (Submodule.map (IsLocalRing.maximalIdeal R).subtype) hspanM
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span] at hmap
    convert hmap using 2
    ext r
    simp only [Set.mem_insert_iff, Set.mem_range, Set.mem_image, Submodule.coe_subtype, ys]
    constructor
    · rintro (h | ⟨j, rfl⟩)
      · exact ⟨⟨x, hxm⟩, Or.inl rfl, h.symm⟩
      · exact ⟨y j, Or.inr ⟨j, rfl⟩, rfl⟩
    · rintro ⟨w, (hw | ⟨j, rfl⟩), rfl⟩
      · left; exact congrArg Subtype.val hw
      · exact Or.inr ⟨j, rfl⟩
  have hmaxQ : IsLocalRing.maximalIdeal (R ⧸ I) =
      Ideal.span (Set.range fun j : Fin m => Ideal.Quotient.mk I (ys j)) := by
    have hmapM : (IsLocalRing.maximalIdeal R).map (Ideal.Quotient.mk I) =
        IsLocalRing.maximalIdeal (R ⧸ I) := by
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        obtain ⟨u, hu⟩ := hu
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : R ⧸ I)
        have h1 : Ideal.Quotient.mk I (r * s) = 1 := by
          rw [map_mul, hs, ← hu, Units.mul_inv]
        have h2 : r * s - 1 ∈ I := Ideal.Quotient.eq.mp (by simpa using h1)
        have h3 : (1 : R) ∈ IsLocalRing.maximalIdeal R := by
          have := (IsLocalRing.maximalIdeal R).sub_mem ((IsLocalRing.maximalIdeal R).mul_mem_right s hr) (hIle h2)
          simp at this
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h3 isUnit_one)
      · intro q hq
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        have hr : r ∈ IsLocalRing.maximalIdeal R := by
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
          intro hu
          rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hq
          exact hq (hu.map (Ideal.Quotient.mk I))
        exact Ideal.mem_map_of_mem _ hr
    rw [← hmapM, ← hspanIdeal, Ideal.map_span, Set.image_insert_eq]
    have hmkx : Ideal.Quotient.mk I x = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hmkx, Ideal.span_insert_zero]
    congr 1
    ext q
    simp [Set.mem_image]
  have hfinQ : (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank ≤ m := by
    rw [hmaxQ]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R ⧸ I)
      (Set.finite_range fun j : Fin m => Ideal.Quotient.mk I (ys j))
    have h2 : (Set.range fun j : Fin m => Ideal.Quotient.mk I (ys j)).ncard ≤ m := by
      rw [← Set.image_univ]
      exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans (by simp)
    exact h1.trans h2
  have hle_nat : (IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank + 1 ≤
      (IsLocalRing.maximalIdeal R).spanFinrank := by
    omega
  have hle_wb : ((IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) + 1 ≤
      ringKrullDim (R ⧸ I) + 1 := by
    rw [hdim, ← hregR]
    exact_mod_cast hle_nat
  rcases eq_or_ne (ringKrullDim (R ⧸ I)) ⊥ with hbot | hnbot
  · rw [hbot] at hdim
    simp at hdim
    rw [← hregR] at hdim
    exact False.elim (WithBot.coe_ne_bot hdim.symm)
  · lift ringKrullDim (R ⧸ I) to ℕ∞ using hnbot with dQ hdQ
    norm_cast at hle_wb
    rw [Nat.cast_add, Nat.cast_one] at hle_wb
    change ((IsLocalRing.maximalIdeal (R ⧸ I)).spanFinrank : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I)
    rw [← hdQ]
    exact WithBot.coe_le_coe.mpr
      ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp hle_wb)

private lemma isRegularRing_A0_quot_f0 : IsRegularRing (A0 ⧸ Ideal.span ({f0} : Set A0)) := by
  let I : Ideal A0 := Ideal.span ({f0} : Set A0)
  rw [isRegularRing_iff]
  intro Q hQ
  let P : Ideal A0 := Q.comap (Ideal.Quotient.mk I)
  have hPprime : P.IsPrime := Ideal.comap_isPrime (Ideal.Quotient.mk I) Q
  have hfP : f0 ∈ P := by
    change Ideal.Quotient.mk I f0 ∈ Q
    have h0 : Ideal.Quotient.mk I f0 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [h0]
    exact Q.zero_mem
  have hregP : IsRegularLocalRing (Localization.AtPrime P) :=
    IsRegularRing.isRegularLocalRing_localization P
  have : IsDomain (Localization.AtPrime P) :=
    IsLocalization.isDomain_localization P.primeCompl_le_nonZeroDivisors
  have hf0_ne : algebraMap A0 (Localization.AtPrime P) f0 ≠ 0 := by
    intro h0
    have hinj := IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
    exact f0_ne_zero (hinj (by simpa using h0))
  have hf0_m : algebraMap A0 (Localization.AtPrime P) f0 ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P (Localization.AtPrime P)]
    exact Ideal.mem_map_of_mem _ hfP
  have hf0_m2 := f0_notMem_maximalIdeal_sq P hfP
  have hregQ' : IsRegularLocalRing
      (Localization.AtPrime P ⧸ Ideal.span ({algebraMap A0 (Localization.AtPrime P) f0} : Set _)) :=
    isRegularLocalRing_quotient_of_notMem_sq hf0_ne hf0_m hf0_m2
  have hmapI : I.map (algebraMap A0 (Localization.AtPrime P)) =
      Ideal.span ({algebraMap A0 (Localization.AtPrime P) f0} : Set _) := by
    simp [I, Ideal.map_span]
  have hsub : Algebra.algebraMapSubmonoid (A0 ⧸ I) P.primeCompl = Q.primeCompl := by
    ext q
    simp only [Algebra.algebraMapSubmonoid, Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hq
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact ⟨a, hq, rfl⟩
  have hloc1 : IsLocalization (Algebra.algebraMapSubmonoid (A0 ⧸ I) P.primeCompl)
      (Localization.AtPrime P ⧸ I.map (algebraMap A0 (Localization.AtPrime P))) := inferInstance
  have hloc2 : IsLocalization Q.primeCompl
      (Localization.AtPrime P ⧸ I.map (algebraMap A0 (Localization.AtPrime P))) := by
    rwa [hsub] at hloc1
  let e1 : (Localization.AtPrime P ⧸ Ideal.span ({algebraMap A0 (Localization.AtPrime P) f0} : Set _)) ≃+*
      (Localization.AtPrime P ⧸ I.map (algebraMap A0 (Localization.AtPrime P))) :=
    (Ideal.quotientEquivAlgOfEq (Localization.AtPrime P) hmapI.symm).toRingEquiv
  let e2 : (Localization.AtPrime P ⧸ I.map (algebraMap A0 (Localization.AtPrime P))) ≃+*
      Localization.AtPrime Q :=
    (@IsLocalization.algEquiv (A0 ⧸ I) _ Q.primeCompl
      (Localization.AtPrime P ⧸ I.map (algebraMap A0 (Localization.AtPrime P))) _ _ hloc2
      (Localization.AtPrime Q) _ _ inferInstance).toRingEquiv
  exact @IsRegularLocalRing.of_ringEquiv
    (Localization.AtPrime P ⧸ Ideal.span ({algebraMap A0 (Localization.AtPrime P) f0} : Set _))
    _ hregQ' (Localization.AtPrime Q) _ (e1.trans e2)

private lemma isRegularRing_Au.{u} : IsRegularRing A_u.{u} :=
  IsRegularRing.of_ringEquiv eA_u.{u}.symm

private lemma isRegularRing_Au_quot_fu.{u} :
    IsRegularRing (A_u.{u} ⧸ Ideal.span ({f_u.{u}} : Set A_u.{u})) := by
  have hmap : (Ideal.span ({f0} : Set A0)).map (eA_u.{u}.symm : A0 →+* A_u.{u}) =
      Ideal.span ({f_u.{u}} : Set A_u.{u}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  let eqv : (A0 ⧸ Ideal.span ({f0} : Set A0)) ≃+* (A_u.{u} ⧸ Ideal.span ({f_u.{u}} : Set A_u.{u})) :=
    Ideal.quotientEquiv (Ideal.span ({f0} : Set A0)) (Ideal.span ({f_u.{u}} : Set A_u.{u}))
      eA_u.{u}.symm hmap.symm
  have : IsRegularRing (A0 ⧸ Ideal.span ({f0} : Set A0)) := isRegularRing_A0_quot_f0
  exact IsRegularRing.of_ringEquiv eqv

-- Part 2: Projective module N_uv and matrix extraction from any extension

private lemma projN0_comp_inclN0 : projN0.comp inclN0 = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨v, hv⟩
  ext i
  simp only [LinearMap.comp_apply, LinearMap.id_apply, projN0, inclN0, Submodule.coe_subtype,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mem_ker.mp hv, map_zero, sub_zero]

private lemma mulVec_Q_R (v : Fin 3 → R0) : Q_R *ᵥ v = inclN0 (projN0 v) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Q_R, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    inclN0, projN0, Submodule.coe_subtype, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    sec0, row0]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma eR_u_algebraMap.{u} (a : A0) :
    eR_u.{u} (algebraMap A_u.{u} R_u.{u} (ULift.up a)) = aToR a :=
  IsLocalization.ringEquivOfRingEquiv_eq
    (show (Submonoid.powers f_u.{u}).map eA_u.{u}.toMonoidHom = Submonoid.powers f0 from
      Submonoid.map_powers eA_u.{u} f_u.{u})
    (ULift.up a)

private lemma projNuv_comp_inclNuv.{u, v} : (projNuv.{u, v}).comp (inclNuv.{u, v}) = LinearMap.id := by
  apply LinearMap.ext
  rintro ⟨⟨x⟩⟩
  change (⟨ULift.up (projN0 (fun i => eR_u.{u} (eR_u.{u}.symm (inclN0 x i))))⟩ : N_uv.{v}) =
    ⟨ULift.up x⟩
  congr 2
  have h : (fun i => eR_u.{u} (eR_u.{u}.symm (inclN0 x i))) = inclN0 x := by
    ext i; exact RingEquiv.apply_symm_apply _ _
  rw [h]
  exact LinearMap.congr_fun projN0_comp_inclN0 x

private lemma finite_Nuv.{u, v} : Module.Finite (R_u.{u}) (N_uv.{v}) :=
  Module.Finite.of_surjective (projNuv.{u, v})
    (Function.RightInverse.surjective (LinearMap.congr_fun projNuv_comp_inclNuv.{u, v}))

private lemma projective_Nuv.{u, v} : Module.Projective (R_u.{u}) (N_uv.{v}) :=
  Module.Projective.of_split (inclNuv.{u, v}) (projNuv.{u, v}) projNuv_comp_inclNuv.{u, v}

private lemma extract_matrices_of_extension.{u, v}
    (M : ModuleCat.{max u v} (A_u.{u}))
    [Module.Finite (A_u.{u}) M] [Module.Projective (A_u.{u}) M]
    (Φ : (R_u.{u} ⊗[A_u.{u}] M) ≃ₗ[R_u.{u}] N_uv.{v}) :
    ∃ (k : ℕ) (P : Matrix (Fin k) (Fin k) A0)
      (B : Matrix (Fin 3) (Fin k) R0) (C : Matrix (Fin k) (Fin 3) R0),
      P * P = P ∧
      B * C = Q_R ∧
      C * B = P.map aToR ∧
      P.map aToR * C = C ∧
      ∀ j : Fin k, ∑ i : Fin 3, rowVec0 i * B i j = 0 := by
  let eA : A_u.{u} ≃+* A0 := eA_u.{u}
  let eR : R_u.{u} ≃+* R0 := eR_u.{u}
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite A_u.{u} M).fg_top
  let k := s.card
  let gen : Fin k → M := fun j => (s.equivFin.symm j : M)
  let surj : (Fin k → A_u.{u}) →ₗ[A_u.{u}] M := Fintype.linearCombination A_u.{u} gen
  have hsurj : Function.Surjective surj := by
    rw [← LinearMap.range_eq_top]
    have hrange : LinearMap.range surj = Submodule.span A_u.{u} (Set.range gen) :=
      Fintype.range_linearCombination A_u.{u} gen
    have hset : Set.range gen = (s : Set M) := by
      ext x
      simp only [Set.mem_range, gen]
      constructor
      · rintro ⟨j, rfl⟩
        exact (s.equivFin.symm j).2
      · intro hx
        exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩
    rw [hrange, hset, hs]
  obtain ⟨sect, hsect⟩ := Module.projective_lifting_property surj LinearMap.id hsurj
  let E_A : (Fin k → A_u.{u}) →ₗ[A_u.{u}] (Fin k → A_u.{u}) := sect.comp surj
  have hE_idem : E_A.comp E_A = E_A := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, E_A]
    have h := LinearMap.congr_fun hsect (surj v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    rw [h]
  let P : Matrix (Fin k) (Fin k) A0 :=
    Matrix.of fun i j => eA (E_A (Pi.single j 1) i)
  have hP_eval : ∀ j : Fin k, ∀ i : Fin k, eA (E_A (Pi.single j 1) i) = P i j := fun _ _ => rfl
  have hP_mulVec : ∀ (v : Fin k → A_u.{u}) (i : Fin k),
      eA (E_A v i) = ∑ j : Fin k, P i j * eA (v j) := by
    intro v i
    have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : A_u.{u}) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_comm, hP_eval]
  have hP_idem : P * P = P := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply]
    have h1 := congrArg (fun f => eA (f (Pi.single j 1) i)) hE_idem
    simp only [LinearMap.comp_apply] at h1
    rw [hP_mulVec (E_A (Pi.single j 1)) i] at h1
    exact h1
  let sectR_A : (R_u.{u} ⊗[A_u.{u}] M) →ₗ[A_u.{u}] (Fin k → R_u.{u}) :=
    TensorProduct.lift
      { toFun := fun r =>
          { toFun := fun m => fun j => r * algebraMap A_u.{u} R_u.{u} (sect m j)
            map_add' := fun m1 m2 => by ext j; simp [map_add, mul_add]
            map_smul' := fun a m => by
              ext j
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
              rw [Algebra.smul_def]
              ring }
        map_add' := fun r1 r2 => by ext m j; simp [add_mul]
        map_smul' := fun a r => by
          ext m j
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
            RingHom.id_apply]
          rw [Algebra.smul_def, Algebra.smul_def]
          ring }
  have hsectR_A_tmul : ∀ (r : R_u.{u}) (m : M) (j : Fin k),
      sectR_A (r ⊗ₜ[A_u.{u}] m) j = r * algebraMap A_u.{u} R_u.{u} (sect m j) :=
    fun _ _ _ => rfl
  let sectR : (R_u.{u} ⊗[A_u.{u}] M) →ₗ[R_u.{u}] (Fin k → R_u.{u}) :=
    { toFun := sectR_A
      map_add' := sectR_A.map_add'
      map_smul' := fun r z => by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul r' m =>
          ext j
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, TensorProduct.smul_tmul',
            hsectR_A_tmul]
          ring
        | add x y hx hy =>
          rw [smul_add, map_add, hx, hy, map_add, smul_add] }
  have hsectR_tmul : ∀ (r : R_u.{u}) (m : M) (j : Fin k),
      sectR (r ⊗ₜ[A_u.{u}] m) j = r * algebraMap A_u.{u} R_u.{u} (sect m j) :=
    fun _ _ _ => rfl
  let toN0 : N_uv.{v} → N0 := fun x => x.val.down
  let ofN0 : N0 → N_uv.{v} := fun x => ⟨ULift.up x⟩
  have htoN0_add : ∀ x y : N_uv.{v}, toN0 (x + y) = toN0 x + toN0 y := fun _ _ => rfl
  have htoN0_smul : ∀ (r : R_u.{u}) (x : N_uv.{v}), toN0 (r • x) = eR r • toN0 x := fun _ _ => rfl
  have hofN0_add : ∀ x y : N0, ofN0 (x + y) = ofN0 x + ofN0 y := fun _ _ => rfl
  have hofN0_smul : ∀ (c : R0) (x : N0), ofN0 (c • x) = eR.symm c • ofN0 x := by
    intro c x
    change (⟨ULift.up (c • x)⟩ : N_uv.{v}) = ⟨ULift.up (eR (eR.symm c) • x)⟩
    rw [RingEquiv.apply_symm_apply]
  have htoN0_sum : ∀ (t : Finset (Fin k)) (g : Fin k → N_uv.{v}),
      toN0 (∑ i ∈ t, g i) = ∑ i ∈ t, toN0 (g i) := by
    intro t g
    induction t using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, htoN0_add, ih]
  have hofN0_sum : ∀ (t : Finset (Fin 3)) (g : Fin 3 → N0),
      ofN0 (∑ i ∈ t, g i) = ∑ i ∈ t, ofN0 (g i) := by
    intro t g
    induction t using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hofN0_add, ih]
  let bCol : Fin k → N0 := fun j =>
    toN0 (Φ ((1 : R_u.{u}) ⊗ₜ[A_u.{u}] (surj (Pi.single j 1))))
  let B : Matrix (Fin 3) (Fin k) R0 := Matrix.of fun i j => inclN0 (bCol j) i
  let C : Matrix (Fin k) (Fin 3) R0 :=
    Matrix.of fun j i => eR (sectR (Φ.symm (ofN0 (projN0 (Pi.single i 1)))) j)
  have hC_mulVec : ∀ (v : Fin 3 → R0) (j : Fin k),
      (C *ᵥ v) j = eR (sectR (Φ.symm (ofN0 (projN0 v))) j) := by
    intro v j
    have hv : v = ∑ i : Fin 3, v i • Pi.single i (1 : R0) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum, hofN0_sum, map_sum, map_sum, Finset.sum_apply, map_sum]
    simp only [Matrix.mulVec, dotProduct, C, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hofN0_smul, map_smul, map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      RingEquiv.apply_symm_apply, mul_comm]
  have hB_mulVec : ∀ (w : Fin k → R0),
      B *ᵥ w = inclN0 (toN0 (Φ (∑ j : Fin k, (eR.symm (w j)) ⊗ₜ[A_u.{u}] (surj (Pi.single j 1))))) := by
    intro w
    rw [map_sum, htoN0_sum, map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have htmul : (eR.symm (w j)) ⊗ₜ[A_u.{u}] (surj (Pi.single j 1)) =
        (eR.symm (w j)) • ((1 : R_u.{u}) ⊗ₜ[A_u.{u}] (surj (Pi.single j 1))) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [htmul, map_smul, htoN0_smul, map_smul, Pi.smul_apply, smul_eq_mul,
      RingEquiv.apply_symm_apply, mul_comm]
  have hreconstruct : ∀ z : R_u.{u} ⊗[A_u.{u}] M,
      ∑ j : Fin k, (sectR z j) ⊗ₜ[A_u.{u}] (surj (Pi.single j 1)) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul r m =>
      have hm_eq : ∑ j : Fin k, (sect m j) • surj (Pi.single j 1) = m := by
        have h1 := LinearMap.congr_fun hsect m
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
        have h2 : sect m = ∑ j : Fin k, (sect m j) • Pi.single j (1 : A_u.{u}) := by
          ext l; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [← h1, h2]
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => (map_smul _ _ _).symm
      conv_rhs => rw [← hm_eq]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsectR_tmul, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]
  have hBC : B * C = Q_R := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, mulVec_Q_R]
    rw [hB_mulVec]
    have h2 : ∀ j : Fin k, eR.symm ((C *ᵥ Pi.single i 1) j) =
        sectR (Φ.symm (ofN0 (projN0 (Pi.single i 1)))) j := by
      intro j
      rw [hC_mulVec, RingEquiv.symm_apply_apply]
    simp_rw [h2]
    rw [hreconstruct, LinearEquiv.apply_symm_apply]
  have hCB : C * B = P.map aToR := by
    apply Matrix.ext
    intro j1 j2
    have h1 : (C * B) j1 j2 = (C *ᵥ (B *ᵥ Pi.single j2 1)) j1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      rfl
    rw [h1]
    have hBcol : B *ᵥ Pi.single j2 (1 : R0) = inclN0 (bCol j2) := by
      ext i; simp [Matrix.mulVec_single, B]
    rw [hBcol, hC_mulVec]
    have hpi := LinearMap.congr_fun projN0_comp_inclN0 (bCol j2)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hpi
    rw [hpi]
    have hof : ofN0 (bCol j2) = Φ ((1 : R_u.{u}) ⊗ₜ[A_u.{u}] (surj (Pi.single j2 1))) := rfl
    rw [hof, LinearEquiv.symm_apply_apply, hsectR_tmul, one_mul]
    simp only [Matrix.map_apply, P]
    have hEA : sect (surj (Pi.single j2 1)) j1 = E_A (Pi.single j2 1) j1 := rfl
    rw [hEA]
    have hup : E_A (Pi.single j2 1) j1 = ULift.up (eA (E_A (Pi.single j2 1) j1)) := rfl
    rw [hup]
    exact eR_u_algebraMap.{u} _
  have hPC : P.map aToR * C = C := by
    rw [← hCB, Matrix.mul_assoc, hBC]
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← Matrix.mulVec_mulVec, mulVec_Q_R]
    ext j
    rw [hC_mulVec, hC_mulVec]
    have hpi := LinearMap.congr_fun projN0_comp_inclN0 (projN0 (Pi.single i 1))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hpi
    rw [hpi]
  have hrowB : ∀ j : Fin k, ∑ i : Fin 3, rowVec0 i * B i j = 0 := by
    intro j
    exact LinearMap.mem_ker.mp (bCol j).2
  exact ⟨k, P, B, C, hP_idem, hBC, hCB, hPC, hrowB⟩

-- Part 3A: Discrete radial parallel transport to a smooth nowhere-vanishing tangent field on S^2

private lemma evalR_aToR (p : Fin 3 → ℝ) (hp : evalA p f0 ≠ 0) (a : A0) :
    evalR p hp (aToR a) = evalA p a :=
  IsLocalization.lift_eq _ a

private lemma evalA_f0 (p : Fin 3 → ℝ) :
    evalA p f0 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 := by
  simp [evalA, f0]

private lemma matNorm_nonneg {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : 0 ≤ matNorm M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma matNorm_neg {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : matNorm (-M) = matNorm M := by
  simp [matNorm, Matrix.neg_apply, abs_neg]

private lemma norm_mulVec_le {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :
    ‖M *ᵥ v‖ ≤ matNorm M * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matNorm_nonneg M) (norm_nonneg v))]
  intro i
  calc ‖(M *ᵥ v) i‖
      = |∑ j : Fin k, M i j * v j| := rfl
    _ ≤ ∑ j : Fin k, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin k, |M i j| * |v j| := by simp_rw [abs_mul]
    _ ≤ ∑ j : Fin k, |M i j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin k, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ matNorm M * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        exact Finset.single_le_sum (f := fun r => ∑ j : Fin k, |M r j|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

private lemma transport_step_nonzero {k : ℕ} (P₁ P₂ : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ)
    (h1 : P₁ *ᵥ v = v) (hv : v ≠ 0) (hclose : matNorm (P₂ - P₁) < 1 / 2) :
    P₂ *ᵥ v ≠ 0 := by
  intro hzero
  have hdiff : (P₁ - P₂) *ᵥ v = v := by
    rw [Matrix.sub_mulVec, h1, hzero, sub_zero]
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hle : ‖v‖ ≤ matNorm (P₁ - P₂) * ‖v‖ := by
    conv_lhs => rw [← hdiff]
    exact norm_mulVec_le (P₁ - P₂) v
  have hclose' : matNorm (P₁ - P₂) < 1 / 2 := by
    have : P₁ - P₂ = -(P₂ - P₁) := by abel
    rw [this, matNorm_neg]
    exact hclose
  nlinarith

private lemma contDiff_evalA (q : A0) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => evalA p q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simpa [evalA] using contDiff_const (c := a)
  | add f g hf hg =>
    simpa [evalA, map_add] using hf.add hg
  | mul_X f i hf =>
    have hX : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => p i) :=
      contDiff_apply ℝ ℝ i
    simpa [evalA, map_mul] using hf.mul hX

private lemma exists_common_denom_matrix {k : ℕ} (B : Matrix (Fin 3) (Fin k) R0) :
    ∃ (m : ℕ) (B0 : Matrix (Fin 3) (Fin k) A0),
      ∀ i j, aToR (f0 ^ m) * B i j = aToR (B0 i j) := by
  have hentry : ∀ (i : Fin 3) (j : Fin k), ∃ (m : ℕ) (a : A0),
      aToR (f0 ^ m) * B i j = aToR a := by
    intro i j
    obtain ⟨⟨a, ⟨s, ⟨m, rfl⟩⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f0) (B i j)
    refine ⟨m, a, ?_⟩
    simpa [aToR, mul_comm] using hs
  choose deg num hdeg using hentry
  let m : ℕ := Finset.univ.sup fun idx : Fin 3 × Fin k => deg idx.1 idx.2
  refine ⟨m, Matrix.of fun i j => f0 ^ (m - deg i j) * num i j, fun i j => ?_⟩
  have hle : deg i j ≤ m := Finset.le_sup (f := fun idx : Fin 3 × Fin k => deg idx.1 idx.2)
    (Finset.mem_univ (i, j))
  simp only [Matrix.of_apply, map_mul]
  rw [← hdeg i j, ← mul_assoc, ← map_mul, ← pow_add, Nat.sub_add_cancel hle]

private lemma smooth_tangent_field_of_matrices {k : ℕ}
    (P : Matrix (Fin k) (Fin k) A0)
    (B : Matrix (Fin 3) (Fin k) R0)
    (C : Matrix (Fin k) (Fin 3) R0)
    (hP_idem : P * P = P)
    (hBC : B * C = Q_R)
    (hCB : C * B = P.map aToR)
    (hPC : P.map aToR * C = C)
    (hrowB : ∀ j : Fin k, ∑ i : Fin 3, rowVec0 i * B i j = 0) :
    ∃ V₁ : E3 → E3,
      ContDiff ℝ (⊤ : ℕ∞) V₁ ∧
      ∀ u : E3, ‖u‖ = 1 →
        inner ℝ u (V₁ u) = 0 ∧ V₁ u ≠ 0 := by
  let P_eval : (Fin 3 → ℝ) → Matrix (Fin k) (Fin k) ℝ := fun p => P.map (evalA p)
  have hP_eval_idem : ∀ p, P_eval p * P_eval p = P_eval p := by
    intro p
    simp only [P_eval, ← Matrix.map_mul, hP_idem]
  let p₀ : Fin 3 → ℝ := ![0, 0, 2]
  have hp₀ : evalA p₀ f0 ≠ 0 := by
    rw [evalA_f0]
    simp only [p₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  let B_p0 := B.map (evalR p₀ hp₀)
  let C_p0 := C.map (evalR p₀ hp₀)
  let Q_p0 := Q_R.map (evalR p₀ hp₀)
  let e₀ : Fin 3 → ℝ := ![1, 0, 0]
  have hQ_p0_e0 : Q_p0 *ᵥ e₀ = e₀ := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e₀, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, mul_one, mul_zero, add_zero]
    simp only [Q_p0, Q_R, Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, rowVec0,
      evalR_aToR, evalA, MvPolynomial.eval_X, p₀, Matrix.cons_val_zero, mul_zero, sub_zero]
    fin_cases i <;> simp
  let v_end : Fin k → ℝ := C_p0 *ᵥ e₀
  have hv_end_ne : v_end ≠ 0 := by
    intro h0
    have h1 : B_p0 *ᵥ v_end = e₀ := by
      simp only [v_end, Matrix.mulVec_mulVec, B_p0, C_p0, ← Matrix.map_mul, hBC]
      exact hQ_p0_e0
    rw [h0, Matrix.mulVec_zero] at h1
    have h2 := congrFun h1 0
    simp [e₀] at h2
  have hv_end_fix : P_eval p₀ *ᵥ v_end = v_end := by
    have hPC_eval : P_eval p₀ * C_p0 = C_p0 := by
      have hmap : (P.map aToR).map (evalR p₀ hp₀) = P_eval p₀ := by
        ext i j
        simp [P_eval, evalR_aToR]
      rw [← hmap]
      simpa [C_p0, Matrix.map_mul] using congrArg (Matrix.map · (evalR p₀ hp₀)) hPC
    simp only [v_end, Matrix.mulVec_mulVec, hPC_eval]
  let K₂ : Set (Fin 3 → ℝ) := Metric.closedBall 0 2
  have hK₂_compact : IsCompact K₂ := isCompact_closedBall 0 2
  have hP_cont : Continuous (fun p : Fin 3 → ℝ => (fun idx : Fin k × Fin k => P_eval p idx.1 idx.2)) := by
    refine continuous_pi fun idx => ?_
    exact (contDiff_evalA (P idx.1 idx.2)).continuous
  have hP_unif := hK₂_compact.uniformContinuousOn_of_continuous hP_cont.continuousOn
  let ε : ℝ := 1 / (2 * ((k : ℝ) * (k : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hP_unif ε hε_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  let L : ℕ := max N 1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : 1 ≤ L := le_max_right N 1
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have h2divL : 2 / (L : ℝ) < δ := by
    have hNL : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast le_max_left N 1
    have h1 : 2 / δ < (L : ℝ) := lt_of_lt_of_le hN hNL
    exact (div_lt_iff₀ hL_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).mp h1)
  have hstep_close : ∀ (p : Fin 3 → ℝ), p ∈ K₂ → ∀ (t₁ t₂ : ℝ),
      0 ≤ t₁ → t₁ ≤ 1 → 0 ≤ t₂ → t₂ ≤ 1 → |t₁ - t₂| ≤ 1 / (L : ℝ) →
      matNorm (P_eval (t₁ • p) - P_eval (t₂ • p)) < 1 / 2 := by
    intro p hp t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 htdiff
    have hp_norm : ‖p‖ ≤ 2 := by simpa [K₂, Metric.mem_closedBall, dist_zero_right] using hp
    have hq₁ : t₁ • p ∈ K₂ := by
      simp only [K₂, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht₁0]
      nlinarith [norm_nonneg p]
    have hq₂ : t₂ • p ∈ K₂ := by
      simp only [K₂, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht₂0]
      nlinarith [norm_nonneg p]
    have hdist : dist (t₁ • p) (t₂ • p) < δ := by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have h1 : |t₁ - t₂| * ‖p‖ ≤ (1 / (L : ℝ)) * 2 :=
        mul_le_mul htdiff hp_norm (norm_nonneg p) (by positivity)
      linarith [show (1 / (L : ℝ)) * 2 = 2 / (L : ℝ) by ring]
    have hdist_P := hδ (t₁ • p) hq₁ (t₂ • p) hq₂ hdist
    have hentry_lt : ∀ i j : Fin k, |P_eval (t₁ • p) i j - P_eval (t₂ • p) i j| < ε := by
      intro i j
      have h1 : dist (P_eval (t₁ • p) i j) (P_eval (t₂ • p) i j) ≤
          dist (fun idx : Fin k × Fin k => P_eval (t₁ • p) idx.1 idx.2)
               (fun idx : Fin k × Fin k => P_eval (t₂ • p) idx.1 idx.2) :=
        dist_le_pi_dist
          (fun idx : Fin k × Fin k => P_eval (t₁ • p) idx.1 idx.2)
          (fun idx : Fin k × Fin k => P_eval (t₂ • p) idx.1 idx.2) (i, j)
      rw [Real.dist_eq] at h1
      exact lt_of_le_of_lt h1 hdist_P
    calc matNorm (P_eval (t₁ • p) - P_eval (t₂ • p))
        = ∑ i : Fin k, ∑ j : Fin k, |P_eval (t₁ • p) i j - P_eval (t₂ • p) i j| := by
            simp [matNorm, Matrix.sub_apply]
      _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ε :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hentry_lt i j).le
      _ = ((k : ℝ) * (k : ℝ)) * ε := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ < 1 / 2 := by
            simp only [ε]
            have hden : 0 < 2 * ((k : ℝ) * (k : ℝ) + 1) := by positivity
            rw [mul_one_div, div_lt_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
            nlinarith
  have hp₀_mem : p₀ ∈ K₂ := by
    simp only [K₂, Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro i
    fin_cases i <;> norm_num [p₀]
  let wBack : ℕ → (Fin k → ℝ) := fun m =>
    Nat.rec v_end (fun r prev => P_eval ((((L - (r + 1) : ℕ) : ℝ) / (L : ℝ)) • p₀) *ᵥ prev) m
  have hwBack : ∀ m ≤ L,
      wBack m ≠ 0 ∧ P_eval ((((L - m : ℕ) : ℝ) / (L : ℝ)) • p₀) *ᵥ wBack m = wBack m := by
    intro m hm
    induction m with
    | zero =>
      have h1 : (((L - 0 : ℕ) : ℝ) / (L : ℝ)) • p₀ = p₀ := by
        simp [div_self hL_pos.ne']
      rw [h1]
      exact ⟨hv_end_ne, hv_end_fix⟩
    | succ r ih =>
      have hr : r ≤ L := Nat.le_of_succ_le hm
      obtain ⟨hne, hfix⟩ := ih hr
      let t₁ : ℝ := ((L - (r + 1) : ℕ) : ℝ) / (L : ℝ)
      let t₂ : ℝ := ((L - r : ℕ) : ℝ) / (L : ℝ)
      have hclose : matNorm (P_eval (t₁ • p₀) - P_eval (t₂ • p₀)) < 1 / 2 := by
        apply hstep_close p₀ hp₀_mem t₁ t₂
        · positivity
        · exact (div_le_one hL_pos).mpr (by exact_mod_cast Nat.sub_le L (r + 1))
        · positivity
        · exact (div_le_one hL_pos).mpr (by exact_mod_cast Nat.sub_le L r)
        · have hsub : (L - r : ℕ) = (L - (r + 1) : ℕ) + 1 := by omega
          have htd : t₁ - t₂ = -(1 / (L : ℝ)) := by
            simp only [t₁, t₂, hsub, Nat.cast_add, Nat.cast_one]
            field_simp [hL_pos.ne']
            ring
          rw [htd, abs_neg, abs_of_pos (by positivity)]
      have hne' : P_eval (t₁ • p₀) *ᵥ wBack r ≠ 0 :=
        transport_step_nonzero (P_eval (t₂ • p₀)) (P_eval (t₁ • p₀)) (wBack r) hfix hne hclose
      have hfix' : P_eval (t₁ • p₀) *ᵥ (P_eval (t₁ • p₀) *ᵥ wBack r) =
          P_eval (t₁ • p₀) *ᵥ wBack r := by
        rw [Matrix.mulVec_mulVec, hP_eval_idem]
      exact ⟨hne', hfix'⟩
  let w₀ : Fin k → ℝ := wBack L
  have hw₀_ne : w₀ ≠ 0 := (hwBack L le_rfl).1
  have hw₀_fix : P_eval 0 *ᵥ w₀ = w₀ := by
    have h := (hwBack L le_rfl).2
    simpa using h
  let W_iter : ℕ → (Fin 3 → ℝ) → (Fin k → ℝ) := fun m =>
    Nat.rec (fun _ => w₀)
      (fun r prev p => P_eval ((((r + 1 : ℕ) : ℝ) / (L : ℝ)) • p) *ᵥ prev p) m
  have hW_iter_props : ∀ m ≤ L, ∀ p ∈ K₂,
      W_iter m p ≠ 0 ∧ P_eval (((m : ℝ) / (L : ℝ)) • p) *ᵥ W_iter m p = W_iter m p := by
    intro m hm p hp
    induction m with
    | zero =>
      simpa [W_iter] using ⟨hw₀_ne, hw₀_fix⟩
    | succ r ih =>
      obtain ⟨hne, hfix⟩ := ih (Nat.le_of_succ_le hm)
      let t₁ : ℝ := ((r + 1 : ℕ) : ℝ) / (L : ℝ)
      let t₂ : ℝ := (r : ℝ) / (L : ℝ)
      have hclose : matNorm (P_eval (t₁ • p) - P_eval (t₂ • p)) < 1 / 2 := by
        apply hstep_close p hp t₁ t₂
        · positivity
        · exact (div_le_one hL_pos).mpr (by exact_mod_cast hm)
        · positivity
        · exact (div_le_one hL_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)
        · have htd : t₁ - t₂ = 1 / (L : ℝ) := by
            simp only [t₁, t₂, Nat.cast_add, Nat.cast_one]
            field_simp [hL_pos.ne']
            ring
          rw [htd, abs_of_pos (by positivity)]
      have hne' : P_eval (t₁ • p) *ᵥ W_iter r p ≠ 0 :=
        transport_step_nonzero (P_eval (t₂ • p)) (P_eval (t₁ • p)) (W_iter r p) hfix hne hclose
      have hfix' : P_eval (t₁ • p) *ᵥ (P_eval (t₁ • p) *ᵥ W_iter r p) =
          P_eval (t₁ • p) *ᵥ W_iter r p := by
        rw [Matrix.mulVec_mulVec, hP_eval_idem]
      exact ⟨hne', hfix'⟩
  have hW_iter_smooth : ∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (W_iter m) := by
    intro m
    induction m with
    | zero => exact contDiff_const
    | succ r ih =>
      rw [contDiff_pi]
      intro i
      simp only [W_iter, Matrix.mulVec, dotProduct]
      refine ContDiff.sum fun j _ => ?_
      have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => (((r + 1 : ℕ) : ℝ) / (L : ℝ)) • p) :=
        contDiff_id.const_smul (((r + 1 : ℕ) : ℝ) / (L : ℝ))
      have hPij : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : Fin 3 → ℝ => P_eval ((((r + 1 : ℕ) : ℝ) / (L : ℝ)) • p) i j) :=
        (contDiff_evalA (P i j)).comp hscale
      have hWj : ContDiff ℝ (⊤ : ℕ∞) (fun p : Fin 3 → ℝ => W_iter r p j) :=
        (contDiff_apply ℝ ℝ j).comp ih
      exact hPij.mul hWj
  let W : (Fin 3 → ℝ) → (Fin k → ℝ) := W_iter L
  have hW_props : ∀ p ∈ K₂, W p ≠ 0 ∧ P_eval p *ᵥ W p = W p := by
    intro p hp
    have h := hW_iter_props L le_rfl p hp
    simpa [W, div_self hL_pos.ne'] using h
  have hW_smooth : ContDiff ℝ (⊤ : ℕ∞) W := hW_iter_smooth L
  obtain ⟨m, B0, hB0⟩ := exists_common_denom_matrix B
  let V : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p => (B0.map (evalA p)) *ᵥ W p
  have hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V := by
    rw [contDiff_pi]
    intro i
    simp only [V, Matrix.mulVec, dotProduct, Matrix.map_apply]
    refine ContDiff.sum fun j _ => ?_
    exact (contDiff_evalA (B0 i j)).mul ((contDiff_apply ℝ ℝ j).comp hW_smooth)
  let eE : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let V₁ : E3 → E3 := fun u => eE.symm (V (fun i => 2 * u i))
  have hV₁_smooth : ContDiff ℝ (⊤ : ℕ∞) V₁ := by
    have hscale : ContDiff ℝ (⊤ : ℕ∞) (fun u : E3 => (2 : ℝ) • eE u) :=
      eE.contDiff.const_smul (2 : ℝ)
    exact eE.symm.contDiff.comp (hV_smooth.comp hscale)
  refine ⟨V₁, hV₁_smooth, fun u hu => ?_⟩
  let p : Fin 3 → ℝ := fun i => 2 * u i
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_three] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hp_sq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 4 := by
    simp only [p]
    nlinarith [hu_sq]
  have hp_mem : p ∈ K₂ := by
    simp only [K₂, Metric.mem_closedBall, dist_zero_right]
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    intro i
    rw [Real.norm_eq_abs]
    have hsq : p i ^ 2 ≤ 4 := by
      fin_cases i
      · change p 0 ^ 2 ≤ 4; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), hp_sq]
      · change p 1 ^ 2 ≤ 4; nlinarith [sq_nonneg (p 0), sq_nonneg (p 2), hp_sq]
      · change p 2 ^ 2 ≤ 4; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), hp_sq]
    nlinarith [sq_abs (p i), abs_nonneg (p i)]
  have hpf0_pos : 0 < evalA p f0 := by
    rw [evalA_f0, hp_sq]
    have hp0_le : p 0 ≤ 2 := by
      nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), hp_sq]
    linarith
  have hpf0_ne : evalA p f0 ≠ 0 := hpf0_pos.ne'
  obtain ⟨hWp_ne, hWp_fix⟩ := hW_props p hp_mem
  let B_p := B.map (evalR p hpf0_ne)
  let C_p := C.map (evalR p hpf0_ne)
  have hB0_eq : ∀ i j, evalA p (B0 i j) = (evalA p f0) ^ m * B_p i j := by
    intro i j
    have h := congrArg (evalR p hpf0_ne) (hB0 i j)
    simp only [map_mul, evalR_aToR, map_pow] at h
    exact h.symm
  have hVp_eq : V p = (evalA p f0) ^ m • (B_p *ᵥ W p) := by
    ext i
    simp only [V, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hB0_eq, mul_assoc]
  have hinner : inner ℝ u (V₁ u) = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_three]
    have hsum : ∑ i : Fin 3, V p i * u i =
        (1 / 2) * (evalA p f0) ^ m * ∑ i : Fin 3, p i * (B_p *ᵥ W p) i := by
      rw [hVp_eq]
      simp only [Pi.smul_apply, smul_eq_mul, p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hdot0 : ∑ i : Fin 3, p i * (B_p *ᵥ W p) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : ∑ i : Fin 3, p i * (B_p i j * W p j) =
          (∑ i : Fin 3, evalR p hpf0_ne (rowVec0 i * B i j)) * W p j := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [B_p, Matrix.map_apply, map_mul, rowVec0, evalR_aToR, evalA, MvPolynomial.eval_X]
        ring
      rw [hj, ← map_sum, hrowB j, map_zero, zero_mul]
    have hV₁_coord : ∀ i : Fin 3, V₁ u i = V p i := fun _ => rfl
    simp only [hV₁_coord]
    have : V p 0 * u 0 + V p 1 * u 1 + V p 2 * u 2 = ∑ i : Fin 3, V p i * u i := by
      rw [Fin.sum_univ_three]
    rw [this, hsum, hdot0, mul_zero]
  have hne : V₁ u ≠ 0 := by
    intro h0
    have hVp0 : V p = 0 := by
      ext i
      exact congrArg (fun v : E3 => v i) h0
    rw [hVp_eq] at hVp0
    have hBpW0 : B_p *ᵥ W p = 0 :=
      (smul_eq_zero.mp hVp0).resolve_left (pow_ne_zero m hpf0_ne)
    have hCB_eval : C_p * B_p = P_eval p := by
      have hmap : (P.map aToR).map (evalR p hpf0_ne) = P_eval p := by
        ext i j; simp [P_eval, evalR_aToR]
      rw [← hmap]
      simpa [C_p, B_p, Matrix.map_mul] using congrArg (Matrix.map · (evalR p hpf0_ne)) hCB
    have hcontr : W p = 0 := by
      rw [← hWp_fix, ← hCB_eval, ← Matrix.mulVec_mulVec, hBpW0, Matrix.mulVec_zero]
    exact hWp_ne hcontr
  exact ⟨hinner, hne⟩

-- Part 3B: Milnor analytic proof of the Hairy Ball Theorem on S^2

private lemma hballDir_norm {x : E3} (hx : x ≠ 0) : ‖hballDir x‖ = 1 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  simp [hballDir, norm_smul, inv_mul_cancel₀ hpos.ne']

private lemma hballW_norm {V : E3 → E3} (hV_ne : ∀ u : E3, ‖u‖ = 1 → V u ≠ 0)
    {x : E3} (hx : x ≠ 0) : ‖hballW V x‖ = ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hvpos : 0 < ‖V (hballDir x)‖ := norm_pos_iff.mpr (hV_ne _ (hballDir_norm hx))
  simp only [hballW, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, abs_inv, abs_of_pos hvpos,
    inv_mul_cancel₀ hvpos.ne', mul_one]

private lemma hballW_orth {V : E3 → E3} (hV_orth : ∀ u : E3, ‖u‖ = 1 → inner ℝ u (V u) = 0)
    {x : E3} (hx : x ≠ 0) : inner ℝ x (hballW V x) = 0 := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hx_eq : x = ‖x‖ • hballDir x := by
    simp [hballDir, smul_smul, mul_inv_cancel₀ hpos.ne']
  have hinner_v : inner ℝ x (V (hballDir x)) = 0 := by
    calc inner ℝ x (V (hballDir x))
        = inner ℝ (‖x‖ • hballDir x) (V (hballDir x)) := by congr 1
      _ = ‖x‖ * inner ℝ (hballDir x) (V (hballDir x)) := by
          rw [inner_smul_left, RCLike.conj_to_real]
      _ = 0 := by rw [hV_orth _ (hballDir_norm hx), mul_zero]
  simp only [hballW, inner_smul_right, hinner_v, mul_zero]

private lemma hballW_smoothAt {V : E3 → E3} (hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V)
    (hV_ne : ∀ u : E3, ‖u‖ = 1 → V u ≠ 0) {x : E3} (hx : x ≠ 0) :
    ContDiffAt ℝ (⊤ : ℕ∞) (hballW V) x := by
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E3 => ‖y‖) x :=
    contDiffAt_id.norm ℝ hx
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E3 => ‖y‖⁻¹) x :=
    hnorm.inv (norm_ne_zero_iff.mpr hx)
  have hdir_s : ContDiffAt ℝ (⊤ : ℕ∞) hballDir x := hinv.smul contDiffAt_id
  have hVdir_s : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E3 => V (hballDir y)) x :=
    hV_smooth.contDiffAt.comp x hdir_s
  have hVne : V (hballDir x) ≠ 0 := hV_ne _ (hballDir_norm hx)
  have hVnorm_inv : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : E3 => ‖V (hballDir y)‖⁻¹) x :=
    (hVdir_s.norm ℝ hVne).inv (norm_ne_zero_iff.mpr hVne)
  exact hnorm.smul (hVnorm_inv.smul hVdir_s)

private lemma hballKbig_compact : IsCompact hballKbig :=
  (isCompact_closedBall (0 : E3) 4).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun _ hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2

private lemma hballK_closed : IsClosed hballK :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private lemma hballA_closed : IsClosed hballA :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

private lemma hballA_compact : IsCompact hballA :=
  (isCompact_closedBall (0 : E3) 2).of_isClosed_subset hballA_closed
    fun _ hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2

private lemma hballKbig_ne0 {x : E3} (hx : x ∈ hballKbig) : x ≠ 0 := fun h0 => by
  have : (1 / 4 : ℝ) ≤ 0 := by simpa [h0] using hx.1
  linarith

private lemma hballK_ne0 {x : E3} (hx : x ∈ hballK) : x ≠ 0 := fun h0 => by
  have : (1 / 2 : ℝ) ≤ 0 := by simpa [h0] using hx.1
  linarith

private lemma hballA_sub_K : hballA ⊆ hballK := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
private lemma hballK_sub_Kbig : hballK ⊆ hballKbig := fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma hballW_lip {V : E3 → E3} (hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V)
    (hV_ne : ∀ u : E3, ‖u‖ = 1 → V u ≠ 0) :
    ∃ C_df : ℝ, 24 ≤ C_df ∧
      (∀ x ∈ hballKbig, ‖fderiv ℝ (hballW V) x‖ ≤ C_df) ∧
      (∀ x ∈ hballK, ∀ y ∈ hballK, ‖hballW V x - hballW V y‖ ≤ C_df * ‖x - y‖) := by
  have hfderiv_contOn : ContinuousOn (fun x : E3 => ‖fderiv ℝ (hballW V) x‖) hballKbig :=
    fun x hx => ((hballW_smoothAt hV_smooth hV_ne (hballKbig_ne0 hx)).continuousAt_fderiv
      (by simp)).norm.continuousWithinAt
  obtain ⟨C0, hC0⟩ := hballKbig_compact.exists_bound_of_continuousOn hfderiv_contOn
  let C_df : ℝ := max (max C0 24) 1
  have hC_ge24 : 24 ≤ C_df := le_trans (le_max_right C0 24) (le_max_left _ 1)
  have hC_bound : ∀ x ∈ hballKbig, ‖fderiv ℝ (hballW V) x‖ ≤ C_df := by
    intro x hx
    have h1 := hC0 x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h1
    exact le_trans h1 (le_trans (le_max_left C0 24) (le_max_left _ 1))
  refine ⟨C_df, hC_ge24, hC_bound, fun x hx y hy => ?_⟩
  by_cases hxy : ‖y - x‖ ≤ 1 / 4
  · have hB_sub : Metric.closedBall x (1 / 4) ⊆ hballKbig := by
      intro z hz
      have hzx : ‖z - x‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      refine ⟨?_, ?_⟩
      · have htri : ‖x‖ ≤ ‖z‖ + ‖z - x‖ := by
          have := norm_add_le z (x - z)
          rw [add_sub_cancel, norm_sub_rev] at this
          exact this
        linarith [hx.1]
      · have htri : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := by
          have := norm_add_le x (z - x)
          simpa [add_sub_cancel] using this
        linarith [hx.2]
    have hmvt : ‖hballW V y - hballW V x‖ ≤ C_df * ‖y - x‖ :=
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z hz => ((hballW_smoothAt hV_smooth hV_ne (hballKbig_ne0 (hB_sub hz))).differentiableAt
          (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz => hC_bound z (hB_sub hz))
        (convex_closedBall x (1 / 4))
        (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hxy)
    rw [norm_sub_rev (hballW V x), norm_sub_rev x]
    exact hmvt
  · push Not at hxy
    have hwx : ‖hballW V x‖ ≤ 3 := by rw [hballW_norm hV_ne (hballK_ne0 hx)]; exact hx.2
    have hwy : ‖hballW V y‖ ≤ 3 := by rw [hballW_norm hV_ne (hballK_ne0 hy)]; exact hy.2
    have h1 : ‖hballW V x - hballW V y‖ ≤ 6 := (norm_sub_le _ _).trans (by linarith)
    have h2 : 1 / 4 < ‖x - y‖ := by rwa [norm_sub_rev] at hxy
    nlinarith

private lemma hballF_norm {V : E3 → E3} (hV_orth : ∀ u : E3, ‖u‖ = 1 → inner ℝ u (V u) = 0)
    (hV_ne : ∀ u : E3, ‖u‖ = 1 → V u ≠ 0) (t : ℝ) {x : E3} (hx : x ≠ 0) :
    ‖hballF V t x‖ = Real.sqrt (1 + t ^ 2) * ‖x‖ := by
  have hsq : ‖hballF V t x‖ ^ 2 = (Real.sqrt (1 + t ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]
    simp only [hballF]
    rw [norm_add_sq_real, inner_smul_right, hballW_orth hV_orth hx, mul_zero, mul_zero, add_zero,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hballW_norm hV_ne hx]
    ring
  have h1 : 0 ≤ ‖hballF V t x‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (1 + t ^ 2) * ‖x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [sq_nonneg (‖hballF V t x‖ - Real.sqrt (1 + t ^ 2) * ‖x‖)]

private lemma hball_det_poly (V : E3 → E3) (t : ℝ) (x : E3) :
    (ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ (hballW V) x).det =
      1 + t * hballC1 V x + t ^ 2 * hballC2 V x + t ^ 3 * hballC3 V x := by
  let T : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ (hballW V) x
  have h1 : T.det = (LinearMap.toMatrix hballB.toBasis hballB.toBasis T.toLinearMap).det :=
    (LinearMap.det_toMatrix hballB.toBasis T.toLinearMap).symm
  rw [h1, Matrix.det_fin_three]
  have hentry : ∀ i j : Fin 3,
      LinearMap.toMatrix hballB.toBasis hballB.toBasis T.toLinearMap i j =
        (if i = j then (1 : ℝ) else 0) + t * hballM V i j x := by
    intro i j
    rw [LinearMap.toMatrix_apply]
    change (hballB.repr (T (hballB j))) i = _
    rw [hballB, EuclideanSpace.basisFun_repr]
    simp only [T, FunLike.coe_add, FunLike.coe_smul, ContinuousLinearMap.id_apply,
      Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hballM]
    congr 1
    change (hballB j) i = if i = j then 1 else 0
    rw [hballB, EuclideanSpace.basisFun_apply]
    simp [PiLp.single_apply]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp only [hentry, Fin.isValue, h01, h02, h10, h12, h20, h21, ↓reduceIte, zero_add,
    hballC1, hballC2, hballC3]
  ring

private lemma hball_det_pos {V : E3 → E3} {C_df : ℝ} (hC_pos : 0 < C_df)
    (hC_bound : ∀ x ∈ hballKbig, ‖fderiv ℝ (hballW V) x‖ ≤ C_df)
    {t : ℝ} (ht0 : 0 ≤ t) (htc : t * C_df ≤ 1 / 32) {x : E3} (hx : x ∈ hballA) :
    0 < (ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ (hballW V) x).det := by
  rw [hball_det_poly]
  have hxK : x ∈ hballKbig := hballK_sub_Kbig (hballA_sub_K hx)
  have hm : ∀ i j : Fin 3, |hballM V i j x| ≤ C_df := fun i j =>
    calc |hballM V i j x| = ‖(fderiv ℝ (hballW V) x (hballB j)) i‖ := rfl
      _ ≤ ‖fderiv ℝ (hballW V) x (hballB j)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖fderiv ℝ (hballW V) x‖ * ‖hballB j‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ (hballW V) x‖ := by rw [hballB.orthonormal.1 j, mul_one]
      _ ≤ C_df := hC_bound x hxK
  have hb1 : |hballC1 V x| ≤ 3 * C_df := by
    have h0 := hm 0 0; have h1 := hm 1 1; have h2 := hm 2 2
    simp only [hballC1]
    linarith [abs_add_le (hballM V 0 0 x + hballM V 1 1 x) (hballM V 2 2 x),
      abs_add_le (hballM V 0 0 x) (hballM V 1 1 x)]
  have hp2 : ∀ a b c d : Fin 3, |hballM V a b x * hballM V c d x| ≤ C_df ^ 2 := fun a b c d => by
    rw [abs_mul, sq]
    exact mul_le_mul (hm a b) (hm c d) (abs_nonneg _) hC_pos.le
  have hb2 : |hballC2 V x| ≤ 6 * C_df ^ 2 := by
    have h0 := hp2 0 0 1 1; have h1 := hp2 0 1 1 0
    have h2 := hp2 0 0 2 2; have h3 := hp2 0 2 2 0
    have h4 := hp2 1 1 2 2; have h5 := hp2 1 2 2 1
    simp only [hballC2]
    linarith [abs_add_le
        (hballM V 0 0 x * hballM V 1 1 x - hballM V 0 1 x * hballM V 1 0 x +
         (hballM V 0 0 x * hballM V 2 2 x - hballM V 0 2 x * hballM V 2 0 x))
        (hballM V 1 1 x * hballM V 2 2 x - hballM V 1 2 x * hballM V 2 1 x),
      abs_add_le
        (hballM V 0 0 x * hballM V 1 1 x - hballM V 0 1 x * hballM V 1 0 x)
        (hballM V 0 0 x * hballM V 2 2 x - hballM V 0 2 x * hballM V 2 0 x),
      abs_sub (hballM V 0 0 x * hballM V 1 1 x) (hballM V 0 1 x * hballM V 1 0 x),
      abs_sub (hballM V 0 0 x * hballM V 2 2 x) (hballM V 0 2 x * hballM V 2 0 x),
      abs_sub (hballM V 1 1 x * hballM V 2 2 x) (hballM V 1 2 x * hballM V 2 1 x)]
  have hp3 : ∀ a b c d e f : Fin 3,
      |hballM V a b x * hballM V c d x * hballM V e f x| ≤ C_df ^ 3 := fun a b c d e f => by
    rw [abs_mul, abs_mul, show C_df ^ 3 = (C_df * C_df) * C_df by ring]
    exact mul_le_mul (mul_le_mul (hm a b) (hm c d) (abs_nonneg _) hC_pos.le)
      (hm e f) (abs_nonneg _) (by positivity)
  have hb3 : |hballC3 V x| ≤ 6 * C_df ^ 3 := by
    have h0 := hp3 0 0 1 1 2 2; have h1 := hp3 0 0 1 2 2 1
    have h2 := hp3 0 1 1 0 2 2; have h3 := hp3 0 1 1 2 2 0
    have h4 := hp3 0 2 1 0 2 1; have h5 := hp3 0 2 1 1 2 0
    simp only [hballC3]
    have a1 := abs_sub (hballM V 0 0 x * hballM V 1 1 x * hballM V 2 2 x -
        hballM V 0 0 x * hballM V 1 2 x * hballM V 2 1 x -
        hballM V 0 1 x * hballM V 1 0 x * hballM V 2 2 x +
        hballM V 0 1 x * hballM V 1 2 x * hballM V 2 0 x +
        hballM V 0 2 x * hballM V 1 0 x * hballM V 2 1 x)
        (hballM V 0 2 x * hballM V 1 1 x * hballM V 2 0 x)
    have a2 := abs_add_le (hballM V 0 0 x * hballM V 1 1 x * hballM V 2 2 x -
        hballM V 0 0 x * hballM V 1 2 x * hballM V 2 1 x -
        hballM V 0 1 x * hballM V 1 0 x * hballM V 2 2 x +
        hballM V 0 1 x * hballM V 1 2 x * hballM V 2 0 x)
        (hballM V 0 2 x * hballM V 1 0 x * hballM V 2 1 x)
    have a3 := abs_add_le (hballM V 0 0 x * hballM V 1 1 x * hballM V 2 2 x -
        hballM V 0 0 x * hballM V 1 2 x * hballM V 2 1 x -
        hballM V 0 1 x * hballM V 1 0 x * hballM V 2 2 x)
        (hballM V 0 1 x * hballM V 1 2 x * hballM V 2 0 x)
    have a4 := abs_sub (hballM V 0 0 x * hballM V 1 1 x * hballM V 2 2 x -
        hballM V 0 0 x * hballM V 1 2 x * hballM V 2 1 x)
        (hballM V 0 1 x * hballM V 1 0 x * hballM V 2 2 x)
    have a5 := abs_sub (hballM V 0 0 x * hballM V 1 1 x * hballM V 2 2 x)
        (hballM V 0 0 x * hballM V 1 2 x * hballM V 2 1 x)
    linarith
  have h1 : |t * hballC1 V x| ≤ 3 / 32 := by
    rw [abs_mul, abs_of_nonneg ht0]; nlinarith
  have h2 : |t ^ 2 * hballC2 V x| ≤ 6 * (1 / 32) ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    have hsq : t ^ 2 * C_df ^ 2 ≤ (1 / 32) ^ 2 := by
      have : (t * C_df) ^ 2 ≤ (1 / 32) ^ 2 := by nlinarith [mul_nonneg ht0 hC_pos.le]
      linarith [show (t * C_df) ^ 2 = t ^ 2 * C_df ^ 2 by ring]
    nlinarith [sq_nonneg t]
  have h3 : |t ^ 3 * hballC3 V x| ≤ 6 * (1 / 32) ^ 3 := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 3)]
    have hcu : t ^ 3 * C_df ^ 3 ≤ (1 / 32) ^ 3 := by
      have : (t * C_df) ^ 3 ≤ (1 / 32) ^ 3 := by
        have hnn : 0 ≤ t * C_df := mul_nonneg ht0 hC_pos.le
        nlinarith [sq_nonneg (t * C_df)]
      linarith [show (t * C_df) ^ 3 = t ^ 3 * C_df ^ 3 by ring]
    nlinarith [pow_nonneg ht0 3]
  linarith [neg_le_of_abs_le h1, neg_le_of_abs_le h2, neg_le_of_abs_le h3]

private lemma hballF_bij {V : E3 → E3} (hV_orth : ∀ u : E3, ‖u‖ = 1 → inner ℝ u (V u) = 0)
    (hV_ne : ∀ u : E3, ‖u‖ = 1 → V u ≠ 0) {C_df : ℝ}
    (hW_lip : ∀ x ∈ hballK, ∀ y ∈ hballK, ‖hballW V x - hballW V y‖ ≤ C_df * ‖x - y‖)
    {t : ℝ} (ht0 : 0 ≤ t) (ht16 : t ≤ 1 / 16) (htc : t * C_df ≤ 1 / 32) :
    Set.InjOn (hballF V t) hballA ∧ hballF V t '' hballA = Real.sqrt (1 + t ^ 2) • hballA := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    have hdiff : x - y = -(t • (hballW V x - hballW V y)) := by
      have h1 : x - y = t • hballW V y - t • hballW V x := by
        calc x - y = (x + t • hballW V x) - y - t • hballW V x := by abel
          _ = (y + t • hballW V y) - y - t • hballW V x := by
              rw [show x + t • hballW V x = y + t • hballW V y from hxy]
          _ = t • hballW V y - t • hballW V x := by abel
      rw [h1, smul_sub]
      abel
    have hnorm : ‖x - y‖ ≤ (1 / 32) * ‖x - y‖ :=
      calc ‖x - y‖ = ‖-(t • (hballW V x - hballW V y))‖ := by rw [hdiff]
        _ = t * ‖hballW V x - hballW V y‖ := by
            rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
        _ ≤ t * (C_df * ‖x - y‖) :=
            mul_le_mul_of_nonneg_left (hW_lip x (hballA_sub_K hx) y (hballA_sub_K hy)) ht0
        _ = (t * C_df) * ‖x - y‖ := by ring
        _ ≤ (1 / 32) * ‖x - y‖ := mul_le_mul_of_nonneg_right htc (norm_nonneg _)
    have h0 : ‖x - y‖ = 0 := by linarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · let s : ℝ := Real.sqrt (1 + t ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs_ge1 : 1 ≤ s := Real.one_le_sqrt.mpr (by nlinarith)
    have hs_le : s ≤ 17 / 16 := by
      have hsq : 1 + t ^ 2 ≤ (17 / 16 : ℝ) ^ 2 := by nlinarith
      exact le_trans (Real.sqrt_le_sqrt hsq) (by rw [Real.sqrt_sq (by norm_num)])
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨s⁻¹ • hballF V t x, ?_, by dsimp; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩
      have hnorm : ‖s⁻¹ • hballF V t x‖ = ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs_pos,
          hballF_norm hV_orth hV_ne t (hballK_ne0 (hballA_sub_K hx)),
          inv_mul_cancel_left₀ hs_pos.ne']
      exact ⟨by rw [hnorm]; exact hx.1, by rw [hnorm]; exact hx.2⟩
    · rintro ⟨z, hz, rfl⟩
      let y0 : E3 := s • z
      have hy0_norm : ‖y0‖ = s * ‖z‖ := by simp [y0, norm_smul, abs_of_pos hs_pos]
      have hy0_ge1 : 1 ≤ ‖y0‖ := by rw [hy0_norm]; nlinarith [hz.1]
      have hy0_le : ‖y0‖ ≤ 17 / 8 := by rw [hy0_norm]; nlinarith [hz.2, hs_pos]
      have hy0_mem : y0 ∈ hballK := ⟨by linarith, by linarith⟩
      let G : E3 → E3 := fun x => y0 - t • hballW V x
      have hG_maps : Set.MapsTo G hballK hballK := by
        intro x hx
        have htw : ‖t • hballW V x‖ ≤ 3 / 16 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, hballW_norm hV_ne (hballK_ne0 hx)]
          nlinarith [hx.2]
        refine ⟨?_, ?_⟩
        · have htri : ‖y0‖ ≤ ‖y0 - t • hballW V x‖ + ‖t • hballW V x‖ := by
            have := norm_add_le (y0 - t • hballW V x) (t • hballW V x)
            simpa [sub_add_cancel] using this
          linarith
        · exact (norm_sub_le y0 (t • hballW V x)).trans (by linarith)
      let rK : NNReal := ⟨1 / 2, by norm_num⟩
      have hG_contr : ContractingWith rK (hG_maps.restrict G hballK hballK) := by
        refine ⟨by change (1 / 2 : ℝ) < 1; norm_num, ?_⟩
        rw [lipschitzWith_iff_dist_le_mul]
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        change dist (G x₁) (G x₂) ≤ (1 / 2 : ℝ) * dist x₁ x₂
        have hdiff : G x₁ - G x₂ = -(t • (hballW V x₁ - hballW V x₂)) := by
          simp only [G, smul_sub]; abel
        rw [dist_eq_norm, dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg ht0]
        calc t * ‖hballW V x₁ - hballW V x₂‖
            ≤ t * (C_df * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left (hW_lip x₁ hx₁ x₂ hx₂) ht0
          _ = (t * C_df) * ‖x₁ - x₂‖ := by ring
          _ ≤ (1 / 2) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      obtain ⟨x, hxK, hfix, -, -⟩ :=
        hG_contr.exists_fixedPoint' hballK_closed.isComplete hG_maps hy0_mem (edist_ne_top _ _)
      have hFx : hballF V t x = y0 := (sub_eq_iff_eq_add.mp hfix).symm
      have hx_norm : ‖x‖ = ‖z‖ := by
        have h1 : s * ‖x‖ = s * ‖z‖ := by
          rw [← hballF_norm hV_orth hV_ne t (hballK_ne0 hxK), hFx, hy0_norm]
        exact mul_left_cancel₀ hs_pos.ne' h1
      exact ⟨x, ⟨by rw [hx_norm]; exact hz.1, by rw [hx_norm]; exact hz.2⟩, hFx⟩

private lemma hballA_vol_pos : 0 < (MeasureTheory.volume hballA).toReal := by
  have hfin : MeasureTheory.volume hballA ≠ ⊤ := hballA_compact.measure_lt_top.ne
  let x₀ : E3 := (3 / 2 : ℝ) • EuclideanSpace.single 0 1
  have hx₀_norm : ‖x₀‖ = 3 / 2 := by
    simp [x₀, norm_smul]
  have hball_sub : Metric.ball x₀ (1 / 4) ⊆ hballA := by
    intro y hy
    have hdy : ‖y - x₀‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    refine ⟨?_, ?_⟩
    · have htri := norm_add_le y (x₀ - y)
      rw [add_sub_cancel, norm_sub_rev] at htri
      linarith
    · have htri := norm_add_le x₀ (y - x₀)
      rw [add_sub_cancel] at htri
      linarith
  have hpos_meas : 0 < MeasureTheory.volume hballA :=
    lt_of_lt_of_le
      (Metric.isOpen_ball.measure_pos MeasureTheory.volume
        (Metric.nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1 / 4)))
      (MeasureTheory.measure_mono hball_sub)
  exact ENNReal.toReal_pos hpos_meas.ne' hfin

private lemma hball_poly_contra {ε a₁ a₂ a₃ : ℝ} (hε : 0 < ε)
    (heq : ∀ t ∈ Set.Ico (0 : ℝ) ε,
      (Real.sqrt (1 + t ^ 2)) ^ 3 = 1 + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) :
    False := by
  let Ppoly : Polynomial ℝ :=
    Polynomial.C 1 + Polynomial.C a₁ * Polynomial.X +
      Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₃ * Polynomial.X ^ 3
  let Qpoly : Polynomial ℝ := Ppoly ^ 2 - (Polynomial.C 1 + Polynomial.X ^ 2) ^ 3
  have hQ_zero_on : ∀ t ∈ Set.Ico (0 : ℝ) ε, Qpoly.eval t = 0 := by
    intro t ht
    have hv := heq t ht
    have hsq : (1 + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) ^ 2 = (1 + t ^ 2) ^ 3 := by
      rw [← hv, ← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt (by positivity : 0 ≤ 1 + t ^ 2)]
    simp only [Qpoly, Ppoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linarith
  have hQ_eq0 : Qpoly = 0 := by
    by_contra hne
    have hsub : Set.Ico (0 : ℝ) ε ⊆ (Qpoly.roots.toFinset : Set ℝ) := by
      intro t ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]
      exact hQ_zero_on t ht
    exact (Set.Ico_infinite hε).not_finite ((Qpoly.roots.toFinset.finite_toSet).subset hsub)
  have hpoly_eq : Ppoly ^ 2 = (Polynomial.C 1 + Polynomial.X ^ 2) ^ 3 :=
    sub_eq_zero.mp hQ_eq0
  have hc1 := congrArg (fun p => p.coeff 1) hpoly_eq
  have hc3 := congrArg (fun p => p.coeff 3) hpoly_eq
  have hc6 := congrArg (fun p => p.coeff 6) hpoly_eq
  have hP2 : Ppoly ^ 2 =
      Polynomial.C 1 + Polynomial.C (2 * a₁) * Polynomial.X +
      Polynomial.C (a₁ ^ 2 + 2 * a₂) * Polynomial.X ^ 2 +
      Polynomial.C (2 * a₃ + 2 * a₁ * a₂) * Polynomial.X ^ 3 +
      Polynomial.C (a₂ ^ 2 + 2 * a₁ * a₃) * Polynomial.X ^ 4 +
      Polynomial.C (2 * a₂ * a₃) * Polynomial.X ^ 5 +
      Polynomial.C (a₃ ^ 2) * Polynomial.X ^ 6 := by
    simp only [Ppoly, map_add, map_mul, map_pow, map_ofNat, map_one]
    ring
  have hRHS : (Polynomial.C (1 : ℝ) + Polynomial.X ^ 2) ^ 3 =
      Polynomial.C 1 + Polynomial.C 3 * Polynomial.X ^ 2 +
      Polynomial.C 3 * Polynomial.X ^ 4 + Polynomial.C 1 * Polynomial.X ^ 6 := by
    simp only [map_one, map_ofNat]
    ring
  rw [hP2, hRHS] at hc1 hc3 hc6
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C] at hc1 hc3 hc6
  norm_num at hc1 hc3 hc6
  rcases hc6 with rfl | rfl <;> rw [hc1] at hc3 <;> norm_num at hc3

private lemma no_smooth_unit_tangent_field_S2
    (V : E3 → E3)
    (hV_smooth : ContDiff ℝ (⊤ : ℕ∞) V)
    (hV_orth : ∀ u : E3, ‖u‖ = 1 → inner ℝ u (V u) = 0)
    (hV_ne : ∀ u : E3, ‖u‖ = 1 → V u ≠ 0) :
    False := by
  obtain ⟨C_df, hC_ge24, hC_bound, hW_lip⟩ := hballW_lip hV_smooth hV_ne
  have hC_pos : 0 < C_df := by linarith
  have hm_contOn : ∀ i j : Fin 3, ContinuousOn (hballM V i j) hballKbig := by
    intro i j x hx
    have h1 : ContinuousAt (fun y : E3 => fderiv ℝ (hballW V) y (hballB j)) x :=
      (ContinuousLinearMap.apply ℝ E3 (hballB j)).continuous.continuousAt.comp
        ((hballW_smoothAt hV_smooth hV_ne (hballKbig_ne0 hx)).continuousAt_fderiv (by simp))
    exact ((EuclideanSpace.proj i).continuous.continuousAt.comp h1).continuousWithinAt
  have hsubA : hballA ⊆ hballKbig := fun _ hx => hballK_sub_Kbig (hballA_sub_K hx)
  have h1_int : MeasureTheory.IntegrableOn (fun _ : E3 => (1 : ℝ)) hballA :=
    continuousOn_const.integrableOn_compact hballA_compact
  have hc₁_int : MeasureTheory.IntegrableOn (hballC1 V) hballA :=
    (((hm_contOn 0 0).add (hm_contOn 1 1) |>.add (hm_contOn 2 2)).mono hsubA).integrableOn_compact
      hballA_compact
  have hc₂_int : MeasureTheory.IntegrableOn (hballC2 V) hballA := by
    have h1 := ((hm_contOn 0 0).mul (hm_contOn 1 1)).sub ((hm_contOn 0 1).mul (hm_contOn 1 0))
    have h2 := ((hm_contOn 0 0).mul (hm_contOn 2 2)).sub ((hm_contOn 0 2).mul (hm_contOn 2 0))
    have h3 := ((hm_contOn 1 1).mul (hm_contOn 2 2)).sub ((hm_contOn 1 2).mul (hm_contOn 2 1))
    exact (((h1.add h2).add h3).mono hsubA).integrableOn_compact hballA_compact
  have hc₃_int : MeasureTheory.IntegrableOn (hballC3 V) hballA := by
    have t1 := ((hm_contOn 0 0).mul (hm_contOn 1 1)).mul (hm_contOn 2 2)
    have t2 := ((hm_contOn 0 0).mul (hm_contOn 1 2)).mul (hm_contOn 2 1)
    have t3 := ((hm_contOn 0 1).mul (hm_contOn 1 0)).mul (hm_contOn 2 2)
    have t4 := ((hm_contOn 0 1).mul (hm_contOn 1 2)).mul (hm_contOn 2 0)
    have t5 := ((hm_contOn 0 2).mul (hm_contOn 1 0)).mul (hm_contOn 2 1)
    have t6 := ((hm_contOn 0 2).mul (hm_contOn 1 1)).mul (hm_contOn 2 0)
    exact ((((((t1.sub t2).sub t3).add t4).add t5).sub t6).mono hsubA).integrableOn_compact
      hballA_compact
  let ε : ℝ := min (1 / (32 * (C_df + 1))) (1 / 16)
  have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
  let V_A : ℝ := (MeasureTheory.volume hballA).toReal
  have hVA_ne : V_A ≠ 0 := hballA_vol_pos.ne'
  let a₁ : ℝ := (∫ x in hballA, hballC1 V x) / V_A
  let a₂ : ℝ := (∫ x in hballA, hballC2 V x) / V_A
  let a₃ : ℝ := (∫ x in hballA, hballC3 V x) / V_A
  refine hball_poly_contra hε_pos (a₁ := a₁) (a₂ := a₂) (a₃ := a₃) fun t ⟨ht0, htε⟩ => ?_
  have ht16 : t ≤ 1 / 16 := le_trans htε.le (min_le_right _ _)
  have htc : t * C_df ≤ 1 / 32 := by
    have h1 : t < 1 / (32 * (C_df + 1)) := lt_of_lt_of_le htε (min_le_left _ _)
    have hden : 0 < 32 * (C_df + 1) := by positivity
    have h2 : t * (32 * (C_df + 1)) < 1 := (lt_div_iff₀ hden).mp h1
    nlinarith
  obtain ⟨hF_inj, hF_img⟩ := hballF_bij hV_orth hV_ne hW_lip ht0 ht16 htc
  have hA_meas : MeasurableSet hballA := hballA_closed.measurableSet
  let L : E3 → (E3 →L[ℝ] E3) := fun x => ContinuousLinearMap.id ℝ E3 + t • fderiv ℝ (hballW V) x
  have hF_deriv : ∀ x ∈ hballA, HasFDerivWithinAt (hballF V t) (L x) hballA x := by
    intro x hx
    have hw' : HasFDerivAt (hballW V) (fderiv ℝ (hballW V) x) x :=
      ((hballW_smoothAt hV_smooth hV_ne (hballK_ne0 (hballA_sub_K hx))).differentiableAt
        (by simp)).hasFDerivAt
    exact ((hasFDerivAt_id x).add (hw'.const_smul t)).hasFDerivWithinAt
  have hjac := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    MeasureTheory.volume hA_meas hF_deriv hF_inj
  rw [hF_img, MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume
    (Real.sqrt_nonneg (1 + t ^ 2)) hballA, finrank_euclideanSpace_fin] at hjac
  have hdet_int :
      (∫⁻ x in hballA, ENNReal.ofReal |(L x).det|) =
      ENNReal.ofReal (∫ x in hballA, (1 + t * hballC1 V x + t ^ 2 * hballC2 V x + t ^ 3 * hballC3 V x)) := by
    have hcongr : ∀ x ∈ hballA, ENNReal.ofReal |(L x).det| =
        ENNReal.ofReal (1 + t * hballC1 V x + t ^ 2 * hballC2 V x + t ^ 3 * hballC3 V x) := by
      intro x hx
      rw [abs_of_pos (hball_det_pos hC_pos hC_bound ht0 htc hx), hball_det_poly]
    rw [MeasureTheory.setLIntegral_congr_fun hA_meas hcongr]
    have hint : MeasureTheory.IntegrableOn
        (fun x => 1 + t * hballC1 V x + t ^ 2 * hballC2 V x + t ^ 3 * hballC3 V x) hballA :=
      ((h1_int.add (hc₁_int.const_mul t)).add (hc₂_int.const_mul (t ^ 2))).add
        (hc₃_int.const_mul (t ^ 3))
    have hnn : ∀ x ∈ hballA, 0 ≤ 1 + t * hballC1 V x + t ^ 2 * hballC2 V x + t ^ 3 * hballC3 V x := by
      intro x hx
      rw [← hball_det_poly]
      exact (hball_det_pos hC_pos hC_bound ht0 htc hx).le
    exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      ((MeasureTheory.ae_restrict_iff' hA_meas).mpr (Filter.Eventually.of_forall hnn))).symm
  rw [hdet_int] at hjac
  have hreal := congrArg ENNReal.toReal hjac
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (Real.sqrt_nonneg _) 3)] at hreal
  have hint_nn : 0 ≤ ∫ x in hballA, (1 + t * hballC1 V x + t ^ 2 * hballC2 V x + t ^ 3 * hballC3 V x) := by
    refine MeasureTheory.setIntegral_nonneg hA_meas fun x hx => ?_
    rw [← hball_det_poly]
    exact (hball_det_pos hC_pos hC_bound ht0 htc hx).le
  rw [ENNReal.toReal_ofReal hint_nn] at hreal
  have hsplit : (∫ x in hballA, (1 + t * hballC1 V x + t ^ 2 * hballC2 V x + t ^ 3 * hballC3 V x)) =
      V_A + t * (∫ x in hballA, hballC1 V x) + t ^ 2 * (∫ x in hballA, hballC2 V x) +
        t ^ 3 * (∫ x in hballA, hballC3 V x) := by
    have hadd1 : MeasureTheory.IntegrableOn (fun x => 1 + t * hballC1 V x) hballA :=
      h1_int.add (hc₁_int.const_mul t)
    have hadd2 : MeasureTheory.IntegrableOn
        (fun x => 1 + t * hballC1 V x + t ^ 2 * hballC2 V x) hballA :=
      hadd1.add (hc₂_int.const_mul (t ^ 2))
    rw [MeasureTheory.integral_add hadd2 (hc₃_int.const_mul (t ^ 3)),
        MeasureTheory.integral_add hadd1 (hc₂_int.const_mul (t ^ 2)),
        MeasureTheory.integral_add h1_int (hc₁_int.const_mul t),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_const]
    simp [V_A, MeasureTheory.measureReal_def]
  rw [hsplit] at hreal
  have hdiv : (Real.sqrt (1 + t ^ 2)) ^ 3 * V_A =
      (1 + a₁ * t + a₂ * t ^ 2 + a₃ * t ^ 3) * V_A := by
    simp only [a₁, a₂, a₃]
    have : (1 + (∫ x in hballA, hballC1 V x) / V_A * t +
        (∫ x in hballA, hballC2 V x) / V_A * t ^ 2 +
        (∫ x in hballA, hballC3 V x) / V_A * t ^ 3) * V_A =
        V_A + t * (∫ x in hballA, hballC1 V x) + t ^ 2 * (∫ x in hballA, hballC2 V x) +
        t ^ 3 * (∫ x in hballA, hballC3 V x) := by
      field_simp [hVA_ne]
    linarith
  exact mul_right_cancel₀ hVA_ne hdiv

end MO300755Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300755.main) := by
  intro hmain
  have hregA : IsRegularRing MO300755Disproof.A_u := MO300755Disproof.isRegularRing_Au
  have hregQ : IsRegularRing
      (MO300755Disproof.A_u ⧸ Ideal.span ({MO300755Disproof.f_u} : Set MO300755Disproof.A_u)) :=
    MO300755Disproof.isRegularRing_Au_quot_fu
  have hfinN : Module.Finite MO300755Disproof.R_u MO300755Disproof.N_uv :=
    MO300755Disproof.finite_Nuv
  have hprojN : Module.Projective MO300755Disproof.R_u MO300755Disproof.N_uv :=
    MO300755Disproof.projective_Nuv
  obtain ⟨M, hfinM, hprojM, ⟨Φ⟩⟩ :=
    hmain MO300755Disproof.A_u MO300755Disproof.f_u (ModuleCat.of MO300755Disproof.R_u MO300755Disproof.N_uv)
  obtain ⟨k, P, B, C, hP, hBC, hCB, hPC, hrowB⟩ :=
    MO300755Disproof.extract_matrices_of_extension M Φ
  obtain ⟨V₁, hV₁_smooth, hV₁⟩ :=
    MO300755Disproof.smooth_tangent_field_of_matrices P B C hP hBC hCB hPC hrowB
  exact MO300755Disproof.no_smooth_unit_tangent_field_S2 V₁ hV₁_smooth
    (fun u hu => (hV₁ u hu).1) (fun u hu => (hV₁ u hu).2)
