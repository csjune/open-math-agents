import OMAStatements.S_mo_514726

-- Reduction mo-514726.R1 of MathOverflow 514726:
-- Every finite nonsolvable group has nontrivial x, y with x ~ y ~ [x, y].
-- Reduces the general conjecture for all finite nonsolvable groups to Thompson's classification
-- of minimal simple groups of order divisible by 3 (H1) and a constructive Fox-ideal lifting
-- witness condition in the group algebras F_p[S] (p | |S|) for the minimal simple families:
-- minimal simple PSL(2, q) (H2), SL(3, 3) (H3), and minimal simple 3'-groups Sz(2^p) (H4).
-- The proof establishes: (1) reduction to a minimal nonsolvable subgroup M with maximal normal
-- subgroup N and minimal simple quotient S = M / N; (2) nilpotency of N via the Frattini
-- argument; (3) p | |S| for every prime p | |N| via abelian Schur-Zassenhaus cocycle averaging;
-- (4) lifting of Fox-ideal witnesses across arbitrary normal p-subgroups by strong induction on
-- |P| and minimal normal elementary abelian central layers using MonoidAlgebra.lift; and
-- (5) gluing p-primary lifts across the nilpotent normal subgroup N via binary CRT fiber products.

namespace OMA.R_mo_514726_R1

open OMA.S_mo_514726

/-- Thompson (1968) classification of minimal simple groups of order divisible by 3:
every finite nonabelian simple group whose proper subgroups are all solvable and whose order
is divisible by 3 is isomorphic to either PSL(2, q) for some prime power q or SL(3, 3). -/
def H1 : Prop :=
  ∀ (S : Type) [Group S] [Finite S],
    IsSimpleGroup S → ¬ Group.IsSolvable S →
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
    3 ∣ Nat.card S →
    (∃ (q n : ℕ) (_ : Fact q.Prime), 0 < n ∧
      Nonempty (S ≃*
        Matrix.SpecialLinearGroup (Fin 2) (GaloisField q n) ⧸
          Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField q n)))) ∨
    Nonempty (S ≃* Matrix.SpecialLinearGroup (Fin 3) (ZMod 3))

/-- Every minimal simple group of the form PSL(2, q) admits a witness (x, y, z, g, h) whose
Fox-derivative right ideal equals the entire group algebra F_p[S] for every prime p | |S|. -/
def H2 : Prop :=
  ∀ (q n : ℕ) [Fact q.Prime], 0 < n →
    let S := Matrix.SpecialLinearGroup (Fin 2) (GaloisField q n) ⧸
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField q n))
    IsSimpleGroup S → ¬ Group.IsSolvable S →
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
    ∃ x y z g h : S,
      x ≠ 1 ∧ z = x * y * x⁻¹ * y⁻¹ ∧ y = g * x * g⁻¹ ∧ z = h * x * h⁻¹ ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card S →
        ∃ rA rB rC : MonoidAlgebra (ZMod p) S,
          ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
            (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              MonoidAlgebra.single g (1 : ZMod p) -
            MonoidAlgebra.single h (1 : ZMod p)) * rA +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
          (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1

/-- The minimal simple group SL(3, 3) admits a witness (x, y, z, g, h) whose Fox-derivative
right ideal equals the entire group algebra F_p[SL(3, 3)] for every prime p | |SL(3, 3)|. -/
def H3 : Prop :=
  let S := Matrix.SpecialLinearGroup (Fin 3) (ZMod 3)
  ∃ x y z g h : S,
    x ≠ 1 ∧ z = x * y * x⁻¹ * y⁻¹ ∧ y = g * x * g⁻¹ ∧ z = h * x * h⁻¹ ∧
    ∀ p : ℕ, p.Prime → p ∣ Nat.card S →
      ∃ rA rB rC : MonoidAlgebra (ZMod p) S,
        ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            MonoidAlgebra.single g (1 : ZMod p) -
          MonoidAlgebra.single h (1 : ZMod p)) * rA +
        (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
          ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
        (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1

/-- Every minimal simple group of order coprime to 3 (Suzuki groups Sz(2^p)) admits a witness
(x, y, z, g, h) whose Fox-derivative right ideal equals F_p[S] for every prime p | |S|. -/
def H4 : Prop :=
  ∀ (S : Type) [Group S] [Finite S],
    IsSimpleGroup S → ¬ Group.IsSolvable S →
    (∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) →
    ¬ (3 ∣ Nat.card S) →
    ∃ x y z g h : S,
      x ≠ 1 ∧ z = x * y * x⁻¹ * y⁻¹ ∧ y = g * x * g⁻¹ ∧ z = h * x * h⁻¹ ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card S →
        ∃ rA rB rC : MonoidAlgebra (ZMod p) S,
          ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
            (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              MonoidAlgebra.single g (1 : ZMod p) -
            MonoidAlgebra.single h (1 : ZMod p)) * rA +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
          (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1

section Helpers

private lemma mk'_eq_one_iff {G : Type} [Group G] (N : Subgroup G) [N.Normal] (x : G) :
    QuotientGroup.mk' N x = 1 ↔ x ∈ N := by
  rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']

private lemma normal_map_of_surjective {G H : Type} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (N : Subgroup G) [N.Normal] :
    (Subgroup.map f N).Normal := by
  refine ⟨fun x hx h => ?_⟩
  rcases hx with ⟨n, hn, rfl⟩
  obtain ⟨g, rfl⟩ := hf h
  exact ⟨g * n * g⁻¹, ‹N.Normal›.conj_mem n hn g, by simp⟩

private lemma card_subgroup_lt_of_ne_top {G : Type} [Group G] [Finite G]
    (K : Subgroup G) (hK : K ≠ ⊤) : Nat.card K < Nat.card G := by
  open scoped Classical in
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hss : (K : Set G) ⊂ Set.univ := by
    rw [Set.ssubset_univ_iff]
    intro hEq
    apply hK
    ext x
    simp [← SetLike.mem_coe, hEq]
  simpa using Set.card_lt_card hss

private lemma card_subgroup_lt_of_lt {G : Type} [Group G] [Finite G]
    {A B : Subgroup G} (hAB : A < B) : Nat.card A < Nat.card B := by
  open scoped Classical in
  have _ : Fintype G := Fintype.ofFinite G
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype B := Fintype.ofFinite B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Set.card_lt_card (Set.ssubset_iff_subset_ne.mpr ⟨hAB.le, fun h => hAB.ne (SetLike.coe_injective h)⟩)

private lemma hasWitness_of_subgroup {G : Type} [Group G] (H : Subgroup G) (hH : HasWitness H) :
    HasWitness G := by
  rcases hH with ⟨x, y, hx1, hy1, hxy, hxc⟩
  refine ⟨x.1, y.1, ?_, ?_, ?_, ?_⟩
  · intro h; exact hx1 (Subtype.ext h)
  · intro h; exact hy1 (Subtype.ext h)
  · rcases hxy with ⟨c, hc⟩
    refine ⟨Units.map H.subtype c, ?_⟩
    simpa [SemiconjBy, Units.map] using congrArg Subtype.val hc
  · rcases hxc with ⟨c, hc⟩
    refine ⟨Units.map H.subtype c, ?_⟩
    simpa [SemiconjBy, Units.map] using congrArg Subtype.val hc

private lemma exists_minimal_nonsolvable {G : Type} [Group G] [Finite G]
    (hG : ¬ Group.IsSolvable G) :
    ∃ M : Subgroup G, ¬ Group.IsSolvable M ∧ ∀ K : Subgroup M, K ≠ ⊤ → Group.IsSolvable K := by
  open scoped Classical in
  have hex : ∃ n : ℕ, ∃ H : Subgroup G, ¬ Group.IsSolvable H ∧ Nat.card H = n := by
    refine ⟨Nat.card (⊤ : Subgroup G), ⊤, ?_, rfl⟩
    intro htop
    exact hG (@Group.isSolvable_of_surjective _ _ _ _ (⊤ : Subgroup G).subtype
      (fun g => ⟨⟨g, trivial⟩, rfl⟩) htop)
  obtain ⟨M, hM_ns, hM_card⟩ := Nat.find_spec hex
  refine ⟨M, hM_ns, fun K hK => ?_⟩
  by_contra hK_ns
  let K' : Subgroup G := K.map M.subtype
  let hK'_iso : K ≃* K' := Subgroup.equivMapOfInjective K M.subtype Subtype.val_injective
  have hK'_ns : ¬ Group.IsSolvable K' := by
    intro h
    exact hK_ns (@Group.isSolvable_of_surjective _ _ _ _ hK'_iso.symm.toMonoidHom
      hK'_iso.symm.surjective h)
  have hK_lt : Nat.card K < Nat.card M := card_subgroup_lt_of_ne_top K hK
  have hK'_lt : Nat.card K' < Nat.find hex := by
    rw [← hM_card, ← Nat.card_congr hK'_iso.toEquiv]
    exact hK_lt
  exact Nat.find_min hex hK'_lt ⟨K', hK'_ns, rfl⟩

private lemma exists_maximal_normal_minimal_simple {M : Type} [Group M] [Finite M]
    (hM_ns : ¬ Group.IsSolvable M) (hM_min : ∀ K : Subgroup M, K ≠ ⊤ → Group.IsSolvable K) :
    ∃ (N : Subgroup M) (_ : N.Normal), N ≠ ⊤ ∧
      IsSimpleGroup (M ⧸ N) ∧ ¬ Group.IsSolvable (M ⧸ N) ∧
      (∀ K : Subgroup (M ⧸ N), K ≠ ⊤ → Group.IsSolvable K) := by
  open scoped Classical in
  have hex : ∃ d : ℕ, ∃ N : Subgroup M, N.Normal ∧ N ≠ ⊤ ∧ Nat.card M - Nat.card N = d := by
    refine ⟨Nat.card M - Nat.card (⊥ : Subgroup M), ⊥, inferInstance, ?_, rfl⟩
    intro hbot
    apply hM_ns
    have hsub : Subsingleton M := by
      refine ⟨fun a b => ?_⟩
      have ha : a ∈ (⊥ : Subgroup M) := hbot ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup M) := hbot ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot] at ha hb
      exact ha.trans hb.symm
    let _ : CommGroup M := { (inferInstance : Group M) with
      mul_comm := fun _ _ => Subsingleton.elim _ _ }
    exact inferInstance
  obtain ⟨N, hN_norm, hN_ne, hN_diff⟩ := Nat.find_spec hex
  have _ : N.Normal := hN_norm
  have h_nontriv : Nontrivial (M ⧸ N) := by
    have hnot : ¬ ∀ x : M, x ∈ N := fun hall => hN_ne (eq_top_iff.mpr (fun x _ => hall x))
    push Not at hnot
    rcases hnot with ⟨x, hx⟩
    refine ⟨QuotientGroup.mk x, 1, ?_⟩
    intro hEq
    exact hx ((QuotientGroup.eq_one_iff x).mp hEq)
  have h_simple : IsSimpleGroup (M ⧸ N) := by
    refine IsSimpleGroup.mk (fun H hH_norm => ?_)
    by_cases hH_bot : H = ⊥
    · exact Or.inl hH_bot
    · right
      let H' : Subgroup M := H.comap (QuotientGroup.mk' N)
      have hH'_norm : H'.Normal := Subgroup.Normal.comap hH_norm (QuotientGroup.mk' N)
      have hN_le : N ≤ H' := by
        intro x hx
        show QuotientGroup.mk' N x ∈ H
        have h1 : QuotientGroup.mk' N x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
        rw [h1]
        exact H.one_mem
      have hN_lt : N < H' := by
        refine lt_of_le_of_ne hN_le ?_
        intro hEq
        apply hH_bot
        ext q
        obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N q
        constructor
        · intro hq
          have hm : m ∈ N := hEq ▸ hq
          rw [Subgroup.mem_bot]
          exact (QuotientGroup.eq_one_iff m).mpr hm
        · intro hq
          rw [Subgroup.mem_bot] at hq
          rw [hq]
          exact H.one_mem
      have hH'_top : H' = ⊤ := by
        by_contra hH'_ne
        have hlt_card : Nat.card N < Nat.card H' := card_subgroup_lt_of_lt hN_lt
        have hH'_le : Nat.card H' ≤ Nat.card M := by
          have _ : Fintype M := Fintype.ofFinite M
          have _ : Fintype H' := Fintype.ofFinite H'
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
          exact Fintype.card_subtype_le _
        have hd_lt : Nat.card M - Nat.card H' < Nat.find hex := by omega
        exact Nat.find_min hex hd_lt ⟨H', hH'_norm, hH'_ne, rfl⟩
      ext q
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hm : m ∈ H' := hH'_top ▸ Subgroup.mem_top m
      exact iff_of_true hm trivial
  have hQ_ns : ¬ Group.IsSolvable (M ⧸ N) := by
    intro hQ_sol
    have hN_sol : Group.IsSolvable N := hM_min N hN_ne
    have hM_sol : Group.IsSolvable M :=
      @Group.isSolvable_of_ker_le_range M _ N (M ⧸ N) _ _ N.subtype (QuotientGroup.mk' N)
        (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype]) hN_sol hQ_sol
    exact hM_ns hM_sol
  have hQ_min : ∀ K : Subgroup (M ⧸ N), K ≠ ⊤ → Group.IsSolvable K := by
    intro K hK_ne
    let K' : Subgroup M := K.comap (QuotientGroup.mk' N)
    have hK'_ne : K' ≠ ⊤ := by
      intro htop
      apply hK_ne
      ext q
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N q
      have hm : m ∈ K' := htop ▸ Subgroup.mem_top m
      exact iff_of_true hm trivial
    have hK'_sol : Group.IsSolvable K' := hM_min K' hK'_ne
    let φ : K' →* K := ((QuotientGroup.mk' N).comp K'.subtype).codRestrict K (fun x => x.2)
    have hsurj : Function.Surjective φ := by
      intro ⟨q, hq⟩
      obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N q
      exact ⟨⟨m, hq⟩, rfl⟩
    exact @Group.isSolvable_of_surjective _ _ _ _ φ hsurj hK'_sol
  exact ⟨N, hN_norm, hN_ne, h_simple, hQ_ns, hQ_min⟩

private lemma sylow_map_normal_of_minimal_nonsolvable {M : Type} [Group M] [Finite M]
    (hM_min : ∀ K : Subgroup M, K ≠ ⊤ → Group.IsSolvable K)
    (N : Subgroup M) [N.Normal] (hQ_ns : ¬ Group.IsSolvable (M ⧸ N))
    (p : ℕ) [Fact p.Prime] (P : Sylow p N) :
    (Subgroup.map N.subtype (P : Subgroup N)).Normal := by
  let PM : Subgroup M := Subgroup.map N.subtype (P : Subgroup N)
  let L : Subgroup M := Subgroup.normalizer (PM : Set M)
  have hsup : L ⊔ N = ⊤ := by
    rw [eq_top_iff]
    intro g _
    let QN : Subgroup N := (PM.map (MulAut.conj g).toMonoidHom).subgroupOf N
    have hPM_le_N : PM ≤ N := by
      rintro _ ⟨x, _, rfl⟩
      exact x.2
    have hconj_le_N : PM.map (MulAut.conj g).toMonoidHom ≤ N := by
      rintro _ ⟨y, hy, rfl⟩
      exact ‹N.Normal›.conj_mem y (hPM_le_N hy) g
    have hQN_map : Subgroup.map N.subtype QN = PM.map (MulAut.conj g).toMonoidHom := by
      ext y
      simp only [Subgroup.mem_map, Subgroup.coe_subtype, QN, Subgroup.mem_subgroupOf]
      constructor
      · rintro ⟨⟨z, hz⟩, hz', rfl⟩
        exact hz'
      · intro hy
        exact ⟨⟨y, hconj_le_N hy⟩, hy, rfl⟩
    have hQN_card : Nat.card QN = Nat.card (P : Subgroup N) := by
      have h1 : Nat.card QN = Nat.card (Subgroup.map N.subtype QN) :=
        Nat.card_congr (Subgroup.equivMapOfInjective QN N.subtype Subtype.val_injective).toEquiv
      have h2 : Nat.card (P : Subgroup N) = Nat.card PM :=
        Nat.card_congr (Subgroup.equivMapOfInjective (P : Subgroup N) N.subtype Subtype.val_injective).toEquiv
      have h3 : Nat.card (PM.map (MulAut.conj g).toMonoidHom) = Nat.card PM :=
        (Nat.card_congr (Subgroup.equivMapOfInjective PM (MulAut.conj g).toMonoidHom
          (MulAut.conj g).injective).toEquiv).symm
      rw [h1, hQN_map, h3, ← h2]
    have hQN_pg : IsPGroup p QN := by
      rw [IsPGroup.iff_card]
      have hP_pg : IsPGroup p (P : Subgroup N) := P.isPGroup'
      rw [IsPGroup.iff_card] at hP_pg
      rcases hP_pg with ⟨k, hk⟩
      exact ⟨k, hQN_card.trans hk⟩
    obtain ⟨Q, hQ_le⟩ := hQN_pg.exists_le_sylow
    have hQN_eq_Q : QN = (Q : Subgroup N) := by
      have hcard_eq : Nat.card QN = Nat.card (Q : Subgroup N) := by
        rw [hQN_card, Sylow.card_eq_multiplicity P, Sylow.card_eq_multiplicity Q]
      exact Subgroup.eq_of_le_of_card_ge hQ_le hcard_eq.ge
    obtain ⟨n, hn⟩ := MulAction.exists_smul_eq N Q P
    have hsmul_mem : ∀ z : N, z ∈ (P : Subgroup N) ↔ ∃ w ∈ (Q : Subgroup N), n * w * n⁻¹ = z := by
      intro z
      rw [← hn]
      change z ∈ ((n • Q : Sylow p N) : Set N) ↔ _
      rw [Sylow.coe_smul]
      constructor
      · rintro ⟨w, hw, hwz⟩
        exact ⟨w, hw, hwz⟩
      · rintro ⟨w, hw, hwz⟩
        exact ⟨w, hw, hwz⟩
    have hng_mem_L : (n : M) * g ∈ L := by
      rw [Subgroup.mem_normalizer_iff]
      intro h
      have hng : (n : M) * g * h * ((n : M) * g)⁻¹ = (n : M) * (g * h * g⁻¹) * (n : M)⁻¹ := by group
      constructor
      · intro hh
        rw [hng]
        have hgh : g * h * g⁻¹ ∈ PM.map (MulAut.conj g).toMonoidHom := ⟨h, hh, rfl⟩
        have hghQ : ⟨g * h * g⁻¹, hconj_le_N hgh⟩ ∈ (Q : Subgroup N) := hQN_eq_Q ▸ hgh
        have hmemP : n * ⟨g * h * g⁻¹, hconj_le_N hgh⟩ * n⁻¹ ∈ (P : Subgroup N) :=
          (hsmul_mem _).mpr ⟨⟨g * h * g⁻¹, hconj_le_N hgh⟩, hghQ, rfl⟩
        exact ⟨n * ⟨g * h * g⁻¹, hconj_le_N hgh⟩ * n⁻¹, hmemP, rfl⟩
      · intro hh
        rw [hng] at hh
        rcases hh with ⟨z, hzP, hzEq⟩
        obtain ⟨w, hwQ, hnw⟩ := (hsmul_mem z).mp hzP
        have hwQN : w ∈ QN := hQN_eq_Q ▸ hwQ
        rcases hwQN with ⟨x, hxPM, hgxw⟩
        have hgxw' : g * x * g⁻¹ = (w : M) := by simpa [MulAut.conj_apply] using hgxw
        have hnw' : (n : M) * (w : M) * (n : M)⁻¹ = (z : M) := by
          simpa [Subgroup.coe_mul, Subgroup.coe_inv] using congrArg Subtype.val hnw
        have hEq_gh : (n : M) * (g * x * g⁻¹) * (n : M)⁻¹ = (n : M) * (g * h * g⁻¹) * (n : M)⁻¹ := by
          have hzEq' : (z : M) = (n : M) * (g * h * g⁻¹) * (n : M)⁻¹ := hzEq
          rw [hgxw', hnw', hzEq']
        have hx_eq_h : x = h := by
          have h1 : g * x * g⁻¹ = g * h * g⁻¹ := mul_left_cancel (mul_right_cancel hEq_gh)
          exact mul_left_cancel (mul_right_cancel h1)
        exact hx_eq_h ▸ hxPM
    have h1 : (n : M) * g ∈ L ⊔ N := Subgroup.mem_sup_left hng_mem_L
    have h2 : (n : M)⁻¹ ∈ L ⊔ N := Subgroup.mem_sup_right (N.inv_mem n.2)
    have h3 : g = (n : M)⁻¹ * ((n : M) * g) := by group
    rw [h3]
    exact (L ⊔ N).mul_mem h2 h1
  have hL_top : L = ⊤ := by
    by_contra hL_ne
    have hL_sol : Group.IsSolvable L := hM_min L hL_ne
    have h_iso1 : ↥L ⧸ N.subgroupOf L ≃* ↥(L ⊔ N) ⧸ N.subgroupOf (L ⊔ N) :=
      QuotientGroup.quotientInfEquivProdNormalQuotient L N
    have h_iso2 : ↥(L ⊔ N) ⧸ N.subgroupOf (L ⊔ N) ≃* M ⧸ N := by
      let φ : ↥(L ⊔ N) →* M ⧸ N := (QuotientGroup.mk' N).comp (L ⊔ N).subtype
      have hsurj : Function.Surjective φ := by
        intro q
        obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective N q
        exact ⟨⟨m, hsup ▸ Subgroup.mem_top m⟩, rfl⟩
      have hker : φ.ker = N.subgroupOf (L ⊔ N) := by
        ext ⟨m, hm⟩
        exact QuotientGroup.eq_one_iff m
      exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
    have hLquot_sol : Group.IsSolvable (↥L ⧸ N.subgroupOf L) :=
      @Group.isSolvable_of_surjective _ _ _ _ (QuotientGroup.mk' (N.subgroupOf L))
        (QuotientGroup.mk'_surjective (N.subgroupOf L)) hL_sol
    exact hQ_ns (@Group.isSolvable_of_surjective _ _ _ _ (h_iso1.trans h_iso2).toMonoidHom
      (h_iso1.trans h_iso2).surjective hLquot_sol)
  refine ⟨fun x hx g => ?_⟩
  have hgL : g ∈ L := hL_top ▸ Subgroup.mem_top g
  exact (Subgroup.mem_normalizer_iff.mp hgL x).mp hx

private lemma isNilpotent_of_sylow_map_normal {M : Type} [Group M] [Finite M]
    (hM_min : ∀ K : Subgroup M, K ≠ ⊤ → Group.IsSolvable K)
    (N : Subgroup M) [N.Normal] (hQ_ns : ¬ Group.IsSolvable (M ⧸ N)) :
    Group.IsNilpotent N := by
  refine ((@Group.isNilpotent_of_finite_tfae N _ _).out 0 3).mpr ?_
  intro p hp P
  have hnormM := sylow_map_normal_of_minimal_nonsolvable hM_min N hQ_ns p P
  refine ⟨fun x hx g => ?_⟩
  have hxM : (x : M) ∈ Subgroup.map N.subtype (P : Subgroup N) := ⟨x, hx, rfl⟩
  have hgxM : (g : M) * (x : M) * (g : M)⁻¹ ∈ Subgroup.map N.subtype (P : Subgroup N) :=
    hnormM.conj_mem (x : M) hxM (g : M)
  rcases hgxM with ⟨y, hyP, hyEq⟩
  have hy_eq : y = g * x * g⁻¹ :=
    Subtype.ext (by simpa [Subgroup.coe_mul, Subgroup.coe_inv] using hyEq)
  exact hy_eq ▸ hyP

private lemma abelian_schur_zassenhaus_complement {E : Type} [Group E] [Finite E]
    (A : Subgroup E) [A.Normal] (p : ℕ) [Fact p.Prime]
    (hA_comm : ∀ a b : A, a * b = b * a)
    (hA_exp : ∀ a : A, a ^ p = 1)
    (hcop : ¬ p ∣ Nat.card (E ⧸ A)) :
    ∃ s : E ⧸ A →* E, (QuotientGroup.mk' A).comp s = MonoidHom.id (E ⧸ A) := by
  open scoped Classical in
  have _ : Fintype (E ⧸ A) := Fintype.ofFinite (E ⧸ A)
  let _ : CommGroup A := { (inferInstance : Group A) with mul_comm := hA_comm }
  let _ : AddCommGroup (Additive A) := inferInstance
  let _ : Module (ZMod p) (Additive A) := AddCommGroup.zmodModule (fun x => by
    change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul 1
    rw [hA_exp])
  let s0 : E ⧸ A → E := Function.surjInv (QuotientGroup.mk'_surjective A)
  have hs0 : ∀ q : E ⧸ A, QuotientGroup.mk' A (s0 q) = q :=
    Function.surjInv_eq (QuotientGroup.mk'_surjective A)
  let act (q : E ⧸ A) (a : Additive A) : Additive A :=
    Additive.ofMul ⟨s0 q * (Additive.toMul a).1 * (s0 q)⁻¹,
      ‹A.Normal›.conj_mem _ (Additive.toMul a).2 (s0 q)⟩
  have hact_add : ∀ q a b, act q (a + b) = act q a + act q b := by
    intro q a b
    apply Additive.toMul.injective
    apply Subtype.ext
    change s0 q * ((Additive.toMul a).1 * (Additive.toMul b).1) * (s0 q)⁻¹ =
      (s0 q * (Additive.toMul a).1 * (s0 q)⁻¹) * (s0 q * (Additive.toMul b).1 * (s0 q)⁻¹)
    group
  have hact_zero : ∀ q, act q 0 = 0 := by
    intro q
    apply Additive.toMul.injective
    apply Subtype.ext
    change s0 q * (1 : E) * (s0 q)⁻¹ = (1 : E)
    group
  have hact_smul : ∀ (q : E ⧸ A) (r : ZMod p) (a : Additive A), act q (r • a) = r • act q a := by
    intro q r a
    let hom : Additive A →+ Additive A := ⟨⟨act q, hact_zero q⟩, hact_add q⟩
    have hr : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
    change hom (r • a) = r • hom a
    rw [hr, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact map_nsmul hom r.val a
  have hact_sum : ∀ (q : E ⧸ A) (S : Finset (E ⧸ A)) (g : E ⧸ A → Additive A),
      act q (∑ y ∈ S, g y) = ∑ y ∈ S, act q (g y) := by
    intro q S g
    exact map_sum (⟨⟨act q, hact_zero q⟩, hact_add q⟩ : Additive A →+ Additive A) g S
  have hf_mem : ∀ x y : E ⧸ A, s0 x * s0 y * (s0 (x * y))⁻¹ ∈ A := by
    intro x y
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' A (s0 x * s0 y * (s0 (x * y))⁻¹) = 1
    rw [map_mul, map_mul, map_inv, hs0, hs0, hs0]
    group
  let f (x y : E ⧸ A) : Additive A := Additive.ofMul ⟨s0 x * s0 y * (s0 (x * y))⁻¹, hf_mem x y⟩
  have hcocycle : ∀ x y z : E ⧸ A, act x (f y z) + f x (y * z) = f x y + f (x * y) z := by
    intro x y z
    apply Additive.toMul.injective
    apply Subtype.ext
    change (s0 x * (s0 y * s0 z * (s0 (y * z))⁻¹) * (s0 x)⁻¹) *
        (s0 x * s0 (y * z) * (s0 (x * (y * z)))⁻¹) =
      (s0 x * s0 y * (s0 (x * y))⁻¹) * (s0 (x * y) * s0 z * (s0 (x * y * z))⁻¹)
    rw [mul_assoc x y z]
    group
  let N_card : ℕ := Fintype.card (E ⧸ A)
  have hN_ne : (N_card : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ N_card := (ZMod.natCast_eq_zero_iff N_card p).mp h0
    rw [Nat.card_eq_fintype_card] at hcop
    exact hcop hdvd
  let invN : ZMod p := (N_card : ZMod p)⁻¹
  have hinvN : invN * (N_card : ZMod p) = 1 := inv_mul_cancel₀ hN_ne
  let c (x : E ⧸ A) : Additive A := invN • ∑ z : E ⧸ A, f x z
  have hcobound : ∀ x y : E ⧸ A, act x (c y) + c x = f x y + c (x * y) := by
    intro x y
    have hsum : ∑ z : E ⧸ A, (act x (f y z) + f x (y * z)) =
        ∑ z : E ⧸ A, (f x y + f (x * y) z) :=
      Finset.sum_congr rfl (fun z _ => hcocycle x y z)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hact_sum] at hsum
    have hreindex : ∑ z : E ⧸ A, f x (y * z) = ∑ z : E ⧸ A, f x z :=
      Equiv.sum_comp (Equiv.mulLeft y) (fun z => f x z)
    rw [hreindex, Finset.sum_const, Finset.card_univ] at hsum
    have hmul := congrArg (fun v : Additive A => invN • v) hsum
    simp only [smul_add] at hmul
    rw [← hact_smul] at hmul
    have hleft : invN • (N_card • f x y) = f x y := by
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul, hinvN, one_smul]
    rw [hleft] at hmul
    exact hmul
  let sfun (x : E ⧸ A) : E := (Additive.toMul (-c x)).1 * s0 x
  have hsfun_mul : ∀ x y : E ⧸ A, sfun (x * y) = sfun x * sfun y := by
    intro x y
    have hkey : (-c x) + act x (-c y) + f x y = -c (x * y) := by
      have h1 := hcobound x y
      have hact_neg : act x (-c y) = -act x (c y) :=
        map_neg (⟨⟨act x, hact_zero x⟩, hact_add x⟩ : Additive A →+ Additive A) (c y)
      rw [hact_neg]
      have h2 : c (x * y) + f x y = c x + act x (c y) := by
        rw [add_comm (c (x * y)), add_comm (c x)]
        exact h1.symm
      calc -c x + -act x (c y) + f x y
          = -(c x + act x (c y)) + f x y := by abel
        _ = -(c (x * y) + f x y) + f x y := by rw [← h2]
        _ = -c (x * y) := by abel
    have hkeyE : (Additive.toMul (-c x)).1 *
        (s0 x * (Additive.toMul (-c y)).1 * (s0 x)⁻¹) *
        (s0 x * s0 y * (s0 (x * y))⁻¹) = (Additive.toMul (-c (x * y))).1 := by
      exact congrArg (fun v : Additive A => (Additive.toMul v).1) hkey
    dsimp only [sfun]
    calc (Additive.toMul (-c (x * y))).1 * s0 (x * y)
        = (Additive.toMul (-c x)).1 *
            (s0 x * (Additive.toMul (-c y)).1 * (s0 x)⁻¹) *
            (s0 x * s0 y * (s0 (x * y))⁻¹) * s0 (x * y) := by rw [← hkeyE]
      _ = (Additive.toMul (-c x)).1 * s0 x * ((Additive.toMul (-c y)).1 * s0 y) := by group
  refine ⟨MonoidHom.mk' sfun hsfun_mul, ?_⟩
  ext x
  change QuotientGroup.mk' A ((Additive.toMul (-c x)).1 * s0 x) = x
  rw [map_mul, (mk'_eq_one_iff A _).mpr (Additive.toMul (-c x)).2, one_mul, hs0]

private lemma sylow_eq_of_normal {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P Q : Sylow p G) (hP : (P : Subgroup G).Normal) : Q = P := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
  rw [← hg]
  apply Sylow.ext
  ext x
  change x ∈ ((g • P : Sylow p G) : Set G) ↔ x ∈ (P : Subgroup G)
  rw [Sylow.coe_smul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hP.conj_mem y hy g
  · intro hx
    refine ⟨g⁻¹ * x * g, ?_, ?_⟩
    · have h := hP.conj_mem x hx g⁻¹
      rwa [inv_inv] at h
    · change g * (g⁻¹ * x * g) * g⁻¹ = x
      group

private lemma nilpotent_sylow_hall_split {M : Type} [Group M] [Finite M]
    (N : Subgroup M) [N.Normal] (hN_nilp : Group.IsNilpotent N)
    (p : ℕ) [Fact p.Prime] (hp_dvd : p ∣ Nat.card N) :
    ∃ (P K : Subgroup M), P.Normal ∧ K.Normal ∧ P ≤ N ∧ K ≤ N ∧
      IsPGroup p P ∧ Nat.Coprime (Nat.card K) p ∧ P ≠ ⊥ ∧
      P ⊓ K = ⊥ ∧ P ⊔ K = N := by
  open scoped Classical in
  have hsylow_norm : ∀ (q : ℕ) [Fact q.Prime] (Q : Sylow q N), (Q : Subgroup N).Normal := by
    have h03 : Group.IsNilpotent N ↔
        ∀ (q : ℕ), Fact q.Prime → ∀ (Q : Sylow q N), (Q : Subgroup N).Normal :=
      (@Group.isNilpotent_of_finite_tfae N _ _).out 0 3
    intro q hq Q
    exact h03.mp hN_nilp q hq Q
  let P0 : Sylow p N := default
  let P : Subgroup M := Subgroup.map N.subtype (P0 : Subgroup N)
  have h04 : Group.IsNilpotent N ↔
      Nonempty (((q : ↥(Nat.card N).primeFactors) → (Q : Sylow q.1 N) → ↥(Q : Subgroup N)) ≃* N) :=
    (@Group.isNilpotent_of_finite_tfae N _ _).out 0 4
  obtain ⟨e⟩ := h04.mp hN_nilp
  have hp_mem : p ∈ (Nat.card N).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Fact.out, hp_dvd, (Nat.card_pos (α := N)).ne'⟩
  let projP : N →* (P0 : Subgroup N) :=
    (Pi.evalMonoidHom (fun Q : Sylow p N => (Q : Subgroup N)) P0).comp
      ((Pi.evalMonoidHom (fun q : (Nat.card N).primeFactors => (Q : Sylow q.1 N) → (Q : Subgroup N))
        ⟨p, hp_mem⟩).comp e.symm.toMonoidHom)
  let K0 : Subgroup N := projP.ker
  have hP0_char : (P0 : Subgroup N).Characteristic := by
    refine Subgroup.characteristic_iff_le_map.mpr (fun f => ?_)
    have hmap_inv : Subgroup.map f.symm.toMonoidHom (P0 : Subgroup N) ≤ (P0 : Subgroup N) := by
      obtain ⟨Q, hQ⟩ := (P0.isPGroup'.map f.symm.toMonoidHom).exists_le_sylow
      exact (sylow_eq_of_normal P0 Q (hsylow_norm p P0)) ▸ hQ
    intro x hx
    exact ⟨f.symm x, hmap_inv ⟨x, hx, rfl⟩, f.apply_symm_apply x⟩
  have hK0_iff : ∀ x : N, x ∈ K0 ↔ Nat.Coprime (orderOf x) p := by
    intro x
    have hx_eq : orderOf x = orderOf (e.symm x) :=
      (orderOf_injective e.symm.toMonoidHom e.symm.injective x).symm
    constructor
    · intro hxK
      have hxP : e.symm x ⟨p, hp_mem⟩ P0 = 1 := hxK
      let m := Nat.card N / (p ^ (Nat.card N).factorization p)
      have hm_cop : Nat.Coprime m p := by
        have hpos : 0 < Nat.card N := Nat.card_pos
        have hdvd_pow : p ^ (Nat.card N).factorization p ∣ Nat.card N :=
          Nat.ordProj_dvd (Nat.card N) p
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
        intro hpm
        have hpow_dvd : p ^ ((Nat.card N).factorization p + 1) ∣ Nat.card N := by
          rw [pow_succ]
          have h1 : p ^ (Nat.card N).factorization p * p ∣ p ^ (Nat.card N).factorization p * m :=
            Nat.mul_dvd_mul_left _ hpm
          rwa [Nat.mul_div_cancel' hdvd_pow] at h1
        have hle :=
          (Nat.Prime.pow_dvd_iff_le_factorization (Fact.out : p.Prime) hpos.ne').mp hpow_dvd
        omega
      have hm_pow : (e.symm x) ^ m = 1 := by
        funext q Q
        change (e.symm x q Q) ^ m = 1
        by_cases hqp : q.1 = p
        · have hq_eq : q = ⟨p, hp_mem⟩ := Subtype.ext hqp
          subst hq_eq
          have hQ_eq : Q = P0 := sylow_eq_of_normal P0 Q (hsylow_norm p P0)
          subst hQ_eq
          rw [hxP, one_pow]
        · have _ : Fact q.1.Prime := ⟨(Nat.mem_primeFactors.mp q.2).1⟩
          have hQ_card : Nat.card (Q : Subgroup N) = q.1 ^ (Nat.card N).factorization q.1 :=
            Sylow.card_eq_multiplicity Q
          have hQ_dvd_N : Nat.card (Q : Subgroup N) ∣ Nat.card N := by
            rw [hQ_card]; exact Nat.ordProj_dvd (Nat.card N) q.1
          have hQ_cop_p : Nat.Coprime (Nat.card (Q : Subgroup N)) (p ^ (Nat.card N).factorization p) := by
            rw [hQ_card]
            exact ((Nat.coprime_primes (Fact.out : q.1.Prime) (Fact.out : p.Prime)).mpr hqp).pow _ _
          have hQ_dvd_m : Nat.card (Q : Subgroup N) ∣ m := by
            have hmul : p ^ (Nat.card N).factorization p * m = Nat.card N :=
              Nat.mul_div_cancel' (Nat.ordProj_dvd (Nat.card N) p)
            have hQ_dvd_mul : Nat.card (Q : Subgroup N) ∣ p ^ (Nat.card N).factorization p * m :=
              hmul.symm ▸ hQ_dvd_N
            exact hQ_cop_p.dvd_of_dvd_mul_left hQ_dvd_mul
          obtain ⟨t, ht⟩ := hQ_dvd_m
          have _ : Fintype (Q : Subgroup N) := Fintype.ofFinite (Q : Subgroup N)
          rw [Nat.card_eq_fintype_card] at ht
          rw [ht, pow_mul, pow_card_eq_one, one_pow]
      rw [hx_eq]
      exact hm_cop.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hm_pow)
    · intro hcop
      show projP x = 1
      have hdvd : orderOf (projP x) ∣ orderOf x := orderOf_map_dvd projP x
      have hcop1 : Nat.Coprime (orderOf (projP x)) p := hcop.coprime_dvd_left hdvd
      obtain ⟨k, hk⟩ := P0.isPGroup' (projP x)
      have hdvd2 : orderOf (projP x) ∣ p ^ k := orderOf_dvd_of_pow_eq_one hk
      have hcop2 : Nat.Coprime (orderOf (projP x)) (p ^ k) := hcop1.pow_right k
      have hord1 : orderOf (projP x) = 1 :=
        Nat.eq_one_of_dvd_one (by simpa [Nat.gcd_eq_left hdvd2] using hcop2.gcd_eq_one)
      exact orderOf_eq_one_iff.mp hord1
  have hK0_char : K0.Characteristic := by
    refine Subgroup.characteristic_iff_le_map.mpr (fun f => ?_)
    intro x hx
    refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
    change f.symm x ∈ K0
    rw [hK0_iff]
    rw [hK0_iff] at hx
    change Nat.Coprime (orderOf (f.symm.toMonoidHom x)) p
    rwa [orderOf_injective f.symm.toMonoidHom f.symm.injective x]
  let K : Subgroup M := Subgroup.map N.subtype K0
  have hP_norm : P.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨y, hy, rfl⟩
    let aut : MulAut N :=
      { toFun := fun z => ⟨g * (z : M) * g⁻¹, ‹N.Normal›.conj_mem _ z.2 g⟩
        invFun := fun z => ⟨g⁻¹ * (z : M) * g, by simpa using ‹N.Normal›.conj_mem _ z.2 g⁻¹⟩
        left_inv := fun z => Subtype.ext (by change g⁻¹ * (g * z.1 * g⁻¹) * g = z.1; group)
        right_inv := fun z => Subtype.ext (by change g * (g⁻¹ * z.1 * g) * g⁻¹ = z.1; group)
        map_mul' := fun a b => Subtype.ext (by
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    have hy' : aut y ∈ (P0 : Subgroup N) := by
      have hfix := hP0_char.fixed aut
      change y ∈ Subgroup.comap aut.toMonoidHom (P0 : Subgroup N)
      rw [hfix]; exact hy
    exact ⟨aut y, hy', rfl⟩
  have hK_norm : K.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨y, hy, rfl⟩
    let aut : MulAut N :=
      { toFun := fun z => ⟨g * (z : M) * g⁻¹, ‹N.Normal›.conj_mem _ z.2 g⟩
        invFun := fun z => ⟨g⁻¹ * (z : M) * g, by simpa using ‹N.Normal›.conj_mem _ z.2 g⁻¹⟩
        left_inv := fun z => Subtype.ext (by change g⁻¹ * (g * z.1 * g⁻¹) * g = z.1; group)
        right_inv := fun z => Subtype.ext (by change g * (g⁻¹ * z.1 * g) * g⁻¹ = z.1; group)
        map_mul' := fun a b => Subtype.ext (by
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    have hy' : aut y ∈ K0 := by
      have hfix := hK0_char.fixed aut
      change y ∈ Subgroup.comap aut.toMonoidHom K0
      rw [hfix]; exact hy
    exact ⟨aut y, hy', rfl⟩
  have hP_le : P ≤ N := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hK_le : K ≤ N := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hP_pg : IsPGroup p P := P0.isPGroup'.map N.subtype
  have hK_cop : Nat.Coprime (Nat.card K) p := by
    have hcard : Nat.card K = Nat.card K0 :=
      (Nat.card_congr (Subgroup.equivMapOfInjective K0 N.subtype Subtype.val_injective).toEquiv).symm
    rw [hcard, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)]
    intro hdvd
    have _ : Fintype K0 := Fintype.ofFinite K0
    rw [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
    have hx_cop : Nat.Coprime (orderOf (x : N)) p := (hK0_iff x.1).mp x.2
    have hord_eq : orderOf (x : N) = p := (Subgroup.orderOf_coe x).trans hx_ord
    rw [hord_eq, Nat.coprime_self] at hx_cop
    exact (Fact.out : p.Prime).ne_one hx_cop
  have hP_ne_bot : P ≠ ⊥ := by
    intro hbot
    have hcard : Nat.card (P0 : Subgroup N) = 1 := by
      have h1 : Nat.card (P0 : Subgroup N) = Nat.card P :=
        Nat.card_congr (Subgroup.equivMapOfInjective (P0 : Subgroup N) N.subtype Subtype.val_injective).toEquiv
      rw [h1, hbot]
      exact Nat.card_unique
    rw [Sylow.card_eq_multiplicity P0] at hcard
    have hfac_pos : 0 < (Nat.card N).factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization (Fact.out : p.Prime) (Nat.card_pos (α := N)).ne').mp hp_dvd
    have hgt : 1 < p ^ (Nat.card N).factorization p :=
      one_lt_pow₀ (Fact.out : p.Prime).one_lt hfac_pos.ne'
    omega
  have hinf : P ⊓ K = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨y, hyP, rfl⟩, ⟨z, hzK, hzEq⟩⟩
    have hyz : y = z := Subtype.ext hzEq.symm
    have hcop : Nat.Coprime (orderOf y) p := (hK0_iff y).mp (hyz ▸ hzK)
    obtain ⟨k, hk⟩ := P0.isPGroup' ⟨y, hyP⟩
    have hy_pow : y ^ p ^ k = 1 := by simpa using congrArg Subtype.val hk
    have hdvd : orderOf y ∣ p ^ k := orderOf_dvd_of_pow_eq_one hy_pow
    have hcop_pow : Nat.Coprime (orderOf y) (p ^ k) := hcop.pow_right k
    have hord1 : orderOf y = 1 :=
      Nat.eq_one_of_dvd_one (by simpa [Nat.gcd_eq_left hdvd] using hcop_pow.gcd_eq_one)
    rw [Subgroup.mem_bot]
    exact congrArg Subtype.val (orderOf_eq_one_iff.mp hord1)
  have hsup : P ⊔ K = N := by
    refine le_antisymm (sup_le hP_le hK_le) ?_
    intro x hxN
    let a : (q : (Nat.card N).primeFactors) → (Q : Sylow q.1 N) → (Q : Subgroup N) :=
      fun q Q => if q.1 = p then e.symm ⟨x, hxN⟩ q Q else 1
    let b : (q : (Nat.card N).primeFactors) → (Q : Sylow q.1 N) → (Q : Subgroup N) :=
      fun q Q => if q.1 = p then 1 else e.symm ⟨x, hxN⟩ q Q
    have hab : a * b = e.symm ⟨x, hxN⟩ := by
      funext q Q
      change a q Q * b q Q = e.symm ⟨x, hxN⟩ q Q
      dsimp only [a, b]
      split_ifs <;> simp
    have hea_P : e a ∈ (P0 : Subgroup N) := by
      have ha_pow : a ^ p ^ (Nat.card N).factorization p = 1 := by
        funext q Q
        change (a q Q) ^ p ^ (Nat.card N).factorization p = 1
        dsimp only [a]
        split_ifs with hqp
        · have hq_eq : q = ⟨p, hp_mem⟩ := Subtype.ext hqp
          subst hq_eq
          have _ : Fintype (Q : Subgroup N) := Fintype.ofFinite (Q : Subgroup N)
          have hcard : Fintype.card (Q : Subgroup N) = p ^ (Nat.card N).factorization p := by
            rw [← Nat.card_eq_fintype_card]
            exact Sylow.card_eq_multiplicity Q
          rw [← hcard]
          exact pow_card_eq_one
        · exact one_pow _
      have hea_pow : (e a) ^ p ^ (Nat.card N).factorization p = 1 := by
        rw [← map_pow, ha_pow, map_one]
      have hcyc_pg : IsPGroup p (Subgroup.zpowers (e a)) := by
        intro ⟨u, hu⟩
        rcases hu with ⟨m, rfl⟩
        refine ⟨(Nat.card N).factorization p, ?_⟩
        apply Subtype.ext
        change (e a ^ m) ^ p ^ (Nat.card N).factorization p = 1
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hea_pow, one_zpow]
      obtain ⟨Q, hQ⟩ := hcyc_pg.exists_le_sylow
      have hQ_eq : Q = P0 := sylow_eq_of_normal P0 Q (hsylow_norm p P0)
      exact hQ_eq ▸ hQ (Subgroup.mem_zpowers (e a))
    have heb_K : e b ∈ K0 := by
      show projP (e b) = 1
      dsimp only [projP]
      simp [b]
    have hx_eq : x = (e a : M) * (e b : M) := by
      have h1 : e a * e b = ⟨x, hxN⟩ := by rw [← map_mul, hab, e.apply_symm_apply]
      exact (congrArg Subtype.val h1).symm
    rw [hx_eq]
    exact (P ⊔ K).mul_mem (Subgroup.mem_sup_left ⟨e a, hea_P, rfl⟩)
      (Subgroup.mem_sup_right ⟨e b, heb_K, rfl⟩)
  exact ⟨P, K, hP_norm, hK_norm, hP_le, hK_le, hP_pg, hK_cop, hP_ne_bot, hinf, hsup⟩

private lemma prime_dvd_card_quotient_of_minimal_nonsolvable {M : Type} [Group M] [Finite M]
    (hM_min : ∀ K : Subgroup M, K ≠ ⊤ → Group.IsSolvable K)
    (N : Subgroup M) [N.Normal] (hN_nilp : Group.IsNilpotent N)
    (hQ_ns : ¬ Group.IsSolvable (M ⧸ N))
    (p : ℕ) [Fact p.Prime] (hp_dvd : p ∣ Nat.card N) :
    p ∣ Nat.card (M ⧸ N) := by
  open scoped Classical in
  by_contra hnot_dvd
  obtain ⟨P, K, hP_norm, hK_norm, hP_le, hK_le, hP_pg, _, hP_ne_bot, hinf, hsup⟩ :=
    nilpotent_sylow_hall_split N hN_nilp p hp_dvd
  have _ : P.Normal := hP_norm
  have _ : K.Normal := hK_norm
  let M1 := M ⧸ K
  let N1 : Subgroup M1 := Subgroup.map (QuotientGroup.mk' K) N
  have _ : N1.Normal := normal_map_of_surjective (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K) N
  have hN1_eq_mapP : N1 = Subgroup.map (QuotientGroup.mk' K) P := by
    ext q
    obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective K q
    simp only [N1, Subgroup.mem_map]
    constructor
    · rintro ⟨n, hn, hmn⟩
      have hn' : n ∈ ((P ⊔ K : Subgroup M) : Set M) := hsup.symm ▸ hn
      rw [Subgroup.mul_normal P K] at hn'
      rcases hn' with ⟨u, hu, v, hv, rfl⟩
      refine ⟨u, hu, ?_⟩
      rw [← hmn, map_mul, (mk'_eq_one_iff K v).mpr hv, mul_one]
    · rintro ⟨u, hu, hmu⟩
      exact ⟨u, hP_le hu, hmu⟩
  have hN1_pg : IsPGroup p N1 := by
    rw [hN1_eq_mapP]
    exact hP_pg.map (QuotientGroup.mk' K)
  have hN1_ne_bot : N1 ≠ ⊥ := by
    intro hbot
    apply hP_ne_bot
    rw [eq_bot_iff]
    intro x hxP
    have hx1 : QuotientGroup.mk' K x ∈ N1 := ⟨x, hP_le hxP, rfl⟩
    rw [hbot, Subgroup.mem_bot, mk'_eq_one_iff] at hx1
    have hx_inf : x ∈ P ⊓ K := ⟨hxP, hx1⟩
    rwa [hinf] at hx_inf
  let Q0 : Subgroup N1 :=
    ⁅(⊤ : Subgroup N1), (⊤ : Subgroup N1)⁆ ⊔ Subgroup.closure {x : N1 | ∃ y : N1, y ^ p = x}
  have hQ0_char : Q0.Characteristic := by
    refine Subgroup.characteristic_iff_le_map.mpr (fun f => ?_)
    refine sup_le ?_ ?_
    · have hcc := (Subgroup.commutator_characteristic (⊤ : Subgroup N1) (⊤ : Subgroup N1)).fixed f.symm
      intro x hx
      refine ⟨f.symm x, ?_, f.apply_symm_apply x⟩
      refine Subgroup.mem_sup_left ?_
      change x ∈ Subgroup.comap f.symm.toMonoidHom ⁅(⊤ : Subgroup N1), (⊤ : Subgroup N1)⁆
      rw [hcc]; exact hx
    · refine (Subgroup.closure_le _).mpr ?_
      rintro x ⟨y, rfl⟩
      refine ⟨f.symm y ^ p, Subgroup.mem_sup_right (Subgroup.subset_closure ⟨f.symm y, rfl⟩), ?_⟩
      change f (f.symm y ^ p) = y ^ p
      rw [map_pow, f.apply_symm_apply]
  have hQ0_ne_top : Q0 ≠ ⊤ := by
    have _ : Nontrivial N1 := by
      have hnot : ¬ ∀ x : N1, x = 1 := by
        intro hall
        apply hN1_ne_bot
        rw [eq_bot_iff]
        intro x hx
        exact congrArg Subtype.val (hall ⟨x, hx⟩)
      push Not at hnot
      rcases hnot with ⟨x, hx⟩
      exact ⟨x, 1, hx⟩
    have hN1_nilp : Group.IsNilpotent N1 := hN1_pg.isNilpotent
    have hexH : ∃ d : ℕ, ∃ H : Subgroup N1, H ≠ ⊤ ∧ Nat.card N1 - Nat.card H = d := by
      refine ⟨Nat.card N1 - Nat.card (⊥ : Subgroup N1), ⊥, ?_, rfl⟩
      intro hbot
      obtain ⟨x, y, hxy⟩ := exists_pair_ne N1
      have hx : x ∈ (⊥ : Subgroup N1) := hbot ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup N1) := hbot ▸ Subgroup.mem_top y
      rw [Subgroup.mem_bot] at hx hy
      exact hxy (hx.trans hy.symm)
    obtain ⟨H, hH_ne, hH_diff⟩ := Nat.find_spec hexH
    have hH_coatom : IsCoatom H := by
      refine ⟨hH_ne, fun L hHL => ?_⟩
      by_contra hL_ne
      have hlt : Nat.card H < Nat.card L := card_subgroup_lt_of_lt hHL
      have hL_le : Nat.card L ≤ Nat.card N1 := by
        have _ : Fintype N1 := Fintype.ofFinite N1
        have _ : Fintype L := Fintype.ofFinite L
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_le _
      have hd_lt : Nat.card N1 - Nat.card L < Nat.find hexH := by omega
      exact Nat.find_min hexH hd_lt ⟨L, hL_ne, rfl⟩
    have hH_norm : H.Normal := by
      have h02 : Group.IsNilpotent N1 ↔ ∀ (L : Subgroup N1), IsCoatom L → L.Normal :=
        (@Group.isNilpotent_of_finite_tfae N1 _ _).out 0 2
      exact h02.mp hN1_nilp H hH_coatom
    have _ : H.Normal := hH_norm
    have hQ_pg : IsPGroup p (N1 ⧸ H) :=
      hN1_pg.of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
    have _ : Nontrivial (N1 ⧸ H) := by
      have hnot : ¬ ∀ x : N1, x ∈ H := fun hall => hH_ne (eq_top_iff.mpr (fun x _ => hall x))
      push Not at hnot
      rcases hnot with ⟨x, hx⟩
      exact ⟨QuotientGroup.mk x, 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩
    have hQ_card_p : Nat.card (N1 ⧸ H) = p := by
      obtain ⟨k, hk⟩ := (IsPGroup.iff_card (p := p) (G := N1 ⧸ H)).mp hQ_pg
      have hgt1 : 1 < Nat.card (N1 ⧸ H) := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, pow_zero] at hk
        omega
      have hp_dvd_Q : p ∣ Nat.card (N1 ⧸ H) := by rw [hk]; exact dvd_pow_self p hk_pos.ne'
      have _ : Fintype (N1 ⧸ H) := Fintype.ofFinite (N1 ⧸ H)
      rw [Nat.card_eq_fintype_card] at hp_dvd_Q
      obtain ⟨x, hx_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_Q
      let C : Subgroup (N1 ⧸ H) := Subgroup.zpowers x
      have hC_ne_bot : C ≠ ⊥ := by
        intro hbot
        have hx1 : x = 1 := by
          have hxC : x ∈ C := Subgroup.mem_zpowers x
          rwa [hbot, Subgroup.mem_bot] at hxC
        rw [hx1, orderOf_one] at hx_ord
        exact (Fact.out : p.Prime).ne_one hx_ord.symm
      have hC_top : C = ⊤ := by
        let C' := C.comap (QuotientGroup.mk' H)
        have hH_lt : H < C' := by
          refine lt_of_le_of_ne (fun y hy => by
            show QuotientGroup.mk' H y ∈ C
            rw [(mk'_eq_one_iff H y).mpr hy]
            exact C.one_mem) ?_
          intro hEq
          apply hC_ne_bot
          ext q
          obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H q
          constructor
          · intro hq
            have hy : y ∈ H := hEq ▸ hq
            rw [Subgroup.mem_bot]
            exact (QuotientGroup.eq_one_iff y).mpr hy
          · intro hq
            rw [Subgroup.mem_bot] at hq
            rw [hq]
            exact C.one_mem
        have hC'_top : C' = ⊤ := hH_coatom.2 C' hH_lt
        ext q
        obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective H q
        have hy : y ∈ C' := hC'_top ▸ Subgroup.mem_top y
        exact iff_of_true hy trivial
      have hC_card : Nat.card C = orderOf x := Nat.card_zpowers x
      have htop_card : Nat.card (⊤ : Subgroup (N1 ⧸ H)) = Nat.card (N1 ⧸ H) :=
        Nat.card_congr Subgroup.topEquiv.toEquiv
      rw [hC_top, htop_card] at hC_card
      exact hC_card.trans hx_ord
    have hQ_comm : ∀ a b : N1 ⧸ H, a * b = b * a := by
      have hcyc := isCyclic_of_prime_card (α := N1 ⧸ H) hQ_card_p
      obtain ⟨g, hg⟩ := hcyc.exists_generator
      intro a b
      obtain ⟨i, rfl⟩ := hg a
      obtain ⟨j, rfl⟩ := hg b
      rw [← zpow_add, add_comm, zpow_add]
    have hQ0_le_H : Q0 ≤ H := by
      refine sup_le ?_ ?_
      · rw [Subgroup.commutator_le]
        intro a _ b _
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' H (a * b * a⁻¹ * b⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [hQ_comm (QuotientGroup.mk' H a) (QuotientGroup.mk' H b)]
        group
      · refine (Subgroup.closure_le H).mpr ?_
        rintro x ⟨y, rfl⟩
        change y ^ p ∈ H
        have _ : Fintype (N1 ⧸ H) := Fintype.ofFinite (N1 ⧸ H)
        have hQp' : Fintype.card (N1 ⧸ H) = p := by
          rw [← Nat.card_eq_fintype_card]; exact hQ_card_p
        rw [← mk'_eq_one_iff H, map_pow, ← hQp']
        exact pow_card_eq_one
    intro htop
    exact hH_ne (eq_top_iff.mpr (htop ▸ hQ0_le_H))
  let Q1 : Subgroup M1 := Subgroup.map N1.subtype Q0
  have hQ1_norm : Q1.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rcases hx with ⟨y, hy, rfl⟩
    let aut : MulAut N1 :=
      { toFun := fun z => ⟨g * (z : M1) * g⁻¹, ‹N1.Normal›.conj_mem _ z.2 g⟩
        invFun := fun z => ⟨g⁻¹ * (z : M1) * g, by
          have h := ‹N1.Normal›.conj_mem _ z.2 g⁻¹
          rwa [inv_inv] at h⟩
        left_inv := fun z => Subtype.ext (by change g⁻¹ * (g * z.1 * g⁻¹) * g = z.1; group)
        right_inv := fun z => Subtype.ext (by change g * (g⁻¹ * z.1 * g) * g⁻¹ = z.1; group)
        map_mul' := fun a b => Subtype.ext (by
          change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
    have hy' : aut y ∈ Q0 := by
      have hfix := hQ0_char.fixed aut
      change y ∈ Subgroup.comap aut.toMonoidHom Q0
      rw [hfix]; exact hy
    exact ⟨aut y, hy', rfl⟩
  have _ : Q1.Normal := hQ1_norm
  let E := M1 ⧸ Q1
  let A : Subgroup E := Subgroup.map (QuotientGroup.mk' Q1) N1
  have _ : A.Normal := normal_map_of_surjective (QuotientGroup.mk' Q1) (QuotientGroup.mk'_surjective Q1) N1
  have hA_ne_bot : A ≠ ⊥ := by
    intro hbot
    apply hQ0_ne_top
    rw [eq_top_iff]
    intro y _
    have hyA : QuotientGroup.mk' Q1 (y : M1) ∈ A := ⟨y.1, y.2, rfl⟩
    rw [hbot, Subgroup.mem_bot, mk'_eq_one_iff] at hyA
    rcases hyA with ⟨z, hzQ0, hzEq⟩
    have hzy : z = y := Subtype.ext hzEq
    exact hzy ▸ hzQ0
  have hA_comm : ∀ a b : A, a * b = b * a := by
    open scoped commutatorElement in
    rintro ⟨a, ⟨x, hx, rfl⟩⟩ ⟨b, ⟨y, hy, rfl⟩⟩
    apply Subtype.ext
    change QuotientGroup.mk' Q1 x * QuotientGroup.mk' Q1 y =
      QuotientGroup.mk' Q1 y * QuotientGroup.mk' Q1 x
    rw [← mul_inv_eq_one, ← map_mul, ← map_mul, ← map_inv, ← map_mul, mk'_eq_one_iff]
    have hcomm : ⁅(⟨x, hx⟩ : N1), (⟨y, hy⟩ : N1)⁆ ∈ Q0 :=
      Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
    refine ⟨⁅(⟨x, hx⟩ : N1), (⟨y, hy⟩ : N1)⁆, hcomm, ?_⟩
    change x * y * x⁻¹ * y⁻¹ = x * y * (y * x)⁻¹
    group
  have hA_exp : ∀ a : A, a ^ p = 1 := by
    rintro ⟨a, ⟨x, hx, rfl⟩⟩
    apply Subtype.ext
    change (QuotientGroup.mk' Q1 x) ^ p = 1
    rw [← map_pow, mk'_eq_one_iff]
    exact ⟨⟨x, hx⟩ ^ p, Subgroup.mem_sup_right (Subgroup.subset_closure ⟨⟨x, hx⟩, rfl⟩), rfl⟩
  let π1 : M →* M1 := QuotientGroup.mk' K
  let π2 : M1 →* E := QuotientGroup.mk' Q1
  let πE : M →* E := π2.comp π1
  let πQ : M →* E ⧸ A := (QuotientGroup.mk' A).comp πE
  have hπQ_surj : Function.Surjective πQ :=
    (QuotientGroup.mk'_surjective A).comp
      ((QuotientGroup.mk'_surjective Q1).comp (QuotientGroup.mk'_surjective K))
  have hπQ_ker : πQ.ker = N := by
    ext m
    change QuotientGroup.mk' A (πE m) = 1 ↔ m ∈ N
    rw [mk'_eq_one_iff]
    constructor
    · rintro ⟨x, hxN1, hEq⟩
      have hdiff : x⁻¹ * QuotientGroup.mk' K m ∈ Q1 := by
        rw [← mk'_eq_one_iff Q1, map_mul, map_inv]
        change (QuotientGroup.mk' Q1 x)⁻¹ * πE m = 1
        rw [hEq, inv_mul_cancel]
      rcases hdiff with ⟨y, _, hyEq⟩
      have hmkN1 : QuotientGroup.mk' K m ∈ N1 := by
        have h1 : QuotientGroup.mk' K m = x * y.1 := by
          have hyEq' : y.1 = x⁻¹ * QuotientGroup.mk' K m := hyEq
          rw [hyEq']; group
        rw [h1]
        exact N1.mul_mem hxN1 y.2
      rcases hmkN1 with ⟨n, hnN, hnEq⟩
      have hmn : n⁻¹ * m ∈ K := by
        rw [← mk'_eq_one_iff K, map_mul, map_inv, hnEq, inv_mul_cancel]
      have hm_eq : m = n * (n⁻¹ * m) := by group
      rw [hm_eq]
      exact N.mul_mem hnN (hK_le hmn)
    · intro hmN
      exact ⟨QuotientGroup.mk' K m, ⟨m, hmN, rfl⟩, rfl⟩
  let isoEA : M ⧸ N ≃* E ⧸ A :=
    (QuotientGroup.quotientMulEquivOfEq hπQ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective πQ hπQ_surj)
  have hcopEA : ¬ p ∣ Nat.card (E ⧸ A) := by
    rw [← Nat.card_congr isoEA.toEquiv]
    exact hnot_dvd
  obtain ⟨s, hs⟩ := abelian_schur_zassenhaus_complement A p hA_comm hA_exp hcopEA
  let H : Subgroup M := s.range.comap πE
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hrange_top : s.range = ⊤ := by
      ext e
      obtain ⟨m, rfl⟩ := ((QuotientGroup.mk'_surjective Q1).comp (QuotientGroup.mk'_surjective K)) e
      have hm : m ∈ H := htop ▸ Subgroup.mem_top m
      exact iff_of_true hm trivial
    apply hA_ne_bot
    rw [eq_bot_iff]
    intro a haA
    have ha_range : a ∈ s.range := hrange_top ▸ Subgroup.mem_top a
    rcases ha_range with ⟨q, rfl⟩
    have hq1 : q = 1 := by
      have h1 : (QuotientGroup.mk' A) (s q) = 1 := (mk'_eq_one_iff A (s q)).mpr haA
      have h2 : (QuotientGroup.mk' A) (s q) = q := by
        simpa using congrArg (fun f : E ⧸ A →* E ⧸ A => f q) hs
      exact h2.symm.trans h1
    rw [hq1, map_one, Subgroup.mem_bot]
  have hH_sol : Group.IsSolvable H := hM_min H hH_ne_top
  have hH_surj : Function.Surjective (πQ.comp H.subtype) := by
    intro q
    obtain ⟨m, hm⟩ := ((QuotientGroup.mk'_surjective Q1).comp (QuotientGroup.mk'_surjective K)) (s q)
    have hmE : πE m = s q := hm
    refine ⟨⟨m, ⟨q, hmE.symm⟩⟩, ?_⟩
    change QuotientGroup.mk' A (πE m) = q
    rw [hmE]
    simpa using congrArg (fun f : E ⧸ A →* E ⧸ A => f q) hs
  have hEA_sol : Group.IsSolvable (E ⧸ A) :=
    @Group.isSolvable_of_surjective _ _ _ _ (πQ.comp H.subtype) hH_surj hH_sol
  exact hQ_ns (@Group.isSolvable_of_surjective _ _ _ _ isoEA.symm.toMonoidHom isoEA.symm.surjective hEA_sol)

private lemma fox_linear_solve
    {S W : Type} [Group S] [AddCommGroup W] {p : ℕ} [Fact p.Prime] [Module (ZMod p) W]
    (act : S → W → W)
    (hact_add : ∀ s a b, act s (a + b) = act s a + act s b)
    (hact_smul : ∀ s (r : ZMod p) a, act s (r • a) = r • act s a)
    (hact_one : ∀ a, act 1 a = a)
    (hact_mul : ∀ s1 s2 a, act (s1 * s2) a = act s1 (act s2 a))
    (x y z g h : S) (rA rB rC : MonoidAlgebra (ZMod p) S)
    (hfox :
      ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
        (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
          MonoidAlgebra.single g (1 : ZMod p) -
        MonoidAlgebra.single h (1 : ZMod p)) * rA +
      (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
        ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
      (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1)
    (c : W) :
    ∃ u w w' : W,
      (u - act (z * y) u + (act x (act g u) - act z (act g u)) - act h u) +
      ((act x w - act x (act y w)) - (act z w - act z (act y w))) +
      (act z w' - w') = -c := by
  let actEnd (s : S) : Module.End (ZMod p) W :=
    { toFun := act s
      map_add' := hact_add s
      map_smul' := hact_smul s }
  let conjHom : S →* Module.End (ZMod p) W :=
    { toFun := actEnd
      map_one' := LinearMap.ext (fun v => hact_one v)
      map_mul' := fun s1 s2 => LinearMap.ext (fun v => hact_mul s1 s2 v) }
  let Φ : MonoidAlgebra (ZMod p) S →ₐ[ZMod p] Module.End (ZMod p) W :=
    MonoidAlgebra.lift (ZMod p) (Module.End (ZMod p) W) S conjHom
  have hΦ_s : ∀ (s : S) (v : W), Φ (MonoidAlgebra.single s (1 : ZMod p)) v = act s v := by
    intro s v
    change (MonoidAlgebra.lift (ZMod p) (Module.End (ZMod p) W) S conjHom)
      (MonoidAlgebra.single s (1 : ZMod p)) v = act s v
    rw [MonoidAlgebra.lift_single, one_smul]
    rfl
  refine ⟨Φ rA (-c), Φ rB (-c), Φ rC (-c), ?_⟩
  have htmp := congrArg (fun M => M (-c)) (congrArg Φ hfox)
  simp only [map_add, map_sub, map_mul, map_one, LinearMap.add_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.one_apply, hΦ_s] at htmp
  refine Eq.trans ?_ htmp
  abel

private lemma fox_ideal_lift_elementary_abelian
    {E Q S : Type} [Group E] [Group Q] [Group S]
    (π : E →* Q) (hπ_surj : Function.Surjective π)
    (ρ : Q →* S) (hρ_surj : Function.Surjective ρ)
    (p : ℕ) [Fact p.Prime]
    (hV_comm : ∀ a b : π.ker, a * b = b * a)
    (hV_exp : ∀ a : π.ker, a ^ p = 1)
    (hV_cent : ∀ (k : E), ρ (π k) = 1 → ∀ (v : π.ker), k * v.1 * k⁻¹ = v.1)
    (x y z g h : Q)
    (hz : z = x * y * x⁻¹ * y⁻¹) (hy : y = g * x * g⁻¹) (hzc : z = h * x * h⁻¹)
    (rA rB rC : MonoidAlgebra (ZMod p) S)
    (hfox :
      ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (ρ z * ρ y) (1 : ZMod p) +
        (MonoidAlgebra.single (ρ x) (1 : ZMod p) - MonoidAlgebra.single (ρ z) (1 : ZMod p)) *
          MonoidAlgebra.single (ρ g) (1 : ZMod p) -
        MonoidAlgebra.single (ρ h) (1 : ZMod p)) * rA +
      (MonoidAlgebra.single (ρ x) (1 : ZMod p) - MonoidAlgebra.single (ρ z) (1 : ZMod p)) *
        ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (ρ y) (1 : ZMod p)) * rB +
      (MonoidAlgebra.single (ρ z) (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1) :
    ∃ x' y' z' g' h' : E,
      π x' = x ∧ π y' = y ∧ π z' = z ∧ π g' = g ∧ π h' = h ∧
      z' = x' * y' * x'⁻¹ * y'⁻¹ ∧ y' = g' * x' * g'⁻¹ ∧ z' = h' * x' * h'⁻¹ := by
  open scoped Classical in
  let V := π.ker
  let _ : CommGroup V := { (inferInstance : Group V) with mul_comm := hV_comm }
  let _ : Module (ZMod p) (Additive V) := AddCommGroup.zmodModule (fun v => by
    change Additive.ofMul ((Additive.toMul v) ^ p) = Additive.ofMul 1
    rw [hV_exp])
  have hcomp_surj : Function.Surjective (ρ.comp π) := hρ_surj.comp hπ_surj
  let liftS : S → E := Function.surjInv hcomp_surj
  have hliftS : ∀ s : S, ρ (π (liftS s)) = s := Function.surjInv_eq hcomp_surj
  have hconj_eq : ∀ (e1 e2 : E), ρ (π e1) = ρ (π e2) →
      ∀ (v : V), e1 * v.1 * e1⁻¹ = e2 * v.1 * e2⁻¹ := by
    intro e1 e2 hEq v
    have hk : ρ (π (e2⁻¹ * e1)) = 1 := by
      rw [map_mul, map_inv, map_mul, map_inv, hEq, inv_mul_cancel]
    have hc := hV_cent (e2⁻¹ * e1) hk v
    have h1 : e2 * (e2⁻¹ * e1 * v.1 * (e2⁻¹ * e1)⁻¹) * e2⁻¹ = e2 * v.1 * e2⁻¹ := by rw [hc]
    have h2 : e2 * (e2⁻¹ * e1 * v.1 * (e2⁻¹ * e1)⁻¹) * e2⁻¹ = e1 * v.1 * e1⁻¹ := by group
    exact h2.symm.trans h1
  let conjE (e : E) (v : Additive V) : Additive V :=
    Additive.ofMul ⟨e * (Additive.toMul v).1 * e⁻¹,
      (MonoidHom.normal_ker π).conj_mem _ (Additive.toMul v).2 e⟩
  let actS (s : S) (v : Additive V) : Additive V := conjE (liftS s) v
  have hconjE_add : ∀ (e : E) (a b : Additive V), conjE e (a + b) = conjE e a + conjE e b := by
    intro e a b
    apply Additive.toMul.injective; apply Subtype.ext
    change e * ((Additive.toMul a).1 * (Additive.toMul b).1) * e⁻¹ =
      (e * (Additive.toMul a).1 * e⁻¹) * (e * (Additive.toMul b).1 * e⁻¹)
    group
  have hconjE_zero : ∀ (e : E), conjE e 0 = 0 := by
    intro e
    apply Additive.toMul.injective; apply Subtype.ext
    change e * (1 : E) * e⁻¹ = (1 : E)
    group
  have hconjE_sub : ∀ (e : E) (a b : Additive V), conjE e (a - b) = conjE e a - conjE e b := by
    intro e a b
    exact map_sub (⟨⟨conjE e, hconjE_zero e⟩, hconjE_add e⟩ : Additive V →+ Additive V) a b
  have hactS_eq : ∀ (e : E) (v : Additive V), actS (ρ (π e)) v = conjE e v := by
    intro e v
    apply Additive.toMul.injective; apply Subtype.ext
    exact hconj_eq (liftS (ρ (π e))) e (hliftS (ρ (π e))) (Additive.toMul v)
  have hactS_smul : ∀ (s : S) (r : ZMod p) (a : Additive V), actS s (r • a) = r • actS s a := by
    intro s r a
    let hom : Additive V →+ Additive V := ⟨⟨actS s, hconjE_zero (liftS s)⟩, hconjE_add (liftS s)⟩
    have hr : r = (r.val : ZMod p) := (ZMod.natCast_zmod_val r).symm
    change hom (r • a) = r • hom a
    rw [hr, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact map_nsmul hom r.val a
  have hactS_one : ∀ a : Additive V, actS 1 a = a := by
    intro a
    have h1 : actS (ρ (π 1)) a = conjE 1 a := hactS_eq 1 a
    rw [map_one, map_one] at h1
    rw [h1]
    apply Additive.toMul.injective; apply Subtype.ext
    change (1 : E) * (Additive.toMul a).1 * (1 : E)⁻¹ = (Additive.toMul a).1
    group
  have hactS_mul : ∀ (s1 s2 : S) (a : Additive V), actS (s1 * s2) a = actS s1 (actS s2 a) := by
    intro s1 s2 a
    have hm : ρ (π (liftS s1 * liftS s2)) = s1 * s2 := by
      rw [map_mul, map_mul, hliftS, hliftS]
    have h1 : actS (s1 * s2) a = conjE (liftS s1 * liftS s2) a := by rw [← hm]; exact hactS_eq _ a
    rw [h1]
    apply Additive.toMul.injective; apply Subtype.ext
    change (liftS s1 * liftS s2) * (Additive.toMul a).1 * (liftS s1 * liftS s2)⁻¹ =
      liftS s1 * (liftS s2 * (Additive.toMul a).1 * (liftS s2)⁻¹) * (liftS s1)⁻¹
    group
  obtain ⟨x0, hx0⟩ := hπ_surj x
  obtain ⟨g0, hg0⟩ := hπ_surj g
  obtain ⟨h0, hh0⟩ := hπ_surj h
  let y0 : E := g0 * x0 * g0⁻¹
  have hy0 : π y0 = y := by simp only [y0, map_mul, map_inv, hg0, hx0, hy]
  let z0 : E := x0 * y0 * x0⁻¹ * y0⁻¹
  have hz0 : π z0 = z := by simp only [z0, map_mul, map_inv, hx0, hy0, hz]
  let h0x0 : E := h0 * x0 * h0⁻¹
  have hh0x0 : π h0x0 = z := by simp only [h0x0, map_mul, map_inv, hh0, hx0, hzc]
  have hc_mem : z0 * h0x0⁻¹ ∈ V := by
    show π (z0 * h0x0⁻¹) = 1
    rw [map_mul, map_inv, hz0, hh0x0, mul_inv_cancel]
  let c : Additive V := Additive.ofMul ⟨z0 * h0x0⁻¹, hc_mem⟩
  obtain ⟨u, w, w', hlinS⟩ :=
    fox_linear_solve actS (fun s => hconjE_add (liftS s)) hactS_smul hactS_one hactS_mul
      (ρ x) (ρ y) (ρ z) (ρ g) (ρ h) rA rB rC hfox c
  have hlin :
      (u - conjE (z0 * y0) u + (conjE x0 (conjE g0 u) - conjE z0 (conjE g0 u)) - conjE h0 u) +
      ((conjE x0 w - conjE x0 (conjE y0 w)) - (conjE z0 w - conjE z0 (conjE y0 w))) +
      (conjE z0 w' - w') = -c := by
    have h_x : ∀ v, actS (ρ x) v = conjE x0 v := fun v => by rw [← hx0]; exact hactS_eq x0 v
    have h_y : ∀ v, actS (ρ y) v = conjE y0 v := fun v => by rw [← hy0]; exact hactS_eq y0 v
    have h_z : ∀ v, actS (ρ z) v = conjE z0 v := fun v => by rw [← hz0]; exact hactS_eq z0 v
    have h_g : ∀ v, actS (ρ g) v = conjE g0 v := fun v => by rw [← hg0]; exact hactS_eq g0 v
    have h_h : ∀ v, actS (ρ h) v = conjE h0 v := fun v => by rw [← hh0]; exact hactS_eq h0 v
    have h_zy : ∀ v, actS (ρ z * ρ y) v = conjE (z0 * y0) v := fun v => by
      rw [← hz0, ← hy0, ← map_mul, ← map_mul]; exact hactS_eq (z0 * y0) v
    simpa only [h_zy, h_x, h_y, h_z, h_g, h_h] using hlinS
  let x' : E := (Additive.toMul u).1 * x0
  let g' : E := (Additive.toMul w).1 * g0
  let h' : E := (Additive.toMul w').1 * h0
  let y' : E := g' * x' * g'⁻¹
  let z' : E := x' * y' * x'⁻¹ * y'⁻¹
  have hx' : π x' = x := by
    rw [show x' = (Additive.toMul u).1 * x0 from rfl, map_mul,
      show π (Additive.toMul u).1 = 1 from (Additive.toMul u).2, one_mul, hx0]
  have hg' : π g' = g := by
    rw [show g' = (Additive.toMul w).1 * g0 from rfl, map_mul,
      show π (Additive.toMul w).1 = 1 from (Additive.toMul w).2, one_mul, hg0]
  have hh' : π h' = h := by
    rw [show h' = (Additive.toMul w').1 * h0 from rfl, map_mul,
      show π (Additive.toMul w').1 = 1 from (Additive.toMul w').2, one_mul, hh0]
  have hy' : π y' = y := by simp only [y', map_mul, map_inv, hg', hx', hy]
  have hz' : π z' = z := by simp only [z', map_mul, map_inv, hx', hy', hz]
  have hconj_coe : ∀ (e : E) (v : Additive V),
      (Additive.toMul (conjE e v)).1 = e * (Additive.toMul v).1 * e⁻¹ := fun _ _ => rfl
  have hadd_coe : ∀ (a b : Additive V),
      (Additive.toMul (a + b)).1 = (Additive.toMul a).1 * (Additive.toMul b).1 := fun _ _ => rfl
  have hneg_coe : ∀ (a : Additive V),
      (Additive.toMul (-a)).1 = (Additive.toMul a).1⁻¹ := fun _ => rfl
  have hsub_coe : ∀ (a b : Additive V),
      (Additive.toMul (a - b)).1 = (Additive.toMul a).1 * (Additive.toMul b).1⁻¹ := fun a b => by
    rw [sub_eq_add_neg]; rfl
  let vy : Additive V := w - conjE y0 w + conjE g0 u
  have hy'_eq : y' = (Additive.toMul vy).1 * y0 := by
    have hcomm1 : (g0 * (Additive.toMul u).1 * g0⁻¹) * (y0 * (Additive.toMul w).1⁻¹ * y0⁻¹) =
        (y0 * (Additive.toMul w).1⁻¹ * y0⁻¹) * (g0 * (Additive.toMul u).1 * g0⁻¹) := by
      have := congrArg Subtype.val (hV_comm (Additive.toMul (conjE g0 u)) (Additive.toMul (-conjE y0 w)))
      simpa [hconj_coe, hneg_coe, Subgroup.coe_mul, mul_inv_rev, mul_assoc] using this
    have hvy_coe : (Additive.toMul vy).1 =
        (Additive.toMul w).1 * (y0 * (Additive.toMul w).1⁻¹ * y0⁻¹) *
        (g0 * (Additive.toMul u).1 * g0⁻¹) := by
      simp only [vy, hadd_coe, hsub_coe, hconj_coe]
      group
    rw [hvy_coe]
    calc y' = ((Additive.toMul w).1 * g0) * ((Additive.toMul u).1 * x0) * ((Additive.toMul w).1 * g0)⁻¹ := rfl
      _ = (Additive.toMul w).1 * ((g0 * (Additive.toMul u).1 * g0⁻¹) *
            (y0 * (Additive.toMul w).1⁻¹ * y0⁻¹)) * y0 := by simp only [y0]; group
      _ = (Additive.toMul w).1 * ((y0 * (Additive.toMul w).1⁻¹ * y0⁻¹) *
            (g0 * (Additive.toMul u).1 * g0⁻¹)) * y0 := by rw [hcomm1]
      _ = _ := by group
  let vh : Additive V := w' - conjE z0 w' + conjE h0 u
  have hhx'_eq : h' * x' * h'⁻¹ = (Additive.toMul vh).1 * h0x0 := by
    have hconj_h0x0 : conjE h0x0 w' = conjE z0 w' := by
      apply Additive.toMul.injective; apply Subtype.ext
      exact hconj_eq h0x0 z0 (by rw [hh0x0, hz0]) (Additive.toMul w')
    have hvh_coe : (Additive.toMul vh).1 =
        (Additive.toMul w').1 * (h0x0 * (Additive.toMul w').1⁻¹ * h0x0⁻¹) *
        (h0 * (Additive.toMul u).1 * h0⁻¹) := by
      dsimp only [vh]
      rw [← hconj_h0x0]
      simp only [hadd_coe, hsub_coe, hconj_coe]
      group
    have hcomm1 : (h0 * (Additive.toMul u).1 * h0⁻¹) * (h0x0 * (Additive.toMul w').1⁻¹ * h0x0⁻¹) =
        (h0x0 * (Additive.toMul w').1⁻¹ * h0x0⁻¹) * (h0 * (Additive.toMul u).1 * h0⁻¹) := by
      have := congrArg Subtype.val (hV_comm (Additive.toMul (conjE h0 u)) (Additive.toMul (-conjE h0x0 w')))
      simpa [hconj_coe, hneg_coe, Subgroup.coe_mul, mul_inv_rev, mul_assoc] using this
    rw [hvh_coe]
    calc h' * x' * h'⁻¹
        = (Additive.toMul w').1 * ((h0 * (Additive.toMul u).1 * h0⁻¹) *
            (h0x0 * (Additive.toMul w').1⁻¹ * h0x0⁻¹)) * h0x0 := by
            simp only [h', x', h0x0]; group
      _ = (Additive.toMul w').1 * ((h0x0 * (Additive.toMul w').1⁻¹ * h0x0⁻¹) *
            (h0 * (Additive.toMul u).1 * h0⁻¹)) * h0x0 := by rw [hcomm1]
      _ = _ := by group
  let vz : Additive V := u + conjE x0 vy - conjE z0 vy - conjE (z0 * y0) u + c
  have hz'_eq : z' = (Additive.toMul vz).1 * h0x0 := by
    have hxy' : x' * y' = (Additive.toMul (u + conjE x0 vy)).1 * (x0 * y0) := by
      rw [hy'_eq]; simp only [x', hadd_coe, hconj_coe]; group
    have hyx' : y' * x' = (Additive.toMul (vy + conjE y0 u)).1 * (y0 * x0) := by
      rw [hy'_eq]; simp only [x', hadd_coe, hconj_coe]; group
    have hz'_mul : z' = (x' * y') * (y' * x')⁻¹ := by simp only [z']; group
    have hz0_mul : z0 = (x0 * y0) * (y0 * x0)⁻¹ := by simp only [z0]; group
    have hzc_eq : z0 = (Additive.toMul c).1 * h0x0 := by change z0 = (z0 * h0x0⁻¹) * h0x0; group
    have hconj_zy : conjE z0 (conjE y0 u) = conjE (z0 * y0) u := by
      apply Additive.toMul.injective; apply Subtype.ext; simp only [hconj_coe]; group
    have hconj_add : conjE z0 (vy + conjE y0 u) = conjE z0 vy + conjE (z0 * y0) u := by
      rw [hconjE_add, hconj_zy]
    have hvz_eq : vz = (u + conjE x0 vy) + -(conjE z0 (vy + conjE y0 u)) + c := by
      dsimp only [vz]; rw [hconj_add]; abel
    rw [hz'_mul, hxy', hyx', hvz_eq]
    simp only [hadd_coe, hneg_coe, hconj_coe]
    calc (Additive.toMul u).1 * (x0 * (Additive.toMul vy).1 * x0⁻¹) * (x0 * y0) *
          ((Additive.toMul vy).1 * (y0 * (Additive.toMul u).1 * y0⁻¹) * (y0 * x0))⁻¹
        = (Additive.toMul u).1 * (x0 * (Additive.toMul vy).1 * x0⁻¹) *
            (z0 * ((Additive.toMul vy).1 * (y0 * (Additive.toMul u).1 * y0⁻¹)) * z0⁻¹)⁻¹ * z0 := by
              rw [hz0_mul]; group
      _ = (Additive.toMul u).1 * (x0 * (Additive.toMul vy).1 * x0⁻¹) *
            (z0 * ((Additive.toMul vy).1 * (y0 * (Additive.toMul u).1 * y0⁻¹)) * z0⁻¹)⁻¹ *
            ((Additive.toMul c).1 * h0x0) := by rw [← hzc_eq]
      _ = _ := by group
  have hvz_eq_vh : vz = vh := by
    have hdiff : vz - vh =
        ((u - conjE (z0 * y0) u + (conjE x0 (conjE g0 u) - conjE z0 (conjE g0 u)) - conjE h0 u) +
         ((conjE x0 w - conjE x0 (conjE y0 w)) - (conjE z0 w - conjE z0 (conjE y0 w))) +
         (conjE z0 w' - w')) + c := by
      simp only [vz, vh, vy, hconjE_add, hconjE_sub]
      abel
    rw [hlin, neg_add_cancel] at hdiff
    exact sub_eq_zero.mp hdiff
  refine ⟨x', y', z', g', h', hx', hy', hz', hg', hh', rfl, rfl, ?_⟩
  rw [hz'_eq, hhx'_eq, hvz_eq_vh]

private lemma fox_ideal_lift_pgroup
    {E S : Type} [Group E] [Finite E] [Group S] [Finite S]
    (π : E →* S) (hπ_surj : Function.Surjective π)
    (p : ℕ) [Fact p.Prime] (hpg : IsPGroup p π.ker)
    (x y z g h : S)
    (hz : z = x * y * x⁻¹ * y⁻¹) (hy : y = g * x * g⁻¹) (hzc : z = h * x * h⁻¹)
    (rA rB rC : MonoidAlgebra (ZMod p) S)
    (hfox :
      ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
        (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
          MonoidAlgebra.single g (1 : ZMod p) -
        MonoidAlgebra.single h (1 : ZMod p)) * rA +
      (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
        ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
      (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1) :
    ∃ x' y' z' g' h' : E,
      π x' = x ∧ π y' = y ∧ π z' = z ∧ π g' = g ∧ π h' = h ∧
      z' = x' * y' * x'⁻¹ * y'⁻¹ ∧ y' = g' * x' * g'⁻¹ ∧ z' = h' * x' * h'⁻¹ := by
  open scoped Classical in
  suffices hgen : ∀ n : ℕ, ∀ (E : Type) [Group E] [Finite E]
      (π : E →* S), Function.Surjective π → IsPGroup p π.ker → Nat.card π.ker = n →
      ∃ x' y' z' g' h' : E,
        π x' = x ∧ π y' = y ∧ π z' = z ∧ π g' = g ∧ π h' = h ∧
        z' = x' * y' * x'⁻¹ * y'⁻¹ ∧ y' = g' * x' * g'⁻¹ ∧ z' = h' * x' * h'⁻¹ by
    exact hgen (Nat.card π.ker) E π hπ_surj hpg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E _ _ π hπ_surj hpg hcard
    by_cases hbot : π.ker = ⊥
    · have hinj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).mp hbot
      let e : E ≃* S := MulEquiv.ofBijective π ⟨hinj, hπ_surj⟩
      refine ⟨e.symm x, e.symm y, e.symm z, e.symm g, e.symm h,
        e.apply_symm_apply x, e.apply_symm_apply y, e.apply_symm_apply z,
        e.apply_symm_apply g, e.apply_symm_apply h, ?_, ?_, ?_⟩
      · apply e.injective; simp [hz]
      · apply e.injective; simp [hy]
      · apply e.injective; simp [hzc]
    · have hexV : ∃ k : ℕ, ∃ V : Subgroup E, V.Normal ∧ V ≤ π.ker ∧ V ≠ ⊥ ∧ Nat.card V = k :=
        ⟨Nat.card π.ker, π.ker, inferInstance, le_rfl, hbot, rfl⟩
      obtain ⟨V, hV_norm, hV_le, hV_ne_bot, hV_card⟩ := Nat.find_spec hexV
      have _ : V.Normal := hV_norm
      have hV_pg : IsPGroup p V := by
        have h1 : IsPGroup p (V.subgroupOf π.ker) := hpg.to_subgroup (V.subgroupOf π.ker)
        have hmap : Subgroup.map π.ker.subtype (V.subgroupOf π.ker) = V := by
          ext u
          simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
          exact ⟨fun ⟨w, hw, hwEq⟩ => hwEq ▸ hw, fun hu => ⟨⟨u, hV_le hu⟩, hu, rfl⟩⟩
        rw [← hmap]
        exact h1.map π.ker.subtype
      have _ : Nontrivial V := by
        have hnot : ¬ ∀ v : V, v = 1 := by
          intro hall
          apply hV_ne_bot
          rw [eq_bot_iff]
          intro u hu
          exact congrArg Subtype.val (hall ⟨u, hu⟩)
        push Not at hnot
        rcases hnot with ⟨v, hv⟩
        exact ⟨v, 1, hv⟩
      let ZV : Subgroup E := Subgroup.map V.subtype (Subgroup.center V)
      have hZV_norm : ZV.Normal := by
        refine ⟨fun u hu g => ?_⟩
        rcases hu with ⟨v, hv, rfl⟩
        refine ⟨⟨g * v.1 * g⁻¹, hV_norm.conj_mem _ v.2 g⟩, ?_, rfl⟩
        change v ∈ Subgroup.center V at hv
        change (⟨g * v.1 * g⁻¹, hV_norm.conj_mem _ v.2 g⟩ : V) ∈ Subgroup.center V
        rw [Subgroup.mem_center_iff] at hv ⊢
        intro w
        have hgw : g⁻¹ * w.1 * g ∈ V := by
          have h := hV_norm.conj_mem _ w.2 g⁻¹; rwa [inv_inv] at h
        have hcomm : g⁻¹ * w.1 * g * v.1 = v.1 * (g⁻¹ * w.1 * g) :=
          congrArg Subtype.val (hv ⟨g⁻¹ * w.1 * g, hgw⟩)
        apply Subtype.ext
        change w.1 * (g * v.1 * g⁻¹) = g * v.1 * g⁻¹ * w.1
        have h1 : g * ((g⁻¹ * w.1 * g) * v.1) * g⁻¹ = g * (v.1 * (g⁻¹ * w.1 * g)) * g⁻¹ := by
          rw [hcomm]
        have hL : g * ((g⁻¹ * w.1 * g) * v.1) * g⁻¹ = w.1 * (g * v.1 * g⁻¹) := by group
        have hR : g * (v.1 * (g⁻¹ * w.1 * g)) * g⁻¹ = g * v.1 * g⁻¹ * w.1 := by group
        exact hL.symm.trans (h1.trans hR)
      let W : Subgroup E :=
        { carrier := {u : E | u ∈ ZV ∧ u ^ p = 1}
          one_mem' := ⟨ZV.one_mem, one_pow p⟩
          mul_mem' := fun {a b} ⟨haZ, haP⟩ ⟨hbZ, hbP⟩ => by
            refine ⟨ZV.mul_mem haZ hbZ, ?_⟩
            rcases haZ with ⟨va, hva, rfl⟩
            rcases hbZ with ⟨vb, _, rfl⟩
            have hcomm : va.1 * vb.1 = vb.1 * va.1 :=
              (congrArg Subtype.val ((Subgroup.mem_center_iff.mp hva) vb)).symm
            have haP' : va.1 ^ p = 1 := haP
            have hbP' : vb.1 ^ p = 1 := hbP
            change (va.1 * vb.1) ^ p = 1
            rw [Commute.mul_pow hcomm, haP', hbP', mul_one]
          inv_mem' := fun {a} ⟨haZ, haP⟩ => ⟨ZV.inv_mem haZ, by rw [inv_pow, haP, inv_one]⟩ }
      have hW_norm : W.Normal := by
        refine ⟨fun u ⟨huZ, huP⟩ g => ⟨hZV_norm.conj_mem u huZ g, ?_⟩⟩
        rw [conj_pow, huP]
        group
      have hW_le_V : W ≤ V := by rintro u ⟨⟨v, _, rfl⟩, _⟩; exact v.2
      have hW_ne_bot : W ≠ ⊥ := by
        have _ : Nontrivial (Subgroup.center V) := hV_pg.center_nontrivial
        have hZV_pg : IsPGroup p (Subgroup.center V) := hV_pg.to_subgroup (Subgroup.center V)
        obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := Subgroup.center V)).mp hZV_pg
        have hgt1 : 1 < Nat.card (Subgroup.center V) :=
          Finite.one_lt_card_iff_nontrivial.mpr inferInstance
        have hm_pos : 0 < m := by
          by_contra h0
          have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
          rw [hm0, pow_zero] at hm
          omega
        have hp_dvd_ZV : p ∣ Nat.card (Subgroup.center V) := by
          rw [hm]; exact dvd_pow_self p hm_pos.ne'
        have _ : Fintype (Subgroup.center V) := Fintype.ofFinite (Subgroup.center V)
        rw [Nat.card_eq_fintype_card] at hp_dvd_ZV
        obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_ZV
        intro hWbot
        have hzW : ((z : V) : E) ∈ W := by
          refine ⟨⟨z.1, z.2, rfl⟩, ?_⟩
          have hz_pow : z ^ p = 1 := by rw [← hz_ord]; exact pow_orderOf_eq_one z
          have h1 := congrArg (fun t : Subgroup.center V => ((t : V) : E)) hz_pow
          simpa using h1
        rw [hWbot, Subgroup.mem_bot] at hzW
        have hz1 : z = 1 := Subtype.ext (Subtype.ext hzW)
        rw [hz1, orderOf_one] at hz_ord
        exact (Fact.out : p.Prime).ne_one hz_ord.symm
      have hW_eq_V : W = V := by
        by_contra hne
        have hlt : Nat.card W < Nat.find hexV := by
          rw [← hV_card]
          exact card_subgroup_lt_of_lt (lt_of_le_of_ne hW_le_V hne)
        exact Nat.find_min hexV hlt ⟨W, hW_norm, hW_le_V.trans hV_le, hW_ne_bot, rfl⟩
      have hV_comm : ∀ a b : V, a * b = b * a := by
        intro a b
        have haW : a.1 ∈ W := hW_eq_V.symm ▸ a.2
        rcases haW.1 with ⟨va, hva, hva_eq⟩
        have hveq : va = a := Subtype.ext hva_eq
        subst hveq
        exact ((Subgroup.mem_center_iff.mp hva) b).symm
      have hV_exp : ∀ a : V, a ^ p = 1 := by
        intro a
        have haW : a.1 ∈ W := hW_eq_V.symm ▸ a.2
        exact Subtype.ext haW.2
      let C : Subgroup E :=
        { carrier := {u : E | u ∈ V ∧ ∀ k ∈ π.ker, k * u * k⁻¹ = u}
          one_mem' := ⟨V.one_mem, fun k _ => by group⟩
          mul_mem' := fun {a b} ⟨haV, haC⟩ ⟨hbV, hbC⟩ =>
            ⟨V.mul_mem haV hbV, fun k hk => by
              calc k * (a * b) * k⁻¹ = (k * a * k⁻¹) * (k * b * k⁻¹) := by group
                _ = a * b := by rw [haC k hk, hbC k hk]⟩
          inv_mem' := fun {a} ⟨haV, haC⟩ =>
            ⟨V.inv_mem haV, fun k hk => by
              calc k * a⁻¹ * k⁻¹ = (k * a * k⁻¹)⁻¹ := by group
                _ = a⁻¹ := by rw [haC k hk]⟩ }
      have hC_norm : C.Normal := by
        refine ⟨fun u ⟨huV, huC⟩ g => ⟨hV_norm.conj_mem u huV g, fun k hk => ?_⟩⟩
        have hgk : g⁻¹ * k * g ∈ π.ker := by simpa using (MonoidHom.normal_ker π).conj_mem k hk g⁻¹
        have h1 := huC (g⁻¹ * k * g) hgk
        calc k * (g * u * g⁻¹) * k⁻¹ = g * ((g⁻¹ * k * g) * u * (g⁻¹ * k * g)⁻¹) * g⁻¹ := by group
          _ = g * u * g⁻¹ := by rw [h1]
      have hC_le_V : C ≤ V := fun _ hu => hu.1
      have hC_ne_bot : C ≠ ⊥ := by
        let _ : MulAction π.ker V :=
          { smul := fun k v => ⟨k.1 * v.1 * k.1⁻¹, hV_norm.conj_mem v.1 v.2 k.1⟩
            one_smul := fun v => Subtype.ext (by change (1 : E) * v.1 * (1 : E)⁻¹ = v.1; group)
            mul_smul := fun k1 k2 v => Subtype.ext (by
              change (k1.1 * k2.1) * v.1 * (k1.1 * k2.1)⁻¹ = k1.1 * (k2.1 * v.1 * k2.1⁻¹) * k1.1⁻¹
              group) }
        have hmod := hpg.card_modEq_card_fixedPoints V
        have hp_dvd_V : p ∣ Nat.card V := by
          obtain ⟨m, hm⟩ := (IsPGroup.iff_card (p := p) (G := V)).mp hV_pg
          have hgt1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
          have hm_pos : 0 < m := by
            by_contra h0
            have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
            rw [hm0, pow_zero] at hm
            omega
          rw [hm]; exact dvd_pow_self p hm_pos.ne'
        have hp_dvd_fix : p ∣ Nat.card (MulAction.fixedPoints π.ker V) :=
          Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hp_dvd_V))
        have hfix_pos : 0 < Nat.card (MulAction.fixedPoints π.ker V) := by
          have _ : Nonempty (MulAction.fixedPoints π.ker V) :=
            ⟨⟨1, fun k => Subtype.ext (by change k.1 * (1 : E) * k.1⁻¹ = 1; group)⟩⟩
          exact Nat.card_pos
        have hfix_gt1 : 1 < Nat.card (MulAction.fixedPoints π.ker V) :=
          lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd hfix_pos hp_dvd_fix)
        have _ : Nontrivial (MulAction.fixedPoints π.ker V) :=
          Finite.one_lt_card_iff_nontrivial.mp hfix_gt1
        obtain ⟨⟨v1, hv1⟩, ⟨v2, hv2⟩, hne12⟩ := exists_pair_ne (MulAction.fixedPoints π.ker V)
        intro hCbot
        have hmemC : ∀ v : MulAction.fixedPoints π.ker V, (v.1 : E) ∈ C := by
          rintro ⟨v, hv⟩
          refine ⟨v.2, fun k hk => ?_⟩
          exact congrArg Subtype.val (hv ⟨k, hk⟩)
        have h1 : (v1 : E) = 1 := by simpa [hCbot] using hmemC ⟨v1, hv1⟩
        have h2 : (v2 : E) = 1 := by simpa [hCbot] using hmemC ⟨v2, hv2⟩
        exact hne12 (Subtype.ext (Subtype.ext (h1.trans h2.symm)))
      have hC_eq_V : C = V := by
        by_contra hne
        have hlt : Nat.card C < Nat.find hexV := by
          rw [← hV_card]
          exact card_subgroup_lt_of_lt (lt_of_le_of_ne hC_le_V hne)
        exact Nat.find_min hexV hlt ⟨C, hC_norm, hC_le_V.trans hV_le, hC_ne_bot, rfl⟩
      let ρ : E ⧸ V →* S := QuotientGroup.lift V π hV_le
      have hρ_surj : Function.Surjective ρ := fun s =>
        let ⟨e, he⟩ := hπ_surj s; ⟨QuotientGroup.mk' V e, he⟩
      have hρ_ker_eq : ρ.ker = Subgroup.map (QuotientGroup.mk' V) π.ker := by
        ext q
        obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective V q
        simp only [ρ, MonoidHom.mem_ker, Subgroup.mem_map]
        constructor
        · intro he; exact ⟨e, he, rfl⟩
        · rintro ⟨u, hu, hEq⟩
          have huv : u⁻¹ * e ∈ V := by
            rw [← mk'_eq_one_iff V, map_mul, map_inv, hEq, inv_mul_cancel]
          have he_eq : e = u * (u⁻¹ * e) := by group
          rw [he_eq]
          exact π.ker.mul_mem hu (hV_le huv)
      have hρ_pg : IsPGroup p ρ.ker := by rw [hρ_ker_eq]; exact hpg.map (QuotientGroup.mk' V)
      have hρ_ker_lt : Nat.card ρ.ker < n := by
        rw [← hcard]
        let ψ : π.ker →* ρ.ker :=
          ((QuotientGroup.mk' V).comp π.ker.subtype).codRestrict ρ.ker (fun u => by
            rw [hρ_ker_eq]; exact ⟨u.1, u.2, rfl⟩)
        have hψ_surj : Function.Surjective ψ := by
          rintro ⟨q, hq⟩
          rw [hρ_ker_eq] at hq
          rcases hq with ⟨u, hu, rfl⟩
          exact ⟨⟨u, hu⟩, rfl⟩
        have hψ_ker : ψ.ker = V.subgroupOf π.ker := by
          ext ⟨u, hu⟩
          simp only [ψ, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
          exact mk'_eq_one_iff V u
        let iso := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
        have hcard_mul := Subgroup.card_mul_index ψ.ker
        have hindex : ψ.ker.index = Nat.card ρ.ker := by
          rw [Subgroup.index_eq_card, Nat.card_congr iso.toEquiv]
        have hker_card : Nat.card ψ.ker = Nat.card V := by
          rw [hψ_ker]
          have hmap : Subgroup.map π.ker.subtype (V.subgroupOf π.ker) = V := by
            ext u
            simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
            exact ⟨fun ⟨w, hw, hwEq⟩ => hwEq ▸ hw, fun hu => ⟨⟨u, hV_le hu⟩, hu, rfl⟩⟩
          have heq := Nat.card_congr
            (Subgroup.equivMapOfInjective (V.subgroupOf π.ker) π.ker.subtype Subtype.val_injective).toEquiv
          rwa [hmap] at heq
        rw [hindex, hker_card] at hcard_mul
        have hV_gt1 : 1 < Nat.card V := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
        have hρ_pos : 0 < Nat.card ρ.ker := Nat.card_pos
        nlinarith
      obtain ⟨x1, y1, z1, g1, h1, hx1, hy1, hz1, hg1, hh1, hzeq1, hyeq1, hzceq1⟩ :=
        ih (Nat.card ρ.ker) hρ_ker_lt (E ⧸ V) ρ hρ_surj hρ_pg rfl
      have hker_comm : ∀ a b : (QuotientGroup.mk' V).ker, a * b = b * a := by
        intro a b
        have ha : a.1 ∈ V := (mk'_eq_one_iff V a.1).mp a.2
        have hb : b.1 ∈ V := (mk'_eq_one_iff V b.1).mp b.2
        exact Subtype.ext (show a.1 * b.1 = b.1 * a.1 from
          congrArg (fun u : V => u.1) (hV_comm ⟨a.1, ha⟩ ⟨b.1, hb⟩))
      have hker_exp : ∀ a : (QuotientGroup.mk' V).ker, a ^ p = 1 := by
        intro a
        have ha : a.1 ∈ V := (mk'_eq_one_iff V a.1).mp a.2
        exact Subtype.ext (show a.1 ^ p = 1 from
          congrArg (fun u : V => u.1) (hV_exp ⟨a.1, ha⟩))
      have hker_cent : ∀ (k : E), ρ (QuotientGroup.mk' V k) = 1 →
          ∀ (v : (QuotientGroup.mk' V).ker), k * v.1 * k⁻¹ = v.1 := by
        intro k hk v
        have hvV : v.1 ∈ V := (mk'_eq_one_iff V v.1).mp v.2
        have hvC : v.1 ∈ C := by rw [hC_eq_V]; exact hvV
        exact hvC.2 k hk
      have hfox1 :
          ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (ρ z1 * ρ y1) (1 : ZMod p) +
            (MonoidAlgebra.single (ρ x1) (1 : ZMod p) - MonoidAlgebra.single (ρ z1) (1 : ZMod p)) *
              MonoidAlgebra.single (ρ g1) (1 : ZMod p) -
            MonoidAlgebra.single (ρ h1) (1 : ZMod p)) * rA +
          (MonoidAlgebra.single (ρ x1) (1 : ZMod p) - MonoidAlgebra.single (ρ z1) (1 : ZMod p)) *
            ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (ρ y1) (1 : ZMod p)) * rB +
          (MonoidAlgebra.single (ρ z1) (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1 := by
        rw [hx1, hy1, hz1, hg1, hh1]; exact hfox
      obtain ⟨x', y', z', g', h', hx', hy', hz', hg', hh', hzeq', hyeq', hzceq'⟩ :=
        fox_ideal_lift_elementary_abelian (QuotientGroup.mk' V) (QuotientGroup.mk'_surjective V)
          ρ hρ_surj p hker_comm hker_exp hker_cent x1 y1 z1 g1 h1 hzeq1 hyeq1 hzceq1 rA rB rC hfox1
      refine ⟨x', y', z', g', h', ?_, ?_, ?_, ?_, ?_, hzeq', hyeq', hzceq'⟩
      · change ρ (QuotientGroup.mk' V x') = x; rw [hx', hx1]
      · change ρ (QuotientGroup.mk' V y') = y; rw [hy', hy1]
      · change ρ (QuotientGroup.mk' V z') = z; rw [hz', hz1]
      · change ρ (QuotientGroup.mk' V g') = g; rw [hg', hg1]
      · change ρ (QuotientGroup.mk' V h') = h; rw [hh', hh1]

private lemma fox_ideal_lift_nilpotent
    {M S : Type} [Group M] [Finite M] [Group S] [Finite S]
    (π : M →* S) (hπ_surj : Function.Surjective π)
    (hN_nilp : Group.IsNilpotent π.ker)
    (x y z g h : S)
    (hz : z = x * y * x⁻¹ * y⁻¹) (hy : y = g * x * g⁻¹) (hzc : z = h * x * h⁻¹)
    (hfox : ∀ p : ℕ, p.Prime → p ∣ Nat.card π.ker →
      ∃ rA rB rC : MonoidAlgebra (ZMod p) S,
        ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            MonoidAlgebra.single g (1 : ZMod p) -
          MonoidAlgebra.single h (1 : ZMod p)) * rA +
        (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
          ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
        (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1) :
    ∃ x' y' z' g' h' : M,
      π x' = x ∧ π y' = y ∧ π z' = z ∧ π g' = g ∧ π h' = h ∧
      z' = x' * y' * x'⁻¹ * y'⁻¹ ∧ y' = g' * x' * g'⁻¹ ∧ z' = h' * x' * h'⁻¹ := by
  open scoped Classical in
  suffices hgen : ∀ n : ℕ, ∀ (M : Type) [Group M] [Finite M]
      (π : M →* S), Function.Surjective π → Group.IsNilpotent π.ker → Nat.card π.ker = n →
      (∀ p : ℕ, p.Prime → p ∣ Nat.card π.ker →
        ∃ rA rB rC : MonoidAlgebra (ZMod p) S,
          ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
            (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              MonoidAlgebra.single g (1 : ZMod p) -
            MonoidAlgebra.single h (1 : ZMod p)) * rA +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
          (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1) →
      ∃ x' y' z' g' h' : M,
        π x' = x ∧ π y' = y ∧ π z' = z ∧ π g' = g ∧ π h' = h ∧
        z' = x' * y' * x'⁻¹ * y'⁻¹ ∧ y' = g' * x' * g'⁻¹ ∧ z' = h' * x' * h'⁻¹ by
    exact hgen (Nat.card π.ker) M π hπ_surj hN_nilp rfl hfox
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M _ _ π hπ_surj hN_nilp hcard hfox_n
    by_cases hbot : π.ker = ⊥
    · have hinj : Function.Injective π := (MonoidHom.ker_eq_bot_iff π).mp hbot
      let e : M ≃* S := MulEquiv.ofBijective π ⟨hinj, hπ_surj⟩
      refine ⟨e.symm x, e.symm y, e.symm z, e.symm g, e.symm h,
        e.apply_symm_apply x, e.apply_symm_apply y, e.apply_symm_apply z,
        e.apply_symm_apply g, e.apply_symm_apply h, ?_, ?_, ?_⟩
      · apply e.injective; simp [hz]
      · apply e.injective; simp [hy]
      · apply e.injective; simp [hzc]
    · have hcard_ne1 : Nat.card π.ker ≠ 1 := by
        intro h1
        have _ : Subsingleton π.ker := Finite.card_le_one_iff_subsingleton.mp h1.le
        apply hbot
        rw [eq_bot_iff]
        intro u hu
        exact congrArg Subtype.val (Subsingleton.elim (⟨u, hu⟩ : π.ker) 1)
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hcard_ne1
      have _ : Fact p.Prime := ⟨hp_prime⟩
      obtain ⟨P, K, hP_norm, hK_norm, hP_le, hK_le, hP_pg, _, hP_ne_bot, hinf, hsup⟩ :=
        nilpotent_sylow_hall_split π.ker hN_nilp p hp_dvd
      have _ : P.Normal := hP_norm
      have _ : K.Normal := hK_norm
      let π1 : M ⧸ K →* S := QuotientGroup.lift K π hK_le
      have hπ1_surj : Function.Surjective π1 := fun s =>
        let ⟨m, hm⟩ := hπ_surj s; ⟨QuotientGroup.mk' K m, hm⟩
      have hπ1_ker : π1.ker = Subgroup.map (QuotientGroup.mk' K) P := by
        ext q
        obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective K q
        simp only [π1, MonoidHom.mem_ker, Subgroup.mem_map]
        constructor
        · intro hm
          have hm' : m ∈ ((P ⊔ K : Subgroup M) : Set M) := hsup.symm ▸ hm
          rw [Subgroup.mul_normal P K] at hm'
          rcases hm' with ⟨u, hu, v, hv, rfl⟩
          refine ⟨u, hu, ?_⟩
          rw [map_mul, (mk'_eq_one_iff K v).mpr hv, mul_one]
        · rintro ⟨u, hu, hEq⟩
          have huv : u⁻¹ * m ∈ K := by
            rw [← mk'_eq_one_iff K, map_mul, map_inv, hEq, inv_mul_cancel]
          have hm_eq : m = u * (u⁻¹ * m) := by group
          rw [hm_eq]
          exact π.ker.mul_mem (hP_le hu) (hK_le huv)
      have hπ1_pg : IsPGroup p π1.ker := by rw [hπ1_ker]; exact hP_pg.map (QuotientGroup.mk' K)
      obtain ⟨rA, rB, rC, hfox_p⟩ := hfox_n p hp_prime hp_dvd
      obtain ⟨x1, y1, z1, g1, h1, hx1, hy1, hz1, hg1, hh1, hzeq1, hyeq1, hzceq1⟩ :=
        fox_ideal_lift_pgroup π1 hπ1_surj p hπ1_pg x y z g h hz hy hzc rA rB rC hfox_p
      let π2 : M ⧸ P →* S := QuotientGroup.lift P π hP_le
      have hπ2_surj : Function.Surjective π2 := fun s =>
        let ⟨m, hm⟩ := hπ_surj s; ⟨QuotientGroup.mk' P m, hm⟩
      have hπ2_ker : π2.ker = Subgroup.map (QuotientGroup.mk' P) K := by
        ext q
        obtain ⟨m, rfl⟩ := QuotientGroup.mk'_surjective P q
        simp only [π2, MonoidHom.mem_ker, Subgroup.mem_map]
        constructor
        · intro hm
          have hm' : m ∈ ((K ⊔ P : Subgroup M) : Set M) := (sup_comm P K ▸ hsup).symm ▸ hm
          rw [Subgroup.mul_normal K P] at hm'
          rcases hm' with ⟨u, hu, v, hv, rfl⟩
          refine ⟨u, hu, ?_⟩
          rw [map_mul, (mk'_eq_one_iff P v).mpr hv, mul_one]
        · rintro ⟨u, hu, hEq⟩
          have huv : u⁻¹ * m ∈ P := by
            rw [← mk'_eq_one_iff P, map_mul, map_inv, hEq, inv_mul_cancel]
          have hm_eq : m = u * (u⁻¹ * m) := by group
          rw [hm_eq]
          exact π.ker.mul_mem (hK_le hu) (hP_le huv)
      let ψK : K →* π2.ker :=
        ((QuotientGroup.mk' P).comp K.subtype).codRestrict π2.ker (fun u => by
          rw [hπ2_ker]; exact ⟨u.1, u.2, rfl⟩)
      have hψK_bij : Function.Bijective ψK := by
        refine ⟨?_, ?_⟩
        · intro a b hab
          have hab' : QuotientGroup.mk' P a.1 = QuotientGroup.mk' P b.1 := congrArg Subtype.val hab
          have hdiff : b.1⁻¹ * a.1 ∈ P := by
            rw [← mk'_eq_one_iff P, map_mul, map_inv, hab', inv_mul_cancel]
          have hinf_mem : b.1⁻¹ * a.1 ∈ P ⊓ K := ⟨hdiff, K.mul_mem (K.inv_mem b.2) a.2⟩
          rw [hinf, Subgroup.mem_bot] at hinf_mem
          exact Subtype.ext (inv_mul_eq_one.mp hinf_mem).symm
        · rintro ⟨q, hq⟩
          rw [hπ2_ker] at hq
          rcases hq with ⟨u, hu, rfl⟩
          exact ⟨⟨u, hu⟩, rfl⟩
      let isoK : K ≃* π2.ker := MulEquiv.ofBijective ψK hψK_bij
      let hK_iso : K.subgroupOf π.ker ≃* K :=
        MulEquiv.ofBijective ((π.ker.subtype.comp (K.subgroupOf π.ker).subtype).codRestrict K (fun u => u.2))
          ⟨fun a b hab => Subtype.ext (Subtype.ext (show a.1.1 = b.1.1 from
            congrArg (fun u : K => u.1) hab)),
           fun u => ⟨⟨⟨u.1, hK_le u.2⟩, u.2⟩, rfl⟩⟩
      have hπ2_nilp : Group.IsNilpotent π2.ker := by
        have hK_nilp : Group.IsNilpotent (K.subgroupOf π.ker) := inferInstance
        exact (Group.isNilpotent_congr (hK_iso.trans isoK)).mp hK_nilp
      have hπ2_card_dvd : Nat.card π2.ker ∣ Nat.card π.ker := by
        rw [← Nat.card_congr isoK.toEquiv, ← Nat.card_congr hK_iso.toEquiv]
        exact Subgroup.card_subgroup_dvd_card (K.subgroupOf π.ker)
      have hπ2_card_lt : Nat.card π2.ker < n := by
        rw [← hcard, ← Nat.card_congr isoK.toEquiv]
        have hne : K ≠ π.ker := by
          intro hEq
          apply hP_ne_bot
          have h1 : P ⊓ π.ker = P := inf_eq_left.mpr hP_le
          rw [← h1, ← hEq, hinf]
        exact card_subgroup_lt_of_lt (lt_of_le_of_ne hK_le hne)
      obtain ⟨x2, y2, z2, g2, h2, hx2, hy2, hz2, hg2, hh2, hzeq2, hyeq2, hzceq2⟩ :=
        ih (Nat.card π2.ker) hπ2_card_lt (M ⧸ P) π2 hπ2_surj hπ2_nilp rfl
          (fun q hq hqdvd => hfox_n q hq (hqdvd.trans hπ2_card_dvd))
      let diag : M →* (M ⧸ K) × (M ⧸ P) :=
        MonoidHom.prod (QuotientGroup.mk' K) (QuotientGroup.mk' P)
      have hdiag_inj : Function.Injective diag := by
        rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
        intro m hm
        simp only [diag, MonoidHom.mem_ker, MonoidHom.prod_apply, Prod.ext_iff, Prod.fst_one,
          Prod.snd_one] at hm
        have hmem : m ∈ P ⊓ K := ⟨(mk'_eq_one_iff P m).mp hm.2, (mk'_eq_one_iff K m).mp hm.1⟩
        rwa [hinf] at hmem
      have hglue : ∀ (a1 : M ⧸ K) (a2 : M ⧸ P), π1 a1 = π2 a2 →
          ∃ m : M, QuotientGroup.mk' K m = a1 ∧ QuotientGroup.mk' P m = a2 := by
        intro a1 a2 hEq
        obtain ⟨m1, rfl⟩ := QuotientGroup.mk'_surjective K a1
        obtain ⟨m2, rfl⟩ := QuotientGroup.mk'_surjective P a2
        have hdiff : m1⁻¹ * m2 ∈ π.ker := by
          show π (m1⁻¹ * m2) = 1
          rw [map_mul, map_inv]
          have hEq' : π m1 = π m2 := hEq
          rw [hEq', inv_mul_cancel]
        have hdiff' : m1⁻¹ * m2 ∈ ((K ⊔ P : Subgroup M) : Set M) :=
          (sup_comm P K ▸ hsup).symm ▸ hdiff
        rw [Subgroup.mul_normal K P] at hdiff'
        rcases hdiff' with ⟨k, hk, u, hu, hku⟩
        refine ⟨m1 * k, ?_, ?_⟩
        · rw [map_mul, (mk'_eq_one_iff K k).mpr hk, mul_one]
        · have h1 : m1 * k = m2 * u⁻¹ := by
            calc m1 * k = m1 * (m1⁻¹ * m2 * u⁻¹) := by rw [← hku]; group
              _ = m2 * u⁻¹ := by group
          rw [h1, map_mul, map_inv, (mk'_eq_one_iff P u).mpr hu, inv_one, mul_one]
      obtain ⟨x', hx'1, hx'2⟩ := hglue x1 x2 (hx1.trans hx2.symm)
      obtain ⟨y', hy'1, hy'2⟩ := hglue y1 y2 (hy1.trans hy2.symm)
      obtain ⟨z', hz'1, hz'2⟩ := hglue z1 z2 (hz1.trans hz2.symm)
      obtain ⟨g', hg'1, hg'2⟩ := hglue g1 g2 (hg1.trans hg2.symm)
      obtain ⟨h', hh'1, hh'2⟩ := hglue h1 h2 (hh1.trans hh2.symm)
      refine ⟨x', y', z', g', h', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change π1 (QuotientGroup.mk' K x') = x; rw [hx'1, hx1]
      · change π1 (QuotientGroup.mk' K y') = y; rw [hy'1, hy1]
      · change π1 (QuotientGroup.mk' K z') = z; rw [hz'1, hz1]
      · change π1 (QuotientGroup.mk' K g') = g; rw [hg'1, hg1]
      · change π1 (QuotientGroup.mk' K h') = h; rw [hh'1, hh1]
      · apply hdiag_inj
        ext
        · change QuotientGroup.mk' K z' = QuotientGroup.mk' K (x' * y' * x'⁻¹ * y'⁻¹)
          simp only [map_mul, map_inv, hz'1, hx'1, hy'1, hzeq1]
        · change QuotientGroup.mk' P z' = QuotientGroup.mk' P (x' * y' * x'⁻¹ * y'⁻¹)
          simp only [map_mul, map_inv, hz'2, hx'2, hy'2, hzeq2]
      · apply hdiag_inj
        ext
        · change QuotientGroup.mk' K y' = QuotientGroup.mk' K (g' * x' * g'⁻¹)
          simp only [map_mul, map_inv, hy'1, hg'1, hx'1, hyeq1]
        · change QuotientGroup.mk' P y' = QuotientGroup.mk' P (g' * x' * g'⁻¹)
          simp only [map_mul, map_inv, hy'2, hg'2, hx'2, hyeq2]
      · apply hdiag_inj
        ext
        · change QuotientGroup.mk' K z' = QuotientGroup.mk' K (h' * x' * h'⁻¹)
          simp only [map_mul, map_inv, hz'1, hh'1, hx'1, hzceq1]
        · change QuotientGroup.mk' P z' = QuotientGroup.mk' P (h' * x' * h'⁻¹)
          simp only [map_mul, map_inv, hz'2, hh'2, hx'2, hzceq2]

private lemma fox_ideal_transport {S S' : Type} [Group S] [Group S'] (e : S ≃* S')
    (hS' : ∃ x y z g h : S',
      x ≠ 1 ∧ z = x * y * x⁻¹ * y⁻¹ ∧ y = g * x * g⁻¹ ∧ z = h * x * h⁻¹ ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card S' →
        ∃ rA rB rC : MonoidAlgebra (ZMod p) S',
          ((1 : MonoidAlgebra (ZMod p) S') - MonoidAlgebra.single (z * y) (1 : ZMod p) +
            (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              MonoidAlgebra.single g (1 : ZMod p) -
            MonoidAlgebra.single h (1 : ZMod p)) * rA +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            ((1 : MonoidAlgebra (ZMod p) S') - MonoidAlgebra.single y (1 : ZMod p)) * rB +
          (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S')) * rC = 1) :
    ∃ x y z g h : S,
      x ≠ 1 ∧ z = x * y * x⁻¹ * y⁻¹ ∧ y = g * x * g⁻¹ ∧ z = h * x * h⁻¹ ∧
      ∀ p : ℕ, p.Prime → p ∣ Nat.card S →
        ∃ rA rB rC : MonoidAlgebra (ZMod p) S,
          ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
            (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              MonoidAlgebra.single g (1 : ZMod p) -
            MonoidAlgebra.single h (1 : ZMod p)) * rA +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            ((1 : MonoidAlgebra (ZMod p) S) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
          (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) S)) * rC = 1 := by
  rcases hS' with ⟨x', y', z', g', h', hx'1, hz', hy', hzc', hfox'⟩
  refine ⟨e.symm x', e.symm y', e.symm z', e.symm g', e.symm h', ?_, ?_, ?_, ?_, ?_⟩
  · intro h1; exact hx'1 (e.symm.injective (h1.trans (map_one e.symm).symm))
  · simp [hz']
  · simp [hy']
  · simp [hzc']
  · intro p hp hdvd
    have hdvd' : p ∣ Nat.card S' := by rwa [← Nat.card_congr e.toEquiv]
    obtain ⟨rA, rB, rC, hEq⟩ := hfox' p hp hdvd'
    let mapE : MonoidAlgebra (ZMod p) S' →+* MonoidAlgebra (ZMod p) S :=
      MonoidAlgebra.mapDomainRingHom (ZMod p) e.symm.toMonoidHom
    have hms : ∀ a : S', mapE (MonoidAlgebra.single a (1 : ZMod p)) =
        MonoidAlgebra.single (e.symm a) (1 : ZMod p) := fun a => by
      change MonoidAlgebra.mapDomain e.symm (MonoidAlgebra.single a (1 : ZMod p)) = _
      exact MonoidAlgebra.mapDomain_single
    refine ⟨mapE rA, mapE rB, mapE rC, ?_⟩
    have hmapped := congrArg mapE hEq
    simp only [map_add, map_sub, map_mul, map_one, hms] at hmapped
    simpa [map_mul] using hmapped

private lemma minimal_simple_transport {S S' : Type} [Group S] [Group S'] (e : S ≃* S')
    (hsimp : IsSimpleGroup S) (hns : ¬ Group.IsSolvable S)
    (hmin : ∀ K : Subgroup S, K ≠ ⊤ → Group.IsSolvable K) :
    IsSimpleGroup S' ∧ ¬ Group.IsSolvable S' ∧ (∀ K : Subgroup S', K ≠ ⊤ → Group.IsSolvable K) := by
  have _ : Nontrivial S := hsimp.toNontrivial
  refine ⟨?_, ?_, ?_⟩
  · refine @IsSimpleGroup.mk S' _ (e.injective.nontrivial) (fun H hH_norm => ?_)
    let H0 : Subgroup S := H.comap e.toMonoidHom
    have hH0_norm : H0.Normal := Subgroup.Normal.comap hH_norm e.toMonoidHom
    rcases hsimp.eq_bot_or_eq_top_of_normal H0 hH0_norm with hbot | htop
    · left
      ext s'
      have hmem : e.symm s' ∈ H0 ↔ s' ∈ H := by simp [H0]
      rw [← hmem, hbot, Subgroup.mem_bot, Subgroup.mem_bot]
      exact ⟨fun h => by rw [← e.apply_symm_apply s', h, map_one], fun h => by rw [h, map_one]⟩
    · right
      ext s'
      have hmem : e.symm s' ∈ H0 ↔ s' ∈ H := by simp [H0]
      rw [← hmem, htop]
      exact iff_of_true trivial trivial
  · intro hsol
    exact hns (@Group.isSolvable_of_surjective _ _ _ _ e.symm.toMonoidHom e.symm.surjective hsol)
  · intro K hK_ne
    let K0 : Subgroup S := K.comap e.toMonoidHom
    have hK0_ne : K0 ≠ ⊤ := by
      intro htop
      apply hK_ne
      ext s'
      have hmem : e.symm s' ∈ K0 := htop ▸ Subgroup.mem_top (e.symm s')
      exact iff_of_true (by simpa [K0] using hmem) trivial
    have hK0_sol : Group.IsSolvable K0 := hmin K0 hK0_ne
    let φ : K0 →* K := (e.toMonoidHom.comp K0.subtype).codRestrict K (fun u => u.2)
    have hsurj : Function.Surjective φ := by
      intro ⟨s', hs'⟩
      refine ⟨⟨e.symm s', by simpa [K0] using hs'⟩, ?_⟩
      apply Subtype.ext
      exact e.apply_symm_apply s'
    exact @Group.isSolvable_of_surjective _ _ _ _ φ hsurj hK0_sol

end Helpers

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_514726.main := by
  intro h1 h2 h3 h4 G _ _ hG_ns
  obtain ⟨M, hM_ns, hM_min⟩ := exists_minimal_nonsolvable hG_ns
  apply hasWitness_of_subgroup M
  obtain ⟨N, hN_norm, _, hS_simp, hS_ns, hS_min⟩ :=
    exists_maximal_normal_minimal_simple hM_ns hM_min
  have _ : N.Normal := hN_norm
  have hN_nilp : Group.IsNilpotent N := isNilpotent_of_sylow_map_normal hM_min N hS_ns
  have hS_witness :
      ∃ x y z g h : M ⧸ N,
        x ≠ 1 ∧ z = x * y * x⁻¹ * y⁻¹ ∧ y = g * x * g⁻¹ ∧ z = h * x * h⁻¹ ∧
        ∀ p : ℕ, p.Prime → p ∣ Nat.card (M ⧸ N) →
          ∃ rA rB rC : MonoidAlgebra (ZMod p) (M ⧸ N),
            ((1 : MonoidAlgebra (ZMod p) (M ⧸ N)) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
              (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
                MonoidAlgebra.single g (1 : ZMod p) -
              MonoidAlgebra.single h (1 : ZMod p)) * rA +
            (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
              ((1 : MonoidAlgebra (ZMod p) (M ⧸ N)) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
            (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) (M ⧸ N))) * rC = 1 := by
    by_cases h3dvd : 3 ∣ Nat.card (M ⧸ N)
    · rcases h1 (M ⧸ N) hS_simp hS_ns hS_min h3dvd with ⟨q, n, hq, hn, ⟨e⟩⟩ | hSL3
      · have _ : Fact q.Prime := hq
        obtain ⟨hS'_simp, hS'_ns, hS'_min⟩ := minimal_simple_transport e hS_simp hS_ns hS_min
        exact fox_ideal_transport e (h2 q n hn hS'_simp hS'_ns hS'_min)
      · rcases hSL3 with ⟨e⟩
        exact fox_ideal_transport e h3
    · exact h4 (M ⧸ N) hS_simp hS_ns hS_min h3dvd
  rcases hS_witness with ⟨x, y, z, g, h, hx1, hz, hy, hzc, hfoxS⟩
  have hfoxN : ∀ p : ℕ, p.Prime → p ∣ Nat.card (QuotientGroup.mk' N).ker →
      ∃ rA rB rC : MonoidAlgebra (ZMod p) (M ⧸ N),
        ((1 : MonoidAlgebra (ZMod p) (M ⧸ N)) - MonoidAlgebra.single (z * y) (1 : ZMod p) +
          (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
            MonoidAlgebra.single g (1 : ZMod p) -
          MonoidAlgebra.single h (1 : ZMod p)) * rA +
        (MonoidAlgebra.single x (1 : ZMod p) - MonoidAlgebra.single z (1 : ZMod p)) *
          ((1 : MonoidAlgebra (ZMod p) (M ⧸ N)) - MonoidAlgebra.single y (1 : ZMod p)) * rB +
        (MonoidAlgebra.single z (1 : ZMod p) - (1 : MonoidAlgebra (ZMod p) (M ⧸ N))) * rC = 1 := by
    intro p hp hdvd
    have _ : Fact p.Prime := ⟨hp⟩
    rw [QuotientGroup.ker_mk'] at hdvd
    exact hfoxS p hp (prime_dvd_card_quotient_of_minimal_nonsolvable hM_min N hN_nilp hS_ns p hdvd)
  have hker_nilp : Group.IsNilpotent (QuotientGroup.mk' N).ker := by
    rw [QuotientGroup.ker_mk']; exact hN_nilp
  obtain ⟨x', y', z', g', h', hx', hy', _, _, _, hzeq', hyeq', hzceq'⟩ :=
    fox_ideal_lift_nilpotent (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N)
      hker_nilp x y z g h hz hy hzc hfoxN
  refine ⟨x', y', ?_, ?_, ⟨Units.mkOfMulEqOne g' g'⁻¹ (mul_inv_cancel g'), ?_⟩,
    ⟨Units.mkOfMulEqOne h' h'⁻¹ (mul_inv_cancel h'), ?_⟩⟩
  · intro h1; apply hx1; rw [← hx', h1, map_one]
  · intro h1
    apply hx1
    have hy1 : y = 1 := by rw [← hy', h1, map_one]
    have hx_eq : x = g⁻¹ * y * g := by rw [hy]; group
    rw [hx_eq, hy1]; group
  · show g' * x' = y' * g'
    rw [hyeq']; group
  · show h' * x' = (x' * y' * x'⁻¹ * y'⁻¹) * h'
    rw [← hzeq', hzceq']; group

end OMA.R_mo_514726_R1
