import OMAStatements.S_mo_334735

namespace MO334735

open OMA.S_mo_334735 AlgebraicGeometry CategoryTheory PowerSeries

noncomputable section

abbrev S := PowerSeries ℚ
abbrev L := Localization.Away (X : S)

def shift (k : ℕ) (f : S) : S := PowerSeries.mk fun n => coeff (n + k) f

def A : Subalgebra ℚ S where
  carrier := {f | coeff 1 f = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp [ha, hb]
  one_mem' := by change coeff 1 (1 : S) = 0; simp
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
  zero_mem' := by change coeff 1 (0 : S) = 0; simp
  algebraMap_mem' c := by change coeff 1 (PowerSeries.C c) = 0; simp

def t2 : A := ⟨X ^ 2, by change coeff 1 (X ^ 2 : S) = 0; rw [coeff_X_pow]; decide⟩
def t3 : A := ⟨X ^ 3, by change coeff 1 (X ^ 3 : S) = 0; rw [coeff_X_pow]; decide⟩

def I : Ideal A := RingHom.ker (PowerSeries.constantCoeff.comp A.val.toRingHom)
abbrev J : Ideal A := Ideal.span {t2}

def mkPiece {K : Ideal A} (n : ℕ) (a : A) (ha : a ∈ K ^ n) : reesPiece K n :=
  ⟨⟨Polynomial.monomial n a, reesAlgebra.monomial_mem.mpr ha⟩, by
    intro i hi
    change (Polynomial.monomial n a).coeff i = 0
    rw [Polynomial.coeff_monomial, if_neg hi.symm]⟩

def fIP : reesPiece I 1 :=
  mkPiece 1 t2 (by rw [pow_one]; change constantCoeff (X ^ 2 : S) = 0; simp)

def fJP : reesPiece J 1 :=
  mkPiece 1 t2 (by rw [pow_one]; exact Ideal.subset_span rfl)

abbrev fI : reesAlgebra I := fIP.1
abbrev fJ : reesAlgebra J := fJP.1

def evL {K : Ideal A} : reesAlgebra K →+* L :=
  (Polynomial.eval₂RingHom ((algebraMap S L).comp A.val.toRingHom)
    (IsLocalization.Away.invSelf (X : S) ^ 2)).comp (reesAlgebra K).subtype

def awayToL {K : Ideal A} (f : reesAlgebra K) (hf : evL f = 1) :
    HomogeneousLocalization.Away (reesPiece K) f →+* L where
  toFun z := IsLocalization.Away.lift f (hf ▸ isUnit_one : IsUnit (evL f)) z.val
  map_one' := by rw [HomogeneousLocalization.val_one, map_one]
  map_mul' x y := by rw [HomogeneousLocalization.val_mul, map_mul]
  map_zero' := by rw [HomogeneousLocalization.val_zero, map_zero]
  map_add' x y := by rw [HomogeneousLocalization.val_add, map_add]

def liftIFun (g : S) : HomogeneousLocalization.Away (reesPiece I) fI :=
  HomogeneousLocalization.mk ⟨1,
    mkPiece 1 ⟨X ^ 2 * g, by change coeff 1 (X ^ 2 * g) = 0; rw [coeff_X_pow_mul', if_neg (by decide)]⟩
      (by rw [pow_one]; change constantCoeff (X ^ 2 * g) = 0; simp),
    fIP, Submonoid.mem_powers fI⟩

def liftJFun (c : A) : HomogeneousLocalization.Away (reesPiece J) fJ :=
  HomogeneousLocalization.mk ⟨0, mkPiece 0 c (by simp), ⟨1, SetLike.GradedOne.one_mem⟩,
    (Submonoid.powers fJ).one_mem⟩

def HasPrincipalNonunits (R : Type*) [CommRing R] : Prop :=
  ∃ π : R, ¬ IsUnit π ∧ ∀ x : R, ¬ IsUnit x → π ∣ x

lemma coeff_shift (k n : ℕ) (f : S) : coeff n (shift k f) = coeff (n + k) f :=
  coeff_mk n _

lemma X_pow_mul_shift {k : ℕ} {f : S} (hf : ∀ i < k, coeff i f = 0) :
    X ^ k * shift k f = f := by
  ext n
  rw [coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_shift, Nat.sub_add_cancel h]
  · exact (hf n (Nat.lt_of_not_ge h)).symm

lemma X_pow_mul_mem_A {k : ℕ} (hk : 2 ≤ k) (f : S) : X ^ k * f ∈ A := by
  change coeff 1 (X ^ k * f) = 0
  rw [coeff_X_pow_mul', if_neg (by omega)]

lemma isUnit_A_iff (a : A) : IsUnit a ↔ constantCoeff a.1 ≠ 0 := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩ h0
    have := congrArg (fun x : A => constantCoeff x.1) huv
    simp [h0] at this
  · intro h0
    obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
    have hmul : a.1 * (u⁻¹ : Sˣ).1 = 1 := by rw [← hu]; exact u.mul_inv
    have h1 : coeff 1 (u⁻¹ : Sˣ).1 = 0 := by
      have hc := congrArg (coeff 1) hmul
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ] at hc
      have ha1 : coeff 1 a.1 = 0 := a.2
      simp [coeff_zero_eq_constantCoeff, ha1] at hc
      exact hc.resolve_left h0
    exact isUnit_iff_exists_inv.mpr ⟨⟨(u⁻¹ : Sˣ).1, h1⟩, Subtype.ext hmul⟩

lemma isLocalRing_A : IsLocalRing A :=
  IsLocalRing.of_nonunits_add fun {a b} ha hb hab => by
    rw [mem_nonunits_iff, isUnit_A_iff, not_not] at ha hb
    rw [isUnit_A_iff] at hab
    exact hab (by simp [ha, hb])

lemma dvd_of_vanish_add_two {m : ℕ} {g f : A} (hg0 : ∀ i < m, coeff i g.1 = 0)
    (hgm : coeff m g.1 ≠ 0) (hf : ∀ i < m + 2, coeff i f.1 = 0) :
    ∃ q : A, f = q * g := by
  obtain ⟨u, hu⟩ := (PowerSeries.isUnit_iff_constantCoeff (φ := shift m g.1)).mpr (by
    rw [← coeff_zero_eq_constantCoeff, coeff_shift, zero_add]
    exact isUnit_iff_ne_zero.mpr hgm)
  refine ⟨⟨X ^ 2 * (shift (m + 2) f.1 * (u⁻¹ : Sˣ).1), X_pow_mul_mem_A le_rfl _⟩, Subtype.ext ?_⟩
  calc f.1 = X ^ (m + 2) * shift (m + 2) f.1 := (X_pow_mul_shift hf).symm
    _ = X ^ 2 * (shift (m + 2) f.1 * (u⁻¹ : Sˣ).1) * (X ^ m * shift m g.1) := by
      rw [← hu, pow_add]
      have hinv : (u⁻¹ : Sˣ).1 * (u : S) = 1 := u.inv_mul
      calc X ^ m * X ^ 2 * shift (m + 2) f.1
          = X ^ m * X ^ 2 * shift (m + 2) f.1 * ((u⁻¹ : Sˣ).1 * (u : S)) := by rw [hinv, mul_one]
        _ = X ^ 2 * (shift (m + 2) f.1 * (u⁻¹ : Sˣ).1) * (X ^ m * (u : S)) := by ring
    _ = X ^ 2 * (shift (m + 2) f.1 * (u⁻¹ : Sˣ).1) * g.1 := by rw [X_pow_mul_shift hg0]

lemma isNoetherianRing_A : IsNoetherianRing A := by
  rw [isNoetherianRing_iff_ideal_fg]
  intro K
  by_cases hK : K = ⊥
  · rw [hK]; exact Submodule.fg_bot
  classical
  have hex : ∃ n : ℕ, ∃ g ∈ K, coeff n g.1 ≠ 0 := by
    obtain ⟨g, hg, hg0⟩ : ∃ g ∈ K, g ≠ 0 := by
      by_contra! h; exact hK (le_antisymm (fun x hx => h x hx) bot_le)
    have : ∃ n, coeff n g.1 ≠ 0 := by
      by_contra! h; exact hg0 (Subtype.ext (PowerSeries.ext fun n => by simpa using h n))
    obtain ⟨n, hn⟩ := this
    exact ⟨n, g, hg, hn⟩
  let m := Nat.find hex
  have hmin : ∀ i < m, ∀ f ∈ K, coeff i f.1 = 0 := fun i hi f hf => by
    by_contra h; exact Nat.find_min hex hi ⟨f, hf, h⟩
  obtain ⟨g0, hg0K, hg0m⟩ := Nat.find_spec hex
  have reduce1 (f : A) (hfK : f ∈ K) :
      ∃ c : ℚ, coeff m (f - algebraMap ℚ A c * g0).1 = 0 ∧
        ∀ i < m, coeff i (f - algebraMap ℚ A c * g0).1 = 0 := by
    refine ⟨coeff m f.1 / coeff m g0.1, ?_, ?_⟩
    · change coeff m (f.1 - PowerSeries.C (coeff m f.1 / coeff m g0.1) * g0.1) = 0
      rw [map_sub, coeff_C_mul, div_mul_cancel₀ _ hg0m, sub_self]
    · intro i hi
      change coeff i (f.1 - PowerSeries.C (coeff m f.1 / coeff m g0.1) * g0.1) = 0
      rw [map_sub, coeff_C_mul, hmin i hi f hfK, hmin i hi g0 hg0K, mul_zero, sub_zero]
  by_cases hex1 : ∃ g1 ∈ K, coeff m g1.1 = 0 ∧ coeff (m + 1) g1.1 ≠ 0
  · obtain ⟨g1, hg1K, hg1m, hg1m1⟩ := hex1
    refine ⟨{g0, g1}, le_antisymm (Ideal.span_le.mpr (by
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> assumption)) ?_⟩
    intro f hfK
    obtain ⟨c, hc0, hclt⟩ := reduce1 f hfK
    let f1 := f - algebraMap ℚ A c * g0
    let d := coeff (m + 1) f1.1 / coeff (m + 1) g1.1
    let f2 := f1 - algebraMap ℚ A d * g1
    have hf2lt : ∀ i < m + 2, coeff i f2.1 = 0 := by
      intro i hi
      change coeff i (f1.1 - PowerSeries.C d * g1.1) = 0
      rw [map_sub, coeff_C_mul]
      by_cases h1 : i < m
      · rw [hclt i h1, hmin i h1 g1 hg1K, mul_zero, sub_zero]
      · by_cases h2 : i = m
        · subst h2; rw [hc0, hg1m, mul_zero, sub_zero]
        · have h3 : i = m + 1 := by omega
          subst h3; rw [div_mul_cancel₀ _ hg1m1, sub_self]
    obtain ⟨q, hq⟩ := dvd_of_vanish_add_two (fun i hi => hmin i hi g0 hg0K) hg0m hf2lt
    have hf_eq : f = (algebraMap ℚ A c + q) * g0 + algebraMap ℚ A d * g1 := by
      dsimp only [f2, f1] at hq; linear_combination hq
    rw [hf_eq]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · push Not at hex1
    refine ⟨{g0}, le_antisymm (Ideal.span_le.mpr (by
      intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      exact hx ▸ hg0K)) ?_⟩
    intro f hfK
    obtain ⟨c, hc0, hclt⟩ := reduce1 f hfK
    let f1 := f - algebraMap ℚ A c * g0
    have hf1lt : ∀ i < m + 2, coeff i f1.1 = 0 := by
      intro i hi
      by_cases h1 : i < m
      · exact hclt i h1
      · by_cases h2 : i = m
        · exact h2 ▸ hc0
        · have h3 : i = m + 1 := by omega
          exact h3 ▸ hex1 f1 (K.sub_mem hfK (K.mul_mem_left _ hg0K)) hc0
    obtain ⟨q, hq⟩ := dvd_of_vanish_add_two (fun i hi => hmin i hi g0 hg0K) hg0m hf1lt
    have hf_eq : f = (algebraMap ℚ A c + q) * g0 := by
      dsimp only [f1] at hq; linear_combination hq
    rw [hf_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

lemma mem_I_pow_vanish {n : ℕ} {a : A} (ha : a ∈ I ^ n) : ∀ i < 2 * n, coeff i a.1 = 0 := by
  induction n generalizing a with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy i hi
      have hy0 : coeff 0 y.1 = 0 := by simpa [I] using hy
      have hy1 : coeff 1 y.1 = 0 := y.2
      change coeff i (x.1 * y.1) = 0
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = i := by simpa using hp
      by_cases h1 : p.1 < 2 * n
      · rw [ih hx p.1 h1, zero_mul]
      · have h2 : p.2 = 0 ∨ p.2 = 1 := by omega
        rcases h2 with h2 | h2 <;> simp [h2, hy0, hy1]
    · intro x y hx hy i hi
      change coeff i (x.1 + y.1) = 0
      rw [map_add, hx i hi, hy i hi, add_zero]

lemma I_sq_lt_J : I ^ 2 < J := by
  refine lt_of_le_of_ne ?_ fun heq => ?_
  · intro a ha
    have hv := mem_I_pow_vanish ha
    have he : a = ⟨X ^ 2 * shift 4 a.1, X_pow_mul_mem_A le_rfl _⟩ * t2 := Subtype.ext <| by
      change a.1 = X ^ 2 * shift 4 a.1 * X ^ 2
      conv_lhs => rw [← X_pow_mul_shift hv]
      ring
    rw [he]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  · have h0 := mem_I_pow_vanish (heq ▸ Ideal.subset_span rfl : t2 ∈ I ^ 2) 2 (by decide)
    change coeff 2 (X ^ 2 : S) = 0 at h0
    rw [coeff_X_pow_self] at h0
    exact one_ne_zero h0

lemma J_lt_I : J < I := by
  refine lt_of_le_of_ne (Ideal.span_le.mpr ?_) fun heq => ?_
  · rintro x rfl; change constantCoeff (X ^ 2 : S) = 0; simp
  · have ht3 : t3 ∈ J := heq.symm ▸ (by change constantCoeff (X ^ 3 : S) = 0; simp)
    rw [Ideal.mem_span_singleton] at ht3
    obtain ⟨q, hq⟩ := ht3
    have hc := congrArg (fun x : A => coeff 3 x.1) hq
    change coeff 3 (X ^ 3 : S) = coeff 3 (X ^ 2 * q.1) at hc
    rw [coeff_X_pow_self, coeff_X_pow_mul', if_pos (by decide : 2 ≤ 3),
      show 3 - 2 = 1 by decide, q.2] at hc
    exact one_ne_zero hc

lemma reesPiece_eq_monomial {K : Ideal A} {n : ℕ} {g : reesAlgebra K} (hg : g ∈ reesPiece K n) :
    g.1 = Polynomial.monomial n (g.1.coeff n) :=
  Polynomial.ext fun i => by
    rw [Polynomial.coeff_monomial]
    split_ifs with h
    · exact h ▸ rfl
    · exact hg i (Ne.symm h)

lemma basicOpen_fI_eq_top : ProjectiveSpectrum.basicOpen (reesPiece I) fI = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _ hfI
  refine x.not_irrelevant_le fun z hz => ?_
  rw [← DirectSum.sum_support_decompose (reesPiece I) z]
  refine x.asHomogeneousIdeal.toIdeal.sum_mem fun n _ => ?_
  by_cases hn : n = 0
  · subst hn
    have h0 : (DirectSum.decompose (reesPiece I) z 0 : reesAlgebra I) = 0 := by
      have := hz; rw [HomogeneousIdeal.mem_irrelevant_iff] at this; exact this
    simp [h0]
  · let g : reesAlgebra I := DirectSum.decompose (reesPiece I) z n
    have hgn : g.1 = Polynomial.monomial n (g.1.coeff n) :=
      reesPiece_eq_monomial (DirectSum.decompose (reesPiece I) z n).2
    let a : A := g.1.coeff n
    have hv := mem_I_pow_vanish (g.2 n)
    let q0 : ℚ := coeff (2 * n) a.1
    let c0 : A := algebraMap ℚ A q0
    let b : A := a - c0 * t2 ^ n
    have hvb : ∀ i < 2 * n + 1, coeff i b.1 = 0 := by
      intro i hi
      change coeff i (a.1 - PowerSeries.C q0 * (X ^ 2) ^ n) = 0
      rw [map_sub, coeff_C_mul, ← pow_mul, coeff_X_pow]
      by_cases h1 : i < 2 * n
      · rw [hv i h1, if_neg (by omega), mul_zero, sub_zero]
      · have h2 : i = 2 * n := by omega
        subst h2; simp [q0]
    have hvb2 : ∀ i < 4 * n + 2, coeff i (b.1 ^ 2) = 0 := by
      intro i hi
      rw [sq, coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hs : p.1 + p.2 = i := by simpa using hp
      by_cases h1 : p.1 < 2 * n + 1
      · rw [hvb p.1 h1, zero_mul]
      · rw [hvb p.2 (by omega), mul_zero]
    let c : A := ⟨X ^ 2 * shift (4 * n + 2) (b.1 ^ 2), X_pow_mul_mem_A le_rfl _⟩
    have hbc : b ^ 2 = c * t2 ^ (2 * n) := Subtype.ext <| by
      change b.1 ^ 2 = X ^ 2 * shift (4 * n + 2) (b.1 ^ 2) * (X ^ 2) ^ (2 * n)
      conv_lhs => rw [← X_pow_mul_shift hvb2]
      rw [← pow_mul, show 2 * (2 * n) = 4 * n by ring,
        show 4 * n + 2 = 2 + 4 * n by ring, pow_add]
      ring
    let h : reesAlgebra I := g - ⟨Polynomial.C c0, (reesAlgebra I).algebraMap_mem c0⟩ * fI ^ n
    have hh1 : h.1 = Polynomial.monomial n b := by
      change g.1 - Polynomial.C c0 * (Polynomial.monomial 1 t2) ^ n = Polynomial.monomial n (a - c0 * t2 ^ n)
      rw [hgn, Polynomial.monomial_pow, Polynomial.C_mul_monomial, one_mul, map_sub]
    have hh_sq : h ^ 2 = ⟨Polynomial.C c, (reesAlgebra I).algebraMap_mem c⟩ * fI ^ (2 * n) := by
      apply Subtype.ext
      change h.1 ^ 2 = Polynomial.C c * (Polynomial.monomial 1 t2) ^ (2 * n)
      rw [hh1, Polynomial.monomial_pow, Polynomial.monomial_pow, Polynomial.C_mul_monomial,
        one_mul, hbc, show n * 2 = 2 * n by ring]
    have hh_mem : h ∈ x.asHomogeneousIdeal.toIdeal :=
      x.isPrime.mem_of_pow_mem 2 (hh_sq ▸ Ideal.mul_mem_left _ _
        (x.asHomogeneousIdeal.toIdeal.pow_mem_of_mem hfI (2 * n) (by omega)))
    have hterm : ⟨Polynomial.C c0, (reesAlgebra I).algebraMap_mem c0⟩ * fI ^ n ∈ x.asHomogeneousIdeal.toIdeal :=
      Ideal.mul_mem_left _ _ (x.asHomogeneousIdeal.toIdeal.pow_mem_of_mem hfI n (Nat.pos_of_ne_zero hn))
    change g ∈ x.asHomogeneousIdeal.toIdeal
    rw [show g = h + ⟨Polynomial.C c0, (reesAlgebra I).algebraMap_mem c0⟩ * fI ^ n from
      (sub_add_cancel _ _).symm]
    exact x.asHomogeneousIdeal.toIdeal.add_mem hh_mem hterm

lemma basicOpen_fJ_eq_top : ProjectiveSpectrum.basicOpen (reesPiece J) fJ = ⊤ := by
  classical
  rw [eq_top_iff]
  intro x _ hfJ
  refine x.not_irrelevant_le fun z hz => ?_
  rw [← DirectSum.sum_support_decompose (reesPiece J) z]
  refine x.asHomogeneousIdeal.toIdeal.sum_mem fun n _ => ?_
  by_cases hn : n = 0
  · subst hn
    have h0 : (DirectSum.decompose (reesPiece J) z 0 : reesAlgebra J) = 0 := by
      have := hz; rw [HomogeneousIdeal.mem_irrelevant_iff] at this; exact this
    simp [h0]
  · let g : reesAlgebra J := DirectSum.decompose (reesPiece J) z n
    have hgn : g.1 = Polynomial.monomial n (g.1.coeff n) :=
      reesPiece_eq_monomial (DirectSum.decompose (reesPiece J) z n).2
    have ha : g.1.coeff n ∈ J ^ n := g.2 n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨c, hc⟩ := ha
    have hg_eq : g = ⟨Polynomial.C c, (reesAlgebra J).algebraMap_mem c⟩ * fJ ^ n := by
      apply Subtype.ext
      change g.1 = Polynomial.C c * (Polynomial.monomial 1 t2) ^ n
      rw [hgn, Polynomial.monomial_pow, Polynomial.C_mul_monomial, one_mul, mul_comm, hc]
    change g ∈ x.asHomogeneousIdeal.toIdeal
    rw [hg_eq]
    exact Ideal.mul_mem_left _ _
      (x.asHomogeneousIdeal.toIdeal.pow_mem_of_mem hfJ n (Nat.pos_of_ne_zero hn))

lemma evL_monomial {K : Ideal A} (n : ℕ) (a : A) (h : Polynomial.monomial n a ∈ reesAlgebra K) :
    evL (⟨Polynomial.monomial n a, h⟩ : reesAlgebra K) =
      algebraMap S L a.1 * (IsLocalization.Away.invSelf (X : S)) ^ (2 * n) := by
  change Polynomial.eval₂ _ _ (Polynomial.monomial n a) = _
  rw [Polynomial.eval₂_monomial, ← pow_mul]
  rfl

lemma algebraMap_X_mul_invSelf : algebraMap S L X * IsLocalization.Away.invSelf (X : S) = 1 :=
  IsLocalization.Away.mul_invSelf (X : S)

lemma evL_fI : evL fI = 1 := by
  change evL (⟨Polynomial.monomial 1 t2, _⟩ : reesAlgebra I) = 1
  rw [evL_monomial]
  change algebraMap S L (X ^ 2) * (IsLocalization.Away.invSelf (X : S)) ^ 2 = 1
  rw [map_pow, ← mul_pow, algebraMap_X_mul_invSelf, one_pow]

lemma evL_fJ : evL fJ = 1 := by
  change evL (⟨Polynomial.monomial 1 t2, _⟩ : reesAlgebra J) = 1
  rw [evL_monomial]
  change algebraMap S L (X ^ 2) * (IsLocalization.Away.invSelf (X : S)) ^ 2 = 1
  rw [map_pow, ← mul_pow, algebraMap_X_mul_invSelf, one_pow]

lemma algebraMap_S_L_inj : Function.Injective (algebraMap S L) :=
  IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (X_ne_zero (R := ℚ))))

lemma evL_piece_eq_zero {K : Ideal A} {n : ℕ} {a : reesAlgebra K} (ha : a ∈ reesPiece K n)
    (h0 : evL a = 0) : a = 0 := by
  have han : a.1 = Polynomial.monomial n (a.1.coeff n) := reesPiece_eq_monomial ha
  have h1 : algebraMap S L (a.1.coeff n).1 * (IsLocalization.Away.invSelf (X : S)) ^ (2 * n) = 0 := by
    have : a = ⟨Polynomial.monomial n (a.1.coeff n), reesAlgebra.monomial_mem.mpr (a.2 n)⟩ :=
      Subtype.ext han
    rw [this, evL_monomial] at h0
    exact h0
  have h2 : algebraMap S L (a.1.coeff n).1 = 0 := by
    have := congrArg (· * (algebraMap S L X) ^ (2 * n)) h1
    rw [zero_mul, mul_assoc, ← mul_pow, mul_comm (IsLocalization.Away.invSelf (X : S)),
      algebraMap_X_mul_invSelf, one_pow, mul_one] at this
    exact this
  have h3 : a.1.coeff n = 0 := Subtype.ext (algebraMap_S_L_inj (h2.trans (map_zero _).symm))
  exact Subtype.ext (by rw [han, h3, Polynomial.monomial_zero_right]; rfl)

lemma awayToL_mk {K : Ideal A} {f : reesAlgebra K} (hf : evL f = 1)
    (n : ℕ) (a d : reesPiece K n) (hd : (d : reesAlgebra K) ∈ Submonoid.powers f) :
    awayToL f hf (HomogeneousLocalization.mk ⟨n, a, d, hd⟩) = evL a.1 := by
  change IsLocalization.Away.lift f (hf ▸ isUnit_one : IsUnit (evL f))
    (Localization.mk a.1 ⟨d.1, hd⟩) = evL a.1
  obtain ⟨k, hk⟩ := hd
  rw [Localization.mk_eq_mk']
  refine (IsLocalization.lift_mk'_spec (M := Submonoid.powers f) _ _ _ _).mpr ?_
  change evL a.1 = evL d.1 * evL a.1
  rw [← hk, map_pow, hf, one_pow, one_mul]

lemma awayToL_inj {K : Ideal A} {f : reesAlgebra K} (hf : evL f = 1) :
    Function.Injective (awayToL f hf) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  induction z using Quotient.inductionOn with
  | h y =>
    have ha : evL y.num.1 = 0 := (awayToL_mk hf y.deg y.num y.den y.den_mem).symm.trans hz
    have h0 : y.num.1 = 0 := evL_piece_eq_zero y.num.2 ha
    apply HomogeneousLocalization.val_injective
    rw [HomogeneousLocalization.val_zero, HomogeneousLocalization.val_mk, h0, Localization.mk_zero]

lemma awayToL_liftIFun (g : S) : awayToL fI evL_fI (liftIFun g) = algebraMap S L g := by
  rw [liftIFun, awayToL_mk]
  change evL (⟨Polynomial.monomial 1 ⟨X ^ 2 * g, _⟩, _⟩ : reesAlgebra I) = algebraMap S L g
  rw [evL_monomial]
  change algebraMap S L (X ^ 2 * g) * (IsLocalization.Away.invSelf (X : S)) ^ 2 = algebraMap S L g
  rw [map_mul, map_pow, mul_comm (algebraMap S L X ^ 2), mul_assoc, ← mul_pow,
    algebraMap_X_mul_invSelf, one_pow, mul_one]

lemma awayToL_liftJFun (c : A) : awayToL fJ evL_fJ (liftJFun c) = algebraMap S L c.1 := by
  rw [liftJFun, awayToL_mk]
  change evL (⟨Polynomial.monomial 0 c, _⟩ : reesAlgebra J) = algebraMap S L c.1
  rw [evL_monomial, mul_zero, pow_zero, mul_one]

lemma exists_awayIIsoS : Nonempty (S ≃+* HomogeneousLocalization.Away (reesPiece I) fI) :=
  ⟨RingEquiv.ofBijective
    ({ toFun := liftIFun
       map_one' := awayToL_inj evL_fI (by simp [awayToL_liftIFun])
       map_mul' := fun x y => awayToL_inj evL_fI (by simp [awayToL_liftIFun])
       map_zero' := awayToL_inj evL_fI (by simp [awayToL_liftIFun])
       map_add' := fun x y => awayToL_inj evL_fI (by simp [awayToL_liftIFun]) } :
      S →+* HomogeneousLocalization.Away (reesPiece I) fI)
    ⟨fun x y h => by
       change liftIFun x = liftIFun y at h
       exact algebraMap_S_L_inj (by rw [← awayToL_liftIFun, ← awayToL_liftIFun, h]),
     fun z => by
       induction z using Quotient.inductionOn with
       | h y =>
         let a : A := y.num.1.1.coeff y.deg
         have ha : y.num.1 = ⟨Polynomial.monomial y.deg a, reesAlgebra.monomial_mem.mpr (y.num.1.2 y.deg)⟩ :=
           Subtype.ext (reesPiece_eq_monomial y.num.2)
         refine ⟨shift (2 * y.deg) a.1, awayToL_inj evL_fI ?_⟩
         change awayToL fI evL_fI (liftIFun (shift (2 * y.deg) a.1)) =
           awayToL fI evL_fI (HomogeneousLocalization.mk y)
         rw [awayToL_liftIFun, awayToL_mk, ha, evL_monomial]
         have hv := mem_I_pow_vanish (y.num.1.2 y.deg)
         conv_rhs => rw [← X_pow_mul_shift hv]
         rw [map_mul, map_pow, mul_comm (algebraMap S L X ^ (2 * y.deg)),
           mul_assoc, ← mul_pow, algebraMap_X_mul_invSelf, one_pow, mul_one]⟩⟩

lemma exists_awayJIsoA : Nonempty (A ≃+* HomogeneousLocalization.Away (reesPiece J) fJ) :=
  ⟨RingEquiv.ofBijective
    ({ toFun := liftJFun
       map_one' := awayToL_inj evL_fJ (by simp [awayToL_liftJFun])
       map_mul' := fun x y => awayToL_inj evL_fJ (by simp [awayToL_liftJFun])
       map_zero' := awayToL_inj evL_fJ (by simp [awayToL_liftJFun])
       map_add' := fun x y => awayToL_inj evL_fJ (by simp [awayToL_liftJFun]) } :
      A →+* HomogeneousLocalization.Away (reesPiece J) fJ)
    ⟨fun x y h => by
       change liftJFun x = liftJFun y at h
       exact Subtype.ext (algebraMap_S_L_inj (by rw [← awayToL_liftJFun, ← awayToL_liftJFun, h])),
     fun z => by
       induction z using Quotient.inductionOn with
       | h y =>
         let a : A := y.num.1.1.coeff y.deg
         have ha : y.num.1 = ⟨Polynomial.monomial y.deg a, reesAlgebra.monomial_mem.mpr (y.num.1.2 y.deg)⟩ :=
           Subtype.ext (reesPiece_eq_monomial y.num.2)
         have hmem : a ∈ J ^ y.deg := y.num.1.2 y.deg
         rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
         obtain ⟨c, hc⟩ := hmem
         refine ⟨c, awayToL_inj evL_fJ ?_⟩
         change awayToL fJ evL_fJ (liftJFun c) = awayToL fJ evL_fJ (HomogeneousLocalization.mk y)
         rw [awayToL_liftJFun, awayToL_mk, ha, evL_monomial, hc]
         change algebraMap S L c.1 =
           algebraMap S L ((X ^ 2) ^ y.deg * c.1) * (IsLocalization.Away.invSelf (X : S)) ^ (2 * y.deg)
         rw [← pow_mul, map_mul, map_pow, mul_comm (algebraMap S L X ^ (2 * y.deg)),
           mul_assoc, ← mul_pow, algebraMap_X_mul_invSelf, one_pow, mul_one]⟩⟩

lemma exists_projΓIsoAway {R : Type} [CommRing R] {𝒜 : ℕ → AddSubgroup R} [GradedRing 𝒜]
    (f : R) (hf : f ∈ 𝒜 1) (htop : ProjectiveSpectrum.basicOpen 𝒜 f = ⊤) :
    Nonempty (Scheme.Γ.obj (Opposite.op (AlgebraicGeometry.Proj 𝒜)) ≅
      CommRingCat.of (HomogeneousLocalization.Away 𝒜 f)) :=
  let e1 : Proj.toLocallyRingedSpace 𝒜 ≅
      (Proj.toLocallyRingedSpace 𝒜).restrict (ProjectiveSpectrum.basicOpen 𝒜 f).isOpenEmbedding :=
    (htop ▸ (Proj.toLocallyRingedSpace 𝒜).restrictTopIso).symm
  let e2 := projIsoSpec 𝒜 f hf (by decide)
  ⟨(LocallyRingedSpace.Γ.mapIso (e1 ≪≫ e2).op).symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))⟩

lemma hasPrincipalNonunits_S : HasPrincipalNonunits S := by
  refine ⟨X, ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  · intro x hx
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not] at hx
    refine ⟨shift 1 x, ?_⟩
    have hv : ∀ i < 1, coeff i x = 0 := fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using hx
    simpa [pow_one] using (X_pow_mul_shift hv).symm

lemma not_hasPrincipalNonunits_A : ¬ HasPrincipalNonunits A := by
  rintro ⟨π, hπu, hπd⟩
  have hπ0 : coeff 0 π.1 = 0 := by
    rw [isUnit_A_iff, not_not, ← coeff_zero_eq_constantCoeff] at hπu; exact hπu
  have hπ1 : coeff 1 π.1 = 0 := π.2
  have ht2u : ¬ IsUnit t2 := by rw [isUnit_A_iff]; simp [t2]
  have ht3u : ¬ IsUnit t3 := by rw [isUnit_A_iff]; simp [t3]
  obtain ⟨u, hu⟩ := hπd t2 ht2u
  obtain ⟨v, hv⟩ := hπd t3 ht3u
  have h2 : coeff 2 π.1 * constantCoeff u.1 = 1 := by
    have hc := congrArg (fun x : A => coeff 2 x.1) hu
    change coeff 2 (X ^ 2 : S) = coeff 2 (π.1 * u.1) at hc
    rw [coeff_X_pow_self, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ] at hc
    simp [hπ0, hπ1] at hc
    exact hc.symm
  have hπ2 : coeff 2 π.1 ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have hv0 : coeff 0 v.1 = 0 := by
    have hc := congrArg (fun x : A => coeff 2 x.1) hv
    change coeff 2 (X ^ 3 : S) = coeff 2 (π.1 * v.1) at hc
    rw [coeff_X_pow, if_neg (by decide : (2 : ℕ) ≠ 3), coeff_mul,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ] at hc
    simp [hπ0, hπ1] at hc
    rw [coeff_zero_eq_constantCoeff]
    exact hc.resolve_left hπ2
  have hv1 : coeff 1 v.1 = 0 := v.2
  have hc3 := congrArg (fun x : A => coeff 3 x.1) hv
  change coeff 3 (X ^ 3 : S) = coeff 3 (π.1 * v.1) at hc3
  rw [coeff_X_pow_self, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ] at hc3
  simp [hπ0, hπ1, hv0, hv1] at hc3

lemma hasPrincipalNonunits_of_ringEquiv {R T : Type*} [CommRing R] [CommRing T]
    (e : R ≃+* T) (h : HasPrincipalNonunits R) : HasPrincipalNonunits T := by
  obtain ⟨π, hπu, hπd⟩ := h
  refine ⟨e π, fun hu => hπu (by simpa using hu.map e.symm.toRingHom), fun x hx => ?_⟩
  obtain ⟨q, hq⟩ := hπd (e.symm x) (fun hu => hx (by simpa using hu.map e.toRingHom))
  exact ⟨e q, by rw [← map_mul, ← hq, e.apply_symm_apply]⟩

theorem solution : type_of% @OMA.S_mo_334735.main := by
  intro hall
  have := isLocalRing_A
  have := isNoetherianRing_A
  obtain ⟨iso⟩ := hall ℚ A I J I_sq_lt_J J_lt_I
  obtain ⟨eI⟩ := exists_awayIIsoS
  obtain ⟨eJ⟩ := exists_awayJIsoA
  obtain ⟨gI⟩ := exists_projΓIsoAway fI fIP.2 basicOpen_fI_eq_top
  obtain ⟨gJ⟩ := exists_projΓIsoAway fJ fJP.2 basicOpen_fJ_eq_top
  let eΓ := gI.symm ≪≫ (Scheme.Γ.mapIso iso.op).symm ≪≫ gJ
  let e : S ≃+* A := eI.trans (eΓ.commRingCatIsoToRingEquiv.trans eJ.symm)
  exact not_hasPrincipalNonunits_A (hasPrincipalNonunits_of_ringEquiv e hasPrincipalNonunits_S)

end
end MO334735

theorem OMA.solution : type_of% @OMA.S_mo_334735.main := MO334735.solution
