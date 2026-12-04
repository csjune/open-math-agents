import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3
import Mathlib

/-!
Prove Firoozbakht.firoozbakht_conjecture_consequence.R3.H2 by covering [11, 5393) with
137 prime milestone steps using fast kernel primitives.
-/

-- Step Firoozbakht.firoozbakht_conjecture_consequence.R3.H2: hypothesis H2 of reduction Firoozbakht.firoozbakht_conjecture_consequence.R3
-- Credit: @csjune

private def milestonesTail : List (ℕ × ℕ) := [
  (13, 885), (17, 947), (19, 1046), (23, 1087), (29, 1158), (31, 1243),
  (37, 1268), (43, 1333), (53, 1389), (61, 1466), (73, 1518), (83, 1584),
  (97, 1632), (113, 1689), (127, 1745), (139, 1789), (157, 1822), (173, 1867),
  (193, 1903), (211, 1943), (233, 1976), (257, 2013), (281, 2049), (307, 2082),
  (331, 2115), (353, 2142), (379, 2166), (401, 2192), (421, 2213), (449, 2231),
  (479, 2255), (509, 2279), (541, 2301), (571, 2324), (601, 2344), (631, 2363),
  (661, 2381), (691, 2398), (727, 2414), (761, 2433), (797, 2450), (829, 2467),
  (863, 2481), (887, 2496), (919, 2506), (953, 2520), (991, 2533), (1031, 2547),
  (1069, 2562), (1109, 2575), (1151, 2589), (1193, 2603), (1231, 2616), (1259, 2627),
  (1301, 2636), (1327, 2648), (1367, 2655), (1409, 2666), (1453, 2677), (1493, 2689),
  (1531, 2699), (1571, 2708), (1613, 2718), (1657, 2727), (1699, 2737), (1741, 2747),
  (1789, 2756), (1831, 2766), (1879, 2774), (1913, 2784), (1951, 2790), (1999, 2798),
  (2039, 2807), (2089, 2814), (2137, 2823), (2179, 2831), (2221, 2838), (2269, 2845),
  (2311, 2853), (2357, 2860), (2399, 2867), (2447, 2874), (2477, 2881), (2521, 2886),
  (2557, 2892), (2609, 2897), (2659, 2905), (2713, 2912), (2767, 2919), (2819, 2927),
  (2861, 2934), (2909, 2939), (2963, 2945), (3011, 2952), (3067, 2958), (3121, 2965),
  (3169, 2971), (3221, 2977), (3271, 2983), (3323, 2988), (3373, 2994), (3413, 3000),
  (3469, 3004), (3527, 3010), (3583, 3016), (3637, 3022), (3691, 3028), (3739, 3033),
  (3797, 3038), (3853, 3044), (3911, 3049), (3967, 3054), (4027, 3060), (4079, 3065),
  (4139, 3070), (4177, 3075), (4231, 3079), (4289, 3083), (4349, 3089), (4409, 3094),
  (4463, 3099), (4523, 3103), (4583, 3108), (4643, 3113), (4703, 3118), (4759, 3123),
  (4817, 3127), (4877, 3131), (4937, 3136), (4999, 3140), (5059, 3145), (5119, 3149),
  (5179, 3154), (5237, 3158), (5297, 3162), (5351, 3166), (5413, 3170)
]

private def primeCheck (q : ℕ) : Bool :=
  Nat.ble 2 q && Nat.blt q 5625 &&
    (List.range' 2 73).all fun d => Nat.ble q d || Nat.blt 0 (q % d)

private lemma primeCheck_sound {q : ℕ} (h : primeCheck q = true) : q.Prime := by
  simp only [primeCheck, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  rcases h with ⟨⟨hq2, hq5625⟩, hall⟩
  by_contra hnp
  have hd_prime : q.minFac.Prime := Nat.minFac_prime (by omega)
  have hd2 : 2 ≤ q.minFac := hd_prime.two_le
  have hsq : q.minFac ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  have hd75 : q.minFac < 75 := by nlinarith
  have hmem : q.minFac ∈ List.range' 2 73 := by
    rw [List.mem_range'_1]
    omega
  have hd_le : q.minFac ≤ q := Nat.minFac_le (by omega)
  have hd_ne : q.minFac ≠ q := fun heq => hnp (heq ▸ hd_prime)
  have hdvd : q % q.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd q)
  rcases hall q.minFac hmem with hle | hmod <;> omega

private def pow256 (m : ℕ) : ℕ :=
  let m2 := m * m
  let m4 := m2 * m2
  let m8 := m4 * m4
  let m16 := m8 * m8
  let m32 := m16 * m16
  let m64 := m32 * m32
  let m128 := m64 * m64
  m128 * m128

private lemma pow256_eq (m : ℕ) : pow256 m = m ^ 256 := by
  dsimp [pow256]
  ring

private def stepOk (m q k : ℕ) : Bool :=
  Nat.blt m q && primeCheck q && Nat.ble 370 k &&
    Nat.ble (1 <<< k) (pow256 m) &&
    Nat.blt (6553600000000 * (q - m) + 2560000 * (6931 * k)) ((6931 * k) * (6931 * k))

private def chainCover (m : ℕ) : List (ℕ × ℕ) → Bool
  | [] => Nat.ble 5393 m
  | (q, k) :: rest => stepOk m q k && chainCover q rest

set_option maxRecDepth 20000 in
private theorem milestones_ok : chainCover 11 milestonesTail = true := by
  decide +kernel

private lemma stepOk_sound {m q k p : ℕ} (hs : stepOk m q k = true) (hmp : m ≤ p) :
    q.Prime ∧
      2560000 ^ 2 * (q - p) + 2560000 * (6931 * (p ^ 256).log2) <
        (6931 * (p ^ 256).log2) ^ 2 := by
  simp only [stepOk, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hs
  rcases hs with ⟨⟨⟨⟨_, hqp⟩, hk370⟩, hkPow⟩, hIneq⟩
  refine ⟨primeCheck_sound hqp, ?_⟩
  rw [Nat.shiftLeft_eq, one_mul, pow256_eq] at hkPow
  have h2pow : 2 ^ k ≤ p ^ 256 := hkPow.trans (Nat.pow_le_pow_left hmp 256)
  have hp_ne : p ^ 256 ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by positivity) h2pow)
  have hkLog : k ≤ (p ^ 256).log2 := by
    rw [Nat.log2_eq_log_two]
    exact (Nat.le_log_iff_pow_le (by norm_num) hp_ne).mpr h2pow
  have hu : 6931 * k ≤ 6931 * (p ^ 256).log2 := Nat.mul_le_mul_left 6931 hkLog
  have hgap : q - p ≤ q - m := Nat.sub_le_sub_left hmp q
  have hbig : 2560000 ≤ 6931 * k := by omega
  have h256 : (2560000 : ℕ) ^ 2 = 6553600000000 := by norm_num
  have hsq1 : (6931 * k) * (6931 * k) = (6931 * k) ^ 2 := (sq (6931 * k)).symm
  rw [hsq1] at hIneq
  rw [h256]
  zify at hIneq hu hgap hbig ⊢
  nlinarith

private lemma chainCover_sound : ∀ (m : ℕ) (tail : List (ℕ × ℕ)),
    chainCover m tail = true →
    ∀ p : ℕ, m ≤ p → p < 5393 →
      ∃ q : ℕ, p < q ∧ q.Prime ∧
        2560000 ^ 2 * (q - p) + 2560000 * (6931 * (p ^ 256).log2) <
          (6931 * (p ^ 256).log2) ^ 2
  | m, [], h, p, hmp, hp5 => by
    simp only [chainCover, Nat.ble_eq] at h
    omega
  | m, (q, k) :: rest, h, p, hmp, hp5 => by
    simp only [chainCover, Bool.and_eq_true] at h
    by_cases hpq : p < q
    · exact ⟨q, hpq, stepOk_sound h.1 hmp⟩
    · exact chainCover_sound q rest h.2 p (by omega) hp5

theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3.H2 := by
  intro p hp11 hp5 _
  exact chainCover_sound 11 milestonesTail milestones_ok p hp11 hp5
