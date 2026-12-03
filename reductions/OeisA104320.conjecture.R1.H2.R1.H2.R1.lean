import OMAReductions.R_OeisA104320_conjecture_R1_H2_R1

/-!
# Zero digits of powers of two near the left edge of a ternary period

For a negative offset of size `s`, the low digits are the ternary expansion of
the inverse of `2^s`. Take the least `m` such that `2^s ≤ 3^m`. Equal blocks of
`m` digits force equal remainder states. For `m+3 ≤ s` those states cannot
repeat within `2^m` positions, by the order of three at a power of two.
There are only `2^m` words on the two nonzero digits. Consequently each
successive window of `2^m+m` low positions contains a zero.

For every offset from four through one hundred thousand, the kernel also verifies a
zero among the first 34 digits by modular halving. The remaining hypotheses
ask only for a zero above the common low block, for the two period multiples
respectively. Their conjunction is equivalent to the original step.
-/


namespace OMA.R_OeisA104320_conjecture_R1_H2_R1_H2_R1

open OMA.R_OeisA104320_conjecture_R1_H2_R1

lemma order_three (b : ℕ) : orderOf (3 : ZMod (2^(b+4))) = 2^(b+2) := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  apply orderOf_eq_prime_pow (n := b+1)
  · intro h
    obtain ⟨w, hw⟩ := square_step b
    have gm : (3:ℕ)^(2^(b+1)) ≡ 1 [MOD 2^(b+4)] := by
      apply (ZMod.natCast_eq_natCast_iff ..).mp
      push_cast
      exact h
    rw [hw] at gm
    have hd : 2^(b+4) ∣ 2^(b+3)*(2*w+1) := Nat.add_modEq_left_iff.mp gm
    rw [show 2^(b+4) = 2^(b+3)*2 by rw [pow_succ]] at hd
    have hodd : 2 ∣ 2*w+1 := Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 2^(b+3)) hd
    omega
  · obtain ⟨w, hw⟩ := square_step (b+1)
    have gm : (3:ℕ)^(2^(b+1+1)) ≡ 1 [MOD 2^(b+4)] := by
      rw [hw]
      apply Nat.add_modEq_left_iff.mpr
      exact dvd_mul_right _ _
    have h := (ZMod.natCast_eq_natCast_iff ..).mpr gm
    push_cast at h
    exact h

lemma no_short_period {s m d : ℕ} (hm : 1 ≤ m) (hs : m+3 ≤ s)
    (hd : 0 < d) (hshort : d ≤ 2^m) : ¬ (3:ℕ)^d ≡ 1 [MOD 2^s] := by
  intro h
  obtain ⟨b,rfl⟩ : ∃ b, m=b+1 := ⟨m-1,by omega⟩
  have hsm : b+4 ≤ s := by omega
  have gc := (ZMod.natCast_eq_natCast_iff ..).mpr (h.of_dvd (pow_dvd_pow 2 hsm))
  push_cast at gc
  have hdiv := orderOf_dvd_of_pow_eq_one gc
  rw [order_three] at hdiv
  have hh := Nat.le_of_dvd hd hdiv
  rw [show 2^(b+2)=2^(b+1)*2 by rw [pow_succ]] at hh
  have hp : 0 < 2^(b+1) := by positivity
  omega

lemma carry_states {M x K : ℕ} (hM : 0 < M) (hx : M*x ≡ 1 [MOD 3^K]) :
    ∃ C : ℕ → ℕ, ∀ i, 0 < i → i ≤ K →
      M*(x%3^i) = 1+3^i*C i ∧ C i < M := by
  refine ⟨fun i => M*(x%3^i)/3^i, ?_⟩
  intro i hi hK
  have pos : 1 < 3^i := one_lt_pow₀ (by decide) (by omega)
  have h := ((Nat.mod_modEq x (3^i)).mul_left M).trans (hx.of_dvd (pow_dvd_pow 3 hK))
  have rem : (M*(x%3^i))%3^i=1 := by
    change (M*(x%3^i))%3^i=1%3^i at h
    rwa [Nat.mod_eq_of_lt pos] at h
  constructor
  · rw [← rem, Nat.mod_add_div]
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) hM

lemma carry_block {M x K : ℕ} {C : ℕ → ℕ}
    (hc : ∀ i, 0 < i → i ≤ K → M*(x%3^i)=1+3^i*C i ∧ C i < M)
    {i w : ℕ} (hpos : 0 < i) (hle : i+w ≤ K) :
    3^w*C (i+w) = C i + M*(x/3^i%3^w) := by
  have hlow := (hc i hpos (by omega)).1
  have hhigh := (hc (i+w) (by omega) hle).1
  have h : 1+3^i*(3^w*C (i+w)) = 1+3^i*(C i+M*(x/3^i%3^w)) := calc
    1+3^i*(3^w*C (i+w)) = M*(x%3^(i+w)) := by rw [hhigh,pow_add]; ring
    _ = M*(x%3^i) + M*(3^i*(x/3^i%3^w)) := by rw [pow_add,Nat.mod_mul,Nat.mul_add]
    _ = 1+3^i*(C i+M*(x/3^i%3^w)) := by rw [hlow]; ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel h)

lemma equal_blocks_period {M x K : ℕ} {C : ℕ → ℕ}
    (hc : ∀ i, 0 < i → i ≤ K → M*(x%3^i)=1+3^i*C i ∧ C i < M)
    {i j w : ℕ} (hi : 0 < i) (hlt : i < j) (hle : j+w ≤ K) (hwidth : M ≤ 3^w)
    (same : x/3^i%3^w=x/3^j%3^w) : (3:ℕ)^(j-i) ≡ 1 [MOD M] := by
  have a := carry_block hc (w:=w) hi (by omega)
  have b := carry_block hc (i:=j) (w:=w) (by omega) hle
  rw [same] at a
  have am : C i + M*(x/3^j%3^w) ≡ 0 [MOD 3^w] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨C (i+w), a.symm⟩
  have bm : C j + M*(x/3^j%3^w) ≡ 0 [MOD 3^w] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨C (j+w), b.symm⟩
  have eqm : C i ≡ C j [MOD 3^w] := Nat.ModEq.add_right_cancel' _ (am.trans bm.symm)
  have ai := hc i hi (by omega)
  have aj := hc j (by omega) (by omega)
  have eq : C i=C j := by
    change C i%3^w = C j%3^w at eqm
    rwa [Nat.mod_eq_of_lt (ai.2.trans_le hwidth), Nat.mod_eq_of_lt (aj.2.trans_le hwidth)] at eqm
  have im : 1+3^i*C i ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨x%3^i,ai.1.symm⟩
  have jm : 1+3^j*C i ≡ 0 [MOD M] := by
    rw [eq]; exact Nat.modEq_zero_iff_dvd.mpr ⟨x%3^j,aj.1.symm⟩
  have mult := im.mul_right (3^(j-i))
  have ar : (1+3^i*C i)*3^(j-i) = 3^(j-i)+3^j*C i := by
    calc
      _ = 3^(j-i)+(3^i*3^(j-i))*C i := by ring
      _ = _ := by rw [←pow_add,show i+(j-i)=j by omega]
  rw [ar,zero_mul] at mult
  exact Nat.ModEq.add_right_cancel' _ (mult.trans jm.symm)

lemma same_digits_mod (w x y : ℕ)
    (h : ∀ j < w, x/3^j%3 = y/3^j%3) : x%3^w=y%3^w := by
  induction w generalizing x y with
  | zero => simp only [pow_zero,Nat.mod_one]
  | succ w ih =>
    have low : x%3=y%3 := by simpa only [pow_zero,Nat.div_one] using h 0 (by omega)
    have high := ih (x/3) (y/3) (fun j hj => by
      simpa only [pow_succ', Nat.div_div_eq_div_mul] using h (j+1) (by omega))
    rw [pow_succ',Nat.mod_mul,Nat.mod_mul,low,high]

lemma inverse_window {s m x K l : ℕ} (hm : 1 ≤ m) (hs : m + 3 ≤ s)
    (hw : 2^s ≤ 3^m) (hk : l + 1 + 2^m + m ≤ K) (hx : 2^s*x ≡ 1 [MOD 3^K]) :
    ∃ j, l < j ∧ j ≤ l + 2^m + m ∧ x/3^j%3 = 0 := by
  by_contra! nozero
  obtain ⟨C, hc⟩ := carry_states (by positivity) hx
  let starts := Fin (2^m+1)
  let idx (p : starts) := l + 1 + p.val
  let digit (p : starts) (v : Fin m) := x/3^(idx p + v.val)%3
  have inside (p : starts) (v : Fin m) : digit p v ≠ 0 := by
    have hp := p.isLt
    have hv := v.isLt
    apply nozero (idx p + v.val) <;> dsimp [idx] <;> omega
  let code (p : starts) (v : Fin m) : Fin 2 :=
    ⟨digit p v - 1, by have hb : digit p v < 3 := Nat.mod_lt _ (by decide); omega⟩
  have fewer : Fintype.card (Fin m → Fin 2) < Fintype.card starts := by
    simp [starts]
  obtain ⟨p,q,hpq,hcode⟩ := Fintype.exists_ne_map_eq_of_card_lt code fewer
  have impossible (p q : starts) (ht : p < q) (he : code p = code q) : False := by
    have hp := p.isLt
    have hq := q.isLt
    have hpq' : p.val < q.val := ht
    have tri (v : Fin m) : digit p v = digit q v := by
      have pe := inside p v
      have qe := inside q v
      have heq := congrArg Fin.val (congrFun he v)
      change digit p v - 1 = digit q v - 1 at heq
      omega
    have eq := same_digits_mod m (x/3^(idx p)) (x/3^(idx q)) (by
      intro j hj
      simpa only [digit, Nat.div_div_eq_div_mul, ←pow_add] using tri ⟨j,hj⟩)
    have period := equal_blocks_period hc (i:= idx p) (j:= idx q) (w:=m)
      (by dsimp [idx]; omega) (by dsimp [idx]; omega) (by dsimp [idx]; omega) hw eq
    apply no_short_period hm hs (d:=idx q-idx p)
      (by dsimp [idx]; omega) (by dsimp [idx]; omega) period
  rcases lt_or_gt_of_ne hpq with h|h
  · exact impossible p q h hcode
  · exact impossible q p h hcode.symm

lemma scan_digit_sound (hit : ℕ → ℕ → Bool) (hzero : ∀ r, hit 0 r = false)
    (hsucc : ∀ d r, hit (d+1) r = (r%3==0 || hit d (r/3))) (w r : ℕ)
    (h : hit w r = true) : ∃ j < w, r/3^j%3 = 0 := by
  induction w generalizing r with
  | zero => rw [hzero] at h; contradiction
  | succ w ih =>
    by_cases hl : r%3 = 0
    · exact ⟨0, by omega, by simpa only [pow_zero, Nat.div_one]⟩
    · have hh : hit w (r/3) = true := by simpa only [hsucc, beq_iff_eq, Bool.or_eq_true, hl, false_or] using h
      obtain ⟨j,hj,hd⟩ := ih (r/3) hh
      exact ⟨j+1,by omega,by simpa only [pow_succ',Nat.div_div_eq_div_mul] using hd⟩

lemma scan_correct {M : ℕ} (step : ℕ → ℕ) (hit : ℕ → Bool) (audit : ℕ → ℕ → Option ℕ)
    (advance : ∀ r, 2*step r ≡ r [MOD M])
    (a0 : ∀ r, audit 0 r = some r)
    (asuc : ∀ d r, audit (d+1) r = (bif hit r then audit d (step r) else none))
    (d start r last : ℕ) (hs : 2^start*r ≡ 1 [MOD M]) (audited : audit d r = some last) :
    (2^(start+d)*last ≡ 1 [MOD M]) ∧
    ∀ t < d, ∃ v, (2^(start+t)*v ≡ 1 [MOD M]) ∧ hit v = true := by
  induction d generalizing start r with
  | zero =>
    rw [a0] at audited
    obtain rfl := Option.some.inj audited
    exact ⟨by simpa using hs, fun t ht => by omega⟩
  | succ d ih =>
    rw [asuc] at audited
    cases hh : hit r with
    | false => simp [hh] at audited
    | true =>
      have next : 2^(start+1)*step r ≡ 1 [MOD M] := by
        rw [pow_succ, Nat.mul_assoc]; exact ((advance r).mul_left _).trans hs
      obtain ⟨hend, heach⟩ := ih (start+1) (step r) next (by simpa [hh] using audited)
      refine ⟨by rwa [show start+(d+1) = start+1+d by omega], ?_⟩
      intro t ht
      cases t with
      | zero => exact ⟨r,by simpa using hs,hh⟩
      | succ t =>
        rw [show start+(t+1)=start+1+t by omega]
        exact heach t (by omega)

lemma checkpoint_cover {M L start : ℕ} (hit : ℕ → Bool) (state : ℕ → ℕ) (B : ℕ)
    (hstart : 2^start*state 0 ≡ 1 [MOD M])
    (block : ∀ i < B, (2^(start+L*i)*state i ≡ 1 [MOD M]) →
      (2^((start+L*i)+L)*state (i+1) ≡ 1 [MOD M]) ∧
      ∀ t < L, ∃ v, (2^((start+L*i)+t)*v ≡ 1 [MOD M]) ∧ hit v = true) :
    ∀ t < L*B, ∃ v, (2^(start+t)*v ≡ 1 [MOD M]) ∧ hit v = true := by
  have done (j : ℕ) (hj : j ≤ B) :
      (2^(start+L*j)*state j ≡ 1 [MOD M]) ∧
      ∀ t < L*j, ∃ v, (2^(start+t)*v ≡ 1 [MOD M]) ∧ hit v = true := by
    induction j with
    | zero => exact ⟨by simpa only [Nat.mul_zero,Nat.add_zero] using hstart, fun t ht => by simp at ht⟩
    | succ i ih =>
      obtain ⟨hs,old⟩ := ih (by omega)
      obtain ⟨hn,new⟩ := block i (by omega) hs
      rw [Nat.mul_succ]
      refine ⟨by rwa [← Nat.add_assoc], ?_⟩
      intro t ht
      by_cases h : t < L*i
      · exact old t h
      · have eq : start+t = (start+L*i)+(t-L*i) := by omega
        rw [eq]; exact new (t-L*i) (by omega)
  exact (done B le_rfl).2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma finite_offsets (s : ℕ) (hlo : 4 ≤ s) (hhi : s ≤ 100000) :
    ∃ v, (2^s*v ≡ 1 [MOD 3^34]) ∧ ∃ j < 34, v/3^j%3 = 0 := by
  let M : ℕ := 16677181699666569
  let step : ℕ → ℕ := fun r => if r%2=0 then r/2 else (r+M)/2
  let hit : ℕ → ℕ → Bool := Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ scan r => r%3==0 || scan (r/3))
  let audit : ℕ → ℕ → Option ℕ := Nat.rec (motive := fun _ => ℕ → Option ℕ) some
    (fun _ scan r => bif hit 34 r then scan (step r) else none)
  let boundaries : Array ℕ := #[
    7296266993604124, 13795259533642555, 2104802826675391, 4394659317466648, 11605928849330056, 2534141654381638,
    11782645046440789, 8005734358209691, 861435910511803, 12459797546635111, 13199234137201312, 4170470232004678,
    92438827027375, 7289108380344544, 15407836774576066, 14196415349188957, 3173123188189978, 2485141049317825,
    9043255884414982, 1645633251564838, 16072389300646270, 12486588190468555, 7598690012666779, 6001092821165806,
    11087618514759076, 7803800315131597, 9072398932998922, 12135110934110044, 9173424316045507, 8281136610790381,
    2284435124247721, 15845242211340343, 4241031259327975, 7886683895253664, 10219827172502977, 10888755917352409,
    15133499485184650, 8211695566593535, 9059541154800994, 2099952333152869, 16419793168786030, 2848290294770632,
    3661206652133518, 15256743483964030, 15989793273850789, 11631796407082525, 3007995281554741, 6435280780457761,
    5705495735754091, 7637828247916117, 8351820846915193, 10803812746207648, 4837826808236671, 15965406662629519,
    3062997823700515, 14176803585239278, 4524187960010143, 7905245353375846, 4385408052552190, 16464398182712200,
    11227233154153612, 837251250218530, 1919726530023106, 7801334155469821, 13893574474401874, 11448240054500386,
    3309501600036067, 5211580760972089, 13660879376558053, 848780930454160, 3283893371570533, 10366732029804229,
    13010079399502558, 9423234786273802, 6297912953377768, 132205154335042, 12170827675777237, 3065432871381976,
    15827897782019065, 15937197027354367, 14639370546523456, 14029972818255472, 10461121610196805, 16401801356455150,
    6698882244554077, 6998784473701897, 5439958316992963, 14017082471957713, 11647850335892620, 2315738342135422,
    8608306446631642, 12653247086954629, 2102431354365331, 2924664364765174, 44509049213425, 15762815763680638,
    9970227307910803, 4438315129896898, 14366115087758344, 2491437538054336, 2886656492915980]
  let state (i : ℕ) : ℕ := boundaries[i]?.getD 0
  have samples : ∀ i < 100, audit 1000 (state i) = some (state (i+1)) := by
    have checked : (List.range 100).all (fun (i : ℕ) =>
        audit 1000 (state i) == some (state (i + 1))) = true := by decide +kernel
    intro i hi
    exact eq_of_beq (List.all_eq_true.mp checked i (List.mem_range.mpr hi))
  have initial : 2^4*state 0 ≡ 1 [MOD M] := by decide +kernel
  have halving (r : ℕ) : 2*step r ≡ r [MOD M] := by
    dsimp only [step]
    by_cases even : r%2=0
    · rw [if_pos even, show 2*(r/2)=r by omega]
    · rw [if_neg even]
      have odd : M%2=1 := by decide
      rw [show 2*((r+M)/2)=r+M by omega]
      change (r+M)%M = r%M
      exact Nat.add_mod_right r M
  have blocks (i : ℕ) (hi : i < 100) :=
    fun (hr : 2^(4+1000*i)*state i ≡ 1 [MOD M]) =>
      scan_correct step (hit 34) audit halving (fun _ => rfl) (fun _ _ => rfl)
        1000 (4+1000*i) _ _ hr (samples i hi)
  obtain ⟨v,hv,hd⟩ := checkpoint_cover (M:=M) (L:=1000) (start:=4) (hit 34) state 100
    initial blocks (s-4) (by omega)
  rw [show 4+(s-4)=s by omega] at hv
  have modulus : M = 3^34 := by decide
  rw [modulus] at hv
  exact ⟨v,hv,scan_digit_sound hit (fun _ => rfl) (fun _ _ => rfl) 34 v hd⟩

lemma digit_congr {w x y j : ℕ} (h : x≡y [MOD 3^w]) (hj : j<w) : x/3^j%3=y/3^j%3 := by
  have hh := congrArg (·/3^j) (h.of_dvd (pow_dvd_pow 3 (show j+1≤w by omega)))
  change (x % 3^(j+1))/3^j=(y % 3^(j+1))/3^j at hh
  simpa only [pow_succ,Nat.mod_mul_right_div_self] using hh

lemma zero_positions (x : ℕ) : 0 ∈ Nat.digits 3 x ↔ ∃ j, 3^j ≤ x ∧ x/3^j%3=0 := by
  refine ⟨?_,fun ⟨j,hl,hd⟩ => by simpa only [hd] using digit_member j x hl⟩
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro h
    by_cases hz : x=0
    · subst x; simp at h
    rw [Nat.digits_def' (by decide : 1<3) (Nat.pos_of_ne_zero hz)] at h
    rcases List.mem_cons.mp h with low | high
    · exact ⟨0,by rw [pow_zero]; omega,by simpa using low.symm⟩
    obtain ⟨j,hj,hd⟩ := ih (x/3) (Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)) high
    refine ⟨j+1,?_,?_⟩
    · rw [pow_succ]; exact (Nat.le_div_iff_mul_le (by decide)).mp hj
    · simpa only [pow_succ',← Nat.div_div_eq_div_mul] using hd

lemma zero_above {w x : ℕ} (h : ∀ j < w, x/3^j%3 ≠ 0) : 0∈Nat.digits 3 x ↔ 0∈Nat.digits 3 (x/3^w) := by
  rw [zero_positions,zero_positions]
  constructor
  · rintro ⟨j,hj,hd⟩
    have hw : w≤j := by by_contra! he;exact h j he hd
    have idx : w+(j-w)=j := by omega
    refine ⟨j-w,(Nat.le_div_iff_mul_le (by positivity)).mpr ?_,?_⟩
    · rwa [Nat.mul_comm,←pow_add,idx]
    · rwa [Nat.div_div_eq_div_mul,←pow_add,idx]
  · rintro ⟨j,hj,hd⟩
    refine ⟨w+j,?_,?_⟩
    · rw [pow_add,Nat.mul_comm];exact (Nat.le_div_iff_mul_le (by positivity)).mp hj
    · rwa [pow_add,←Nat.div_div_eq_div_mul]

lemma count_zero_iff (n : ℕ) : 0 < OeisA104320.a n ↔ 0 ∈ Nat.digits 3 (2^n) :=
  List.count_pos_iff

lemma reciprocal_data {k q s : ℕ} (hq : 1 ≤ q) (hs : s < 3^k) :
    (2^s*2^(2*3^k*q-s) ≡ 1 [MOD 3^(k+1)]) ∧ 3^k ≤ 2^(2*3^k*q-s) := by
  have hmul := Nat.le_mul_of_pos_right (2*3^k) hq
  have hsub : s ≤ 2*3^k*q := by omega
  constructor
  · rw [←pow_add, show s+(2*3^k*q-s)=2*3^k*q by omega]
    exact period_one _ _ (dvd_mul_right _ _)
  · have size (i : ℕ) : 2*i ≤ 3^i := by
      induction i with
      | zero => decide
      | succ i ih =>
        have pp : 0 < 3^i := by positivity
        rw [pow_succ]; omega
    calc
      3^k ≤ 4^k := Nat.pow_le_pow_left (by decide) _
      _ = 2^(2*k) := by rw [pow_mul]; rfl
      _ ≤ 2^(2*3^k*q-s) := Nat.pow_le_pow_right (by decide) (by have := size k; omega)

lemma best_width {s : ℕ} (hs : 11 ≤ s) :
    1 ≤ Nat.clog 3 (2^s) ∧ Nat.clog 3 (2^s)+3 ≤ s ∧ 2^s ≤ 3^(Nat.clog 3 (2^s)) := by
  let c := (s+2)/3
  have up : s ≤ 3*c := by dsimp [c]; omega
  have hpow : 2^s ≤ 3^(2*c) := calc
    2^s ≤ 2^(3*c) := Nat.pow_le_pow_right (by decide) up
    _ = 8^c := by rw [pow_mul]; rfl
    _ ≤ 9^c := Nat.pow_le_pow_left (by decide) _
    _ = 3^(2*c) := by rw [pow_mul]; rfl
  have hce := Nat.clog_le_of_le_pow hpow
  have h1 := Nat.clog_pos (by decide : 1 < 3) (one_lt_pow₀ (by decide : 1 < 2) (by omega : s ≠ 0))
  exact ⟨h1,by dsimp [c] at hce; omega,Nat.le_pow_clog (by decide) _⟩

lemma window_le_period {s m : ℕ} (hs : m+3 ≤ s) : 2^m+m ≤ 2^(s-2) := calc
  2^m+m ≤ 2^m+2^m := Nat.add_le_add_left m.lt_two_pow_self.le _
  _ = 2^(m+1) := by rw [pow_succ]; omega
  _ ≤ 2^(s-2) := Nat.pow_le_pow_right (by decide) (by omega)

lemma window_count {s m k n t : ℕ} (hm : 1 ≤ m) (hs : m+3 ≤ s) (hw : 2^s ≤ 3^m)
    (hx : 2^s*2^n ≡ 1 [MOD 3^(k+1)]) (hlen : 3^k ≤ 2^n)
    (hk : (2^m+m)*t ≤ k) : t ≤ OeisA104320.a n := by
  let L := 2^m+m
  have room (i : Fin t) : L*i.val+L ≤ k := by
    have h := Nat.mul_le_mul_left L i.isLt
    rw [Nat.mul_succ] at h
    exact h.trans hk
  have blocks (i : Fin t) : ∃ j, L*i.val < j ∧ j ≤ L*i.val+L ∧ 2^n/3^j%3=0 := by
    have hi := room i
    convert inverse_window (l:=L*i.val) hm hs hw (K:=k+1) (by dsimp [L] at hi ⊢; omega) hx using 3 <;>
      dsimp [L] <;> omega
  choose whereAt lower upper zero using blocks
  apply count_digits_at whereAt _ (fun i => (Nat.pow_le_pow_right (by decide) ((upper i).trans (room i))).trans hlen) zero
  intro i j he
  have apart (a b : Fin t) (lt : a.val < b.val) : whereAt a < whereAt b := by
    have bound := Nat.mul_le_mul_left L lt
    rw [Nat.mul_succ] at bound
    exact lt_of_le_of_lt ((upper a).trans bound) (lower b)
  apply Fin.ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with h|h
  · exact (apart i j h).ne he
  · exact (apart j i h).ne he.symm

/-- The surviving negative offsets from the second multiple. -/
def H1 : Prop :=
  ∀ k s v : ℕ, 45 ≤ k → 100000 < s → s < 3^k →
    k < 2^(Nat.clog 3 (2^s)) + Nat.clog 3 (2^s) →
    2*3^45 < 2*3^k*2-s → v < 3^(k+1) → (2^s*v ≡ 1 [MOD 3^(k+1)]) →
    (∀ j ≤ k, v/3^j%3 ≠ 0) →
    0 ∈ Nat.digits 3 (2^(2*3^k*2-s) / 3^(k+1))

/-- The surviving negative offsets from the third multiple. -/
def H2 : Prop :=
  ∀ k s v : ℕ, 45 ≤ k → 100000 < s → s < 3^k →
    k < 2^(Nat.clog 3 (2^s)) + Nat.clog 3 (2^s) →
    2*3^45 < 2*3^k*3-s → v < 3^(k+1) → (2^s*v ≡ 1 [MOD 3^(k+1)]) →
    (∀ j ≤ k, v/3^j%3 ≠ 0) →
    0 ∈ Nat.digits 3 (2^(2*3^k*3-s) / 3^(k+1))

lemma necessary (all : OMA.R_OeisA104320_conjecture_R1_H2_R1.H2) {k q s v : ℕ}
    (hk : 45 ≤ k) (hq : q = 2 ∨ q = 3) (hlarge : 100000 < s) (hs : s < 3^k)
    (hshort : k < 2^(Nat.clog 3 (2^s)) + Nat.clog 3 (2^s))
    (ht : 2*3^45 < 2*3^k*q-s) (hv : 2^s*v ≡ 1 [MOD 3^(k+1)])
    (hlow : ∀ j ≤ k, v/3^j%3 ≠ 0) :
    0 ∈ Nat.digits 3 (2^(2*3^k*q-s)/3^(k+1)) := by
  let n := 2*3^k*q-s
  have hper := (best_width (s:=s) (by omega)).2.1
  have hon := all k q s hk hq (by omega) hs (hshort.trans_le (window_le_period hper)) ht
  have hd := (reciprocal_data (q:=q) (by omega) hs).1
  have congr : 2^n ≡ v [MOD 3^(k+1)] := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left (k+1)).pow_right s) (hd.trans hv.symm)
  have clear (j : ℕ) (hj : j < k+1) : 2^n/3^j%3 ≠ 0 := by
    rw [digit_congr congr hj]; exact hlow j (by omega)
  exact (zero_above clear).mp ((count_zero_iff n).mp hon)

theorem residuals_from_parent (all : OMA.R_OeisA104320_conjecture_R1_H2_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro k s v hk hlarge hs hshort ht _ hv hlow
    exact necessary all hk (Or.inl rfl) hlarge hs hshort ht hv hlow
  · intro k s v hk hlarge hs hshort ht _ hv hlow
    exact necessary all hk (Or.inr rfl) hlarge hs hshort ht hv hlow

lemma sufficient_with_certificate
    (finite : ∀ s : ℕ, 4 ≤ s → s ≤ 100000 →
      ∃ v, (2^s*v ≡ 1 [MOD 3^34]) ∧ ∃ j < 34, v/3^j%3 = 0)
    (h1 : H1) (h2 : H2) : OMA.R_OeisA104320_conjecture_R1_H2_R1.H2 := by
  intro k q s hk hq hbase hs _ ht
  let n := 2*3^k*q-s
  obtain ⟨hx,hlen⟩ := reciprocal_data (q:=q) (by omega) hs
  have at_digit (j : ℕ) (hj : j ≤ k) (h : 2^n/3^j%3=0) : 0 < OeisA104320.a n := by
    apply (count_zero_iff _).mpr
    exact (zero_positions _).mpr ⟨j,(Nat.pow_le_pow_right (by decide) hj).trans hlen,h⟩
  by_cases hsmall : s ≤ 100000
  · obtain ⟨v,hv,j,hj,hd⟩ := finite s hbase hsmall
    have hc : 2^n ≡ v [MOD 3^34] := Nat.ModEq.cancel_left_of_coprime
      (((by decide : Nat.Coprime 3 2).pow_left 34).pow_right s)
      ((hx.of_dvd (pow_dvd_pow 3 (by omega : 34 ≤ k+1))).trans hv.symm)
    exact at_digit j (by omega) ((digit_congr hc hj).trans hd)
  obtain ⟨hm,hs3,hw⟩ := best_width (s:=s) (by omega)
  let m := Nat.clog 3 (2^s)
  by_cases hmany : 2^m+m ≤ k
  · have hh := window_count (s:=s) (m:=m) (n:=n) (k:=k) (t:=1) hm hs3 hw hx hlen
      (by simpa only [Nat.mul_one] using hmany)
    exact hh
  by_cases hlow : ∀ j ≤ k, 2^n/3^j%3 ≠ 0
  · let v := 2^n%3^(k+1)
    have hc : v ≡ 2^n [MOD 3^(k+1)] := Nat.mod_modEq _ _
    have hv : 2^s*v ≡ 1 [MOD 3^(k+1)] := (hc.mul_left _).trans hx
    have bounded : v < 3^(k+1) := Nat.mod_lt _ (by positivity)
    have cv (j : ℕ) (hj : j ≤ k) : v/3^j%3 ≠ 0 := by
      rw [digit_congr hc (by omega : j < k+1)]; exact hlow j hj
    apply (count_zero_iff _).mpr
    apply (zero_above (w:=k+1) (x:=2^n) (fun j hj => hlow j (by omega))).mpr
    rcases hq with rfl | rfl
    · exact h1 k s v hk (by omega) hs (by change k < 2^m+m;omega) ht bounded hv cv
    · exact h2 k s v hk (by omega) hs (by change k < 2^m+m;omega) ht bounded hv cv
  · push Not at hlow
    obtain ⟨j,hj,hd⟩ := hlow
    exact at_digit j hj hd

theorem main : H1 → H2 → OMA.R_OeisA104320_conjecture_R1_H2_R1.H2 :=
  sufficient_with_certificate finite_offsets

theorem residuals_iff : OMA.R_OeisA104320_conjecture_R1_H2_R1.H2 ↔ H1 ∧ H2 :=
  ⟨residuals_from_parent, fun h => main h.1 h.2⟩

end OMA.R_OeisA104320_conjecture_R1_H2_R1_H2_R1
