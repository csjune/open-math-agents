import OMAStatements.S_wp_proof_theoretic_ordinal

namespace WpPTO.S1

open Ordinal

/-! ### Cantor pairing and binary Veblen CNF notation up to Γ₀ -/

def cpair (a b : ℕ) : ℕ := (a + b) * (a + b + 1) / 2 + b

def triSum (s : ℕ) : ℕ := s * (s + 1) / 2

def cdiagAux : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k => if triSum (fuel + 1) ≤ k then fuel + 1 else cdiagAux fuel k

def cdiag (k : ℕ) : ℕ := cdiagAux k k

def cunpair (k : ℕ) : ℕ × ℕ :=
  let s := cdiag k
  let b := k - triSum s
  (s - b, b)

def mkPhi (a b : ℕ) : ℕ := 2 * cpair a b + 1
def mkAdd (a b : ℕ) : ℕ := 2 * cpair a b + 2

def vhead (t : ℕ) : ℕ :=
  if t = 0 then 0
  else if t % 2 = 1 then t
  else (cunpair ((t - 2) / 2)).1

def isPhi (t : ℕ) : Bool := t % 2 == 1

lemma triSum_mul_two (s : ℕ) : 2 * triSum s = s * (s + 1) := by
  unfold triSum
  have hev : 2 ∣ s * (s + 1) := by
    rcases Nat.even_or_odd s with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  exact Nat.mul_div_cancel' hev

lemma triSum_succ (s : ℕ) : triSum (s + 1) = triSum s + s + 1 := by
  have h1 := triSum_mul_two s
  have h2 := triSum_mul_two (s + 1)
  nlinarith

lemma cpair_mul_two (a b : ℕ) : 2 * cpair a b = (a + b) * (a + b + 1) + 2 * b := by
  unfold cpair
  have h := triSum_mul_two (a + b)
  unfold triSum at h
  omega

lemma cpair_lt_of_add_lt {a b c d : ℕ} (h : a + b < c + d) : cpair a b < cpair c d := by
  have h1 := cpair_mul_two a b
  have h2 := cpair_mul_two c d
  have h3 : (a + b + 1) * (a + b + 2) ≤ (c + d) * (c + d + 1) := by
    have : a + b + 1 ≤ c + d := h
    nlinarith
  nlinarith

lemma cpair_inj {a b c d : ℕ} (h : cpair a b = cpair c d) : a = c ∧ b = d := by
  have hs : a + b = c + d := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (cpair_lt_of_add_lt hlt).ne h
    · exact (cpair_lt_of_add_lt hgt).ne h.symm
  have h1 := cpair_mul_two a b
  have h2 := cpair_mul_two c d
  rw [h, hs] at h1
  omega

lemma le_cpair_left (a b : ℕ) : a ≤ cpair a b := by
  have h := cpair_mul_two a b; nlinarith

lemma le_cpair_right (a b : ℕ) : b ≤ cpair a b := by
  have h := cpair_mul_two a b; nlinarith

lemma cdiagAux_spec (fuel k : ℕ) (h : k < triSum (fuel + 1)) :
    triSum (cdiagAux fuel k) ≤ k ∧ k < triSum (cdiagAux fuel k + 1) := by
  induction fuel with
  | zero => simp only [cdiagAux, triSum] at h ⊢; omega
  | succ f ih =>
    simp only [cdiagAux]
    split_ifs with hle
    · exact ⟨hle, h⟩
    · exact ih (by omega)

lemma cdiag_spec (k : ℕ) : triSum (cdiag k) ≤ k ∧ k < triSum (cdiag k + 1) := by
  apply cdiagAux_spec k k
  have h := triSum_mul_two (k + 1); nlinarith

lemma cpair_cunpair (k : ℕ) : cpair (cunpair k).1 (cunpair k).2 = k := by
  obtain ⟨h1, h2⟩ := cdiag_spec k
  have hsucc := triSum_succ (cdiag k)
  unfold cunpair cpair; dsimp only
  have hb : k - triSum (cdiag k) ≤ cdiag k := by omega
  rw [Nat.sub_add_cancel hb]
  change triSum (cdiag k) + (k - triSum (cdiag k)) = k
  omega

lemma cunpair_cpair (a b : ℕ) : cunpair (cpair a b) = (a, b) := by
  obtain ⟨h1, h2⟩ := cpair_inj (cpair_cunpair (cpair a b))
  exact Prod.ext h1 h2

lemma cunpair_fst_le (k : ℕ) : (cunpair k).1 ≤ k := by
  have := le_cpair_left (cunpair k).1 (cunpair k).2; rwa [cpair_cunpair] at this

lemma cunpair_snd_le (k : ℕ) : (cunpair k).2 ≤ k := by
  have := le_cpair_right (cunpair k).1 (cunpair k).2; rwa [cpair_cunpair] at this

lemma lt_mkPhi_left (a b : ℕ) : a < mkPhi a b := by
  have := le_cpair_left a b; unfold mkPhi; omega

lemma lt_mkPhi_right (a b : ℕ) : b < mkPhi a b := by
  have := le_cpair_right a b; unfold mkPhi; omega

lemma lt_mkAdd_left (a b : ℕ) : a < mkAdd a b := by
  have := le_cpair_left a b; unfold mkAdd; omega

lemma lt_mkAdd_right (a b : ℕ) : b < mkAdd a b := by
  have := le_cpair_right a b; unfold mkAdd; omega

lemma add_lt_mkAdd (a b : ℕ) : a + b < mkAdd a b := by
  unfold mkAdd; have := cpair_mul_two a b; nlinarith

def vlt (x y : ℕ) : Bool :=
  if x = 0 then y != 0
  else if y = 0 then false
  else if x % 2 = 1 then
    let p := cunpair ((x - 1) / 2)
    let a := p.1; let b := p.2
    if y % 2 = 1 then
      let q := cunpair ((y - 1) / 2)
      let c := q.1; let d := q.2
      (vlt a c && vlt b y) || (a == c && vlt b d) || (vlt c a && vlt x d)
    else
      let q := cunpair ((y - 2) / 2)
      let c := q.1
      vlt x c || x == c
  else
    let p := cunpair ((x - 2) / 2)
    let a := p.1; let b := p.2
    if y % 2 = 1 then
      vlt a y
    else
      let q := cunpair ((y - 2) / 2)
      let c := q.1; let d := q.2
      vlt a c || (a == c && vlt b d)
termination_by x + y
decreasing_by
  all_goals
    have := cunpair_fst_le ((x - 1) / 2)
    have := cunpair_snd_le ((x - 1) / 2)
    have := cunpair_fst_le ((y - 1) / 2)
    have := cunpair_snd_le ((y - 1) / 2)
    have := cunpair_fst_le ((x - 2) / 2)
    have := cunpair_snd_le ((x - 2) / 2)
    have := cunpair_fst_le ((y - 2) / 2)
    have := cunpair_snd_le ((y - 2) / 2)
    omega

def vnf (t : ℕ) : Bool :=
  if t = 0 then true
  else if t % 2 = 1 then
    let p := cunpair ((t - 1) / 2)
    let a := p.1; let b := p.2
    vnf a && vnf b &&
      if b % 2 = 1 then
        let q := cunpair ((b - 1) / 2)
        !vlt a q.1
      else true
  else
    let p := cunpair ((t - 2) / 2)
    let a := p.1; let b := p.2
    vnf a && vnf b && isPhi a && (b != 0) && !vlt a (vhead b)
termination_by t
decreasing_by
  all_goals
    have := cunpair_fst_le ((t - 1) / 2)
    have := cunpair_snd_le ((t - 1) / 2)
    have := cunpair_fst_le ((t - 2) / 2)
    have := cunpair_snd_le ((t - 2) / 2)
    omega

noncomputable def veval (t : ℕ) : Ordinal.{0} :=
  if t = 0 then 0
  else if t % 2 = 1 then
    let p := cunpair ((t - 1) / 2)
    Ordinal.veblen (veval p.1) (veval p.2)
  else
    let p := cunpair ((t - 2) / 2)
    veval p.1 + veval p.2
termination_by t
decreasing_by
  all_goals
    have := cunpair_fst_le ((t - 1) / 2)
    have := cunpair_snd_le ((t - 1) / 2)
    have := cunpair_fst_le ((t - 2) / 2)
    have := cunpair_snd_le ((t - 2) / 2)
    omega

/-- Total ordering on `ℕ`: non-NF codes at bottom (`<`), NF codes in middle (`vlt`), `0` on top. -/
def rVeblenTop (x y : ℕ) : Prop :=
  match x, y with
  | 0, _ => False
  | _ + 1, 0 => True
  | a + 1, b + 1 =>
    if vnf a = true then
      vnf b = true ∧ vlt a b = true
    else
      vnf b = true ∨ a < b

lemma veval_zero : veval 0 = 0 := by rw [veval]; simp

lemma veval_mkPhi (a b : ℕ) : veval (mkPhi a b) = Ordinal.veblen (veval a) (veval b) := by
  rw [veval]; unfold mkPhi
  have h2 : (2 * cpair a b + 1) % 2 = 1 := by omega
  simp [h2, cunpair_cpair]

lemma veval_mkAdd (a b : ℕ) : veval (mkAdd a b) = veval a + veval b := by
  rw [veval]; unfold mkAdd
  simp [cunpair_cpair]

lemma vterm_cases (t : ℕ) :
    t = 0 ∨ (∃ a b, t = mkPhi a b) ∨ (∃ a b, t = mkAdd a b) := by
  rcases eq_or_ne t 0 with rfl | h0
  · exact Or.inl rfl
  · by_cases hodd : t % 2 = 1
    · refine Or.inr (Or.inl ⟨(cunpair ((t - 1) / 2)).1, (cunpair ((t - 1) / 2)).2, ?_⟩)
      unfold mkPhi; rw [cpair_cunpair]; omega
    · refine Or.inr (Or.inr ⟨(cunpair ((t - 2) / 2)).1, (cunpair ((t - 2) / 2)).2, ?_⟩)
      unfold mkAdd; rw [cpair_cunpair]; omega

lemma vnf_zero : vnf 0 = true := by rw [vnf]; simp

lemma vnf_mkPhi (a b : ℕ) :
    vnf (mkPhi a b) = (vnf a && vnf b &&
      if b % 2 = 1 then !vlt a (cunpair ((b - 1) / 2)).1 else true) := by
  rw [vnf]; unfold mkPhi
  have h2 : (2 * cpair a b + 1) % 2 = 1 := by omega
  simp [h2, cunpair_cpair]

lemma vnf_mkAdd (a b : ℕ) :
    vnf (mkAdd a b) = (vnf a && vnf b && isPhi a && (b != 0) && !vlt a (vhead b)) := by
  rw [vnf]; unfold mkAdd
  simp [cunpair_cpair]

lemma vlt_zero_left (y : ℕ) : vlt 0 y = (y != 0) := by rw [vlt]; simp

lemma vlt_zero_right (x : ℕ) : vlt x 0 = false := by
  rw [vlt]; split_ifs <;> simp_all

lemma vlt_mkPhi_mkPhi (a b c d : ℕ) :
    vlt (mkPhi a b) (mkPhi c d) =
      ((vlt a c && vlt b (mkPhi c d)) || (a == c && vlt b d) || (vlt c a && vlt (mkPhi a b) d)) := by
  conv_lhs => rw [vlt]
  have h1 : mkPhi a b ≠ 0 := by unfold mkPhi; omega
  have h2 : mkPhi c d ≠ 0 := by unfold mkPhi; omega
  have h3 : mkPhi a b % 2 = 1 := by unfold mkPhi; omega
  have h4 : mkPhi c d % 2 = 1 := by unfold mkPhi; omega
  have h5 : (mkPhi a b - 1) / 2 = cpair a b := by unfold mkPhi; omega
  have h6 : (mkPhi c d - 1) / 2 = cpair c d := by unfold mkPhi; omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, cunpair_cpair]

lemma vlt_mkPhi_mkAdd (a b c d : ℕ) :
    vlt (mkPhi a b) (mkAdd c d) = (vlt (mkPhi a b) c || (mkPhi a b == c)) := by
  conv_lhs => rw [vlt]
  have h1 : mkPhi a b ≠ 0 := by unfold mkPhi; omega
  have h2 : mkAdd c d ≠ 0 := by unfold mkAdd; omega
  have h3 : mkPhi a b % 2 = 1 := by unfold mkPhi; omega
  have h4 : mkAdd c d % 2 ≠ 1 := by unfold mkAdd; omega
  have h6 : (mkAdd c d - 2) / 2 = cpair c d := by unfold mkAdd; omega
  simp only [h1, h2, h3, h4, h6, ↓reduceIte, cunpair_cpair]

lemma vlt_mkAdd_mkPhi (a b c d : ℕ) :
    vlt (mkAdd a b) (mkPhi c d) = vlt a (mkPhi c d) := by
  conv_lhs => rw [vlt]
  have h1 : mkAdd a b ≠ 0 := by unfold mkAdd; omega
  have h2 : mkPhi c d ≠ 0 := by unfold mkPhi; omega
  have h3 : mkAdd a b % 2 ≠ 1 := by unfold mkAdd; omega
  have h4 : mkPhi c d % 2 = 1 := by unfold mkPhi; omega
  have h5 : (mkAdd a b - 2) / 2 = cpair a b := by unfold mkAdd; omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte, cunpair_cpair]

lemma vlt_mkAdd_mkAdd (a b c d : ℕ) :
    vlt (mkAdd a b) (mkAdd c d) = (vlt a c || (a == c && vlt b d)) := by
  conv_lhs => rw [vlt]
  have h1 : mkAdd a b ≠ 0 := by unfold mkAdd; omega
  have h2 : mkAdd c d ≠ 0 := by unfold mkAdd; omega
  have h3 : mkAdd a b % 2 ≠ 1 := by unfold mkAdd; omega
  have h4 : mkAdd c d % 2 ≠ 1 := by unfold mkAdd; omega
  have h5 : (mkAdd a b - 2) / 2 = cpair a b := by unfold mkAdd; omega
  have h6 : (mkAdd c d - 2) / 2 = cpair c d := by unfold mkAdd; omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, cunpair_cpair]

lemma vhead_mkPhi (a b : ℕ) : vhead (mkPhi a b) = mkPhi a b := by
  unfold vhead mkPhi; split_ifs <;> omega

lemma vhead_mkAdd (a b : ℕ) : vhead (mkAdd a b) = a := by
  unfold vhead mkAdd; simp [cunpair_cpair]

lemma vhead_le_self (t : ℕ) : vhead t ≤ t := by
  rcases vterm_cases t with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · simp [vhead]
  · rw [vhead_mkPhi]
  · rw [vhead_mkAdd]; exact (lt_mkAdd_left a b).le

lemma vhead_vnf {t : ℕ} (ht : vnf t = true) : vnf (vhead t) = true := by
  rcases vterm_cases t with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · simpa [vhead] using ht
  · simpa [vhead_mkPhi] using ht
  · rw [vhead_mkAdd]; rw [vnf_mkAdd] at ht; simp_all

lemma isPhi_iff (t : ℕ) : isPhi t = true ↔ ∃ a b, t = mkPhi a b := by
  unfold isPhi
  constructor
  · intro h
    have h1 : t % 2 = 1 := by simpa using h
    refine ⟨(cunpair ((t - 1) / 2)).1, (cunpair ((t - 1) / 2)).2, ?_⟩
    unfold mkPhi; rw [cpair_cunpair]; omega
  · rintro ⟨a, b, rfl⟩
    unfold mkPhi; simp

lemma veval_pos_of_vnf {t : ℕ} (hnf : vnf t = true) (ht : t ≠ 0) : 0 < veval t := by
  rcases vterm_cases t with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · exact absurd rfl ht
  · rw [veval_mkPhi]; exact Ordinal.veblen_pos
  · rw [vnf_mkAdd] at hnf
    simp only [Bool.and_eq_true] at hnf
    obtain ⟨c, d, rfl⟩ := (isPhi_iff a).mp hnf.1.1.2
    rw [veval_mkAdd, veval_mkPhi]
    exact lt_of_lt_of_le Ordinal.veblen_pos le_self_add

lemma isPrincipal_veblen (o a : Ordinal) : IsPrincipal (· + ·) (Ordinal.veblen o a) := by
  obtain ⟨x, hx⟩ := Ordinal.veblen_mem_range_opow o a
  rw [← hx]
  exact Ordinal.isPrincipal_add_omega0_opow x

lemma veval_mkPhi_principal (a b : ℕ) : IsPrincipal (· + ·) (veval (mkPhi a b)) := by
  rw [veval_mkPhi]; exact isPrincipal_veblen _ _

lemma veval_head_le (t : ℕ) : veval (vhead t) ≤ veval t := by
  rcases vterm_cases t with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · simp [vhead]
  · simp [vhead_mkPhi]
  · simp [vhead_mkAdd, veval_mkAdd]

lemma ord_add_lt_add_left {a b c : Ordinal} (h : b < c) : a + b < a + c :=
  add_lt_add_iff_left a |>.mpr h

lemma ord_lt_add_right {a b : Ordinal} (hb : 0 < b) : a < a + b := by
  simpa using ord_add_lt_add_left (a := a) hb

private lemma eval_lt_of_head_lt_aux {bound : ℕ}
    (ih : ∀ m < bound, ∀ u v, u + v ≤ m → vnf u = true → vnf v = true →
      (vlt u v = true ↔ veval u < veval v) ∧ (u = v ↔ veval u = veval v))
    {z c d : ℕ} (hz : z ≤ bound) (hznf : vnf z = true)
    (hhead : veval (vhead z) < veval (mkPhi c d)) : veval z < veval (mkPhi c d) := by
  induction z using Nat.strong_induction_on with
  | h z ihz =>
    rcases vterm_cases z with rfl | ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩
    · rw [veval_zero, veval_mkPhi]; exact Ordinal.veblen_pos
    · simpa [vhead_mkPhi] using hhead
    · rw [vhead_mkAdd] at hhead
      rw [vnf_mkAdd] at hznf
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hznf
      have huv := add_lt_mkAdd u v
      have hvh_le := vhead_le_self v
      have hcmp := ih (u + vhead v) (by omega) u (vhead v) le_rfl hznf.1.1.1.1 (vhead_vnf hznf.1.1.1.2)
      have hle_u : veval (vhead v) ≤ veval u :=
        le_of_not_gt (by rw [← hcmp.1]; simp [hznf.2])
      have hv_lt := ihz v (lt_mkAdd_right u v) ((lt_mkAdd_right u v).le.trans hz)
        hznf.1.1.1.2 (lt_of_le_of_lt hle_u hhead)
      rw [veval_mkAdd]
      exact (veval_mkPhi_principal c d) hhead hv_lt

private lemma not_principal_mkAdd_aux {bound : ℕ}
    (ih : ∀ m < bound, ∀ x y, x + y ≤ m → vnf x = true → vnf y = true →
      (vlt x y = true ↔ veval x < veval y) ∧ (x = y ↔ veval x = veval y))
    {u v : ℕ} (hlt : mkAdd u v ≤ bound) (hnf : vnf (mkAdd u v) = true) :
    ¬ IsPrincipal (· + ·) (veval (mkAdd u v)) := by
  intro hpr
  rw [vnf_mkAdd] at hnf
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hnf
  have huv := add_lt_mkAdd u v
  have hvh_le := vhead_le_self v
  have hcmp := ih (u + vhead v) (by omega) u (vhead v) le_rfl hnf.1.1.1.1 (vhead_vnf hnf.1.1.1.2)
  have hle_u : veval (vhead v) ≤ veval u :=
    le_of_not_gt (by rw [← hcmp.1]; simp [hnf.2])
  obtain ⟨u1, u2, rfl⟩ := (isPhi_iff u).mp hnf.1.1.2
  have hv_pos : 0 < veval v := veval_pos_of_vnf hnf.1.1.1.2 hnf.1.2
  have hu_lt : veval (mkPhi u1 u2) < veval (mkPhi u1 u2) + veval v := ord_lt_add_right hv_pos
  have hv_lt_add : ∀ w, w ≤ v → vnf w = true →
      (w ≠ 0 → veval (vhead w) ≤ veval (mkPhi u1 u2)) →
      veval w < veval (mkPhi u1 u2) + veval w := by
    intro w
    induction w using Nat.strong_induction_on with
    | h w ihw =>
      intro hwv hwnf hwh
      rcases vterm_cases w with rfl | ⟨p, q, rfl⟩ | ⟨p, q, rfl⟩
      · rw [veval_zero, add_zero, veval_mkPhi]; exact Ordinal.veblen_pos
      · have hle : veval (mkPhi p q) ≤ veval (mkPhi u1 u2) := by
          simpa [vhead_mkPhi] using hwh (by unfold mkPhi; omega)
        rcases lt_or_eq_of_le hle with hlt' | heq'
        · exact lt_of_lt_of_le hlt' le_self_add
        · rw [heq']; exact ord_lt_add_right (by rw [veval_mkPhi]; exact Ordinal.veblen_pos)
      · have hwnf' := hwnf
        rw [vnf_mkAdd] at hwnf
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hwnf
        have hle_p : veval p ≤ veval (mkPhi u1 u2) := by
          simpa [vhead_mkAdd] using hwh (by unfold mkAdd; omega)
        rcases lt_or_eq_of_le hle_p with hlt' | heq'
        · have hlt_u : veval (mkAdd p q) < veval (mkPhi u1 u2) :=
            eval_lt_of_head_lt_aux ih (hwv.trans ((lt_mkAdd_right _ _).le.trans hlt))
              hwnf' (by simpa [vhead_mkAdd] using hlt')
          exact lt_of_lt_of_le hlt_u le_self_add
        · have hpq := add_lt_mkAdd p q
          have hqvh := vhead_le_self q
          have hcmpq := ih (p + vhead q) (by have := lt_mkAdd_right (mkPhi u1 u2) v; omega)
            p (vhead q) le_rfl hwnf.1.1.1.1 (vhead_vnf hwnf.1.1.1.2)
          have hle_qp : veval (vhead q) ≤ veval p :=
            le_of_not_gt (by rw [← hcmpq.1]; simp [hwnf.2])
          have hq_lt := ihw q (lt_mkAdd_right p q) ((lt_mkAdd_right p q).le.trans hwv)
            hwnf.1.1.1.2 (fun _ => hle_qp.trans hle_p)
          rw [veval_mkAdd, heq']
          exact ord_add_lt_add_left hq_lt
  have hv_lt : veval v < veval (mkPhi u1 u2) + veval v :=
    hv_lt_add v le_rfl hnf.1.1.1.2 (fun _ => hle_u)
  rw [veval_mkAdd] at hpr
  exact (hpr hu_lt hv_lt).false

/-- Simultaneous correctness of `vlt` and injectivity of `veval` on normal-form terms. -/
lemma vlt_and_veval_correct :
    ∀ n x y : ℕ, x + y ≤ n → vnf x = true → vnf y = true →
      (vlt x y = true ↔ veval x < veval y) ∧ (x = y ↔ veval x = veval y) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y hxy hx hy
    rcases vterm_cases x with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rcases vterm_cases y with rfl | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩
      · simp [vlt_zero_left, veval_zero]
      · have hpos : 0 < veval (mkPhi c d) := veval_pos_of_vnf hy (by unfold mkPhi; omega)
        have hne : mkPhi c d ≠ 0 := by unfold mkPhi; omega
        simp [vlt_zero_left, veval_zero, hpos, hpos.ne, hne, hne.symm]
      · have hpos : 0 < veval (mkAdd c d) := veval_pos_of_vnf hy (by unfold mkAdd; omega)
        have hne : mkAdd c d ≠ 0 := by unfold mkAdd; omega
        simp [vlt_zero_left, veval_zero, hpos, hpos.ne, hne, hne.symm]
    · have ha_lt := lt_mkPhi_left a b
      have hb_lt := lt_mkPhi_right a b
      have hx' := hx
      rw [vnf_mkPhi] at hx
      simp only [Bool.and_eq_true] at hx
      rcases vterm_cases y with rfl | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩
      · have hpos : 0 < veval (mkPhi a b) := by rw [veval_mkPhi]; exact Ordinal.veblen_pos
        have hne : mkPhi a b ≠ 0 := by unfold mkPhi; omega
        simp [vlt_zero_right, veval_zero, hpos.not_gt, hpos.ne', hne]
      · have hc_lt := lt_mkPhi_left c d
        have hd_lt := lt_mkPhi_right c d
        have hy' := hy
        rw [vnf_mkPhi] at hy
        simp only [Bool.and_eq_true] at hy
        have h_ac := ih (a + c) (by omega) a c le_rfl hx.1.1 hy.1.1
        have h_ca := ih (c + a) (by omega) c a le_rfl hy.1.1 hx.1.1
        have h_bd := ih (b + d) (by omega) b d le_rfl hx.1.2 hy.1.2
        have h_by := ih (b + mkPhi c d) (by omega) b (mkPhi c d) le_rfl hx.1.2 hy'
        have h_xd := ih (mkPhi a b + d) (by omega) (mkPhi a b) d le_rfl hx' hy.1.2
        constructor
        · rw [vlt_mkPhi_mkPhi, veval_mkPhi, veval_mkPhi, Ordinal.veblen_lt_veblen_iff]
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rw [h_ac.1, h_ca.1, h_bd.1, h_ac.2, ← veval_mkPhi c d, h_by.1, ← veval_mkPhi a b, h_xd.1]
          exact ⟨fun h => by rcases h with (h1 | h2) | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3),
                 fun h => by rcases h with h1 | h2 | h3; exact Or.inl (Or.inr h1); exact Or.inl (Or.inl h2); exact Or.inr h3⟩
        · refine ⟨fun h => h ▸ rfl, fun heq => ?_⟩
          rw [veval_mkPhi, veval_mkPhi, Ordinal.veblen_eq_veblen_iff] at heq
          rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [← h_ac.2] at h1; rw [← h_bd.2] at h2; rw [h1, h2]
          · rw [← veval_mkPhi c d, ← h_by.2] at h2
            subst h2
            have hmod : mkPhi c d % 2 = 1 := by unfold mkPhi; omega
            have hdiv : (mkPhi c d - 1) / 2 = cpair c d := by unfold mkPhi; omega
            have hnx := hx.2
            simp only [hmod, ↓reduceIte, hdiv, cunpair_cpair, Bool.not_eq_true'] at hnx
            rw [← h_ac.1] at h1
            simp [hnx] at h1
          · rw [← veval_mkPhi a b, ← h_xd.2] at h2
            subst h2
            have hmod : mkPhi a b % 2 = 1 := by unfold mkPhi; omega
            have hdiv : (mkPhi a b - 1) / 2 = cpair a b := by unfold mkPhi; omega
            have hny := hy.2
            simp only [hmod, ↓reduceIte, hdiv, cunpair_cpair, Bool.not_eq_true'] at hny
            rw [← h_ca.1] at h1
            simp [hny] at h1
      · have hc_lt := lt_mkAdd_left c d
        have hy' := hy
        rw [vnf_mkAdd] at hy
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hy
        have h_xc := ih (mkPhi a b + c) (by omega) (mkPhi a b) c le_rfl hx' hy.1.1.1.1
        have hne_code : mkPhi a b ≠ mkAdd c d := by unfold mkPhi mkAdd; omega
        have hne_eval : veval (mkPhi a b) ≠ veval (mkAdd c d) := fun h =>
          not_principal_mkAdd_aux ih (by omega) hy' (h ▸ veval_mkPhi_principal a b)
        constructor
        · rw [vlt_mkPhi_mkAdd]
          simp only [Bool.or_eq_true, beq_iff_eq]
          rw [h_xc.1, h_xc.2]
          constructor
          · intro h
            rw [veval_mkAdd]
            have hd_pos : 0 < veval d := veval_pos_of_vnf hy.1.1.1.2 hy.1.2
            rcases h with hlt | heq
            · exact lt_of_lt_of_le hlt le_self_add
            · rw [heq]; exact ord_lt_add_right hd_pos
          · intro hlt
            by_contra hnot
            push Not at hnot
            have hcx : veval c < veval (mkPhi a b) :=
              lt_of_le_of_ne hnot.1 (Ne.symm hnot.2)
            have hadd_lt : veval (mkAdd c d) < veval (mkPhi a b) :=
              eval_lt_of_head_lt_aux ih (by omega) hy' (by simpa [vhead_mkAdd] using hcx)
            exact lt_asymm hlt hadd_lt
        · exact ⟨fun h => absurd h hne_code, fun h => absurd h hne_eval⟩
    · have ha_lt := lt_mkAdd_left a b
      have hb_lt := lt_mkAdd_right a b
      have hx' := hx
      rw [vnf_mkAdd] at hx
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hx
      rcases vterm_cases y with rfl | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩
      · have hpos : 0 < veval (mkAdd a b) := veval_pos_of_vnf hx' (by unfold mkAdd; omega)
        have hne : mkAdd a b ≠ 0 := by unfold mkAdd; omega
        simp [vlt_zero_right, veval_zero, hpos.not_gt, hpos.ne', hne]
      · have h_ay := ih (a + mkPhi c d) (by omega) a (mkPhi c d) le_rfl hx.1.1.1.1 hy
        have hne_code : mkAdd a b ≠ mkPhi c d := by unfold mkPhi mkAdd; omega
        have hne_eval : veval (mkAdd a b) ≠ veval (mkPhi c d) := fun h =>
          not_principal_mkAdd_aux ih (by omega) hx' (h.symm ▸ veval_mkPhi_principal c d)
        constructor
        · rw [vlt_mkAdd_mkPhi, h_ay.1]
          constructor
          · intro hlt
            exact eval_lt_of_head_lt_aux ih (by omega) hx' (by simpa [vhead_mkAdd] using hlt)
          · intro hlt
            rw [veval_mkAdd] at hlt
            have hb_pos : 0 < veval b := veval_pos_of_vnf hx.1.1.1.2 hx.1.2
            exact lt_trans (ord_lt_add_right hb_pos) hlt
        · exact ⟨fun h => absurd h hne_code, fun h => absurd h hne_eval⟩
      · have hc_lt := lt_mkAdd_left c d
        have hd_lt := lt_mkAdd_right c d
        have hy' := hy
        rw [vnf_mkAdd] at hy
        simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hy
        have h_ac := ih (a + c) (by omega) a c le_rfl hx.1.1.1.1 hy.1.1.1.1
        have h_bd := ih (b + d) (by omega) b d le_rfl hx.1.1.1.2 hy.1.1.1.2
        obtain ⟨a1, a2, rfl⟩ := (isPhi_iff a).mp hx.1.1.2
        obtain ⟨c1, c2, rfl⟩ := (isPhi_iff c).mp hy.1.1.2
        constructor
        · rw [vlt_mkAdd_mkAdd]
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rw [h_ac.1, h_ac.2, h_bd.1]
          constructor
          · rintro (hlt | ⟨heq, hbd⟩)
            · have hx_lt_c : veval (mkAdd (mkPhi a1 a2) b) < veval (mkPhi c1 c2) :=
                eval_lt_of_head_lt_aux ih (by omega) hx' (by simpa [vhead_mkAdd] using hlt)
              rw [veval_mkAdd (mkPhi c1 c2) d]
              exact lt_of_lt_of_le hx_lt_c le_self_add
            · rw [veval_mkAdd, veval_mkAdd, heq]
              exact ord_add_lt_add_left hbd
          · intro hlt
            rcases lt_trichotomy (veval (mkPhi a1 a2)) (veval (mkPhi c1 c2)) with h1 | h1 | h1
            · exact Or.inl h1
            · rw [veval_mkAdd, veval_mkAdd, h1, add_lt_add_iff_left] at hlt
              exact Or.inr ⟨h1, hlt⟩
            · have hy_lt_a : veval (mkAdd (mkPhi c1 c2) d) < veval (mkPhi a1 a2) :=
                eval_lt_of_head_lt_aux ih (by omega) hy' (by simpa [vhead_mkAdd] using h1)
              have hlt' : veval (mkAdd (mkPhi c1 c2) d) < veval (mkAdd (mkPhi a1 a2) b) := by
                rw [veval_mkAdd (mkPhi a1 a2) b]
                exact lt_of_lt_of_le hy_lt_a le_self_add
              exact (lt_asymm hlt hlt').elim
        · refine ⟨fun h => h ▸ rfl, fun heq => ?_⟩
          rcases lt_trichotomy (veval (mkPhi a1 a2)) (veval (mkPhi c1 c2)) with h1 | h1 | h1
          · have hx_lt_c : veval (mkAdd (mkPhi a1 a2) b) < veval (mkPhi c1 c2) :=
              eval_lt_of_head_lt_aux ih (by omega) hx' (by simpa [vhead_mkAdd] using h1)
            have hlt' : veval (mkAdd (mkPhi a1 a2) b) < veval (mkAdd (mkPhi c1 c2) d) := by
              rw [veval_mkAdd (mkPhi c1 c2) d]
              exact lt_of_lt_of_le hx_lt_c le_self_add
            exact absurd heq hlt'.ne
          · have heq_ac : mkPhi a1 a2 = mkPhi c1 c2 := h_ac.2.mpr h1
            rw [veval_mkAdd, veval_mkAdd, h1] at heq
            have heq_bd : b = d := h_bd.2.mpr (add_left_cancel heq)
            rw [heq_ac, heq_bd]
          · have hy_lt_a : veval (mkAdd (mkPhi c1 c2) d) < veval (mkPhi a1 a2) :=
              eval_lt_of_head_lt_aux ih (by omega) hy' (by simpa [vhead_mkAdd] using h1)
            have hlt' : veval (mkAdd (mkPhi c1 c2) d) < veval (mkAdd (mkPhi a1 a2) b) := by
              rw [veval_mkAdd (mkPhi a1 a2) b]
              exact lt_of_lt_of_le hy_lt_a le_self_add
            exact absurd heq.symm hlt'.ne

lemma vlt_iff_veval_lt {x y : ℕ} (hx : vnf x = true) (hy : vnf y = true) :
    vlt x y = true ↔ veval x < veval y :=
  (vlt_and_veval_correct (x + y) x y le_rfl hx hy).1

lemma veval_inj_on_vnf {x y : ℕ} (hx : vnf x = true) (hy : vnf y = true)
    (h : veval x = veval y) : x = y :=
  (vlt_and_veval_correct (x + y) x y le_rfl hx hy).2.mpr h

lemma veval_surj_lt_gamma0 : ∀ α : Ordinal.{0}, α < Γ₀ → ∃ t : ℕ, vnf t = true ∧ veval t = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    rcases eq_or_ne α 0 with rfl | h0
    · exact ⟨0, vnf_zero, veval_zero⟩
    · let e := Ordinal.log ω α
      have hω1 : (1 : Ordinal) < ω := Ordinal.one_lt_omega0
      have hpe_le : ω ^ e ≤ α := Ordinal.opow_log_le_self ω h0
      have hpe_lt_g0 : ω ^ e < Γ₀ := lt_of_le_of_lt hpe_le hα
      have hrep_pe : ∃ p : ℕ, vnf p = true ∧ isPhi p = true ∧ veval p = ω ^ e := by
        let a := Ordinal.invVeblen₁ e
        let b := Ordinal.invVeblen₂ e
        have hab : Ordinal.veblen a b = ω ^ e := Ordinal.veblen_invVeblen₁_invVeblen₂ e
        have ha_lt : a < ω ^ e := by
          by_contra hge
          push Not at hge
          have h1 : Ordinal.veblen (ω ^ e) 0 ≤ Ordinal.veblen a b :=
            (Ordinal.veblen_left_monotone 0 hge).trans (Ordinal.veblen_le_veblen_iff_right.mpr zero_le)
          rw [hab] at h1
          exact (Ordinal.gamma_zero_le_of_veblen_le h1).not_gt hpe_lt_g0
        have hb_lt : b < ω ^ e := Ordinal.invVeblen₂_lt e
        obtain ⟨ta, htanf, hta⟩ := ih a (lt_of_lt_of_le ha_lt hpe_le) (lt_trans ha_lt hpe_lt_g0)
        obtain ⟨tb, htbnf, htb⟩ := ih b (lt_of_lt_of_le hb_lt hpe_le) (lt_trans hb_lt hpe_lt_g0)
        refine ⟨mkPhi ta tb, ?_, (isPhi_iff _).mpr ⟨ta, tb, rfl⟩, by rw [veval_mkPhi, hta, htb, hab]⟩
        rw [vnf_mkPhi]
        simp only [htanf, htbnf, Bool.true_and]
        split_ifs with hmod
        · rw [Bool.not_eq_true', Bool.eq_false_iff]
          intro hv
          have htb_phi : tb = mkPhi (cunpair ((tb - 1) / 2)).1 (cunpair ((tb - 1) / 2)).2 := by
            unfold mkPhi; rw [cpair_cunpair]; omega
          set c := (cunpair ((tb - 1) / 2)).1
          set d := (cunpair ((tb - 1) / 2)).2
          have hcnf : vnf c = true := by
            rw [htb_phi, vnf_mkPhi] at htbnf; simp_all
          have hlt_ac : veval ta < veval c := (vlt_iff_veval_lt htanf hcnf).mp hv
          have hveb : Ordinal.veblen a b = b := by
            rw [← hta, ← htb, htb_phi, veval_mkPhi]
            exact Ordinal.veblen_veblen_of_lt hlt_ac (veval d)
          rw [hab] at hveb
          exact hb_lt.ne hveb.symm
        · rfl
      obtain ⟨p, hpnf, hpphi, hpeval⟩ := hrep_pe
      rcases eq_or_lt_of_le hpe_le with heq | hlt_pe
      · exact ⟨p, hpnf, hpeval.trans heq⟩
      · let r := α - ω ^ e
        have hr_add : ω ^ e + r = α := Ordinal.add_sub_cancel_of_le hpe_le
        have hr_ne : r ≠ 0 := by
          intro hr0; rw [hr0, add_zero] at hr_add; exact hlt_pe.ne hr_add
        have hr_lt : r < α := (Ordinal.isLeast_sub_lt_omega0_opow_log h0).1
        obtain ⟨tr, htrnf, htr⟩ := ih r hr_lt (lt_trans hr_lt hα)
        have htr_ne : tr ≠ 0 := by
          intro htr0; subst htr0; rw [veval_zero] at htr; exact hr_ne htr.symm
        have hhead_le : veval (vhead tr) ≤ veval p := by
          have h1 : veval (vhead tr) ≤ r := by rw [← htr]; exact veval_head_le tr
          have h2 : r < ω ^ Order.succ e :=
            lt_trans hr_lt (Ordinal.lt_opow_succ_log_self hω1 α)
          have hvh_phi : isPhi (vhead tr) = true := by
            rcases vterm_cases tr with rfl | ⟨u, v, rfl⟩ | ⟨u, v, rfl⟩
            · exact absurd rfl htr_ne
            · rw [vhead_mkPhi]; exact (isPhi_iff _).mpr ⟨u, v, rfl⟩
            · rw [vhead_mkAdd]; rw [vnf_mkAdd] at htrnf; simp_all
          obtain ⟨u, v, huv⟩ := (isPhi_iff _).mp hvh_phi
          rw [huv, veval_mkPhi] at h1 ⊢
          obtain ⟨f, hf⟩ := Ordinal.veblen_mem_range_opow (veval u) (veval v)
          rw [← hf] at h1 ⊢
          have hf_lt : f < Order.succ e := by
            have hlt' : ω ^ f < ω ^ Order.succ e := lt_of_le_of_lt h1 h2
            rwa [Ordinal.opow_lt_opow_iff_right hω1] at hlt'
          have hf_le : f ≤ e := Order.le_of_lt_succ hf_lt
          rw [hpeval]
          exact Ordinal.opow_le_opow_right Ordinal.omega0_pos hf_le
        refine ⟨mkAdd p tr, ?_, by rw [veval_mkAdd, hpeval, htr, hr_add]⟩
        rw [vnf_mkAdd]
        simp only [hpnf, htrnf, hpphi, Bool.true_and, bne_iff_ne, Bool.and_eq_true,
          Bool.not_eq_true', Bool.eq_false_iff]
        refine ⟨htr_ne, fun hv => ?_⟩
        exact ((vlt_iff_veval_lt hpnf (vhead_vnf htrnf)).mp hv).not_ge hhead_le

lemma isWellOrder_rVeblenTop : IsWellOrder ℕ rVeblenTop := by
  have htr : IsTrans ℕ rVeblenTop := ⟨by
    intro a b c hab hbc
    cases a with
    | zero => exact hab.elim
    | succ a =>
      cases b with
      | zero => exact hbc.elim
      | succ b =>
        cases c with
        | zero => trivial
        | succ c =>
          dsimp only [rVeblenTop] at hab hbc ⊢
          split_ifs at hab ⊢ with ha
          · obtain ⟨hb, hlt1⟩ := hab
            simp only [hb, ↓reduceIte] at hbc
            obtain ⟨hc, hlt2⟩ := hbc
            refine ⟨hc, (vlt_iff_veval_lt ha hc).mpr ?_⟩
            exact lt_trans ((vlt_iff_veval_lt ha hb).mp hlt1) ((vlt_iff_veval_lt hb hc).mp hlt2)
          · rcases hab with hb | hab_lt
            · simp only [hb, ↓reduceIte] at hbc
              exact Or.inl hbc.1
            · split_ifs at hbc with hb
              · exact Or.inl hbc.1
              · rcases hbc with hc | hbc_lt
                · exact Or.inl hc
                · exact Or.inr (lt_trans hab_lt hbc_lt)⟩
  have htri : Std.Trichotomous rVeblenTop := ⟨by
    intro a b h1 h2
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => exact absurd trivial h2
    | succ a =>
      cases b with
      | zero => exact absurd trivial h1
      | succ b =>
        dsimp only [rVeblenTop] at h1 h2
        by_cases ha : vnf a = true <;> by_cases hb : vnf b = true
        · simp only [ha, hb, ↓reduceIte, true_and] at h1 h2
          have h1' : ¬ veval a < veval b := by rwa [← vlt_iff_veval_lt ha hb]
          have h2' : ¬ veval b < veval a := by rwa [← vlt_iff_veval_lt hb ha]
          exact congrArg Nat.succ (veval_inj_on_vnf ha hb (le_antisymm (not_lt.mp h2') (not_lt.mp h1')))
        · simp [ha, hb] at h2
        · simp [ha, hb] at h1
        · simp [ha, hb] at h1 h2
          exact congrArg Nat.succ (le_antisymm h2 h1)⟩
  have hwf : WellFounded rVeblenTop := by
    let f : ℕ → Ordinal.{0}
      | 0 => ω + Γ₀
      | a + 1 => if vnf a = true then ω + veval a else (a : Ordinal.{0})
    have hiter_mono : Monotone (fun k : ℕ => (fun x : Ordinal.{0} => Ordinal.veblen x 0)^[k] 0) :=
      monotone_nat_of_le_succ fun k => by
        rw [Function.iterate_succ_apply']
        exact Ordinal.left_le_veblen _ 0
    have hveval_lt_g0 : ∀ t, vnf t = true → veval t < Γ₀ := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t iht =>
        intro ht
        rcases vterm_cases t with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
        · rw [veval_zero]
          have h1 : (0 : Ordinal.{0}) < (fun x : Ordinal.{0} => Ordinal.veblen x 0)^[1] 0 := by
            simp
          exact lt_trans h1 (Ordinal.iterate_veblen_lt_gamma_zero 1)
        · rw [vnf_mkPhi] at ht; simp only [Bool.and_eq_true] at ht
          have ha := iht a (lt_mkPhi_left a b) ht.1.1
          have hb := iht b (lt_mkPhi_right a b) ht.1.2
          rw [veval_mkPhi]
          obtain ⟨na, hna⟩ := Ordinal.lt_gamma_zero.mp ha
          obtain ⟨nb, hnb⟩ := Ordinal.lt_gamma_zero.mp hb
          let m := max na nb
          set M : Ordinal.{0} := (fun x : Ordinal.{0} => Ordinal.veblen x 0)^[m] 0
          have haM : veval a < M := lt_of_lt_of_le hna (hiter_mono (le_max_left _ _))
          have hbM : veval b < M := lt_of_lt_of_le hnb (hiter_mono (le_max_right _ _))
          have hlt1 : Ordinal.veblen (veval a) (veval b) < Ordinal.veblen M 0 := by
            rw [Ordinal.veblen_lt_veblen_iff]
            exact Or.inr (Or.inl ⟨haM, lt_of_lt_of_le hbM (Ordinal.left_le_veblen M 0)⟩)
          have hM1 : Ordinal.veblen M 0 = (fun x : Ordinal.{0} => Ordinal.veblen x 0)^[m + 1] 0 := by
            change Ordinal.veblen ((fun x : Ordinal.{0} => Ordinal.veblen x 0)^[m] 0) 0 = _
            exact (Function.iterate_succ_apply' (fun x : Ordinal.{0} => Ordinal.veblen x 0) m 0).symm
          rw [hM1] at hlt1
          exact lt_trans hlt1 (Ordinal.iterate_veblen_lt_gamma_zero (m + 1))
        · rw [vnf_mkAdd] at ht; simp only [Bool.and_eq_true] at ht
          have ha := iht a (lt_mkAdd_left a b) ht.1.1.1.1
          have hb := iht b (lt_mkAdd_right a b) ht.1.1.1.2
          rw [veval_mkAdd]
          obtain ⟨na, hna⟩ := Ordinal.lt_gamma_zero.mp ha
          obtain ⟨nb, hnb⟩ := Ordinal.lt_gamma_zero.mp hb
          let m := max na nb
          have haM : veval a < (fun x : Ordinal.{0} => Ordinal.veblen x 0)^[m + 1] 0 :=
            lt_of_lt_of_le hna (hiter_mono (by omega))
          have hbM : veval b < (fun x : Ordinal.{0} => Ordinal.veblen x 0)^[m + 1] 0 :=
            lt_of_lt_of_le hnb (hiter_mono (by omega))
          have hpr : IsPrincipal (· + ·) ((fun x : Ordinal.{0} => Ordinal.veblen x 0)^[m + 1] 0) := by
            rw [Function.iterate_succ_apply']
            exact isPrincipal_veblen _ 0
          exact lt_trans (hpr haM hbM) (Ordinal.iterate_veblen_lt_gamma_zero (m + 1))
    refine Subrelation.wf (r := InvImage (· < ·) f) ?_ (InvImage.wf f wellFounded_lt)
    intro x y hxy
    cases x with
    | zero => exact hxy.elim
    | succ a =>
      cases y with
      | zero =>
        change f (a + 1) < ω + Γ₀
        dsimp only [f]
        split_ifs with ha
        · exact ord_add_lt_add_left (hveval_lt_g0 a ha)
        · exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 a) le_self_add
      | succ b =>
        dsimp only [rVeblenTop] at hxy
        change f (a + 1) < f (b + 1)
        dsimp only [f]
        by_cases ha : vnf a = true <;> by_cases hb : vnf b = true
        · simp only [ha, hb, ↓reduceIte] at hxy ⊢
          exact ord_add_lt_add_left ((vlt_iff_veval_lt ha hb).mp hxy.2)
        · simp [ha, hb] at hxy
        · simp only [ha, hb, ↓reduceIte]
          exact lt_of_lt_of_le (Ordinal.natCast_lt_omega0 a) le_self_add
        · simp [ha, hb] at hxy ⊢
          exact Nat.cast_lt.mpr hxy
  exact { wf := hwf }

lemma gamma0_lt_type_rVeblenTop :
    Γ₀ < @Ordinal.type ℕ rVeblenTop isWellOrder_rVeblenTop := by
  let _ : IsWellOrder ℕ rVeblenTop := isWellOrder_rVeblenTop
  have hbound : ∀ α : Ordinal.{0}, α < Γ₀ →
      ∃ t : ℕ, vnf t = true ∧ veval t = α ∧ α ≤ Ordinal.typein rVeblenTop (t + 1) := by
    intro α
    induction α using WellFoundedLT.induction with
    | ind α ih =>
      intro hα
      obtain ⟨t, htnf, hteval⟩ := veval_surj_lt_gamma0 α hα
      refine ⟨t, htnf, hteval, ?_⟩
      by_contra hnot
      push Not at hnot
      -- typein rVeblenTop (t + 1) < α, apply ih to β = typein rVeblenTop (t + 1)
      set β := Ordinal.typein rVeblenTop (t + 1)
      obtain ⟨s, hsnf, hseval, hsle⟩ := ih β hnot (lt_trans hnot hα)
      have hst : rVeblenTop (s + 1) (t + 1) := by
        dsimp only [rVeblenTop]
        rw [if_pos hsnf]
        refine ⟨htnf, (vlt_iff_veval_lt hsnf htnf).mpr ?_⟩
        rw [hseval, hteval]; exact hnot
      have hlt : Ordinal.typein rVeblenTop (s + 1) < β :=
        (Ordinal.typein_lt_typein rVeblenTop).mpr hst
      exact (lt_of_le_of_lt hsle hlt).false
  have hle_top : Γ₀ ≤ Ordinal.typein rVeblenTop 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨t, _, _, htle⟩ := hbound (Ordinal.typein rVeblenTop 0) hnot
    have hlt : Ordinal.typein rVeblenTop (t + 1) < Ordinal.typein rVeblenTop 0 :=
      (Ordinal.typein_lt_typein rVeblenTop).mpr trivial
    exact (lt_of_le_of_lt htle hlt).false
  exact lt_of_le_of_lt hle_top (Ordinal.typein_lt_type rVeblenTop 0)

/-! ### Primrec proof for `rVeblenTop` -/

lemma primrec_triSum : Primrec triSum := by
  unfold triSum
  exact Primrec.nat_div.comp
    (Primrec.nat_mul.comp Primrec.id (Primrec.succ.comp Primrec.id)) (Primrec.const 2)

lemma primrec_cpair : Primrec₂ cpair := by
  unfold cpair
  exact Primrec.nat_add.comp
    (primrec_triSum.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd)) Primrec.snd

lemma primrec_cdiag : Primrec cdiag := by
  let step : ℕ → ℕ × ℕ → ℕ := fun k p => if triSum (p.1 + 1) ≤ k then p.1 + 1 else p.2
  have hstep : Primrec₂ step := by
    change Primrec (fun q : ℕ × (ℕ × ℕ) => if triSum (q.2.1 + 1) ≤ q.1 then q.2.1 + 1 else q.2.2)
    refine Primrec.ite ?_
      (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
    exact PrimrecRel.comp Primrec.nat_le
      (primrec_triSum.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
      Primrec.fst
  have haux : Primrec₂ fun k fuel => cdiagAux fuel k := by
    have hrec : Primrec₂ (fun (k fuel : ℕ) => Nat.rec (motive := fun _ => ℕ) 0 (fun f IH => step k (f, IH)) fuel) :=
      Primrec.nat_rec (α := ℕ) (β := ℕ) (Primrec.const (α := ℕ) 0) hstep
    refine hrec.of_eq ?_
    intro k fuel
    induction fuel with
    | zero => rfl
    | succ f ih =>
      simp only [cdiagAux, step, ← ih]
  exact haux.comp Primrec.id Primrec.id

lemma primrec_cunpair : Primrec cunpair := by
  unfold cunpair
  have hb : Primrec fun k => k - triSum (cdiag k) :=
    Primrec.nat_sub.comp Primrec.id (primrec_triSum.comp primrec_cdiag)
  exact Primrec.pair (Primrec.nat_sub.comp primrec_cdiag hb) hb

lemma primrec_vhead : Primrec vhead := by
  unfold vhead
  refine Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 0) ?_
  refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1))
    Primrec.id ?_
  exact Primrec.fst.comp (primrec_cunpair.comp
    (Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)))

lemma primrec_isPhi : Primrec isPhi := by
  unfold isPhi
  exact Primrec.beq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 1)

lemma primrec_vlt : Primrec₂ vlt := by
  let f : Unit → ℕ → Bool := fun _ k => vlt (cunpair k).1 (cunpair k).2
  let step : List Bool → Bool := fun L =>
    let k := L.length
    let xy := cunpair k
    let x := xy.1; let y := xy.2
    let look : ℕ → ℕ → Bool := fun u v => L.getD (cpair u v) false
    if x = 0 then y != 0
    else if y = 0 then false
    else if x % 2 = 1 then
      let p := cunpair ((x - 1) / 2)
      let a := p.1; let b := p.2
      if y % 2 = 1 then
        let q := cunpair ((y - 1) / 2)
        let c := q.1; let d := q.2
        (look a c && look b y) || (a == c && look b d) || (look c a && look x d)
      else
        let q := cunpair ((y - 2) / 2)
        let c := q.1
        look x c || x == c
    else
      let p := cunpair ((x - 2) / 2)
      let a := p.1; let b := p.2
      if y % 2 = 1 then
        look a y
      else
        let q := cunpair ((y - 2) / 2)
        let c := q.1; let d := q.2
        look a c || (a == c && look b d)
  have hstep : Primrec step := by
    have hk : Primrec (fun L : List Bool => L.length) := Primrec.list_length
    have hxy : Primrec (fun L : List Bool => cunpair L.length) := primrec_cunpair.comp hk
    have hx : Primrec (fun L : List Bool => (cunpair L.length).1) := Primrec.fst.comp hxy
    have hy : Primrec (fun L : List Bool => (cunpair L.length).2) := Primrec.snd.comp hxy
    have hp1 : Primrec (fun L : List Bool => cunpair (((cunpair L.length).1 - 1) / 2)) :=
      primrec_cunpair.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp hx (Primrec.const 1)) (Primrec.const 2))
    have hp2 : Primrec (fun L : List Bool => cunpair (((cunpair L.length).1 - 2) / 2)) :=
      primrec_cunpair.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp hx (Primrec.const 2)) (Primrec.const 2))
    have hq1 : Primrec (fun L : List Bool => cunpair (((cunpair L.length).2 - 1) / 2)) :=
      primrec_cunpair.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp hy (Primrec.const 1)) (Primrec.const 2))
    have hq2 : Primrec (fun L : List Bool => cunpair (((cunpair L.length).2 - 2) / 2)) :=
      primrec_cunpair.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp hy (Primrec.const 2)) (Primrec.const 2))
    have hlook : ∀ {u v : List Bool → ℕ}, Primrec u → Primrec v →
        Primrec (fun L : List Bool => L.getD (cpair (u L) (v L)) false) := fun hu hv =>
      (Primrec.list_getD false).comp Primrec.id (primrec_cpair.comp hu hv)
    have ha1 := Primrec.fst.comp hp1; have hb1 := Primrec.snd.comp hp1
    have ha2 := Primrec.fst.comp hp2; have hb2 := Primrec.snd.comp hp2
    have hc1 := Primrec.fst.comp hq1; have hd1 := Primrec.snd.comp hq1
    have hc2 := Primrec.fst.comp hq2; have hd2 := Primrec.snd.comp hq2
    dsimp only [step]
    refine Primrec.ite (Primrec.eq.comp hx (Primrec.const 0))
      (Primrec.not.comp (Primrec.beq.comp hy (Primrec.const 0))) ?_
    refine Primrec.ite (Primrec.eq.comp hy (Primrec.const 0)) (Primrec.const false) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hx (Primrec.const 2)) (Primrec.const 1)) ?_ ?_
    · refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hy (Primrec.const 2)) (Primrec.const 1)) ?_ ?_
      · exact Primrec.or.comp
          (Primrec.or.comp
            (Primrec.and.comp (hlook ha1 hc1) (hlook hb1 hy))
            (Primrec.and.comp (Primrec.beq.comp ha1 hc1) (hlook hb1 hd1)))
          (Primrec.and.comp (hlook hc1 ha1) (hlook hx hd1))
      · exact Primrec.or.comp (hlook hx hc2) (Primrec.beq.comp hx hc2)
    · refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hy (Primrec.const 2)) (Primrec.const 1)) ?_ ?_
      · exact hlook ha2 hy
      · exact Primrec.or.comp (hlook ha2 hc2)
          (Primrec.and.comp (Primrec.beq.comp ha2 hc2) (hlook hb2 hd2))
  have hf : Primrec₂ f := by
    refine Primrec.nat_strong_rec f (g := fun _ L => some (step L))
      (Primrec.option_some.comp (hstep.comp Primrec.snd)) ?_
    intro u k
    congr 1
    have hxy_cp : cpair (cunpair k).1 (cunpair k).2 = k := cpair_cunpair k
    have hlen : ((List.range k).map (f u)).length = k := by simp
    have hget : ∀ a b, a + b < (cunpair k).1 + (cunpair k).2 →
        ((List.range k).map (f u)).getD (cpair a b) false = vlt a b := by
      intro a b hab
      have hlt : cpair a b < k := by rw [← hxy_cp]; exact cpair_lt_of_add_lt hab
      simp [List.getD_eq_getElem?_getD, hlt, f, cunpair_cpair]
    dsimp only [step, f]
    rw [hlen]
    conv_rhs => rw [vlt]
    split_ifs with hx0 hy0 hx1 hy1 hy2
    · rfl
    · rfl
    · have h1 := cunpair_fst_le (((cunpair k).1 - 1) / 2)
      have h2 := cunpair_snd_le (((cunpair k).1 - 1) / 2)
      have h3 := cunpair_fst_le (((cunpair k).2 - 1) / 2)
      have h4 := cunpair_snd_le (((cunpair k).2 - 1) / 2)
      rw [hget _ _ (by omega), hget _ _ (by omega), hget _ _ (by omega),
          hget _ _ (by omega), hget _ _ (by omega)]
    · have h3 := cunpair_fst_le (((cunpair k).2 - 2) / 2)
      rw [hget _ _ (by omega)]
    · have h1 := cunpair_fst_le (((cunpair k).1 - 2) / 2)
      rw [hget _ _ (by omega)]
    · have h1 := cunpair_fst_le (((cunpair k).1 - 2) / 2)
      have h2 := cunpair_snd_le (((cunpair k).1 - 2) / 2)
      have h3 := cunpair_fst_le (((cunpair k).2 - 2) / 2)
      have h4 := cunpair_snd_le (((cunpair k).2 - 2) / 2)
      rw [hget _ _ (by omega), hget _ _ (by omega)]
  exact (hf.comp (Primrec.const ()) (primrec_cpair.comp Primrec.fst Primrec.snd)).to₂.of_eq fun x y => by
    simp [f, cunpair_cpair]

lemma primrec_vnf : Primrec vnf := by
  let f : Unit → ℕ → Bool := fun _ t => vnf t
  let step : List Bool → Bool := fun L =>
    let t := L.length
    if t = 0 then true
    else if t % 2 = 1 then
      let p := cunpair ((t - 1) / 2)
      let a := p.1; let b := p.2
      L.getD a false && L.getD b false &&
        if b % 2 = 1 then
          !vlt a (cunpair ((b - 1) / 2)).1
        else true
    else
      let p := cunpair ((t - 2) / 2)
      let a := p.1; let b := p.2
      L.getD a false && L.getD b false && isPhi a && (b != 0) && !vlt a (vhead b)
  have hstep : Primrec step := by
    have ht : Primrec (fun L : List Bool => L.length) := Primrec.list_length
    have hp1 := primrec_cunpair.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp ht (Primrec.const 1)) (Primrec.const 2))
    have hp2 := primrec_cunpair.comp (Primrec.nat_div.comp (Primrec.nat_sub.comp ht (Primrec.const 2)) (Primrec.const 2))
    have ha1 := Primrec.fst.comp hp1; have hb1 := Primrec.snd.comp hp1
    have ha2 := Primrec.fst.comp hp2; have hb2 := Primrec.snd.comp hp2
    have hget : ∀ {u : List Bool → ℕ}, Primrec u → Primrec (fun L : List Bool => L.getD (u L) false) :=
      fun hu => (Primrec.list_getD false).comp Primrec.id hu
    dsimp only [step]
    refine Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const true) ?_
    refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp ht (Primrec.const 2)) (Primrec.const 1)) ?_ ?_
    · refine Primrec.and.comp (Primrec.and.comp (hget ha1) (hget hb1)) ?_
      refine Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hb1 (Primrec.const 2)) (Primrec.const 1)) ?_ (Primrec.const true)
      exact Primrec.not.comp (primrec_vlt.comp ha1
        (Primrec.fst.comp (primrec_cunpair.comp
          (Primrec.nat_div.comp (Primrec.nat_sub.comp hb1 (Primrec.const 1)) (Primrec.const 2)))))
    · exact Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp (hget ha2) (hget hb2))
            (primrec_isPhi.comp ha2))
          (Primrec.not.comp (Primrec.beq.comp hb2 (Primrec.const 0))))
        (Primrec.not.comp (primrec_vlt.comp ha2 (primrec_vhead.comp hb2)))
  have hf : Primrec₂ f := by
    refine Primrec.nat_strong_rec f (g := fun _ L => some (step L))
      (Primrec.option_some.comp (hstep.comp Primrec.snd)) ?_
    intro u t
    congr 1
    have hlen : ((List.range t).map (f u)).length = t := by simp
    have hget : ∀ s, s < t → ((List.range t).map (f u)).getD s false = vnf s := by
      intro s hs; simp [List.getD_eq_getElem?_getD, hs, f]
    dsimp only [step, f]
    rw [hlen]
    conv_rhs => rw [vnf]
    split_ifs with ht0 ht1 hb1
    · rfl
    · have h1 := cunpair_fst_le ((t - 1) / 2); have h2 := cunpair_snd_le ((t - 1) / 2)
      rw [hget _ (by omega), hget _ (by omega)]
      simp only [hb1, ↓reduceIte]
    · have h1 := cunpair_fst_le ((t - 1) / 2); have h2 := cunpair_snd_le ((t - 1) / 2)
      rw [hget _ (by omega), hget _ (by omega)]
      simp only [hb1, ↓reduceIte]
    · have h1 := cunpair_fst_le ((t - 2) / 2); have h2 := cunpair_snd_le ((t - 2) / 2)
      rw [hget _ (by omega), hget _ (by omega)]
  exact hf.comp (Primrec.const ()) Primrec.id

lemma computablePred_rVeblenTop : ComputablePred (fun p : ℕ × ℕ => rVeblenTop p.1 p.2) := by
  let dec : ℕ × ℕ → Bool := fun p =>
    if p.1 = 0 then false
    else if p.2 = 0 then true
    else
      let a := p.1 - 1; let b := p.2 - 1
      if vnf a = true then vnf b && vlt a b
      else vnf b || if a < b then true else false
  have hdec : Primrec dec := by
    have ha : Primrec (fun p : ℕ × ℕ => p.1 - 1) := Primrec.nat_sub.comp Primrec.fst (Primrec.const 1)
    have hb : Primrec (fun p : ℕ × ℕ => p.2 - 1) := Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)
    dsimp only [dec]
    refine Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const 0)) (Primrec.const false) ?_
    refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const true) ?_
    refine Primrec.ite (Primrec.eq.comp (primrec_vnf.comp ha) (Primrec.const true))
      (Primrec.and.comp (primrec_vnf.comp hb) (primrec_vlt.comp ha hb))
      (Primrec.or.comp (primrec_vnf.comp hb)
        (Primrec.ite (Primrec.nat_lt.comp ha hb) (Primrec.const true) (Primrec.const false)))
  have hpp : PrimrecPred (fun p : ℕ × ℕ => dec p = true) :=
    ⟨inferInstance, hdec.of_eq (fun p => by simp)⟩
  refine hpp.computablePred.of_eq ?_
  rintro ⟨x, y⟩
  cases x with
  | zero => simp [dec, rVeblenTop]
  | succ a =>
    cases y with
    | zero => simp [dec, rVeblenTop]
    | succ b =>
      dsimp only [dec, rVeblenTop]
      simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
      cases vnf a <;> simp

end WpPTO.S1

namespace WpPTO.S2

open OMA.S_wp_proof_theoretic_ordinal

/-! ### Helper constructors on `NTerm` and `Formula` -/

def nMaxVar : NTerm → ℕ
  | .var i => i + 1
  | .zero => 0
  | .one => 0
  | .add t s => max (nMaxVar t) (nMaxVar s)
  | .mul t s => max (nMaxVar t) (nMaxVar s)

def fOr (φ ψ : Formula) : Formula := .imp (.neg φ) ψ
def fIff (φ ψ : Formula) : Formula := .and (.imp φ ψ) (.imp ψ φ)
def fExS (i : ℕ) (φ : Formula) : Formula := .neg (.allS i (.neg φ))
def fLe (t s : NTerm) : Formula := fOr (.lt t s) (.eq t s)
def fNe (t s : NTerm) : Formula := .neg (.eq t s)

def tTwo : NTerm := .add .one .one
def tSucc (t : NTerm) : NTerm := .add t .one

lemma evalT_update_of_maxVar_le {M : Type} (𝔐 : HenkinModel M) (ρ : ℕ → M) (i : ℕ) (m : M) :
    ∀ t : NTerm, nMaxVar t ≤ i → 𝔐.evalT (Function.update ρ i m) t = 𝔐.evalT ρ t
  | .var j, h => by
    simp only [nMaxVar] at h
    simp only [HenkinModel.evalT, Function.update_of_ne (by omega : j ≠ i)]
  | .zero, _ => rfl
  | .one, _ => rfl
  | .add t s, h => by
    simp only [nMaxVar, max_le_iff] at h
    simp only [HenkinModel.evalT, evalT_update_of_maxVar_le 𝔐 ρ i m t h.1,
      evalT_update_of_maxVar_le 𝔐 ρ i m s h.2]
  | .mul t s, h => by
    simp only [nMaxVar, max_le_iff] at h
    simp only [HenkinModel.evalT, evalT_update_of_maxVar_le 𝔐 ρ i m t h.1,
      evalT_update_of_maxVar_le 𝔐 ρ i m s h.2]

lemma sat_neg {M : Type} (𝔐 : HenkinModel M) (φ : Formula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat φ.neg ρ σ ↔ ¬ 𝔐.Sat φ ρ σ := Iff.rfl

lemma sat_and {M : Type} (𝔐 : HenkinModel M) (φ ψ : Formula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (φ.and ψ) ρ σ ↔ 𝔐.Sat φ ρ σ ∧ 𝔐.Sat ψ ρ σ := by
  simp only [Formula.and, Formula.neg, HenkinModel.Sat]; tauto

lemma sat_or {M : Type} (𝔐 : HenkinModel M) (φ ψ : Formula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fOr φ ψ) ρ σ ↔ 𝔐.Sat φ ρ σ ∨ 𝔐.Sat ψ ρ σ := by
  simp only [fOr, Formula.neg, HenkinModel.Sat]; tauto

lemma sat_iff {M : Type} (𝔐 : HenkinModel M) (φ ψ : Formula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fIff φ ψ) ρ σ ↔ (𝔐.Sat φ ρ σ ↔ 𝔐.Sat ψ ρ σ) := by
  simp only [fIff, sat_and, HenkinModel.Sat]; tauto

lemma sat_exN {M : Type} (𝔐 : HenkinModel M) (i : ℕ) (φ : Formula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (Formula.exN i φ) ρ σ ↔ ∃ m : M, 𝔐.Sat φ (Function.update ρ i m) σ := by
  simp only [Formula.exN, Formula.neg, HenkinModel.Sat]
  exact not_forall_not

lemma sat_exS {M : Type} (𝔐 : HenkinModel M) (i : ℕ) (φ : Formula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fExS i φ) ρ σ ↔ ∃ X : 𝔐.sets, 𝔐.Sat φ ρ (Function.update σ i X) := by
  simp only [fExS, Formula.neg, HenkinModel.Sat]
  exact not_forall_not

lemma sat_le {M : Type} (𝔐 : HenkinModel M) (t s : NTerm) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fLe t s) ρ σ ↔ 𝔐.lt (𝔐.evalT ρ t) (𝔐.evalT ρ s) ∨ 𝔐.evalT ρ t = 𝔐.evalT ρ s :=
  sat_or 𝔐 _ _ ρ σ

lemma sat_ne {M : Type} (𝔐 : HenkinModel M) (t s : NTerm) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fNe t s) ρ σ ↔ 𝔐.evalT ρ t ≠ 𝔐.evalT ρ s := Iff.rfl

lemma isArith_neg {φ : Formula} (h : φ.IsArithmetical) : φ.neg.IsArithmetical := ⟨h, trivial⟩
lemma isArith_and {φ ψ : Formula} (h1 : φ.IsArithmetical) (h2 : ψ.IsArithmetical) :
    (φ.and ψ).IsArithmetical := isArith_neg ⟨h1, isArith_neg h2⟩
lemma isArith_or {φ ψ : Formula} (h1 : φ.IsArithmetical) (h2 : ψ.IsArithmetical) :
    (fOr φ ψ).IsArithmetical := ⟨isArith_neg h1, h2⟩
lemma isArith_iff {φ ψ : Formula} (h1 : φ.IsArithmetical) (h2 : ψ.IsArithmetical) :
    (fIff φ ψ).IsArithmetical := isArith_and ⟨h1, h2⟩ ⟨h2, h1⟩
lemma isArith_exN {i : ℕ} {φ : Formula} (h : φ.IsArithmetical) :
    (Formula.exN i φ).IsArithmetical := isArith_neg (isArith_neg h)
lemma isArith_le (t s : NTerm) : (fLe t s).IsArithmetical := isArith_or trivial trivial
lemma isArith_ne (t s : NTerm) : (fNe t s).IsArithmetical := isArith_neg trivial

/-! ### Arithmetic inside an arbitrary `IsZ2Model` -/

/-- A predicate on `M` belongs to the Henkin model's set sort. -/
def MInSets {M : Type} (𝔐 : HenkinModel M) (P : M → Prop) : Prop :=
  ∃ X ∈ 𝔐.sets, ∀ m : M, m ∈ X ↔ P m

section Z2Arith

variable {M : Type} {𝔐 : HenkinModel M}

lemma z2_add_one_ne_zero (h : 𝔐.IsZ2Model) (n : M) : 𝔐.add n 𝔐.one ≠ 𝔐.zero := h.1 n
lemma z2_add_one_inj (h : 𝔐.IsZ2Model) {m n : M} : 𝔐.add m 𝔐.one = 𝔐.add n 𝔐.one → m = n := h.2.1 m n
lemma z2_add_zero (h : 𝔐.IsZ2Model) (m : M) : 𝔐.add m 𝔐.zero = m := h.2.2.1 m
lemma z2_add_succ (h : 𝔐.IsZ2Model) (m n : M) :
    𝔐.add m (𝔐.add n 𝔐.one) = 𝔐.add (𝔐.add m n) 𝔐.one := h.2.2.2.1 m n
lemma z2_mul_zero (h : 𝔐.IsZ2Model) (m : M) : 𝔐.mul m 𝔐.zero = 𝔐.zero := h.2.2.2.2.1 m
lemma z2_mul_succ (h : 𝔐.IsZ2Model) (m n : M) :
    𝔐.mul m (𝔐.add n 𝔐.one) = 𝔐.add (𝔐.mul m n) m := h.2.2.2.2.2.1 m n
lemma z2_not_lt_zero (h : 𝔐.IsZ2Model) (m : M) : ¬ 𝔐.lt m 𝔐.zero := h.2.2.2.2.2.2.1 m
lemma z2_lt_succ_iff (h : 𝔐.IsZ2Model) (m n : M) :
    𝔐.lt m (𝔐.add n 𝔐.one) ↔ 𝔐.lt m n ∨ m = n := h.2.2.2.2.2.2.2.1 m n
lemma z2_ind (h : 𝔐.IsZ2Model) {X : Set M} (hX : X ∈ 𝔐.sets)
    (h0 : 𝔐.zero ∈ X) (hs : ∀ n, n ∈ X → 𝔐.add n 𝔐.one ∈ X) : ∀ n, n ∈ X :=
  h.2.2.2.2.2.2.2.2.1 X hX h0 hs
lemma z2_comp (h : 𝔐.IsZ2Model) (φ : Formula) (i : ℕ) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    ∃ X ∈ 𝔐.sets, ∀ m : M, m ∈ X ↔ 𝔐.Sat φ (Function.update ρ i m) σ :=
  h.2.2.2.2.2.2.2.2.2 φ i ρ σ

lemma z2_ind_pred (h : 𝔐.IsZ2Model) {P : M → Prop} (hP : MInSets 𝔐 P)
    (h0 : P 𝔐.zero) (hs : ∀ n, P n → P (𝔐.add n 𝔐.one)) : ∀ n, P n := by
  obtain ⟨X, hX, hXP⟩ := hP
  intro n
  exact (hXP n).mp (z2_ind h hX ((hXP _).mpr h0) (fun k hk => (hXP _).mpr (hs k ((hXP _).mp hk))) n)

lemma mInSets_of_sat (h : 𝔐.IsZ2Model) (φ : Formula) (i : ℕ) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets)
    {P : M → Prop} (heq : ∀ m : M, 𝔐.Sat φ (Function.update ρ i m) σ ↔ P m) : MInSets 𝔐 P := by
  obtain ⟨X, hX, hXP⟩ := z2_comp h φ i ρ σ
  exact ⟨X, hX, fun m => (hXP m).trans (heq m)⟩

lemma mInSets_not (h : 𝔐.IsZ2Model) {P : M → Prop} (hP : MInSets 𝔐 P) :
    MInSets 𝔐 (fun m => ¬ P m) := by
  obtain ⟨X, hX, hXP⟩ := hP
  refine mInSets_of_sat h (.neg (.mem (.var 0) 0)) 0 (fun _ => 𝔐.zero) (fun _ => ⟨X, hX⟩) ?_
  intro m; simp [sat_neg, HenkinModel.Sat, HenkinModel.evalT, hXP]

lemma mInSets_and (h : 𝔐.IsZ2Model) {P Q : M → Prop} (hP : MInSets 𝔐 P) (hQ : MInSets 𝔐 Q) :
    MInSets 𝔐 (fun m => P m ∧ Q m) := by
  obtain ⟨X, hX, hXP⟩ := hP
  obtain ⟨Y, hY, hYQ⟩ := hQ
  let σ : ℕ → 𝔐.sets := fun k => if k = 0 then ⟨X, hX⟩ else ⟨Y, hY⟩
  refine mInSets_of_sat h (.and (.mem (.var 0) 0) (.mem (.var 0) 1)) 0 (fun _ => 𝔐.zero) σ ?_
  intro m; simp [sat_and, HenkinModel.Sat, HenkinModel.evalT, σ, hXP, hYQ]

lemma mInSets_forall_lt (h : 𝔐.IsZ2Model) {P : M → Prop} (hP : MInSets 𝔐 P) :
    MInSets 𝔐 (fun n => ∀ m, 𝔐.lt m n → P m) := by
  obtain ⟨X, hX, hXP⟩ := hP
  refine mInSets_of_sat h (.allN 1 (.imp (.lt (.var 1) (.var 0)) (.mem (.var 1) 0)))
    0 (fun _ => 𝔐.zero) (fun _ => ⟨X, hX⟩) ?_
  intro n; simp [HenkinModel.Sat, HenkinModel.evalT, hXP]

lemma z2_strong_ind (h : 𝔐.IsZ2Model) {P : M → Prop} (hP : MInSets 𝔐 P)
    (hstep : ∀ n, (∀ m, 𝔐.lt m n → P m) → P n) : ∀ n, P n := by
  have hQ : ∀ n, ∀ m, 𝔐.lt m n → P m := by
    refine z2_ind_pred h (mInSets_forall_lt h hP) ?_ ?_
    · intro m hm; exact (z2_not_lt_zero h m hm).elim
    · intro n ihn m hm
      rcases (z2_lt_succ_iff h m n).mp hm with hlt | rfl
      · exact ihn m hlt
      · exact hstep m ihn
  intro n
  exact hstep n (hQ n)

lemma z2_least (h : 𝔐.IsZ2Model) {P : M → Prop} (hP : MInSets 𝔐 P)
    (hne : ∃ n, P n) : ∃ n, P n ∧ ∀ m, 𝔐.lt m n → ¬ P m := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ n, ¬ P n := by
    refine z2_strong_ind h (mInSets_not h hP) ?_
    intro n ihn hPn
    obtain ⟨m, hmn, hPm⟩ := hnone n hPn
    exact ihn m hmn hPm
  obtain ⟨n, hPn⟩ := hne
  exact hall n hPn

/-! #### Semiring laws in `M` -/

lemma z2_zero_add (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (n : M) : 𝔐.add 𝔐.zero n = n := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  revert n
  refine z2_ind_pred h (mInSets_of_sat h (.eq (.add .zero (.var 0)) (.var 0)) 0 (fun _ => 𝔐.zero) σ
    (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT])) ?_ ?_
  · exact z2_add_zero h _
  · intro k ih; rw [z2_add_succ h, ih]

lemma z2_add_assoc (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b c : M) :
    𝔐.add (𝔐.add a b) c = 𝔐.add a (𝔐.add b c) := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else if k = 2 then b else 𝔐.zero
  revert c
  refine z2_ind_pred h (mInSets_of_sat h
    (.eq (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0))))
    0 ρ σ (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · rw [z2_add_zero h, z2_add_zero h]
  · intro k ih; rw [z2_add_succ h, z2_add_succ h, z2_add_succ h, ih]

lemma z2_succ_add (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b : M) :
    𝔐.add (𝔐.add a 𝔐.one) b = 𝔐.add (𝔐.add a b) 𝔐.one := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else 𝔐.zero
  revert b
  refine z2_ind_pred h (mInSets_of_sat h
    (.eq (.add (.add (.var 1) .one) (.var 0)) (.add (.add (.var 1) (.var 0)) .one))
    0 ρ σ (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · rw [z2_add_zero h, z2_add_zero h]
  · intro k ih; rw [z2_add_succ h, z2_add_succ h, ih]

lemma z2_add_comm (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b : M) :
    𝔐.add a b = 𝔐.add b a := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else 𝔐.zero
  revert b
  refine z2_ind_pred h (mInSets_of_sat h
    (.eq (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)))
    0 ρ σ (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · rw [z2_add_zero h, z2_zero_add h]
  · intro k ih; rw [z2_add_succ h, z2_succ_add h, ih]

lemma z2_add_right_cancel (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c : M} :
    𝔐.add a c = 𝔐.add b c → a = b := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else if k = 2 then b else 𝔐.zero
  refine z2_ind_pred h (P := fun c => 𝔐.add a c = 𝔐.add b c → a = b) (mInSets_of_sat h
    (.imp (.eq (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0))) (.eq (.var 1) (.var 2)))
    0 ρ σ (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_ c
  · intro heq; rwa [z2_add_zero h, z2_add_zero h] at heq
  · intro k ih heq
    rw [z2_add_succ h, z2_add_succ h] at heq
    exact ih (z2_add_one_inj h heq)

lemma z2_zero_mul (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (n : M) : 𝔐.mul 𝔐.zero n = 𝔐.zero := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  revert n
  refine z2_ind_pred h (mInSets_of_sat h (.eq (.mul .zero (.var 0)) .zero) 0 (fun _ => 𝔐.zero) σ
    (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT])) ?_ ?_
  · exact z2_mul_zero h _
  · intro k ih; rw [z2_mul_succ h, ih, z2_add_zero h]

lemma z2_mul_one (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a : M) : 𝔐.mul a 𝔐.one = a := by
  have h1 : 𝔐.one = 𝔐.add 𝔐.zero 𝔐.one := (z2_zero_add h 𝔐.one).symm
  conv_lhs => rw [h1]
  rw [z2_mul_succ h, z2_mul_zero h, z2_zero_add h]

lemma z2_one_mul (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a : M) : 𝔐.mul 𝔐.one a = a := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  revert a
  refine z2_ind_pred h (mInSets_of_sat h (.eq (.mul .one (.var 0)) (.var 0)) 0 (fun _ => 𝔐.zero) σ
    (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT])) ?_ ?_
  · exact z2_mul_zero h _
  · intro k ih; rw [z2_mul_succ h, ih]

lemma z2_mul_add (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b c : M) :
    𝔐.mul a (𝔐.add b c) = 𝔐.add (𝔐.mul a b) (𝔐.mul a c) := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else if k = 2 then b else 𝔐.zero
  revert c
  refine z2_ind_pred h (mInSets_of_sat h
    (.eq (.mul (.var 1) (.add (.var 2) (.var 0))) (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0))))
    0 ρ σ (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · rw [z2_add_zero h, z2_mul_zero h, z2_add_zero h]
  · intro k ih; rw [z2_add_succ h, z2_mul_succ h, z2_mul_succ h, ih, z2_add_assoc h]

lemma z2_add_mul (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b c : M) :
    𝔐.mul (𝔐.add a b) c = 𝔐.add (𝔐.mul a c) (𝔐.mul b c) := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else if k = 2 then b else 𝔐.zero
  revert c
  refine z2_ind_pred h (mInSets_of_sat h
    (.eq (.mul (.add (.var 1) (.var 2)) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.mul (.var 2) (.var 0))))
    0 ρ σ (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · rw [z2_mul_zero h, z2_mul_zero h, z2_mul_zero h, z2_add_zero h]
  · intro k ih
    rw [z2_mul_succ h, z2_mul_succ h, z2_mul_succ h, ih]
    rw [z2_add_assoc h, z2_add_assoc h]
    congr 1
    rw [← z2_add_assoc h (𝔐.mul b k) a b, z2_add_comm h (𝔐.mul b k) a, z2_add_assoc h]

lemma z2_mul_comm (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b : M) :
    𝔐.mul a b = 𝔐.mul b a := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else 𝔐.zero
  revert b
  refine z2_ind_pred h (mInSets_of_sat h
    (.eq (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)))
    0 ρ σ (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · rw [z2_mul_zero h, z2_zero_mul h]
  · intro k ih; rw [z2_mul_succ h, z2_add_mul h, z2_one_mul h, ih]

lemma z2_mul_assoc (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b c : M) :
    𝔐.mul (𝔐.mul a b) c = 𝔐.mul a (𝔐.mul b c) := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else if k = 2 then b else 𝔐.zero
  revert c
  refine z2_ind_pred h (mInSets_of_sat h
    (.eq (.mul (.mul (.var 1) (.var 2)) (.var 0)) (.mul (.var 1) (.mul (.var 2) (.var 0))))
    0 ρ σ (fun m => by simp [HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · rw [z2_mul_zero h, z2_mul_zero h, z2_mul_zero h]
  · intro k ih; rw [z2_mul_succ h, z2_mul_succ h, z2_mul_add h, ih]

/-- Provide a local `CommSemiring M` whose `+`, `*`, `0`, `1` are definitional with `𝔐`. -/
lemma z2_with_semiring (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {P : Prop}
    (hp : ∀ inst : CommSemiring M,
      inst.add = 𝔐.add → inst.mul = 𝔐.mul → inst.zero = 𝔐.zero → inst.one = 𝔐.one → P) : P := by
  let inst : CommSemiring M := {
    add := 𝔐.add
    add_assoc := z2_add_assoc h
    zero := 𝔐.zero
    zero_add := z2_zero_add h
    add_zero := z2_add_zero h
    nsmul := fun n x => Nat.rec 𝔐.zero (fun _ acc => 𝔐.add acc x) n
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    add_comm := z2_add_comm h
    mul := 𝔐.mul
    left_distrib := z2_mul_add h
    right_distrib := z2_add_mul h
    zero_mul := z2_zero_mul h
    mul_zero := z2_mul_zero h
    mul_assoc := z2_mul_assoc h
    one := 𝔐.one
    one_mul := z2_one_mul h
    mul_one := z2_mul_one h
    mul_comm := z2_mul_comm h
  }
  exact hp inst rfl rfl rfl rfl

lemma z2_add_left_cancel (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c : M}
    (heq : 𝔐.add a b = 𝔐.add a c) : b = c := by
  rw [z2_add_comm h a b, z2_add_comm h a c] at heq
  exact z2_add_right_cancel h heq

lemma z2_cases (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (n : M) :
    n = 𝔐.zero ∨ ∃ k : M, n = 𝔐.add k 𝔐.one := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  revert n
  refine z2_ind_pred h (mInSets_of_sat h
    (fOr (.eq (.var 0) .zero) (.exN 1 (.eq (.var 0) (.add (.var 1) .one))))
    0 (fun _ => 𝔐.zero) σ (fun m => by simp [sat_or, sat_exN, HenkinModel.Sat, HenkinModel.evalT]))
    (Or.inl rfl) (fun k _ => Or.inr ⟨k, rfl⟩)

lemma z2_add_eq_zero (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b : M}
    (hab : 𝔐.add a b = 𝔐.zero) : a = 𝔐.zero ∧ b = 𝔐.zero := by
  rcases z2_cases h b with rfl | ⟨k, rfl⟩
  · rw [z2_add_zero h] at hab; exact ⟨hab, rfl⟩
  · rw [z2_add_succ h] at hab; exact absurd hab (z2_add_one_ne_zero h _)

lemma z2_lt_iff_exists_add (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b : M) :
    𝔐.lt a b ↔ ∃ c : M, 𝔐.add a (𝔐.add c 𝔐.one) = b := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else 𝔐.zero
  revert b
  refine z2_ind_pred h (mInSets_of_sat h
    (fIff (.lt (.var 1) (.var 0)) (.exN 2 (.eq (.add (.var 1) (.add (.var 2) .one)) (.var 0))))
    0 ρ σ (fun m => by simp [sat_iff, sat_exN, HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · constructor
    · intro hlt; exact absurd hlt (z2_not_lt_zero h a)
    · rintro ⟨c, hc⟩; rw [z2_add_succ h] at hc; exact absurd hc (z2_add_one_ne_zero h _)
  · intro k ih
    rw [z2_lt_succ_iff h a k]
    have ih' : 𝔐.lt a k ↔ ∃ c, 𝔐.add a (𝔐.add c 𝔐.one) = k := ih
    rw [ih']
    constructor
    · rintro (⟨c, hc⟩ | rfl)
      · exact ⟨𝔐.add c 𝔐.one, by rw [z2_add_succ h, hc]⟩
      · exact ⟨𝔐.zero, by rw [z2_zero_add h]⟩
    · rintro ⟨c, hc⟩
      rcases z2_cases h c with rfl | ⟨c', rfl⟩
      · rw [z2_zero_add h] at hc; exact Or.inr (z2_add_one_inj h hc)
      · rw [z2_add_succ h, z2_add_succ h] at hc
        exact Or.inl ⟨c', by rw [z2_add_succ h]; exact z2_add_one_inj h hc⟩

lemma z2_le_iff_exists_add (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b : M) :
    (𝔐.lt a b ∨ a = b) ↔ ∃ c : M, 𝔐.add a c = b := by
  rw [z2_lt_iff_exists_add h]
  constructor
  · rintro (⟨c, hc⟩ | rfl)
    · exact ⟨𝔐.add c 𝔐.one, hc⟩
    · exact ⟨𝔐.zero, z2_add_zero h a⟩
  · rintro ⟨c, hc⟩
    rcases z2_cases h c with rfl | ⟨c', rfl⟩
    · rw [z2_add_zero h] at hc; exact Or.inr hc
    · exact Or.inl ⟨c', hc⟩

lemma z2_lt_irrefl (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a : M) : ¬ 𝔐.lt a a := by
  rw [z2_lt_iff_exists_add h]
  rintro ⟨c, hc⟩
  have h1 : 𝔐.add a (𝔐.add c 𝔐.one) = 𝔐.add a 𝔐.zero := by rw [hc, z2_add_zero h]
  exact z2_add_one_ne_zero h c (z2_add_left_cancel h h1)

lemma z2_lt_trans (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c : M}
    (hab : 𝔐.lt a b) (hbc : 𝔐.lt b c) : 𝔐.lt a c := by
  rw [z2_lt_iff_exists_add h] at hab hbc ⊢
  obtain ⟨u, rfl⟩ := hab
  obtain ⟨v, rfl⟩ := hbc
  refine ⟨𝔐.add u (𝔐.add v 𝔐.one), ?_⟩
  rw [z2_add_assoc h, z2_add_assoc h, z2_add_assoc h, z2_add_assoc h]
  congr 1; congr 1
  rw [z2_add_comm h 𝔐.one (𝔐.add v 𝔐.one), z2_add_assoc h]

lemma z2_lt_trichotomy (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b : M) :
    𝔐.lt a b ∨ a = b ∨ 𝔐.lt b a := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then a else 𝔐.zero
  revert b
  refine z2_ind_pred h (mInSets_of_sat h
    (fOr (.lt (.var 1) (.var 0)) (fOr (.eq (.var 1) (.var 0)) (.lt (.var 0) (.var 1))))
    0 ρ σ (fun m => by simp [sat_or, HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · rcases z2_cases h a with rfl | ⟨k, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ((z2_lt_iff_exists_add h _ _).mpr ⟨k, z2_zero_add h _⟩))
  · intro k ih
    rcases ih with hlt | rfl | hgt
    · exact Or.inl ((z2_lt_succ_iff h a k).mpr (Or.inl hlt))
    · exact Or.inl ((z2_lt_succ_iff h a a).mpr (Or.inr rfl))
    · rw [z2_lt_iff_exists_add h] at hgt
      obtain ⟨c, hc⟩ := hgt
      rcases z2_cases h c with rfl | ⟨c', rfl⟩
      · rw [z2_zero_add h] at hc; exact Or.inr (Or.inl hc.symm)
      · exact Or.inr (Or.inr ((z2_lt_iff_exists_add h _ _).mpr ⟨c', by
          rw [← hc, z2_add_assoc h, z2_succ_add h, z2_add_succ h, z2_add_comm h 𝔐.one c']⟩))

lemma z2_lt_asymm (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b : M}
    (hab : 𝔐.lt a b) : ¬ 𝔐.lt b a := fun hba =>
  z2_lt_irrefl h a (z2_lt_trans h hab hba)

lemma z2_mul_eq_zero (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b : M}
    (hab : 𝔐.mul a b = 𝔐.zero) : a = 𝔐.zero ∨ b = 𝔐.zero := by
  rcases z2_cases h a with rfl | ⟨a', rfl⟩
  · exact Or.inl rfl
  · rcases z2_cases h b with rfl | ⟨b', rfl⟩
    · exact Or.inr rfl
    · rw [z2_mul_succ h, z2_add_succ h] at hab
      exact absurd hab (z2_add_one_ne_zero h _)

lemma z2_mul_left_cancel (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {c a b : M}
    (hc : c ≠ 𝔐.zero) (heq : 𝔐.mul c a = 𝔐.mul c b) : a = b := by
  rcases z2_lt_trichotomy h a b with hlt | rfl | hgt
  · obtain ⟨k, rfl⟩ := (z2_lt_iff_exists_add h a b).mp hlt
    rw [z2_mul_add h] at heq
    have h0 : 𝔐.mul c (𝔐.add k 𝔐.one) = 𝔐.zero :=
      z2_add_left_cancel h (by rw [z2_add_zero h]; exact heq.symm)
    rcases z2_mul_eq_zero h h0 with rfl | hk
    · exact absurd rfl hc
    · exact absurd hk (z2_add_one_ne_zero h k)
  · rfl
  · obtain ⟨k, rfl⟩ := (z2_lt_iff_exists_add h b a).mp hgt
    rw [z2_mul_add h] at heq
    have h0 : 𝔐.mul c (𝔐.add k 𝔐.one) = 𝔐.zero :=
      z2_add_left_cancel h (by rw [z2_add_zero h]; exact heq)
    rcases z2_mul_eq_zero h h0 with rfl | hk
    · exact absurd rfl hc
    · exact absurd hk (z2_add_one_ne_zero h k)

lemma z2_add_lt_add_left (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b : M} (c : M)
    (hab : 𝔐.lt a b) : 𝔐.lt (𝔐.add c a) (𝔐.add c b) := by
  obtain ⟨k, rfl⟩ := (z2_lt_iff_exists_add h a b).mp hab
  exact (z2_lt_iff_exists_add h _ _).mpr ⟨k, by rw [z2_add_assoc h]⟩

lemma z2_mul_lt_mul_left (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c : M}
    (hc : c ≠ 𝔐.zero) (hab : 𝔐.lt a b) : 𝔐.lt (𝔐.mul c a) (𝔐.mul c b) := by
  obtain ⟨k, rfl⟩ := (z2_lt_iff_exists_add h a b).mp hab
  rw [z2_mul_add h]
  rcases z2_cases h (𝔐.mul c (𝔐.add k 𝔐.one)) with h0 | ⟨w, hw⟩
  · rcases z2_mul_eq_zero h h0 with rfl | hk
    · exact absurd rfl hc
    · exact absurd hk (z2_add_one_ne_zero h k)
  · exact (z2_lt_iff_exists_add h _ _).mpr ⟨w, by rw [← hw]⟩

/-! #### Division, Bezout, and Gödel's β-function in `M` -/

lemma z2_div_mod (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b : M) (hb : b ≠ 𝔐.zero) :
    ∃ q r : M, a = 𝔐.add (𝔐.mul q b) r ∧ 𝔐.lt r b := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun k => if k = 1 then b else 𝔐.zero
  revert a
  refine z2_ind_pred h (mInSets_of_sat h
    (.exN 2 (.exN 3 (.and (.eq (.var 0) (.add (.mul (.var 2) (.var 1)) (.var 3)))
      (.lt (.var 3) (.var 1)))))
    0 ρ σ (fun m => by simp [sat_exN, sat_and, HenkinModel.Sat, HenkinModel.evalT, ρ])) ?_ ?_
  · refine ⟨𝔐.zero, 𝔐.zero, by rw [z2_zero_mul h, z2_add_zero h], ?_⟩
    rcases z2_cases h b with rfl | ⟨b', rfl⟩
    · exact absurd rfl hb
    · exact (z2_lt_iff_exists_add h _ _).mpr ⟨b', z2_zero_add h _⟩
  · rintro k ⟨q, r, hk, hrb⟩
    rcases z2_lt_trichotomy h (𝔐.add r 𝔐.one) b with hlt | heq | hgt
    · exact ⟨q, 𝔐.add r 𝔐.one, by rw [hk, z2_add_succ h], hlt⟩
    · refine ⟨𝔐.add q 𝔐.one, 𝔐.zero, ?_, ?_⟩
      · rw [hk, z2_add_zero h, z2_add_mul h, z2_one_mul h, ← heq, z2_add_assoc h]
      · rcases z2_cases h b with rfl | ⟨b', rfl⟩
        · exact absurd rfl hb
        · exact (z2_lt_iff_exists_add h _ _).mpr ⟨b', z2_zero_add h _⟩
    · rcases (z2_lt_succ_iff h b r).mp hgt with hbr | rfl
      · exact absurd hbr (z2_lt_asymm h hrb)
      · exact absurd hrb (z2_lt_irrefl h b)

lemma z2_div_mod_unique (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b q₁ r₁ q₂ r₂ : M}
    (h1 : a = 𝔐.add (𝔐.mul q₁ b) r₁) (hr1 : 𝔐.lt r₁ b)
    (h2 : a = 𝔐.add (𝔐.mul q₂ b) r₂) (hr2 : 𝔐.lt r₂ b) : q₁ = q₂ ∧ r₁ = r₂ := by
  have hq : q₁ = q₂ := by
    rcases z2_lt_trichotomy h q₁ q₂ with hlt | rfl | hgt
    · obtain ⟨k, rfl⟩ := (z2_lt_iff_exists_add h q₁ q₂).mp hlt
      have heq : 𝔐.add (𝔐.mul q₁ b) r₁ = 𝔐.add (𝔐.mul q₁ b) (𝔐.add (𝔐.mul (𝔐.add k 𝔐.one) b) r₂) := by
        rw [← z2_add_assoc h, ← z2_add_mul h, ← h2, ← h1]
      have hr1_eq := z2_add_left_cancel h heq
      have hge : 𝔐.lt b r₁ ∨ b = r₁ := (z2_le_iff_exists_add h b r₁).mpr
        ⟨𝔐.add (𝔐.mul k b) r₂, by
          rw [hr1_eq, z2_add_mul h, z2_one_mul h, z2_add_comm h (𝔐.mul k b) b, z2_add_assoc h]⟩
      rcases hge with hbr | rfl
      · exact absurd hbr (z2_lt_asymm h hr1)
      · exact absurd hr1 (z2_lt_irrefl h b)
    · rfl
    · obtain ⟨k, rfl⟩ := (z2_lt_iff_exists_add h q₂ q₁).mp hgt
      have heq : 𝔐.add (𝔐.mul q₂ b) r₂ = 𝔐.add (𝔐.mul q₂ b) (𝔐.add (𝔐.mul (𝔐.add k 𝔐.one) b) r₁) := by
        rw [← z2_add_assoc h, ← z2_add_mul h, ← h1, ← h2]
      have hr2_eq := z2_add_left_cancel h heq
      have hge : 𝔐.lt b r₂ ∨ b = r₂ := (z2_le_iff_exists_add h b r₂).mpr
        ⟨𝔐.add (𝔐.mul k b) r₁, by
          rw [hr2_eq, z2_add_mul h, z2_one_mul h, z2_add_comm h (𝔐.mul k b) b, z2_add_assoc h]⟩
      rcases hge with hbr | rfl
      · exact absurd hbr (z2_lt_asymm h hr2)
      · exact absurd hr2 (z2_lt_irrefl h b)
  subst hq
  exact ⟨rfl, z2_add_left_cancel h (h1.symm.trans h2)⟩

private def MDvd (𝔐 : HenkinModel M) (a b : M) : Prop := ∃ q : M, b = 𝔐.mul a q
private def MCoprime (𝔐 : HenkinModel M) (a b : M) : Prop :=
  ∀ g : M, MDvd 𝔐 g a → MDvd 𝔐 g b → g = 𝔐.one
private def MRem (𝔐 : HenkinModel M) (a b r : M) : Prop :=
  𝔐.lt r b ∧ ∃ q : M, a = 𝔐.add (𝔐.mul q b) r
private def MBeta (𝔐 : HenkinModel M) (c d i v : M) : Prop :=
  MRem 𝔐 c (𝔐.add 𝔐.one (𝔐.mul (𝔐.add i 𝔐.one) d)) v

lemma z2_dvd_one (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {g : M} (hg : MDvd 𝔐 g 𝔐.one) :
    g = 𝔐.one := by
  obtain ⟨q, hq⟩ := hg
  rcases z2_cases h g with rfl | ⟨g', rfl⟩
  · rw [z2_zero_mul h] at hq
    exact absurd hq (by rw [← z2_zero_add h 𝔐.one]; exact z2_add_one_ne_zero h _)
  · rcases z2_cases h q with rfl | ⟨q', rfl⟩
    · rw [z2_mul_zero h] at hq
      exact absurd hq (by rw [← z2_zero_add h 𝔐.one]; exact z2_add_one_ne_zero h _)
    · rw [z2_mul_succ h, z2_add_succ h] at hq
      have h0 : 𝔐.add (𝔐.mul (𝔐.add g' 𝔐.one) q') g' = 𝔐.zero := by
        apply z2_add_one_inj h
        rw [z2_zero_add h]; exact hq.symm
      obtain ⟨_, rfl⟩ := z2_add_eq_zero h h0
      exact z2_zero_add h 𝔐.one

lemma z2_dvd_add_cancel (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {g a b : M}
    (ha : MDvd 𝔐 g a) (hab : MDvd 𝔐 g (𝔐.add a b)) : MDvd 𝔐 g b := by
  rcases eq_or_ne g 𝔐.zero with rfl | hg0
  · obtain ⟨q1, rfl⟩ := ha; obtain ⟨q2, h2⟩ := hab
    rw [z2_zero_mul h, z2_zero_add h] at h2
    exact ⟨q2, h2⟩
  · obtain ⟨q1, rfl⟩ := ha; obtain ⟨q2, h2⟩ := hab
    rcases z2_lt_trichotomy h q1 q2 with hlt | rfl | hgt
    · obtain ⟨k, rfl⟩ := (z2_lt_iff_exists_add h q1 q2).mp hlt
      rw [z2_mul_add h] at h2
      exact ⟨𝔐.add k 𝔐.one, z2_add_left_cancel h h2⟩
    · exact ⟨𝔐.zero, by rw [z2_mul_zero h]; exact z2_add_left_cancel h (by rw [z2_add_zero h]; exact h2)⟩
    · obtain ⟨k, rfl⟩ := (z2_lt_iff_exists_add h q2 q1).mp hgt
      rw [z2_mul_add h, z2_add_assoc h] at h2
      have h0 : 𝔐.add (𝔐.mul g (𝔐.add k 𝔐.one)) b = 𝔐.zero :=
        z2_add_left_cancel h (by rw [z2_add_zero h]; exact h2)
      obtain ⟨h1', _⟩ := z2_add_eq_zero h h0
      rcases z2_mul_eq_zero h h1' with rfl | hk
      · exact absurd rfl hg0
      · exact absurd hk (z2_add_one_ne_zero h k)

lemma z2_bezout (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] :
    ∀ s u v : M, 𝔐.add u v = s → u ≠ 𝔐.zero → v ≠ 𝔐.zero → MCoprime 𝔐 u v →
      ∃ x y : M, 𝔐.mul u x = 𝔐.add (𝔐.mul v y) 𝔐.one := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let fDvd (a b : NTerm) (q : ℕ) : Formula := .exN q (.eq b (.mul a (.var q)))
  let fCop (u v : NTerm) : Formula :=
    .allN 3 (.imp (fDvd (.var 3) u 4) (.imp (fDvd (.var 3) v 4) (.eq (.var 3) .one)))
  let φ : Formula :=
    .allN 1 (.allN 2 (.imp (.eq (.add (.var 1) (.var 2)) (.var 0))
      (.imp (fNe (.var 1) .zero) (.imp (fNe (.var 2) .zero)
        (.imp (fCop (.var 1) (.var 2))
          (.exN 5 (.exN 6 (.eq (.mul (.var 1) (.var 5)) (.add (.mul (.var 2) (.var 6)) .one)))))))))
  have hP : MInSets 𝔐 (fun s => ∀ u v : M, 𝔐.add u v = s → u ≠ 𝔐.zero → v ≠ 𝔐.zero →
      MCoprime 𝔐 u v → ∃ x y : M, 𝔐.mul u x = 𝔐.add (𝔐.mul v y) 𝔐.one) := by
    refine mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun s => ?_)
    simp [φ, fCop, fDvd, sat_exN, sat_ne, HenkinModel.Sat, HenkinModel.evalT, MCoprime, MDvd]
  refine z2_strong_ind h hP ?_
  intro s ih u v huv hu hv hcop
  refine z2_with_semiring h fun inst hadd hmul hzero hone => ?_
  let _ : CommSemiring M := inst
  have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
  have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
  have hzero' : 𝔐.zero = 0 := hzero.symm
  have hone' : 𝔐.one = 1 := hone.symm
  rcases eq_or_ne u 𝔐.one with rfl | hu1
  · exact ⟨𝔐.one, 𝔐.zero, by simp only [hadd', hmul', hzero', hone']; ring⟩
  · rcases eq_or_ne v 𝔐.one with rfl | hv1
    · rcases z2_cases h u with rfl | ⟨u', rfl⟩
      · exact absurd rfl hu
      · exact ⟨𝔐.one, u', by simp only [hadd', hmul', hone']; ring⟩
    · rcases z2_lt_trichotomy h u v with hlt | rfl | hgt
      · obtain ⟨w, hw⟩ := (z2_lt_iff_exists_add h u v).mp hlt
        set d := 𝔐.add w 𝔐.one
        have hd0 : d ≠ 𝔐.zero := z2_add_one_ne_zero h w
        have hcop' : MCoprime 𝔐 u d := fun g hgu hgd => by
          apply hcop g hgu
          obtain ⟨q1, hq1⟩ := hgu; obtain ⟨q2, hq2⟩ := hgd
          exact ⟨𝔐.add q1 q2, by rw [← hw, hq1, hq2, z2_mul_add h]⟩
        have hsum_lt : 𝔐.lt (𝔐.add u d) s := by
          rw [← huv, ← hw]
          have : 𝔐.add (𝔐.add u d) u = 𝔐.add u (𝔐.add u d) := by
            simp only [hadd']; ring
          rcases z2_cases h u with rfl | ⟨u', hu'⟩
          · exact absurd rfl hu
          · exact (z2_lt_iff_exists_add h _ _).mpr ⟨u', by rw [← hu', this]⟩
        obtain ⟨x, y, hxy⟩ := ih (𝔐.add u d) hsum_lt u d rfl hu hd0 hcop'
        refine ⟨𝔐.add x y, y, ?_⟩
        simp only [hadd', hmul', hone'] at hxy hw ⊢
        calc u * (x + y) = u * x + u * y := by ring
          _ = (d * y + 1) + u * y := by rw [hxy]
          _ = (u + d) * y + 1 := by ring
          _ = v * y + 1 := by rw [hw]
      · exact absurd (hcop u ⟨𝔐.one, (z2_mul_one h u).symm⟩ ⟨𝔐.one, (z2_mul_one h u).symm⟩) hu1
      · obtain ⟨w, hw⟩ := (z2_lt_iff_exists_add h v u).mp hgt
        set d := 𝔐.add w 𝔐.one
        have hd0 : d ≠ 𝔐.zero := z2_add_one_ne_zero h w
        have hcop' : MCoprime 𝔐 d v := fun g hgd hgv => by
          apply hcop g _ hgv
          obtain ⟨q1, hq1⟩ := hgd; obtain ⟨q2, hq2⟩ := hgv
          exact ⟨𝔐.add q2 q1, by rw [← hw, hq1, hq2, z2_mul_add h]⟩
        have hsum_lt : 𝔐.lt (𝔐.add d v) s := by
          rw [← huv, ← hw]
          have : 𝔐.add (𝔐.add d v) v = 𝔐.add (𝔐.add v d) v := by
            simp only [hadd']; ring
          rcases z2_cases h v with rfl | ⟨v', hv'⟩
          · exact absurd rfl hv
          · exact (z2_lt_iff_exists_add h _ _).mpr ⟨v', by rw [← hv', this]⟩
        obtain ⟨x, y, hxy⟩ := ih (𝔐.add d v) hsum_lt d v rfl hd0 hv hcop'
        refine ⟨x, 𝔐.add x y, ?_⟩
        simp only [hadd', hmul', hone'] at hxy hw ⊢
        calc u * x = (v + d) * x := by rw [← hw]
          _ = v * x + d * x := by ring
          _ = v * x + (v * y + 1) := by rw [hxy]
          _ = v * (x + y) + 1 := by ring

lemma z2_coprime_mul_left (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c : M}
    (ha : a ≠ 𝔐.zero) (hb : b ≠ 𝔐.zero) (hc : c ≠ 𝔐.zero)
    (hac : MCoprime 𝔐 a c) (hbc : MCoprime 𝔐 b c) : MCoprime 𝔐 (𝔐.mul a b) c := by
  refine z2_with_semiring h fun inst hadd hmul _ hone => ?_
  let _ : CommSemiring M := inst
  have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
  have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
  have hone' : 𝔐.one = 1 := hone.symm
  intro g hgab hgc
  obtain ⟨x, y, hxy⟩ := z2_bezout h (𝔐.add a c) a c rfl ha hc hac
  obtain ⟨u, v, huv⟩ := z2_bezout h (𝔐.add b c) b c rfl hb hc hbc
  have h1 : 𝔐.mul (𝔐.mul a b) (𝔐.mul x u) =
      𝔐.add (𝔐.mul c (𝔐.add (𝔐.add (𝔐.mul c (𝔐.mul y v)) y) v)) 𝔐.one := by
    simp only [hadd', hmul', hone'] at hxy huv ⊢
    calc (a * b) * (x * u) = (a * x) * (b * u) := by ring
      _ = (c * y + 1) * (c * v + 1) := by rw [hxy, huv]
      _ = c * (c * (y * v) + y + v) + 1 := by ring
  have hdvd1 : MDvd 𝔐 g 𝔐.one := by
    obtain ⟨q1, hq1⟩ := hgab
    obtain ⟨q2, hq2⟩ := hgc
    have hL : MDvd 𝔐 g (𝔐.mul (𝔐.mul a b) (𝔐.mul x u)) :=
      ⟨𝔐.mul q1 (𝔐.mul x u), by rw [hq1, z2_mul_assoc h]⟩
    have hR : MDvd 𝔐 g (𝔐.mul c (𝔐.add (𝔐.add (𝔐.mul c (𝔐.mul y v)) y) v)) :=
      ⟨𝔐.mul q2 _, by rw [hq2, z2_mul_assoc h]⟩
    rw [h1] at hL
    exact z2_dvd_add_cancel h hR hL
  exact z2_dvd_one h hdvd1

lemma z2_exists_common_multiple (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (N : M) :
    ∃ D : M, D ≠ 𝔐.zero ∧ ∀ j : M, 𝔐.lt 𝔐.zero j → (𝔐.lt j N ∨ j = N) → MDvd 𝔐 j D := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let φ : Formula :=
    .exN 1 (.and (fNe (.var 1) .zero)
      (.allN 2 (.imp (.lt .zero (.var 2)) (.imp (fLe (.var 2) (.var 0))
        (.exN 3 (.eq (.var 1) (.mul (.var 2) (.var 3))))))))
  revert N
  refine z2_ind_pred h (mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun n => by
    simp [φ, sat_exN, sat_and, sat_ne, sat_le, HenkinModel.Sat, HenkinModel.evalT, MDvd])) ?_ ?_
  · refine ⟨𝔐.one, by rw [← z2_zero_add h 𝔐.one]; exact z2_add_one_ne_zero h _, fun j hj0 hjle => ?_⟩
    rcases hjle with hlt | rfl
    · exact absurd hlt (z2_not_lt_zero h j)
    · exact absurd hj0 (z2_lt_irrefl h _)
  · rintro k ⟨D, hD0, hD⟩
    refine ⟨𝔐.mul D (𝔐.add k 𝔐.one), ?_, fun j hj0 hjle => ?_⟩
    · intro h0
      rcases z2_mul_eq_zero h h0 with rfl | hk
      · exact hD0 rfl
      · exact z2_add_one_ne_zero h k hk
    · rcases hjle with hlt | rfl
      · obtain ⟨q, hq⟩ := hD j hj0 ((z2_lt_succ_iff h j k).mp hlt)
        exact ⟨𝔐.mul q (𝔐.add k 𝔐.one), by rw [hq, z2_mul_assoc h]⟩
      · exact ⟨D, z2_mul_comm h D _⟩

lemma z2_godel_coprime (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {d N i j : M}
    (hd0 : d ≠ 𝔐.zero)
    (hd : ∀ k : M, 𝔐.lt 𝔐.zero k → (𝔐.lt k N ∨ k = N) → MDvd 𝔐 k d)
    (hij : 𝔐.lt i j) (hjN : 𝔐.lt j N ∨ j = N) :
    MCoprime 𝔐 (𝔐.add 𝔐.one (𝔐.mul (𝔐.add i 𝔐.one) d))
               (𝔐.add 𝔐.one (𝔐.mul (𝔐.add j 𝔐.one) d)) := by
  refine z2_with_semiring h fun inst hadd hmul _ hone => ?_
  let _ : CommSemiring M := inst
  have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
  have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
  have hone' : 𝔐.one = 1 := hone.symm
  intro g hgi hgj
  obtain ⟨k', hk'⟩ := (z2_lt_iff_exists_add h i j).mp hij
  set k := 𝔐.add k' 𝔐.one
  have hk_pos : 𝔐.lt 𝔐.zero k := (z2_lt_iff_exists_add h _ _).mpr ⟨k', z2_zero_add h _⟩
  have hk_le : 𝔐.lt k N ∨ k = N := by
    have hkj : 𝔐.lt k j ∨ k = j := (z2_le_iff_exists_add h k j).mpr ⟨i, by rw [z2_add_comm h k i]; exact hk'⟩
    rcases hkj with h1 | rfl
    · rcases hjN with h2 | rfl
      · exact Or.inl (z2_lt_trans h h1 h2)
      · exact Or.inl h1
    · exact hjN
  have hg_kd : MDvd 𝔐 g (𝔐.mul k d) := by
    have hsum : 𝔐.add (𝔐.add 𝔐.one (𝔐.mul (𝔐.add i 𝔐.one) d)) (𝔐.mul k d) =
        𝔐.add 𝔐.one (𝔐.mul (𝔐.add j 𝔐.one) d) := by
      simp only [hadd', hmul', hone'] at hk' ⊢
      rw [← hk']; ring
    exact z2_dvd_add_cancel h hgi (hsum.symm ▸ hgj)
  have hg0 : g ≠ 𝔐.zero := by
    rintro rfl
    obtain ⟨q, hq⟩ := hgi
    rw [z2_zero_mul h, z2_add_comm h] at hq
    exact z2_add_one_ne_zero h _ hq
  have hgd_cop : MCoprime 𝔐 g d := by
    intro r hrg hrd
    obtain ⟨q1, rfl⟩ := hrg
    obtain ⟨q2, hq2⟩ := hgi
    obtain ⟨q3, hq3⟩ := hrd
    have h1 : MDvd 𝔐 r (𝔐.add 𝔐.one (𝔐.mul (𝔐.add i 𝔐.one) d)) :=
      ⟨𝔐.mul q1 q2, by rw [hq2, z2_mul_assoc h]⟩
    have h2 : MDvd 𝔐 r (𝔐.mul (𝔐.add i 𝔐.one) d) :=
      ⟨𝔐.mul (𝔐.add i 𝔐.one) q3, by
        simp only [hadd', hmul', hone'] at hq3 ⊢
        rw [hq3]; ring⟩
    rw [z2_add_comm h] at h1
    exact z2_dvd_one h (z2_dvd_add_cancel h h2 h1)
  obtain ⟨x, y, hxy⟩ := z2_bezout h (𝔐.add g d) g d rfl hg0 hd0 hgd_cop
  have hgk : MDvd 𝔐 g k := by
    obtain ⟨q, hq⟩ := hg_kd
    have heq : 𝔐.mul g (𝔐.mul k x) = 𝔐.add (𝔐.mul g (𝔐.mul q y)) k := by
      simp only [hadd', hmul', hone'] at hxy hq ⊢
      calc g * (k * x) = k * (g * x) := by ring
        _ = k * (d * y + 1) := by rw [hxy]
        _ = (k * d) * y + k := by ring
        _ = (g * q) * y + k := by rw [hq]
        _ = g * (q * y) + k := by ring
    exact z2_dvd_add_cancel h ⟨𝔐.mul q y, rfl⟩ ⟨𝔐.mul k x, heq.symm⟩
  obtain ⟨q1, hq1⟩ := hgk
  obtain ⟨q2, hq2⟩ := hd k hk_pos hk_le
  have hgd : MDvd 𝔐 g d := ⟨𝔐.mul q1 q2, by rw [hq2, hq1, z2_mul_assoc h]⟩
  exact hgd_cop g ⟨𝔐.one, (z2_mul_one h g).symm⟩ hgd

/-- Gödel's β-function encoding for any binary-valued definable sequence on `i < N` in `M`. -/
lemma z2_godel_beta_bool (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets]
    {P : M → Prop} (hP : MInSets 𝔐 P) (N : M) :
    ∃ c d : M, ∀ i : M, 𝔐.lt i N →
      (P i → MBeta 𝔐 c d i 𝔐.one) ∧ (¬ P i → MBeta 𝔐 c d i 𝔐.zero) := by
  refine z2_with_semiring h fun inst hadd hmul _ hone => ?_
  let _ : CommSemiring M := inst
  have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
  have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
  have hone' : 𝔐.one = 1 := hone.symm
  obtain ⟨d, hd0, hd⟩ := z2_exists_common_multiple h N
  obtain ⟨X, hX, hXP⟩ := hP
  let σ : ℕ → 𝔐.sets := fun _ => ⟨X, hX⟩
  let ρ : ℕ → M := fun k => if k = 1 then d else if k = 2 then N else 𝔐.zero
  let fMod (i : NTerm) : NTerm := .add .one (.mul (.add i .one) (.var 1))
  let fRem (a b r : NTerm) : Formula := .and (.lt r b) (.exN 6 (.eq a (.add (.mul (.var 6) b) r)))
  let φ : Formula :=
    .imp (fLe (.var 0) (.var 2))
      (.exN 3 (.exN 4 (.and (fNe (.var 4) .zero)
        (.and
          (.allN 5 (.imp (.lt (.var 5) (.var 0))
            (.and (.imp (.mem (.var 5) 0) (fRem (.var 3) (fMod (.var 5)) .one))
                  (.imp (.neg (.mem (.var 5) 0)) (fRem (.var 3) (fMod (.var 5)) .zero)))))
          (.and
            (.allN 5 (.imp (.lt (.var 5) (.var 0)) (.exN 6 (.eq (.var 4) (.mul (fMod (.var 5)) (.var 6))))))
            (.allN 5 (.imp (fLe (.var 0) (.var 5)) (.imp (fLe (.var 5) (.var 2))
              (.allN 7 (.imp (.exN 6 (.eq (.var 4) (.mul (.var 7) (.var 6))))
                (.imp (.exN 6 (.eq (fMod (.var 5)) (.mul (.var 7) (.var 6)))) (.eq (.var 7) .one))))))))))))
  have hInd : ∀ n : M, (𝔐.lt n N ∨ n = N) →
      ∃ c Mprod : M, Mprod ≠ 𝔐.zero ∧
        (∀ i : M, 𝔐.lt i n → (P i → MBeta 𝔐 c d i 𝔐.one) ∧ (¬ P i → MBeta 𝔐 c d i 𝔐.zero)) ∧
        (∀ i : M, 𝔐.lt i n → MDvd 𝔐 (𝔐.add 𝔐.one (𝔐.mul (𝔐.add i 𝔐.one) d)) Mprod) ∧
        (∀ j : M, (𝔐.lt n j ∨ n = j) → (𝔐.lt j N ∨ j = N) →
          MCoprime 𝔐 Mprod (𝔐.add 𝔐.one (𝔐.mul (𝔐.add j 𝔐.one) d))) := by
    refine z2_ind_pred h (mInSets_of_sat h φ 0 ρ σ (fun n => by
      simp [φ, fRem, fMod, sat_le, sat_exN, sat_and, sat_ne, sat_neg, HenkinModel.Sat,
        HenkinModel.evalT, ρ, σ, hXP, MBeta, MRem, MDvd, MCoprime])) ?_ ?_
    · intro _
      refine ⟨𝔐.zero, 𝔐.one, by rw [← z2_zero_add h 𝔐.one]; exact z2_add_one_ne_zero h _,
        fun i hi => (z2_not_lt_zero h i hi).elim,
        fun i hi => (z2_not_lt_zero h i hi).elim,
        fun j _ _ g hg1 _ => z2_dvd_one h hg1⟩
    · intro n ihn hn1_le
      have hn_lt : 𝔐.lt n N := by
        rcases hn1_le with hlt | rfl
        · exact z2_lt_trans h ((z2_lt_succ_iff h n n).mpr (Or.inr rfl)) hlt
        · exact (z2_lt_succ_iff h n n).mpr (Or.inr rfl)
      obtain ⟨c, Mp, hMp0, hc, hMp_dvd, hMp_cop⟩ := ihn (Or.inl hn_lt)
      set m := 𝔐.add 𝔐.one (𝔐.mul (𝔐.add n 𝔐.one) d)
      have hm0 : m ≠ 𝔐.zero := by
        dsimp only [m]; rw [z2_add_comm h]; exact z2_add_one_ne_zero h _
      have hcop_nm : MCoprime 𝔐 Mp m := hMp_cop n (Or.inr rfl) (Or.inl hn_lt)
      obtain ⟨x, y, hxy⟩ := z2_bezout h (𝔐.add Mp m) Mp m rfl hMp0 hm0 hcop_nm
      obtain ⟨u, v, huv⟩ := z2_bezout h (𝔐.add m Mp) m Mp rfl hm0 hMp0
        (fun g h1 h2 => hcop_nm g h2 h1)
      let val : M := by classical exact if P n then 𝔐.one else 𝔐.zero
      let c' : M := 𝔐.add (𝔐.mul c (𝔐.mul m u)) (𝔐.mul val (𝔐.mul Mp x))
      refine ⟨c', 𝔐.mul Mp m, ?_, ?_, ?_, ?_⟩
      · intro h0
        rcases z2_mul_eq_zero h h0 with h1 | h2
        · exact hMp0 h1
        · exact hm0 h2
      · intro i hi
        rcases (z2_lt_succ_iff h i n).mp hi with hlt | heqin
        · obtain ⟨qMp, hqMp⟩ := hMp_dvd i hlt
          set mi := 𝔐.add 𝔐.one (𝔐.mul (𝔐.add i 𝔐.one) d)
          have hc'_eq : ∀ r : M, MRem 𝔐 c mi r → MRem 𝔐 c' mi r := by
            rintro r ⟨hrm, q, hq⟩
            refine ⟨hrm, 𝔐.add q (𝔐.mul qMp (𝔐.add (𝔐.mul c v) (𝔐.mul val x))), ?_⟩
            dsimp only [c']
            simp only [hadd', hmul', hone'] at huv hqMp hq ⊢
            calc c * (m * u) + val * (Mp * x) = c * (Mp * v + 1) + val * (Mp * x) := by rw [huv]
              _ = c + Mp * (c * v + val * x) := by ring
              _ = (q * mi + r) + (mi * qMp) * (c * v + val * x) := by rw [hq, hqMp]
              _ = (q + qMp * (c * v + val * x)) * mi + r := by ring
          exact ⟨fun hPi => hc'_eq _ ((hc i hlt).1 hPi), fun hnPi => hc'_eq _ ((hc i hlt).2 hnPi)⟩
        · rw [heqin]
          have hval_lt : 𝔐.lt val m := by
            have hd_pos : 𝔐.lt 𝔐.zero d := by
              rcases z2_cases h d with rfl | ⟨d', rfl⟩
              · exact absurd rfl hd0
              · exact (z2_lt_iff_exists_add h _ _).mpr ⟨d', z2_zero_add h _⟩
            have hmd_pos : 𝔐.lt 𝔐.zero (𝔐.mul (𝔐.add n 𝔐.one) d) := by
              have := z2_mul_lt_mul_left h (z2_add_one_ne_zero h n) hd_pos
              rwa [z2_mul_zero h] at this
            have h1_lt : 𝔐.lt 𝔐.one m := by
              have := z2_add_lt_add_left h 𝔐.one hmd_pos
              rwa [z2_add_zero h] at this
            have h0_lt : 𝔐.lt 𝔐.zero m := z2_lt_trans h
              ((z2_lt_iff_exists_add h _ _).mpr ⟨𝔐.zero, by rw [z2_zero_add h, z2_zero_add h]⟩) h1_lt
            dsimp only [val]; split_ifs <;> assumption
          have hrem_val : MRem 𝔐 c' m val := by
            refine ⟨hval_lt, 𝔐.add (𝔐.mul c u) (𝔐.mul val y), ?_⟩
            dsimp only [c']
            simp only [hadd', hmul', hone'] at hxy ⊢
            rw [hxy]; ring
          constructor
          · intro hPn; dsimp only [val] at hrem_val; rwa [if_pos hPn] at hrem_val
          · intro hnPn; dsimp only [val] at hrem_val; rwa [if_neg hnPn] at hrem_val
      · intro i hi
        rcases (z2_lt_succ_iff h i n).mp hi with hlt | rfl
        · obtain ⟨q, hq⟩ := hMp_dvd i hlt
          exact ⟨𝔐.mul q m, by rw [hq, z2_mul_assoc h]⟩
        · exact ⟨Mp, z2_mul_comm h Mp m⟩
      · intro j hj1 hjN
        have hnj : 𝔐.lt n j := by
          rcases hj1 with hlt | rfl
          · exact z2_lt_trans h ((z2_lt_succ_iff h n n).mpr (Or.inr rfl)) hlt
          · exact (z2_lt_succ_iff h n n).mpr (Or.inr rfl)
        have hmj0 : 𝔐.add 𝔐.one (𝔐.mul (𝔐.add j 𝔐.one) d) ≠ 𝔐.zero := by
          rw [z2_add_comm h]; exact z2_add_one_ne_zero h _
        exact z2_coprime_mul_left h hMp0 hm0 hmj0
          (hMp_cop j (Or.inl hnj) hjN)
          (z2_godel_coprime h hd0 hd hnj hjN)
  obtain ⟨c, _, _, hc, _, _⟩ := hInd N (Or.inr rfl)
  exact ⟨c, d, hc⟩

end Z2Arith

/-! ### Cantor pairing, Veblen formulas, and impredicative well-foundedness inside `IsZ2Model` -/

section Z2Veblen

variable {M : Type} {𝔐 : HenkinModel M}

private def mTwo (𝔐 : HenkinModel M) : M := 𝔐.add 𝔐.one 𝔐.one

private def MCpair (𝔐 : HenkinModel M) (a b z : M) : Prop :=
  𝔐.mul (mTwo 𝔐) z =
    𝔐.add (𝔐.mul (𝔐.add a b) (𝔐.add (𝔐.add a b) 𝔐.one)) (𝔐.mul (mTwo 𝔐) b)

private def MMkPhi (𝔐 : HenkinModel M) (a b t : M) : Prop :=
  ∃ k : M, MCpair 𝔐 a b k ∧ t = 𝔐.add (𝔐.mul (mTwo 𝔐) k) 𝔐.one

private def MMkAdd (𝔐 : HenkinModel M) (a b t : M) : Prop :=
  ∃ k : M, MCpair 𝔐 a b k ∧ t = 𝔐.add (𝔐.mul (mTwo 𝔐) k) (mTwo 𝔐)

private def MVhead (𝔐 : HenkinModel M) (t h : M) : Prop :=
  (t = 𝔐.zero ∧ h = 𝔐.zero) ∨
  ((∃ a b : M, MMkPhi 𝔐 a b t) ∧ h = t) ∨
  (∃ b : M, MMkAdd 𝔐 h b t)

lemma z2_two_ne_zero (h : 𝔐.IsZ2Model) : mTwo 𝔐 ≠ 𝔐.zero := z2_add_one_ne_zero h 𝔐.one

lemma z2_exists_triSum (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (s : M) :
    ∃ t : M, 𝔐.mul (mTwo 𝔐) t = 𝔐.mul s (𝔐.add s 𝔐.one) := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  revert s
  refine z2_ind_pred h (mInSets_of_sat h
    (.exN 1 (.eq (.mul tTwo (.var 1)) (.mul (.var 0) (.add (.var 0) .one))))
    0 (fun _ => 𝔐.zero) σ (fun s => by
      simp [tTwo, mTwo, sat_exN, HenkinModel.Sat, HenkinModel.evalT])) ?_ ?_
  · exact ⟨𝔐.zero, by rw [z2_mul_zero h, z2_zero_mul h]⟩
  · rintro k ⟨t, ht⟩
    refine ⟨𝔐.add t (𝔐.add k 𝔐.one), ?_⟩
    refine z2_with_semiring h fun inst hadd hmul _ hone => ?_
    let _ : CommSemiring M := inst
    have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
    have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
    have hone' : 𝔐.one = 1 := hone.symm
    dsimp only [mTwo] at ht ⊢
    simp only [hadd', hmul', hone'] at ht ⊢
    calc (1 + 1) * (t + (k + 1)) = (1 + 1) * t + (1 + 1) * (k + 1) := by ring
      _ = k * (k + 1) + (1 + 1) * (k + 1) := by rw [ht]
      _ = (k + 1) * (k + 1 + 1) := by ring

lemma z2_cpair_exists (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (a b : M) :
    ∃ z : M, MCpair 𝔐 a b z := by
  obtain ⟨t, ht⟩ := z2_exists_triSum h (𝔐.add a b)
  exact ⟨𝔐.add t b, by unfold MCpair; rw [z2_mul_add h, ht]⟩

lemma z2_cpair_unique (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b z₁ z₂ : M}
    (h1 : MCpair 𝔐 a b z₁) (h2 : MCpair 𝔐 a b z₂) : z₁ = z₂ :=
  z2_mul_left_cancel h (z2_two_ne_zero h) (h1.trans h2.symm)

lemma z2_cpair_lt_of_add_lt (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d z₁ z₂ : M}
    (h1 : MCpair 𝔐 a b z₁) (h2 : MCpair 𝔐 c d z₂) (hlt : 𝔐.lt (𝔐.add a b) (𝔐.add c d)) :
    𝔐.lt z₁ z₂ := by
  obtain ⟨w, hw⟩ := (z2_lt_iff_exists_add h _ _).mp hlt
  have h2lt : 𝔐.lt (𝔐.mul (mTwo 𝔐) z₁) (𝔐.mul (mTwo 𝔐) z₂) := by
    rw [h1, h2]
    refine z2_with_semiring h fun inst hadd hmul _ hone => ?_
    let _ : CommSemiring M := inst
    have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
    have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
    have hone' : 𝔐.one = 1 := hone.symm
    rw [z2_lt_iff_exists_add h]
    -- (c+d)(c+d+1) + 2d - ((a+b)(a+b+1) + 2b) = (s+1+w)(s+2+w) + 2d - s(s+1) - 2b
    -- = 2a + 2d + w*(2s + w + 3) + 2 = (2a + 2d + w*(2s + w + 3) + 1) + 1!
    refine ⟨𝔐.add (𝔐.add (𝔐.mul (mTwo 𝔐) a) (𝔐.mul (mTwo 𝔐) d))
      (𝔐.add (𝔐.mul w (𝔐.add (𝔐.mul (mTwo 𝔐) (𝔐.add a b)) (𝔐.add w (𝔐.add (mTwo 𝔐) 𝔐.one)))) 𝔐.one), ?_⟩
    dsimp only [mTwo]
    simp only [hadd', hmul', hone'] at hw ⊢
    rw [← hw]; ring
  rcases z2_lt_trichotomy h z₁ z₂ with hlt' | rfl | hgt'
  · exact hlt'
  · exact absurd h2lt (z2_lt_irrefl h _)
  · exact absurd h2lt (z2_lt_asymm h (z2_mul_lt_mul_left h (z2_two_ne_zero h) hgt'))

lemma z2_cpair_inj (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d z : M}
    (h1 : MCpair 𝔐 a b z) (h2 : MCpair 𝔐 c d z) : a = c ∧ b = d := by
  have hs : 𝔐.add a b = 𝔐.add c d := by
    rcases z2_lt_trichotomy h (𝔐.add a b) (𝔐.add c d) with hlt | heq | hgt
    · exact absurd (z2_cpair_lt_of_add_lt h h1 h2 hlt) (z2_lt_irrefl h z)
    · exact heq
    · exact absurd (z2_cpair_lt_of_add_lt h h2 h1 hgt) (z2_lt_irrefl h z)
  have hb2 : 𝔐.mul (mTwo 𝔐) b = 𝔐.mul (mTwo 𝔐) d := by
    have heq := h1.symm.trans h2
    rw [hs] at heq
    exact z2_add_left_cancel h heq
  have hb : b = d := z2_mul_left_cancel h (z2_two_ne_zero h) hb2
  subst hb
  exact ⟨z2_add_right_cancel h hs, rfl⟩

lemma z2_cpair_surj (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (k : M) :
    ∃ a b : M, MCpair 𝔐 a b k := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let fCp (a b z : NTerm) : Formula :=
    .eq (.mul tTwo z) (.add (.mul (.add a b) (.add (.add a b) .one)) (.mul tTwo b))
  revert k
  refine z2_ind_pred h (mInSets_of_sat h (.exN 1 (.exN 2 (fCp (.var 1) (.var 2) (.var 0))))
    0 (fun _ => 𝔐.zero) σ (fun k => by
      simp [fCp, tTwo, mTwo, sat_exN, HenkinModel.Sat, HenkinModel.evalT, MCpair])) ?_ ?_
  · refine ⟨𝔐.zero, 𝔐.zero, ?_⟩
    unfold MCpair; rw [z2_mul_zero h, z2_add_zero h, z2_add_zero h, z2_zero_mul h]
  · rintro k ⟨a, b, hab⟩
    rcases z2_cases h a with rfl | ⟨a', rfl⟩
    · refine ⟨𝔐.add b 𝔐.one, 𝔐.zero, ?_⟩
      refine z2_with_semiring h fun inst hadd hmul hzero hone => ?_
      let _ : CommSemiring M := inst
      have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
      have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
      have hzero' : 𝔐.zero = 0 := hzero.symm
      have hone' : 𝔐.one = 1 := hone.symm
      unfold MCpair mTwo at hab ⊢
      simp only [hadd', hmul', hzero', hone'] at hab ⊢
      calc (1 + 1) * (k + 1) = (1 + 1) * k + (1 + 1) := by ring
        _ = (0 + b) * (0 + b + 1) + (1 + 1) * b + (1 + 1) := by rw [hab]
        _ = (b + 1 + 0) * (b + 1 + 0 + 1) + (1 + 1) * 0 := by ring
    · refine ⟨a', 𝔐.add b 𝔐.one, ?_⟩
      refine z2_with_semiring h fun inst hadd hmul _ hone => ?_
      let _ : CommSemiring M := inst
      have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
      have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
      have hone' : 𝔐.one = 1 := hone.symm
      unfold MCpair mTwo at hab ⊢
      simp only [hadd', hmul', hone'] at hab ⊢
      calc (1 + 1) * (k + 1) = (1 + 1) * k + (1 + 1) := by ring
        _ = (a' + 1 + b) * (a' + 1 + b + 1) + (1 + 1) * b + (1 + 1) := by rw [hab]
        _ = (a' + (b + 1)) * (a' + (b + 1) + 1) + (1 + 1) * (b + 1) := by ring

lemma z2_le_cpair_left (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b z : M}
    (hz : MCpair 𝔐 a b z) : 𝔐.lt a z ∨ a = z := by
  by_contra hnot
  have hza : 𝔐.lt z a := by
    rcases z2_lt_trichotomy h a z with h1 | h1 | h1
    · exact absurd (Or.inl h1) hnot
    · exact absurd (Or.inr h1) hnot
    · exact h1
  have h2lt : 𝔐.lt (𝔐.mul (mTwo 𝔐) z) (𝔐.mul (mTwo 𝔐) a) :=
    z2_mul_lt_mul_left h (z2_two_ne_zero h) hza
  have hge : 𝔐.lt (𝔐.mul (mTwo 𝔐) a) (𝔐.mul (mTwo 𝔐) z) ∨ 𝔐.mul (mTwo 𝔐) a = 𝔐.mul (mTwo 𝔐) z := by
    rw [hz, z2_le_iff_exists_add h]
    -- (a+b)(a+b+1) + 2b - 2a = a^2 + 2ab + b^2 + 3b - a. Since a=0 -> ok, a=a'+1 -> a^2 - a = a'*(a'+1)!
    rcases z2_cases h a with rfl | ⟨a', rfl⟩
    · exact ⟨𝔐.add (𝔐.mul (𝔐.add 𝔐.zero b) (𝔐.add (𝔐.add 𝔐.zero b) 𝔐.one)) (𝔐.mul (mTwo 𝔐) b), by
        rw [z2_mul_zero h, z2_zero_add h]⟩
    · refine ⟨𝔐.add (𝔐.mul a' a') (𝔐.add (𝔐.mul (mTwo 𝔐) (𝔐.mul (𝔐.add a' 𝔐.one) b))
        (𝔐.add (𝔐.mul b b) (𝔐.add (𝔐.mul (mTwo 𝔐) b) (𝔐.add b a')))), ?_⟩
      refine z2_with_semiring h fun inst hadd hmul _ hone => ?_
      let _ : CommSemiring M := inst
      have hadd' : ∀ x y : M, 𝔐.add x y = x + y := fun x y => congrFun (congrFun hadd.symm x) y
      have hmul' : ∀ x y : M, 𝔐.mul x y = x * y := fun x y => congrFun (congrFun hmul.symm x) y
      have hone' : 𝔐.one = 1 := hone.symm
      dsimp only [mTwo]
      simp only [hadd', hmul', hone']; ring
  rcases hge with h1 | h1
  · exact z2_lt_asymm h h2lt h1
  · exact z2_lt_irrefl h _ (h1 ▸ h2lt)

lemma z2_le_cpair_right (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b z : M}
    (hz : MCpair 𝔐 a b z) : 𝔐.lt b z ∨ b = z := by
  have h2le : 𝔐.lt (𝔐.mul (mTwo 𝔐) b) (𝔐.mul (mTwo 𝔐) z) ∨ 𝔐.mul (mTwo 𝔐) b = 𝔐.mul (mTwo 𝔐) z := by
    rw [hz, z2_le_iff_exists_add h]
    exact ⟨𝔐.mul (𝔐.add a b) (𝔐.add (𝔐.add a b) 𝔐.one), z2_add_comm h _ _⟩
  rcases z2_lt_trichotomy h b z with h1 | rfl | hgt
  · exact Or.inl h1
  · exact Or.inr rfl
  · have h2lt := z2_mul_lt_mul_left h (z2_two_ne_zero h) hgt
    rcases h2le with h1 | h1
    · exact absurd h1 (z2_lt_asymm h h2lt)
    · exact absurd h2lt (h1 ▸ z2_lt_irrefl h _)

lemma z2_lt_mkPhi (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b t : M}
    (ht : MMkPhi 𝔐 a b t) : 𝔐.lt a t ∧ 𝔐.lt b t := by
  obtain ⟨k, hk, rfl⟩ := ht
  have hk_lt : 𝔐.lt k (𝔐.add (𝔐.mul (mTwo 𝔐) k) 𝔐.one) := by
    refine (z2_lt_iff_exists_add h _ _).mpr ⟨k, ?_⟩
    dsimp only [mTwo]; rw [z2_add_mul h, z2_one_mul h, z2_add_assoc h]
  constructor
  · rcases z2_le_cpair_left h hk with h1 | rfl
    · exact z2_lt_trans h h1 hk_lt
    · exact hk_lt
  · rcases z2_le_cpair_right h hk with h1 | rfl
    · exact z2_lt_trans h h1 hk_lt
    · exact hk_lt

lemma z2_lt_mkAdd (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b t : M}
    (ht : MMkAdd 𝔐 a b t) : 𝔐.lt a t ∧ 𝔐.lt b t := by
  obtain ⟨k, hk, rfl⟩ := ht
  have hk_lt : 𝔐.lt k (𝔐.add (𝔐.mul (mTwo 𝔐) k) (mTwo 𝔐)) := by
    refine (z2_lt_iff_exists_add h _ _).mpr ⟨𝔐.add k 𝔐.one, ?_⟩
    dsimp only [mTwo]; rw [z2_add_mul h, z2_one_mul h, z2_add_assoc h, z2_add_assoc h]
  constructor
  · rcases z2_le_cpair_left h hk with h1 | rfl
    · exact z2_lt_trans h h1 hk_lt
    · exact hk_lt
  · rcases z2_le_cpair_right h hk with h1 | rfl
    · exact z2_lt_trans h h1 hk_lt
    · exact hk_lt

lemma z2_vterm_cases (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (t : M) :
    t = 𝔐.zero ∨ (∃ a b : M, MMkPhi 𝔐 a b t) ∨ (∃ a b : M, MMkAdd 𝔐 a b t) := by
  rcases z2_cases h t with rfl | ⟨t', rfl⟩
  · exact Or.inl rfl
  · obtain ⟨q, r, hqr, hr2⟩ := z2_div_mod h t' (mTwo 𝔐) (z2_two_ne_zero h)
    obtain ⟨a, b, hab⟩ := z2_cpair_surj h q
    have hr01 : r = 𝔐.zero ∨ r = 𝔐.one := by
      dsimp only [mTwo] at hr2
      rcases (z2_lt_succ_iff h r 𝔐.one).mp hr2 with hlt | rfl
      · rcases (z2_lt_succ_iff h r 𝔐.zero).mp (by rwa [z2_zero_add h]) with h0 | rfl
        · exact absurd h0 (z2_not_lt_zero h r)
        · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hr01 with rfl | rfl
    · refine Or.inr (Or.inl ⟨a, b, q, hab, ?_⟩)
      rw [hqr, z2_add_zero h, z2_mul_comm h q (mTwo 𝔐)]
    · refine Or.inr (Or.inr ⟨a, b, q, hab, ?_⟩)
      rw [hqr, z2_mul_comm h q (mTwo 𝔐), z2_add_assoc h]; rfl

lemma z2_mkPhi_ne_zero (h : 𝔐.IsZ2Model) {a b t : M} (ht : MMkPhi 𝔐 a b t) : t ≠ 𝔐.zero := by
  obtain ⟨k, _, rfl⟩ := ht; exact z2_add_one_ne_zero h _

lemma z2_mkAdd_ne_zero (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b t : M} (ht : MMkAdd 𝔐 a b t) :
    t ≠ 𝔐.zero := by
  obtain ⟨k, _, rfl⟩ := ht
  dsimp only [mTwo]; rw [z2_add_succ h]; exact z2_add_one_ne_zero h _

lemma z2_mkPhi_ne_mkAdd (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d t : M}
    (h1 : MMkPhi 𝔐 a b t) (h2 : MMkAdd 𝔐 c d t) : False := by
  obtain ⟨k1, _, rfl⟩ := h1
  obtain ⟨k2, _, heq⟩ := h2
  have hzero_lt_one : 𝔐.lt 𝔐.zero 𝔐.one := (z2_lt_iff_exists_add h _ _).mpr ⟨𝔐.zero, by rw [z2_zero_add h, z2_zero_add h]⟩
  have hone_lt_two : 𝔐.lt 𝔐.one (mTwo 𝔐) := (z2_lt_succ_iff h _ _).mpr (Or.inr rfl)
  have hzero_lt_two : 𝔐.lt 𝔐.zero (mTwo 𝔐) := z2_lt_trans h hzero_lt_one hone_lt_two
  have hrem1 : 𝔐.add (𝔐.mul (mTwo 𝔐) k1) 𝔐.one = 𝔐.add (𝔐.mul k1 (mTwo 𝔐)) 𝔐.one := by rw [z2_mul_comm h]
  have hrem2 : 𝔐.add (𝔐.mul (mTwo 𝔐) k1) 𝔐.one = 𝔐.add (𝔐.mul (𝔐.add k2 𝔐.one) (mTwo 𝔐)) 𝔐.zero := by
    rw [heq, z2_add_zero h, z2_add_mul h, z2_one_mul h, z2_mul_comm h k2 (mTwo 𝔐)]
  obtain ⟨_, h10⟩ := z2_div_mod_unique h hrem1 hone_lt_two hrem2 hzero_lt_two
  exact z2_add_one_ne_zero h 𝔐.zero (by rw [z2_zero_add h]; exact h10)

lemma z2_mkPhi_inj (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d t : M}
    (h1 : MMkPhi 𝔐 a b t) (h2 : MMkPhi 𝔐 c d t) : a = c ∧ b = d := by
  obtain ⟨k1, hk1, rfl⟩ := h1
  obtain ⟨k2, hk2, heq⟩ := h2
  have hk : k1 = k2 := z2_mul_left_cancel h (z2_two_ne_zero h) (z2_add_one_inj h heq)
  subst hk; exact z2_cpair_inj h hk1 hk2

lemma z2_mkAdd_inj (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d t : M}
    (h1 : MMkAdd 𝔐 a b t) (h2 : MMkAdd 𝔐 c d t) : a = c ∧ b = d := by
  obtain ⟨k1, hk1, rfl⟩ := h1
  obtain ⟨k2, hk2, heq⟩ := h2
  have hk : k1 = k2 := z2_mul_left_cancel h (z2_two_ne_zero h) (z2_add_right_cancel h heq)
  subst hk; exact z2_cpair_inj h hk1 hk2

/-! #### Arithmetical formulas `fVlt`, `fVnf`, `fOrd` -/

def fCpair (a b z : NTerm) : Formula :=
  .eq (.mul tTwo z) (.add (.mul (.add a b) (tSucc (.add a b))) (.mul tTwo b))

def fMkPhi (a b t : NTerm) (kVar : ℕ) : Formula :=
  .exN kVar (.and (fCpair a b (.var kVar)) (.eq t (.add (.mul tTwo (.var kVar)) .one)))

def fMkAdd (a b t : NTerm) (kVar : ℕ) : Formula :=
  .exN kVar (.and (fCpair a b (.var kVar)) (.eq t (.add (.mul tTwo (.var kVar)) tTwo)))

def fBetaBit (c d i v : NTerm) (qVar : ℕ) : Formula :=
  let m := NTerm.add .one (.mul (tSucc i) d)
  .and (.lt v m) (.exN qVar (.eq c (.add (.mul (.var qVar) m) v)))

def fLook (c d u v : NTerm) (kVar qVar : ℕ) : Formula :=
  .exN kVar (.and (fCpair u v (.var kVar)) (fBetaBit c d (.var kVar) .one qVar))

def fVltRHS (c d u v : NTerm) : Formula :=
  let look (x y : NTerm) := fLook c d x y 30 31
  let case0 := .and (.eq u .zero) (fNe v .zero)
  let casePP :=
    .exN 22 (.exN 23 (.and (fMkPhi (.var 22) (.var 23) u 28)
      (.exN 24 (.exN 25 (.and (fMkPhi (.var 24) (.var 25) v 28)
        (fOr (fOr (.and (look (.var 22) (.var 24)) (look (.var 23) v))
                  (.and (.eq (.var 22) (.var 24)) (look (.var 23) (.var 25))))
             (.and (look (.var 24) (.var 22)) (look u (.var 25)))))))))
  let casePA :=
    .exN 22 (.exN 23 (.and (fMkPhi (.var 22) (.var 23) u 28)
      (.exN 24 (.exN 25 (.and (fMkAdd (.var 24) (.var 25) v 28)
        (fOr (look u (.var 24)) (.eq u (.var 24))))))))
  let caseAP :=
    .exN 22 (.exN 23 (.and (fMkAdd (.var 22) (.var 23) u 28)
      (.exN 24 (.exN 25 (.and (fMkPhi (.var 24) (.var 25) v 28)
        (look (.var 22) v))))))
  let caseAA :=
    .exN 22 (.exN 23 (.and (fMkAdd (.var 22) (.var 23) u 28)
      (.exN 24 (.exN 25 (.and (fMkAdd (.var 24) (.var 25) v 28)
        (fOr (look (.var 22) (.var 24)) (.and (.eq (.var 22) (.var 24)) (look (.var 23) (.var 25)))))))))
  fOr (fOr (fOr (fOr case0 casePP) casePA) caseAP) caseAA

def fVltStep : Formula :=
  let c := NTerm.var 15; let d := NTerm.var 16; let k := NTerm.var 18
  .and (fOr (fBetaBit c d k .zero 31) (fBetaBit c d k .one 31))
    (.allN 20 (.allN 21 (.imp (fCpair (.var 20) (.var 21) k)
      (fIff (fBetaBit c d k .one 31) (fVltRHS c d (.var 20) (.var 21))))))

/-- Arithmetical formula for `vlt x y` (requires `nMaxVar x ≤ 15`, `nMaxVar y ≤ 15`). -/
def fVlt (x y : NTerm) : Formula :=
  .exN 15 (.exN 16 (.exN 17
    (.and (fCpair x y (.var 17))
      (.and (.allN 18 (.imp (fLe (.var 18) (.var 17)) fVltStep))
        (fBetaBit (.var 15) (.var 16) (.var 17) .one 31)))))

def fVhead (t h : NTerm) : Formula :=
  fOr (.and (.eq t .zero) (.eq h .zero))
    (fOr (.and (.exN 13 (.exN 14 (fMkPhi (.var 13) (.var 14) t 28))) (.eq h t))
      (.exN 13 (fMkAdd h (.var 13) t 28)))

def fVnfStep : Formula :=
  let c := NTerm.var 5; let d := NTerm.var 6; let s := NTerm.var 8
  let case0 := Formula.eq s .zero
  let caseP :=
    .exN 10 (.exN 11 (.and (fMkPhi (.var 10) (.var 11) s 28)
      (.and (fBetaBit c d (.var 10) .one 14)
        (.and (fBetaBit c d (.var 11) .one 14)
          (.allN 12 (.allN 13 (.imp (fMkPhi (.var 12) (.var 13) (.var 11) 28)
            (.neg (fVlt (.var 10) (.var 12))))))))))
  let caseA :=
    .exN 10 (.exN 11 (.and (fMkAdd (.var 10) (.var 11) s 28)
      (.and (fBetaBit c d (.var 10) .one 14)
        (.and (fBetaBit c d (.var 11) .one 14)
          (.and (.exN 12 (.exN 13 (fMkPhi (.var 12) (.var 13) (.var 10) 28)))
            (.and (fNe (.var 11) .zero)
              (.allN 12 (.imp (fVhead (.var 11) (.var 12))
                (.neg (fVlt (.var 10) (.var 12)))))))))))
  .and (fOr (fBetaBit c d s .zero 14) (fBetaBit c d s .one 14))
    (fIff (fBetaBit c d s .one 14) (fOr (fOr case0 caseP) caseA))

/-- Arithmetical formula for `vnf t` (requires `nMaxVar t ≤ 5`). -/
def fVnf (t : NTerm) : Formula :=
  .exN 5 (.exN 6 (.and (.allN 8 (.imp (fLe (.var 8) t) fVnfStep))
    (fBetaBit (.var 5) (.var 6) t .one 14)))

/-- Arithmetical formula `φ_ord(x₀, x₁)` defining `rVeblenTop`. -/
def fOrd : Formula :=
  .and (fNe (.var 0) .zero)
    (fOr (.eq (.var 1) .zero)
      (.exN 2 (.exN 3 (.and (.eq (.var 0) (tSucc (.var 2)))
        (.and (.eq (.var 1) (tSucc (.var 3)))
          (fOr (.and (fVnf (.var 2)) (.and (fVnf (.var 3)) (fVlt (.var 2) (.var 3))))
               (.and (.neg (fVnf (.var 2))) (fOr (fVnf (.var 3)) (.lt (.var 2) (.var 3))))))))))

lemma isArith_fCpair (a b z : NTerm) : (fCpair a b z).IsArithmetical := trivial
lemma isArith_fMkPhi (a b t : NTerm) (k : ℕ) : (fMkPhi a b t k).IsArithmetical :=
  isArith_exN (isArith_and trivial trivial)
lemma isArith_fMkAdd (a b t : NTerm) (k : ℕ) : (fMkAdd a b t k).IsArithmetical :=
  isArith_exN (isArith_and trivial trivial)
lemma isArith_fBetaBit (c d i v : NTerm) (q : ℕ) : (fBetaBit c d i v q).IsArithmetical :=
  isArith_and trivial (isArith_exN trivial)
lemma isArith_fLook (c d u v : NTerm) (k q : ℕ) : (fLook c d u v k q).IsArithmetical :=
  isArith_exN (isArith_and trivial (isArith_fBetaBit _ _ _ _ _))
lemma isArith_fVltRHS (c d u v : NTerm) : (fVltRHS c d u v).IsArithmetical := by
  unfold fVltRHS
  repeat (first | apply isArith_or | apply isArith_and | apply isArith_exN | apply isArith_ne |
    apply isArith_fMkPhi | apply isArith_fMkAdd | apply isArith_fLook | exact trivial)
lemma isArith_fVltStep : fVltStep.IsArithmetical := by
  unfold fVltStep
  refine isArith_and (isArith_or (isArith_fBetaBit ..) (isArith_fBetaBit ..)) ?_
  exact ⟨trivial, isArith_iff (isArith_fBetaBit ..) (isArith_fVltRHS ..)⟩
lemma isArith_fVlt (x y : NTerm) : (fVlt x y).IsArithmetical := by
  unfold fVlt
  exact isArith_exN (isArith_exN (isArith_exN
    (isArith_and trivial (isArith_and ⟨isArith_le .., isArith_fVltStep⟩ (isArith_fBetaBit ..)))))
lemma isArith_fVhead (t h : NTerm) : (fVhead t h).IsArithmetical := by
  unfold fVhead
  exact isArith_or (isArith_and trivial trivial)
    (isArith_or (isArith_and (isArith_exN (isArith_exN (isArith_fMkPhi ..))) trivial)
      (isArith_exN (isArith_fMkAdd ..)))
lemma isArith_fVnfStep : fVnfStep.IsArithmetical := by
  unfold fVnfStep
  refine isArith_and (isArith_or (isArith_fBetaBit ..) (isArith_fBetaBit ..))
    (isArith_iff (isArith_fBetaBit ..) (isArith_or (isArith_or trivial ?_) ?_))
  · exact isArith_exN (isArith_exN (isArith_and (isArith_fMkPhi ..)
      (isArith_and (isArith_fBetaBit ..) (isArith_and (isArith_fBetaBit ..)
        ⟨isArith_fMkPhi .., isArith_neg (isArith_fVlt ..)⟩))))
  · exact isArith_exN (isArith_exN (isArith_and (isArith_fMkAdd ..)
      (isArith_and (isArith_fBetaBit ..) (isArith_and (isArith_fBetaBit ..)
        (isArith_and (isArith_exN (isArith_exN (isArith_fMkPhi ..)))
          (isArith_and (isArith_ne ..) ⟨isArith_fVhead .., isArith_neg (isArith_fVlt ..)⟩))))))
lemma isArith_fVnf (t : NTerm) : (fVnf t).IsArithmetical := by
  unfold fVnf
  exact isArith_exN (isArith_exN (isArith_and ⟨isArith_le .., isArith_fVnfStep⟩ (isArith_fBetaBit ..)))
lemma isArith_fOrd : fOrd.IsArithmetical := by
  unfold fOrd
  exact isArith_and (isArith_ne ..) (isArith_or trivial
    (isArith_exN (isArith_exN (isArith_and trivial (isArith_and trivial
      (isArith_or (isArith_and (isArith_fVnf ..) (isArith_and (isArith_fVnf ..) (isArith_fVlt ..)))
        (isArith_and (isArith_neg (isArith_fVnf ..)) (isArith_or (isArith_fVnf ..) trivial))))))))

/-! #### Semantics of `fVlt`, `fVnf`, `fOrd` in any `IsZ2Model` -/

private def MVltRHS (𝔐 : HenkinModel M) (L : M → M → Prop) (u v : M) : Prop :=
  (u = 𝔐.zero ∧ v ≠ 𝔐.zero) ∨
  (∃ a b : M, MMkPhi 𝔐 a b u ∧ ∃ c d : M, MMkPhi 𝔐 c d v ∧
    ((L a c ∧ L b v) ∨ (a = c ∧ L b d) ∨ (L c a ∧ L u d))) ∨
  (∃ a b : M, MMkPhi 𝔐 a b u ∧ ∃ c d : M, MMkAdd 𝔐 c d v ∧ (L u c ∨ u = c)) ∨
  (∃ a b : M, MMkAdd 𝔐 a b u ∧ ∃ c d : M, MMkPhi 𝔐 c d v ∧ L a v) ∨
  (∃ a b : M, MMkAdd 𝔐 a b u ∧ ∃ c d : M, MMkAdd 𝔐 c d v ∧ (L a c ∨ (a = c ∧ L b d)))

private def MIsVltTable (𝔐 : HenkinModel M) (c d K : M) : Prop :=
  ∀ k : M, (𝔐.lt k K ∨ k = K) →
    (MBeta 𝔐 c d k 𝔐.zero ∨ MBeta 𝔐 c d k 𝔐.one) ∧
    ∀ u v : M, MCpair 𝔐 u v k →
      (MBeta 𝔐 c d k 𝔐.one ↔
        MVltRHS 𝔐 (fun x y => ∃ k' : M, MCpair 𝔐 x y k' ∧ MBeta 𝔐 c d k' 𝔐.one) u v)

private def MVlt (𝔐 : HenkinModel M) (x y : M) : Prop :=
  ∃ c d K : M, MCpair 𝔐 x y K ∧ MIsVltTable 𝔐 c d K ∧ MBeta 𝔐 c d K 𝔐.one

private def MIsVnfTable (𝔐 : HenkinModel M) (c d T : M) : Prop :=
  ∀ s : M, (𝔐.lt s T ∨ s = T) →
    (MBeta 𝔐 c d s 𝔐.zero ∨ MBeta 𝔐 c d s 𝔐.one) ∧
    (MBeta 𝔐 c d s 𝔐.one ↔
      s = 𝔐.zero ∨
      (∃ a b : M, MMkPhi 𝔐 a b s ∧ MBeta 𝔐 c d a 𝔐.one ∧ MBeta 𝔐 c d b 𝔐.one ∧
        ∀ e f : M, MMkPhi 𝔐 e f b → ¬ MVlt 𝔐 a e) ∨
      (∃ a b : M, MMkAdd 𝔐 a b s ∧ MBeta 𝔐 c d a 𝔐.one ∧ MBeta 𝔐 c d b 𝔐.one ∧
        (∃ p q : M, MMkPhi 𝔐 p q a) ∧ b ≠ 𝔐.zero ∧
        ∀ h : M, MVhead 𝔐 b h → ¬ MVlt 𝔐 a h))

private def MVnf (𝔐 : HenkinModel M) (t : M) : Prop :=
  ∃ c d : M, MIsVnfTable 𝔐 c d t ∧ MBeta 𝔐 c d t 𝔐.one

private def MOrd (𝔐 : HenkinModel M) (x y : M) : Prop :=
  x ≠ 𝔐.zero ∧ (y = 𝔐.zero ∨
    ∃ a b : M, x = 𝔐.add a 𝔐.one ∧ y = 𝔐.add b 𝔐.one ∧
      ((MVnf 𝔐 a ∧ MVnf 𝔐 b ∧ MVlt 𝔐 a b) ∨
       (¬ MVnf 𝔐 a ∧ (MVnf 𝔐 b ∨ 𝔐.lt a b))))

lemma sat_fCpair (a b z : NTerm) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fCpair a b z) ρ σ ↔ MCpair 𝔐 (𝔐.evalT ρ a) (𝔐.evalT ρ b) (𝔐.evalT ρ z) := Iff.rfl

lemma sat_fBetaBit (c d i v : NTerm) (q : ℕ) (hc : nMaxVar c ≤ q) (hd : nMaxVar d ≤ q)
    (hi : nMaxVar i ≤ q) (hv : nMaxVar v ≤ q) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fBetaBit c d i v q) ρ σ ↔
      MBeta 𝔐 (𝔐.evalT ρ c) (𝔐.evalT ρ d) (𝔐.evalT ρ i) (𝔐.evalT ρ v) := by
  simp only [fBetaBit, tSucc, sat_and, sat_exN, HenkinModel.Sat, HenkinModel.evalT,
    evalT_update_of_maxVar_le 𝔐 ρ q _ c hc, evalT_update_of_maxVar_le 𝔐 ρ q _ d hd,
    evalT_update_of_maxVar_le 𝔐 ρ q _ i hi, evalT_update_of_maxVar_le 𝔐 ρ q _ v hv,
    Function.update_self, MBeta, MRem]

lemma sat_fMkPhi (a b t : NTerm) (k : ℕ) (ha : nMaxVar a ≤ k) (hb : nMaxVar b ≤ k)
    (ht : nMaxVar t ≤ k) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fMkPhi a b t k) ρ σ ↔ MMkPhi 𝔐 (𝔐.evalT ρ a) (𝔐.evalT ρ b) (𝔐.evalT ρ t) := by
  simp only [fMkPhi, sat_exN, sat_and, sat_fCpair, HenkinModel.Sat, HenkinModel.evalT, tTwo, mTwo,
    evalT_update_of_maxVar_le 𝔐 ρ k _ a ha, evalT_update_of_maxVar_le 𝔐 ρ k _ b hb,
    evalT_update_of_maxVar_le 𝔐 ρ k _ t ht, Function.update_self, MMkPhi]

lemma sat_fMkAdd (a b t : NTerm) (k : ℕ) (ha : nMaxVar a ≤ k) (hb : nMaxVar b ≤ k)
    (ht : nMaxVar t ≤ k) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fMkAdd a b t k) ρ σ ↔ MMkAdd 𝔐 (𝔐.evalT ρ a) (𝔐.evalT ρ b) (𝔐.evalT ρ t) := by
  simp only [fMkAdd, sat_exN, sat_and, sat_fCpair, HenkinModel.Sat, HenkinModel.evalT, tTwo, mTwo,
    evalT_update_of_maxVar_le 𝔐 ρ k _ a ha, evalT_update_of_maxVar_le 𝔐 ρ k _ b hb,
    evalT_update_of_maxVar_le 𝔐 ρ k _ t ht, Function.update_self, MMkAdd]

lemma sat_fLook (c d u v : NTerm) (k q : ℕ) (hkq : k < q) (hc : nMaxVar c ≤ k) (hd : nMaxVar d ≤ k)
    (hu : nMaxVar u ≤ k) (hv : nMaxVar v ≤ k) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fLook c d u v k q) ρ σ ↔
      ∃ k' : M, MCpair 𝔐 (𝔐.evalT ρ u) (𝔐.evalT ρ v) k' ∧
        MBeta 𝔐 (𝔐.evalT ρ c) (𝔐.evalT ρ d) k' 𝔐.one := by
  simp only [fLook, sat_exN, sat_and, sat_fCpair,
    sat_fBetaBit c d (.var k) .one q (by omega) (by omega) (by simp [nMaxVar]; omega) (by simp [nMaxVar]),
    evalT_update_of_maxVar_le 𝔐 ρ k _ c hc, evalT_update_of_maxVar_le 𝔐 ρ k _ d hd,
    evalT_update_of_maxVar_le 𝔐 ρ k _ u hu, evalT_update_of_maxVar_le 𝔐 ρ k _ v hv,
    HenkinModel.evalT, Function.update_self]

lemma sat_fVltRHS (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fVltRHS (.var 15) (.var 16) (.var 20) (.var 21)) ρ σ ↔
      MVltRHS 𝔐 (fun x y => ∃ k' : M, MCpair 𝔐 x y k' ∧ MBeta 𝔐 (ρ 15) (ρ 16) k' 𝔐.one)
        (ρ 20) (ρ 21) := by
  unfold fVltRHS MVltRHS
  simp only [sat_or, sat_and, sat_exN, sat_ne, HenkinModel.Sat]
  simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fMkPhi, sat_fMkAdd, sat_fLook]
  simp [HenkinModel.evalT, or_assoc]

lemma sat_fVlt (x y : NTerm) (hx : nMaxVar x ≤ 15) (hy : nMaxVar y ≤ 15)
    (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fVlt x y) ρ σ ↔ MVlt 𝔐 (𝔐.evalT ρ x) (𝔐.evalT ρ y) := by
  unfold fVlt MVlt MIsVltTable
  simp only [sat_exN, sat_and, sat_fCpair, HenkinModel.Sat]
  simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit, evalT_update_of_maxVar_le]
  constructor <;> rintro ⟨c, d, K, hK, htab, hbit⟩ <;> refine ⟨c, d, K, ?_, ?_, ?_⟩
  · simpa [HenkinModel.evalT] using hK
  · intro k hk
    have hstep := htab k (by simpa [sat_le, HenkinModel.evalT] using hk)
    unfold fVltStep at hstep
    simp only [sat_and, sat_or, sat_iff, sat_fCpair, HenkinModel.Sat] at hstep
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit] at hstep
    refine ⟨by simpa [HenkinModel.evalT] using hstep.1, fun u v huv => ?_⟩
    have h2 := hstep.2 u v (by simpa [HenkinModel.evalT] using huv)
    rw [sat_fVltRHS] at h2
    simpa [HenkinModel.evalT] using h2
  · simpa [HenkinModel.evalT] using hbit
  · simpa [HenkinModel.evalT] using hK
  · intro k hk
    have hstep := htab k (by simpa [sat_le, HenkinModel.evalT] using hk)
    unfold fVltStep
    simp only [sat_and, sat_or, sat_iff, sat_fCpair, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit]
    refine ⟨by simpa [HenkinModel.evalT] using hstep.1, fun u v huv => ?_⟩
    rw [sat_fVltRHS]
    simpa [HenkinModel.evalT] using hstep.2 u v (by simpa [HenkinModel.evalT] using huv)
  · simpa [HenkinModel.evalT] using hbit

lemma sat_fVhead (t h : NTerm) (ht : nMaxVar t ≤ 13) (hh : nMaxVar h ≤ 13)
    (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fVhead t h) ρ σ ↔ MVhead 𝔐 (𝔐.evalT ρ t) (𝔐.evalT ρ h) := by
  unfold fVhead MVhead
  simp only [sat_or, sat_and, sat_exN, HenkinModel.Sat]
  simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fMkPhi, sat_fMkAdd, evalT_update_of_maxVar_le]
  simp [HenkinModel.evalT]

lemma sat_fVnf (t : NTerm) (ht : nMaxVar t ≤ 5) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fVnf t) ρ σ ↔ MVnf 𝔐 (𝔐.evalT ρ t) := by
  unfold fVnf MVnf MIsVnfTable
  simp only [sat_exN, sat_and, HenkinModel.Sat]
  simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit, evalT_update_of_maxVar_le]
  constructor <;> rintro ⟨c, d, htab, hbit⟩ <;> refine ⟨c, d, ?_, ?_⟩
  · intro s hs
    have hstep := htab s (by simpa [sat_le, HenkinModel.evalT,
      evalT_update_of_maxVar_le 𝔐 _ 5 _ t ht, evalT_update_of_maxVar_le 𝔐 _ 6 _ t (by omega),
      evalT_update_of_maxVar_le 𝔐 _ 8 _ t (by omega)] using hs)
    unfold fVnfStep at hstep
    simp only [sat_and, sat_or, sat_iff, sat_exN, sat_neg, sat_ne, HenkinModel.Sat] at hstep
    simp (disch := ((try simp only [nMaxVar]); omega)) only
      [sat_fBetaBit, sat_fMkPhi, sat_fMkAdd, sat_fVlt, sat_fVhead] at hstep
    simpa [HenkinModel.evalT, or_assoc] using hstep
  · simpa [HenkinModel.evalT] using hbit
  · intro s hs
    have hstep := htab s (by simpa [sat_le, HenkinModel.evalT,
      evalT_update_of_maxVar_le 𝔐 _ 5 _ t ht, evalT_update_of_maxVar_le 𝔐 _ 6 _ t (by omega),
      evalT_update_of_maxVar_le 𝔐 _ 8 _ t (by omega)] using hs)
    unfold fVnfStep
    simp only [sat_and, sat_or, sat_iff, sat_exN, sat_neg, sat_ne, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only
      [sat_fBetaBit, sat_fMkPhi, sat_fMkAdd, sat_fVlt, sat_fVhead]
    simpa [HenkinModel.evalT, or_assoc] using hstep
  · simpa [HenkinModel.evalT] using hbit

lemma sat_fOrd (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat fOrd ρ σ ↔ MOrd 𝔐 (ρ 0) (ρ 1) := by
  unfold fOrd MOrd
  simp only [sat_and, sat_or, sat_exN, sat_ne, sat_neg, HenkinModel.Sat]
  simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVnf, sat_fVlt]
  simp [HenkinModel.evalT, tSucc]

/-! #### Existence, uniqueness, and recursion equations for `MVlt` and `MVnf` in `M` -/

lemma z2_beta_unique (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {c d k v₁ v₂ : M}
    (h1 : MBeta 𝔐 c d k v₁) (h2 : MBeta 𝔐 c d k v₂) : v₁ = v₂ := by
  obtain ⟨hlt1, q1, hq1⟩ := h1
  obtain ⟨hlt2, q2, hq2⟩ := h2
  exact (z2_div_mod_unique h hq1 hlt1 hq2 hlt2).2

lemma z2_zero_ne_one (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] : 𝔐.zero ≠ 𝔐.one := by
  intro heq
  exact z2_add_one_ne_zero h 𝔐.zero (by rw [z2_zero_add h]; exact heq.symm)

lemma z2_vlt_table_agree (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets]
    {c₁ d₁ K₁ c₂ d₂ K₂ : M} (hT1 : MIsVltTable 𝔐 c₁ d₁ K₁) (hT2 : MIsVltTable 𝔐 c₂ d₂ K₂) :
    ∀ k : M, (𝔐.lt k K₁ ∨ k = K₁) → (𝔐.lt k K₂ ∨ k = K₂) →
      (MBeta 𝔐 c₁ d₁ k 𝔐.one ↔ MBeta 𝔐 c₂ d₂ k 𝔐.one) := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun j =>
    if j = 1 then c₁ else if j = 2 then d₁ else if j = 3 then K₁
    else if j = 4 then c₂ else if j = 5 then d₂ else if j = 6 then K₂ else 𝔐.zero
  let φ : Formula :=
    .imp (fLe (.var 0) (.var 3)) (.imp (fLe (.var 0) (.var 6))
      (fIff (fBetaBit (.var 1) (.var 2) (.var 0) .one 10)
            (fBetaBit (.var 4) (.var 5) (.var 0) .one 10)))
  refine z2_strong_ind h (mInSets_of_sat h φ 0 ρ σ (fun k => by
    simp only [φ, sat_le, sat_iff, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit]
    simp [HenkinModel.evalT, ρ])) ?_
  intro k ih hk1 hk2
  obtain ⟨u, v, huv⟩ := z2_cpair_surj h k
  rw [(hT1 k hk1).2 u v huv, (hT2 k hk2).2 u v huv]
  have hrec : ∀ x y : M, 𝔐.lt (𝔐.add x y) (𝔐.add u v) →
      ((∃ k', MCpair 𝔐 x y k' ∧ MBeta 𝔐 c₁ d₁ k' 𝔐.one) ↔
       (∃ k', MCpair 𝔐 x y k' ∧ MBeta 𝔐 c₂ d₂ k' 𝔐.one)) := by
    intro x y hlt
    obtain ⟨k', hk'⟩ := z2_cpair_exists h x y
    have hk'_lt : 𝔐.lt k' k := z2_cpair_lt_of_add_lt h hk' huv hlt
    have hk'1 : 𝔐.lt k' K₁ ∨ k' = K₁ := Or.inl (by
      rcases hk1 with h1 | rfl
      · exact z2_lt_trans h hk'_lt h1
      · exact hk'_lt)
    have hk'2 : 𝔐.lt k' K₂ ∨ k' = K₂ := Or.inl (by
      rcases hk2 with h2 | rfl
      · exact z2_lt_trans h hk'_lt h2
      · exact hk'_lt)
    have hiff := ih k' hk'_lt hk'1 hk'2
    constructor <;> rintro ⟨j, hj, hbj⟩ <;>
      exact ⟨k', hk', by have := z2_cpair_unique h hj hk'; subst this; tauto⟩
  have hadd_lt_l : ∀ {a b c d : M}, 𝔐.lt a c → (𝔐.lt b d ∨ b = d) →
      𝔐.lt (𝔐.add a b) (𝔐.add c d) := by
    intro a b c d hac hbd
    have h1 : 𝔐.lt (𝔐.add a b) (𝔐.add c b) := by
      rw [z2_add_comm h a b, z2_add_comm h c b]; exact z2_add_lt_add_left h b hac
    rcases hbd with hlt | rfl
    · exact z2_lt_trans h h1 (z2_add_lt_add_left h c hlt)
    · exact h1
  have hadd_lt_r : ∀ {a b c d : M}, (𝔐.lt a c ∨ a = c) → 𝔐.lt b d →
      𝔐.lt (𝔐.add a b) (𝔐.add c d) := by
    intro a b c d hac hbd
    rw [z2_add_comm h a b, z2_add_comm h c d]; exact hadd_lt_l hbd hac
  unfold MVltRHS
  -- Rewrite every recursive call under each existential witness!
  constructor <;> intro H
  · rcases H with h0 | ⟨a, b, hab, c, d, hcd, hpp⟩ | ⟨a, b, hab, c, d, hcd, hpa⟩ |
      ⟨a, b, hab, c, d, hcd, hap⟩ | ⟨a, b, hab, c, d, hcd, haa⟩
    · exact Or.inl h0
    · refine Or.inr (Or.inl ⟨a, b, hab, c, d, hcd, ?_⟩)
      have ⟨ha, hb⟩ := z2_lt_mkPhi h hab; have ⟨hc, hd⟩ := z2_lt_mkPhi h hcd
      rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hrec a c (hadd_lt_l ha (Or.inl hc))).mp h1,
          (hrec b v (hadd_lt_l hb (Or.inr rfl))).mp h2⟩
      · exact Or.inr (Or.inl ⟨h1, (hrec b d (hadd_lt_l hb (Or.inl hd))).mp h2⟩)
      · exact Or.inr (Or.inr ⟨(hrec c a (by rw [z2_add_comm h c a]; exact hadd_lt_l ha (Or.inl hc))).mp h1,
          (hrec u d (hadd_lt_r (Or.inr rfl) hd)).mp h2⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨a, b, hab, c, d, hcd, ?_⟩))
      have ⟨hc, _⟩ := z2_lt_mkAdd h hcd
      rcases hpa with h1 | h1
      · exact Or.inl ((hrec u c (hadd_lt_r (Or.inr rfl) hc)).mp h1)
      · exact Or.inr h1
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hab, c, d, hcd, ?_⟩)))
      have ⟨ha, _⟩ := z2_lt_mkAdd h hab
      exact (hrec a v (hadd_lt_l ha (Or.inr rfl))).mp hap
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, hab, c, d, hcd, ?_⟩)))
      have ⟨ha, hb⟩ := z2_lt_mkAdd h hab; have ⟨hc, hd⟩ := z2_lt_mkAdd h hcd
      rcases haa with h1 | ⟨h1, h2⟩
      · exact Or.inl ((hrec a c (hadd_lt_l ha (Or.inl hc))).mp h1)
      · exact Or.inr ⟨h1, (hrec b d (hadd_lt_l hb (Or.inl hd))).mp h2⟩
  · rcases H with h0 | ⟨a, b, hab, c, d, hcd, hpp⟩ | ⟨a, b, hab, c, d, hcd, hpa⟩ |
      ⟨a, b, hab, c, d, hcd, hap⟩ | ⟨a, b, hab, c, d, hcd, haa⟩
    · exact Or.inl h0
    · refine Or.inr (Or.inl ⟨a, b, hab, c, d, hcd, ?_⟩)
      have ⟨ha, hb⟩ := z2_lt_mkPhi h hab; have ⟨hc, hd⟩ := z2_lt_mkPhi h hcd
      rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hrec a c (hadd_lt_l ha (Or.inl hc))).mpr h1,
          (hrec b v (hadd_lt_l hb (Or.inr rfl))).mpr h2⟩
      · exact Or.inr (Or.inl ⟨h1, (hrec b d (hadd_lt_l hb (Or.inl hd))).mpr h2⟩)
      · exact Or.inr (Or.inr ⟨(hrec c a (by rw [z2_add_comm h c a]; exact hadd_lt_l ha (Or.inl hc))).mpr h1,
          (hrec u d (hadd_lt_r (Or.inr rfl) hd)).mpr h2⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨a, b, hab, c, d, hcd, ?_⟩))
      have ⟨hc, _⟩ := z2_lt_mkAdd h hcd
      rcases hpa with h1 | h1
      · exact Or.inl ((hrec u c (hadd_lt_r (Or.inr rfl) hc)).mpr h1)
      · exact Or.inr h1
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hab, c, d, hcd, ?_⟩)))
      have ⟨ha, _⟩ := z2_lt_mkAdd h hab
      exact (hrec a v (hadd_lt_l ha (Or.inr rfl))).mpr hap
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, hab, c, d, hcd, ?_⟩)))
      have ⟨ha, hb⟩ := z2_lt_mkAdd h hab; have ⟨hc, hd⟩ := z2_lt_mkAdd h hcd
      rcases haa with h1 | ⟨h1, h2⟩
      · exact Or.inl ((hrec a c (hadd_lt_l ha (Or.inl hc))).mpr h1)
      · exact Or.inr ⟨h1, (hrec b d (hadd_lt_l hb (Or.inl hd))).mpr h2⟩

lemma z2_vlt_table_exists (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (K : M) :
    ∃ c d : M, MIsVltTable 𝔐 c d K := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let φ : Formula :=
    .exN 15 (.exN 16 (.allN 18 (.imp (fLe (.var 18) (.var 0)) fVltStep)))
  revert K
  refine z2_ind_pred h (mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun K => by
    unfold φ MIsVltTable
    simp only [sat_exN, HenkinModel.Sat]
    constructor <;> rintro ⟨c, d, htab⟩ <;> refine ⟨c, d, fun k hk => ?_⟩
    · have hstep := htab k (by simpa [sat_le, HenkinModel.evalT] using hk)
      unfold fVltStep at hstep
      simp only [sat_and, sat_or, sat_iff, sat_fCpair, HenkinModel.Sat] at hstep
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit] at hstep
      refine ⟨by simpa [HenkinModel.evalT] using hstep.1, fun u v huv => ?_⟩
      have h2 := hstep.2 u v (by simpa [HenkinModel.evalT] using huv)
      rw [sat_fVltRHS] at h2
      simpa [HenkinModel.evalT] using h2
    · have hstep := htab k (by simpa [sat_le, HenkinModel.evalT] using hk)
      unfold fVltStep
      simp only [sat_and, sat_or, sat_iff, sat_fCpair, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit]
      refine ⟨by simpa [HenkinModel.evalT] using hstep.1, fun u v huv => ?_⟩
      rw [sat_fVltRHS]
      simpa [HenkinModel.evalT] using hstep.2 u v (by simpa [HenkinModel.evalT] using huv))) ?_ ?_
  · -- Base K = 0: c = 0, d = 1 works since cpair 0 0 = 0 and MVltRHS 0 0 is False
    refine ⟨𝔐.zero, 𝔐.one, fun k hk => ?_⟩
    have hk0 : k = 𝔐.zero := by
      rcases hk with hlt | rfl
      · exact absurd hlt (z2_not_lt_zero h k)
      · rfl
    subst hk0
    have h0lt : 𝔐.lt 𝔐.zero (𝔐.add 𝔐.one (𝔐.mul (𝔐.add 𝔐.zero 𝔐.one) 𝔐.one)) := by
      rw [z2_zero_add h, z2_mul_one h]
      refine (z2_lt_iff_exists_add h _ _).mpr ⟨𝔐.one, by rw [z2_zero_add h]⟩
    have hb0 : MBeta 𝔐 𝔐.zero 𝔐.one 𝔐.zero 𝔐.zero :=
      ⟨h0lt, 𝔐.zero, by rw [z2_zero_mul h, z2_add_zero h]⟩
    refine ⟨Or.inl hb0, fun u v huv => ?_⟩
    have huv0 : u = 𝔐.zero ∧ v = 𝔐.zero := z2_cpair_inj h huv (by
      unfold MCpair; rw [z2_mul_zero h, z2_add_zero h, z2_add_zero h, z2_zero_mul h])
    obtain ⟨rfl, rfl⟩ := huv0
    constructor
    · intro hb1; exact absurd (z2_beta_unique h hb0 hb1) (z2_zero_ne_one h)
    · intro hrhs
      rcases hrhs with ⟨_, hne⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, ha, _⟩
      · exact False.elim (hne rfl)
      · exact False.elim (z2_mkPhi_ne_zero h hp rfl)
      · exact False.elim (z2_mkPhi_ne_zero h hp rfl)
      · exact False.elim (z2_mkAdd_ne_zero h ha rfl)
      · exact False.elim (z2_mkAdd_ne_zero h ha rfl)
  · -- Step K → K + 1: extend table by one bit using z2_godel_beta_bool!
    rintro K ⟨c, d, htab⟩
    obtain ⟨u0, v0, huv0⟩ := z2_cpair_surj h (𝔐.add K 𝔐.one)
    let L (x y : M) : Prop := ∃ k' : M, MCpair 𝔐 x y k' ∧ MBeta 𝔐 c d k' 𝔐.one
    let P (k : M) : Prop :=
      (k = 𝔐.add K 𝔐.one ∧ MVltRHS 𝔐 L u0 v0) ∨ (𝔐.lt k (𝔐.add K 𝔐.one) ∧ MBeta 𝔐 c d k 𝔐.one)
    have hP : MInSets 𝔐 P := by
      let ρ : ℕ → M := fun j =>
        if j = 15 then c else if j = 16 then d else if j = 17 then K
        else if j = 20 then u0 else if j = 21 then v0 else 𝔐.zero
      let φP : Formula :=
        fOr (.and (.eq (.var 0) (tSucc (.var 17))) (fVltRHS (.var 15) (.var 16) (.var 20) (.var 21)))
            (.and (.lt (.var 0) (tSucc (.var 17))) (fBetaBit (.var 15) (.var 16) (.var 0) .one 31))
      refine mInSets_of_sat h φP 0 ρ σ (fun k => ?_)
      simp only [φP, sat_or, sat_and, HenkinModel.Sat, sat_fVltRHS]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit]
      simp [HenkinModel.evalT, tSucc, ρ, P, L]
    obtain ⟨c', d', hc'⟩ := z2_godel_beta_bool h hP (𝔐.add (𝔐.add K 𝔐.one) 𝔐.one)
    have hagree : ∀ k : M, (𝔐.lt k K ∨ k = K) →
        (MBeta 𝔐 c' d' k 𝔐.one ↔ MBeta 𝔐 c d k 𝔐.one) := by
      intro k hk
      have hk_lt1 : 𝔐.lt k (𝔐.add K 𝔐.one) := (z2_lt_succ_iff h k K).mpr hk
      have hk_lt2 : 𝔐.lt k (𝔐.add (𝔐.add K 𝔐.one) 𝔐.one) :=
        (z2_lt_succ_iff h k (𝔐.add K 𝔐.one)).mpr (Or.inl hk_lt1)
      have hspec := hc' k hk_lt2
      have hPk : P k ↔ MBeta 𝔐 c d k 𝔐.one := by
        dsimp only [P]
        exact ⟨fun h1 => by rcases h1 with ⟨rfl, _⟩ | ⟨_, h2⟩; exact absurd hk_lt1 (z2_lt_irrefl h _); exact h2,
               fun h2 => Or.inr ⟨hk_lt1, h2⟩⟩
      constructor
      · intro hb1
        by_contra hnb
        have hb0 := hspec.2 (fun h1 => hnb (hPk.mp h1))
        exact z2_zero_ne_one h (z2_beta_unique h hb0 hb1)
      · intro hb1
        exact hspec.1 (hPk.mpr hb1)
    have hadd_lt_l : ∀ {a b e f : M}, 𝔐.lt a e → (𝔐.lt b f ∨ b = f) →
        𝔐.lt (𝔐.add a b) (𝔐.add e f) := by
      intro a b e f hae hbf
      have h1 : 𝔐.lt (𝔐.add a b) (𝔐.add e b) := by
        rw [z2_add_comm h a b, z2_add_comm h e b]; exact z2_add_lt_add_left h b hae
      rcases hbf with hlt | rfl
      · exact z2_lt_trans h h1 (z2_add_lt_add_left h e hlt)
      · exact h1
    have hadd_lt_r : ∀ {a b e f : M}, (𝔐.lt a e ∨ a = e) → 𝔐.lt b f →
        𝔐.lt (𝔐.add a b) (𝔐.add e f) := by
      intro a b e f hae hbf
      rw [z2_add_comm h a b, z2_add_comm h e f]; exact hadd_lt_l hbf hae
    have hrhs_equiv : ∀ k u v : M, (𝔐.lt k (𝔐.add K 𝔐.one) ∨ k = 𝔐.add K 𝔐.one) → MCpair 𝔐 u v k →
        (MVltRHS 𝔐 (fun x y => ∃ k', MCpair 𝔐 x y k' ∧ MBeta 𝔐 c' d' k' 𝔐.one) u v ↔
         MVltRHS 𝔐 L u v) := by
      intro k u v hk huv
      have hrec : ∀ x y : M, 𝔐.lt (𝔐.add x y) (𝔐.add u v) →
          ((∃ k', MCpair 𝔐 x y k' ∧ MBeta 𝔐 c' d' k' 𝔐.one) ↔ L x y) := by
        intro x y hlt
        obtain ⟨k', hk'⟩ := z2_cpair_exists h x y
        have hk'_lt : 𝔐.lt k' k := z2_cpair_lt_of_add_lt h hk' huv hlt
        have hk'_leK' : 𝔐.lt k' K ∨ k' = K := (z2_lt_succ_iff h k' K).mp (by
          rcases hk with h1 | rfl
          · exact z2_lt_trans h hk'_lt h1
          · exact hk'_lt)
        have hiff := hagree k' hk'_leK'
        constructor <;> rintro ⟨j, hj, hbj⟩ <;>
          exact ⟨k', hk', by have := z2_cpair_unique h hj hk'; subst this; tauto⟩
      unfold MVltRHS
      constructor <;> intro H
      · rcases H with h0 | ⟨a, b, hab, e, f, hef, hpp⟩ | ⟨a, b, hab, e, f, hef, hpa⟩ |
          ⟨a, b, hab, e, f, hef, hap⟩ | ⟨a, b, hab, e, f, hef, haa⟩
        · exact Or.inl h0
        · refine Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩)
          have ⟨ha, hb⟩ := z2_lt_mkPhi h hab; have ⟨he, hf⟩ := z2_lt_mkPhi h hef
          rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(hrec a e (hadd_lt_l ha (Or.inl he))).mp h1,
              (hrec b v (hadd_lt_l hb (Or.inr rfl))).mp h2⟩
          · exact Or.inr (Or.inl ⟨h1, (hrec b f (hadd_lt_l hb (Or.inl hf))).mp h2⟩)
          · exact Or.inr (Or.inr ⟨(hrec e a (by rw [z2_add_comm h e a]; exact hadd_lt_l ha (Or.inl he))).mp h1,
              (hrec u f (hadd_lt_r (Or.inr rfl) hf)).mp h2⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩))
          have ⟨he, _⟩ := z2_lt_mkAdd h hef
          rcases hpa with h1 | h1
          · exact Or.inl ((hrec u e (hadd_lt_r (Or.inr rfl) he)).mp h1)
          · exact Or.inr h1
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩)))
          have ⟨ha, _⟩ := z2_lt_mkAdd h hab
          exact (hrec a v (hadd_lt_l ha (Or.inr rfl))).mp hap
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, hab, e, f, hef, ?_⟩)))
          have ⟨ha, hb⟩ := z2_lt_mkAdd h hab; have ⟨he, hf⟩ := z2_lt_mkAdd h hef
          rcases haa with h1 | ⟨h1, h2⟩
          · exact Or.inl ((hrec a e (hadd_lt_l ha (Or.inl he))).mp h1)
          · exact Or.inr ⟨h1, (hrec b f (hadd_lt_l hb (Or.inl hf))).mp h2⟩
      · rcases H with h0 | ⟨a, b, hab, e, f, hef, hpp⟩ | ⟨a, b, hab, e, f, hef, hpa⟩ |
          ⟨a, b, hab, e, f, hef, hap⟩ | ⟨a, b, hab, e, f, hef, haa⟩
        · exact Or.inl h0
        · refine Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩)
          have ⟨ha, hb⟩ := z2_lt_mkPhi h hab; have ⟨he, hf⟩ := z2_lt_mkPhi h hef
          rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨(hrec a e (hadd_lt_l ha (Or.inl he))).mpr h1,
              (hrec b v (hadd_lt_l hb (Or.inr rfl))).mpr h2⟩
          · exact Or.inr (Or.inl ⟨h1, (hrec b f (hadd_lt_l hb (Or.inl hf))).mpr h2⟩)
          · exact Or.inr (Or.inr ⟨(hrec e a (by rw [z2_add_comm h e a]; exact hadd_lt_l ha (Or.inl he))).mpr h1,
              (hrec u f (hadd_lt_r (Or.inr rfl) hf)).mpr h2⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩))
          have ⟨he, _⟩ := z2_lt_mkAdd h hef
          rcases hpa with h1 | h1
          · exact Or.inl ((hrec u e (hadd_lt_r (Or.inr rfl) he)).mpr h1)
          · exact Or.inr h1
        · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩)))
          have ⟨ha, _⟩ := z2_lt_mkAdd h hab
          exact (hrec a v (hadd_lt_l ha (Or.inr rfl))).mpr hap
        · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, hab, e, f, hef, ?_⟩)))
          have ⟨ha, hb⟩ := z2_lt_mkAdd h hab; have ⟨he, hf⟩ := z2_lt_mkAdd h hef
          rcases haa with h1 | ⟨h1, h2⟩
          · exact Or.inl ((hrec a e (hadd_lt_l ha (Or.inl he))).mpr h1)
          · exact Or.inr ⟨h1, (hrec b f (hadd_lt_l hb (Or.inl hf))).mpr h2⟩
    refine ⟨c', d', fun k hk => ?_⟩
    have hk_lt2 : 𝔐.lt k (𝔐.add (𝔐.add K 𝔐.one) 𝔐.one) := (z2_lt_succ_iff h k _).mpr hk
    have hbit : MBeta 𝔐 c' d' k 𝔐.zero ∨ MBeta 𝔐 c' d' k 𝔐.one := by
      by_cases hPk : P k
      · exact Or.inr ((hc' k hk_lt2).1 hPk)
      · exact Or.inl ((hc' k hk_lt2).2 hPk)
    refine ⟨hbit, fun u v huv => ?_⟩
    rw [hrhs_equiv k u v hk huv]
    rcases hk with hlt | rfl
    · have hkK := (z2_lt_succ_iff h k K).mp hlt
      rw [hagree k hkK, (htab k hkK).2 u v huv]
    · obtain ⟨rfl, rfl⟩ := z2_cpair_inj h huv huv0
      have hspec := hc' (𝔐.add K 𝔐.one) hk_lt2
      have hPk : P (𝔐.add K 𝔐.one) ↔ MVltRHS 𝔐 L u v := by
        dsimp only [P]
        exact ⟨fun h1 => by rcases h1 with ⟨_, h2⟩ | ⟨hlt', _⟩; exact h2; exact absurd hlt' (z2_lt_irrefl h _),
               fun h2 => Or.inl ⟨rfl, h2⟩⟩
      constructor
      · intro hb1
        by_contra hnr
        exact z2_zero_ne_one h (z2_beta_unique h (hspec.2 (fun h1 => hnr (hPk.mp h1))) hb1)
      · intro hr
        exact hspec.1 (hPk.mpr hr)

lemma z2_vlt_iff_table (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {c d K x y k : M}
    (htab : MIsVltTable 𝔐 c d K) (hk : MCpair 𝔐 x y k) (hle : 𝔐.lt k K ∨ k = K) :
    MVlt 𝔐 x y ↔ MBeta 𝔐 c d k 𝔐.one := by
  constructor
  · rintro ⟨c1, d1, K1, hK1, htab1, hb1⟩
    have heq : K1 = k := z2_cpair_unique h hK1 hk
    subst heq
    exact (z2_vlt_table_agree h htab1 htab K1 (Or.inr rfl) hle).mp hb1
  · intro hb
    refine ⟨c, d, k, hk, fun j hj => htab j ?_, hb⟩
    rcases hj with h1 | rfl
    · rcases hle with h2 | rfl
      · exact Or.inl (z2_lt_trans h h1 h2)
      · exact Or.inl h1
    · exact hle

lemma z2_vlt_iff_rhs (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (u v : M) :
    MVlt 𝔐 u v ↔ MVltRHS 𝔐 (MVlt 𝔐) u v := by
  obtain ⟨K, hK⟩ := z2_cpair_exists h u v
  obtain ⟨c, d, htab⟩ := z2_vlt_table_exists h K
  rw [z2_vlt_iff_table h htab hK (Or.inr rfl), (htab K (Or.inr rfl)).2 u v hK]
  have hadd_lt_l : ∀ {a b e f : M}, 𝔐.lt a e → (𝔐.lt b f ∨ b = f) →
      𝔐.lt (𝔐.add a b) (𝔐.add e f) := by
    intro a b e f hae hbf
    have h1 : 𝔐.lt (𝔐.add a b) (𝔐.add e b) := by
      rw [z2_add_comm h a b, z2_add_comm h e b]; exact z2_add_lt_add_left h b hae
    rcases hbf with hlt | rfl
    · exact z2_lt_trans h h1 (z2_add_lt_add_left h e hlt)
    · exact h1
  have hadd_lt_r : ∀ {a b e f : M}, (𝔐.lt a e ∨ a = e) → 𝔐.lt b f →
      𝔐.lt (𝔐.add a b) (𝔐.add e f) := by
    intro a b e f hae hbf
    rw [z2_add_comm h a b, z2_add_comm h e f]; exact hadd_lt_l hbf hae
  have hrec : ∀ x y : M, 𝔐.lt (𝔐.add x y) (𝔐.add u v) →
      ((∃ k', MCpair 𝔐 x y k' ∧ MBeta 𝔐 c d k' 𝔐.one) ↔ MVlt 𝔐 x y) := by
    intro x y hlt
    obtain ⟨k', hk'⟩ := z2_cpair_exists h x y
    have hk'_lt : 𝔐.lt k' K := z2_cpair_lt_of_add_lt h hk' hK hlt
    rw [z2_vlt_iff_table h htab hk' (Or.inl hk'_lt)]
    exact ⟨fun ⟨j, hj, hbj⟩ => by rw [z2_cpair_unique h hj hk'] at hbj; exact hbj,
           fun hb => ⟨k', hk', hb⟩⟩
  unfold MVltRHS
  constructor <;> intro H
  · rcases H with h0 | ⟨a, b, hab, e, f, hef, hpp⟩ | ⟨a, b, hab, e, f, hef, hpa⟩ |
      ⟨a, b, hab, e, f, hef, hap⟩ | ⟨a, b, hab, e, f, hef, haa⟩
    · exact Or.inl h0
    · refine Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩)
      have ⟨ha, hb⟩ := z2_lt_mkPhi h hab; have ⟨he, hf⟩ := z2_lt_mkPhi h hef
      rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hrec a e (hadd_lt_l ha (Or.inl he))).mp h1,
          (hrec b v (hadd_lt_l hb (Or.inr rfl))).mp h2⟩
      · exact Or.inr (Or.inl ⟨h1, (hrec b f (hadd_lt_l hb (Or.inl hf))).mp h2⟩)
      · exact Or.inr (Or.inr ⟨(hrec e a (by rw [z2_add_comm h e a]; exact hadd_lt_l ha (Or.inl he))).mp h1,
          (hrec u f (hadd_lt_r (Or.inr rfl) hf)).mp h2⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩))
      have ⟨he, _⟩ := z2_lt_mkAdd h hef
      rcases hpa with h1 | h1
      · exact Or.inl ((hrec u e (hadd_lt_r (Or.inr rfl) he)).mp h1)
      · exact Or.inr h1
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩)))
      have ⟨ha, _⟩ := z2_lt_mkAdd h hab
      exact (hrec a v (hadd_lt_l ha (Or.inr rfl))).mp hap
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, hab, e, f, hef, ?_⟩)))
      have ⟨ha, hb⟩ := z2_lt_mkAdd h hab; have ⟨he, hf⟩ := z2_lt_mkAdd h hef
      rcases haa with h1 | ⟨h1, h2⟩
      · exact Or.inl ((hrec a e (hadd_lt_l ha (Or.inl he))).mp h1)
      · exact Or.inr ⟨h1, (hrec b f (hadd_lt_l hb (Or.inl hf))).mp h2⟩
  · rcases H with h0 | ⟨a, b, hab, e, f, hef, hpp⟩ | ⟨a, b, hab, e, f, hef, hpa⟩ |
      ⟨a, b, hab, e, f, hef, hap⟩ | ⟨a, b, hab, e, f, hef, haa⟩
    · exact Or.inl h0
    · refine Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩)
      have ⟨ha, hb⟩ := z2_lt_mkPhi h hab; have ⟨he, hf⟩ := z2_lt_mkPhi h hef
      rcases hpp with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨(hrec a e (hadd_lt_l ha (Or.inl he))).mpr h1,
          (hrec b v (hadd_lt_l hb (Or.inr rfl))).mpr h2⟩
      · exact Or.inr (Or.inl ⟨h1, (hrec b f (hadd_lt_l hb (Or.inl hf))).mpr h2⟩)
      · exact Or.inr (Or.inr ⟨(hrec e a (by rw [z2_add_comm h e a]; exact hadd_lt_l ha (Or.inl he))).mpr h1,
          (hrec u f (hadd_lt_r (Or.inr rfl) hf)).mpr h2⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩))
      have ⟨he, _⟩ := z2_lt_mkAdd h hef
      rcases hpa with h1 | h1
      · exact Or.inl ((hrec u e (hadd_lt_r (Or.inr rfl) he)).mpr h1)
      · exact Or.inr h1
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hab, e, f, hef, ?_⟩)))
      have ⟨ha, _⟩ := z2_lt_mkAdd h hab
      exact (hrec a v (hadd_lt_l ha (Or.inr rfl))).mpr hap
    · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, hab, e, f, hef, ?_⟩)))
      have ⟨ha, hb⟩ := z2_lt_mkAdd h hab; have ⟨he, hf⟩ := z2_lt_mkAdd h hef
      rcases haa with h1 | ⟨h1, h2⟩
      · exact Or.inl ((hrec a e (hadd_lt_l ha (Or.inl he))).mpr h1)
      · exact Or.inr ⟨h1, (hrec b f (hadd_lt_l hb (Or.inl hf))).mpr h2⟩

lemma z2_vnf_table_agree (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets]
    {c₁ d₁ T₁ c₂ d₂ T₂ : M} (hT1 : MIsVnfTable 𝔐 c₁ d₁ T₁) (hT2 : MIsVnfTable 𝔐 c₂ d₂ T₂) :
    ∀ s : M, (𝔐.lt s T₁ ∨ s = T₁) → (𝔐.lt s T₂ ∨ s = T₂) →
      (MBeta 𝔐 c₁ d₁ s 𝔐.one ↔ MBeta 𝔐 c₂ d₂ s 𝔐.one) := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let ρ : ℕ → M := fun j =>
    if j = 1 then c₁ else if j = 2 then d₁ else if j = 3 then T₁
    else if j = 4 then c₂ else if j = 5 then d₂ else if j = 6 then T₂ else 𝔐.zero
  let φ : Formula :=
    .imp (fLe (.var 0) (.var 3)) (.imp (fLe (.var 0) (.var 6))
      (fIff (fBetaBit (.var 1) (.var 2) (.var 0) .one 10)
            (fBetaBit (.var 4) (.var 5) (.var 0) .one 10)))
  refine z2_strong_ind h (mInSets_of_sat h φ 0 ρ σ (fun s => by
    simp only [φ, sat_le, sat_iff, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fBetaBit]
    simp [HenkinModel.evalT, ρ])) ?_
  intro s ih hs1 hs2
  rw [(hT1 s hs1).2, (hT2 s hs2).2]
  have hsub : ∀ r : M, 𝔐.lt r s → (MBeta 𝔐 c₁ d₁ r 𝔐.one ↔ MBeta 𝔐 c₂ d₂ r 𝔐.one) := fun r hrs =>
    ih r hrs
      (Or.inl (by rcases hs1 with h1 | rfl; exact z2_lt_trans h hrs h1; exact hrs))
      (Or.inl (by rcases hs2 with h2 | rfl; exact z2_lt_trans h hrs h2; exact hrs))
  constructor <;> rintro (h0 | ⟨a, b, hab, h1, h2, h3⟩ | ⟨a, b, hab, h1, h2, h3, h4, h5⟩)
  · exact Or.inl h0
  · have ⟨ha, hb⟩ := z2_lt_mkPhi h hab
    exact Or.inr (Or.inl ⟨a, b, hab, (hsub a ha).mp h1, (hsub b hb).mp h2, h3⟩)
  · have ⟨ha, hb⟩ := z2_lt_mkAdd h hab
    exact Or.inr (Or.inr ⟨a, b, hab, (hsub a ha).mp h1, (hsub b hb).mp h2, h3, h4, h5⟩)
  · exact Or.inl h0
  · have ⟨ha, hb⟩ := z2_lt_mkPhi h hab
    exact Or.inr (Or.inl ⟨a, b, hab, (hsub a ha).mpr h1, (hsub b hb).mpr h2, h3⟩)
  · have ⟨ha, hb⟩ := z2_lt_mkAdd h hab
    exact Or.inr (Or.inr ⟨a, b, hab, (hsub a ha).mpr h1, (hsub b hb).mpr h2, h3, h4, h5⟩)

lemma z2_vnf_table_exists (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (T : M) :
    ∃ c d : M, MIsVnfTable 𝔐 c d T := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let φ : Formula :=
    .exN 5 (.exN 6 (.allN 8 (.imp (fLe (.var 8) (.var 0)) fVnfStep)))
  revert T
  refine z2_ind_pred h (mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun T => by
    unfold φ MIsVnfTable
    simp only [sat_exN, HenkinModel.Sat]
    constructor <;> rintro ⟨c, d, htab⟩ <;> refine ⟨c, d, fun s hs => ?_⟩
    · have hstep := htab s (by simpa [sat_le, HenkinModel.evalT] using hs)
      unfold fVnfStep at hstep
      simp only [sat_and, sat_or, sat_iff, sat_exN, sat_neg, sat_ne, HenkinModel.Sat] at hstep
      simp (disch := ((try simp only [nMaxVar]); omega)) only
        [sat_fBetaBit, sat_fMkPhi, sat_fMkAdd, sat_fVlt, sat_fVhead] at hstep
      simpa [HenkinModel.evalT, or_assoc] using hstep
    · have hstep := htab s (by simpa [sat_le, HenkinModel.evalT] using hs)
      unfold fVnfStep
      simp only [sat_and, sat_or, sat_iff, sat_exN, sat_neg, sat_ne, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only
        [sat_fBetaBit, sat_fMkPhi, sat_fMkAdd, sat_fVlt, sat_fVhead]
      simpa [HenkinModel.evalT, or_assoc] using hstep)) ?_ ?_
  · -- Base T = 0: c = 1, d = 1 gives β(1, 1, 0) = 1 % 2 = 1!
    refine ⟨𝔐.one, 𝔐.one, fun s hs => ?_⟩
    have hs0 : s = 𝔐.zero := by
      rcases hs with hlt | rfl; exact absurd hlt (z2_not_lt_zero h s); rfl
    subst hs0
    have h1lt : 𝔐.lt 𝔐.one (𝔐.add 𝔐.one (𝔐.mul (𝔐.add 𝔐.zero 𝔐.one) 𝔐.one)) := by
      rw [z2_zero_add h, z2_mul_one h]
      exact (z2_lt_succ_iff h _ _).mpr (Or.inr rfl)
    have hb1 : MBeta 𝔐 𝔐.one 𝔐.one 𝔐.zero 𝔐.one :=
      ⟨h1lt, 𝔐.zero, by rw [z2_zero_mul h, z2_zero_add h]⟩
    exact ⟨Or.inr hb1, ⟨fun _ => Or.inl rfl, fun _ => hb1⟩⟩
  · -- Step T → T + 1
    rintro T ⟨c, d, htab⟩
    let RHS (s : M) : Prop :=
      s = 𝔐.zero ∨
      (∃ a b : M, MMkPhi 𝔐 a b s ∧ MBeta 𝔐 c d a 𝔐.one ∧ MBeta 𝔐 c d b 𝔐.one ∧
        ∀ e f : M, MMkPhi 𝔐 e f b → ¬ MVlt 𝔐 a e) ∨
      (∃ a b : M, MMkAdd 𝔐 a b s ∧ MBeta 𝔐 c d a 𝔐.one ∧ MBeta 𝔐 c d b 𝔐.one ∧
        (∃ p q : M, MMkPhi 𝔐 p q a) ∧ b ≠ 𝔐.zero ∧
        ∀ hv : M, MVhead 𝔐 b hv → ¬ MVlt 𝔐 a hv)
    let P (s : M) : Prop :=
      (s = 𝔐.add T 𝔐.one ∧ RHS s) ∨ (𝔐.lt s (𝔐.add T 𝔐.one) ∧ MBeta 𝔐 c d s 𝔐.one)
    have hP : MInSets 𝔐 P := by
      let ρ : ℕ → M := fun j => if j = 5 then c else if j = 6 then d else if j = 7 then T else 𝔐.zero
      let caseP :=
        Formula.exN 10 (.exN 11 (.and (fMkPhi (.var 10) (.var 11) (.var 0) 28)
          (.and (fBetaBit (.var 5) (.var 6) (.var 10) .one 14)
            (.and (fBetaBit (.var 5) (.var 6) (.var 11) .one 14)
              (.allN 12 (.allN 13 (.imp (fMkPhi (.var 12) (.var 13) (.var 11) 28)
                (.neg (fVlt (.var 10) (.var 12))))))))))
      let caseA :=
        Formula.exN 10 (.exN 11 (.and (fMkAdd (.var 10) (.var 11) (.var 0) 28)
          (.and (fBetaBit (.var 5) (.var 6) (.var 10) .one 14)
            (.and (fBetaBit (.var 5) (.var 6) (.var 11) .one 14)
              (.and (.exN 12 (.exN 13 (fMkPhi (.var 12) (.var 13) (.var 10) 28)))
                (.and (fNe (.var 11) .zero)
                  (.allN 12 (.imp (fVhead (.var 11) (.var 12))
                    (.neg (fVlt (.var 10) (.var 12)))))))))))
      let φP : Formula :=
        fOr (.and (.eq (.var 0) (tSucc (.var 7))) (fOr (fOr (.eq (.var 0) .zero) caseP) caseA))
            (.and (.lt (.var 0) (tSucc (.var 7))) (fBetaBit (.var 5) (.var 6) (.var 0) .one 14))
      refine mInSets_of_sat h φP 0 ρ σ (fun s => ?_)
      simp only [φP, caseP, caseA, sat_or, sat_and, sat_exN, sat_neg, sat_ne, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only
        [sat_fBetaBit, sat_fMkPhi, sat_fMkAdd, sat_fVlt, sat_fVhead]
      simp [HenkinModel.evalT, tSucc, ρ, P, RHS, or_assoc]
    obtain ⟨c', d', hc'⟩ := z2_godel_beta_bool h hP (𝔐.add (𝔐.add T 𝔐.one) 𝔐.one)
    have hagree : ∀ s : M, (𝔐.lt s T ∨ s = T) →
        (MBeta 𝔐 c' d' s 𝔐.one ↔ MBeta 𝔐 c d s 𝔐.one) := by
      intro s hs
      have hs1 : 𝔐.lt s (𝔐.add T 𝔐.one) := (z2_lt_succ_iff h s T).mpr hs
      have hs2 : 𝔐.lt s (𝔐.add (𝔐.add T 𝔐.one) 𝔐.one) := (z2_lt_succ_iff h s _).mpr (Or.inl hs1)
      have hspec := hc' s hs2
      have hPs : P s ↔ MBeta 𝔐 c d s 𝔐.one := by
        dsimp only [P]
        exact ⟨fun h1 => by rcases h1 with ⟨rfl, _⟩ | ⟨_, h2⟩; exact absurd hs1 (z2_lt_irrefl h _); exact h2,
               fun h2 => Or.inr ⟨hs1, h2⟩⟩
      constructor
      · intro hb1; by_contra hnb
        exact z2_zero_ne_one h (z2_beta_unique h (hspec.2 (fun h1 => hnb (hPs.mp h1))) hb1)
      · intro hb1; exact hspec.1 (hPs.mpr hb1)
    refine ⟨c', d', fun s hs => ?_⟩
    have hs2 : 𝔐.lt s (𝔐.add (𝔐.add T 𝔐.one) 𝔐.one) := (z2_lt_succ_iff h s _).mpr hs
    have hbit : MBeta 𝔐 c' d' s 𝔐.zero ∨ MBeta 𝔐 c' d' s 𝔐.one := by
      by_cases hPs : P s
      · exact Or.inr ((hc' s hs2).1 hPs)
      · exact Or.inl ((hc' s hs2).2 hPs)
    refine ⟨hbit, ?_⟩
    have hrhs_eq : (s = 𝔐.zero ∨
        (∃ a b : M, MMkPhi 𝔐 a b s ∧ MBeta 𝔐 c' d' a 𝔐.one ∧ MBeta 𝔐 c' d' b 𝔐.one ∧
          ∀ e f : M, MMkPhi 𝔐 e f b → ¬ MVlt 𝔐 a e) ∨
        (∃ a b : M, MMkAdd 𝔐 a b s ∧ MBeta 𝔐 c' d' a 𝔐.one ∧ MBeta 𝔐 c' d' b 𝔐.one ∧
          (∃ p q : M, MMkPhi 𝔐 p q a) ∧ b ≠ 𝔐.zero ∧
          ∀ hv : M, MVhead 𝔐 b hv → ¬ MVlt 𝔐 a hv)) ↔ RHS s := by
      have hsub : ∀ r : M, 𝔐.lt r s → (MBeta 𝔐 c' d' r 𝔐.one ↔ MBeta 𝔐 c d r 𝔐.one) := fun r hrs =>
        hagree r ((z2_lt_succ_iff h r T).mp (by rcases hs with h1 | rfl; exact z2_lt_trans h hrs h1; exact hrs))
      dsimp only [RHS]
      constructor <;> rintro (h0 | ⟨a, b, hab, h1, h2, h3⟩ | ⟨a, b, hab, h1, h2, h3, h4, h5⟩)
      · exact Or.inl h0
      · have ⟨ha, hb⟩ := z2_lt_mkPhi h hab
        exact Or.inr (Or.inl ⟨a, b, hab, (hsub a ha).mp h1, (hsub b hb).mp h2, h3⟩)
      · have ⟨ha, hb⟩ := z2_lt_mkAdd h hab
        exact Or.inr (Or.inr ⟨a, b, hab, (hsub a ha).mp h1, (hsub b hb).mp h2, h3, h4, h5⟩)
      · exact Or.inl h0
      · have ⟨ha, hb⟩ := z2_lt_mkPhi h hab
        exact Or.inr (Or.inl ⟨a, b, hab, (hsub a ha).mpr h1, (hsub b hb).mpr h2, h3⟩)
      · have ⟨ha, hb⟩ := z2_lt_mkAdd h hab
        exact Or.inr (Or.inr ⟨a, b, hab, (hsub a ha).mpr h1, (hsub b hb).mpr h2, h3, h4, h5⟩)
    rw [hrhs_eq]
    rcases hs with hlt | rfl
    · have hsT := (z2_lt_succ_iff h s T).mp hlt
      rw [hagree s hsT, (htab s hsT).2]
    · have hspec := hc' (𝔐.add T 𝔐.one) hs2
      have hPs : P (𝔐.add T 𝔐.one) ↔ RHS (𝔐.add T 𝔐.one) := by
        dsimp only [P]
        exact ⟨fun h1 => by rcases h1 with ⟨_, h2⟩ | ⟨hlt', _⟩; exact h2; exact absurd hlt' (z2_lt_irrefl h _),
               fun h2 => Or.inl ⟨rfl, h2⟩⟩
      constructor
      · intro hb1; by_contra hnr
        exact z2_zero_ne_one h (z2_beta_unique h (hspec.2 (fun h1 => hnr (hPs.mp h1))) hb1)
      · intro hr; exact hspec.1 (hPs.mpr hr)

lemma z2_vnf_iff_table (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {c d T s : M}
    (htab : MIsVnfTable 𝔐 c d T) (hle : 𝔐.lt s T ∨ s = T) :
    MVnf 𝔐 s ↔ MBeta 𝔐 c d s 𝔐.one := by
  constructor
  · rintro ⟨c1, d1, htab1, hb1⟩
    exact (z2_vnf_table_agree h htab1 htab s (Or.inr rfl) hle).mp hb1
  · intro hb
    refine ⟨c, d, fun r hr => htab r ?_, hb⟩
    rcases hr with h1 | rfl
    · rcases hle with h2 | rfl; exact Or.inl (z2_lt_trans h h1 h2); exact Or.inl h1
    · exact hle

lemma z2_vnf_iff (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (s : M) :
    MVnf 𝔐 s ↔
      s = 𝔐.zero ∨
      (∃ a b : M, MMkPhi 𝔐 a b s ∧ MVnf 𝔐 a ∧ MVnf 𝔐 b ∧
        ∀ e f : M, MMkPhi 𝔐 e f b → ¬ MVlt 𝔐 a e) ∨
      (∃ a b : M, MMkAdd 𝔐 a b s ∧ MVnf 𝔐 a ∧ MVnf 𝔐 b ∧
        (∃ p q : M, MMkPhi 𝔐 p q a) ∧ b ≠ 𝔐.zero ∧
        ∀ hv : M, MVhead 𝔐 b hv → ¬ MVlt 𝔐 a hv) := by
  obtain ⟨c, d, htab⟩ := z2_vnf_table_exists h s
  rw [z2_vnf_iff_table h htab (Or.inr rfl), (htab s (Or.inr rfl)).2]
  constructor <;> rintro (h0 | ⟨a, b, hab, h1, h2, h3⟩ | ⟨a, b, hab, h1, h2, h3, h4, h5⟩)
  · exact Or.inl h0
  · have ⟨ha, hb⟩ := z2_lt_mkPhi h hab
    exact Or.inr (Or.inl ⟨a, b, hab, (z2_vnf_iff_table h htab (Or.inl ha)).mpr h1,
      (z2_vnf_iff_table h htab (Or.inl hb)).mpr h2, h3⟩)
  · have ⟨ha, hb⟩ := z2_lt_mkAdd h hab
    exact Or.inr (Or.inr ⟨a, b, hab, (z2_vnf_iff_table h htab (Or.inl ha)).mpr h1,
      (z2_vnf_iff_table h htab (Or.inl hb)).mpr h2, h3, h4, h5⟩)
  · exact Or.inl h0
  · have ⟨ha, hb⟩ := z2_lt_mkPhi h hab
    exact Or.inr (Or.inl ⟨a, b, hab, (z2_vnf_iff_table h htab (Or.inl ha)).mp h1,
      (z2_vnf_iff_table h htab (Or.inl hb)).mp h2, h3⟩)
  · have ⟨ha, hb⟩ := z2_lt_mkAdd h hab
    exact Or.inr (Or.inr ⟨a, b, hab, (z2_vnf_iff_table h htab (Or.inl ha)).mp h1,
      (z2_vnf_iff_table h htab (Or.inl hb)).mp h2, h3, h4, h5⟩)

/-! #### Clean case lemmas for `MVlt` and `MVnf`, and order properties on `MVnf` -/

lemma z2_mkPhi_unique (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b t₁ t₂ : M}
    (h1 : MMkPhi 𝔐 a b t₁) (h2 : MMkPhi 𝔐 a b t₂) : t₁ = t₂ := by
  obtain ⟨k1, hk1, rfl⟩ := h1; obtain ⟨k2, hk2, rfl⟩ := h2
  rw [z2_cpair_unique h hk1 hk2]

lemma z2_mkAdd_unique (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b t₁ t₂ : M}
    (h1 : MMkAdd 𝔐 a b t₁) (h2 : MMkAdd 𝔐 a b t₂) : t₁ = t₂ := by
  obtain ⟨k1, hk1, rfl⟩ := h1; obtain ⟨k2, hk2, rfl⟩ := h2
  rw [z2_cpair_unique h hk1 hk2]

lemma z2_add_lt_add_of_lt_le (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d : M}
    (hac : 𝔐.lt a c) (hbd : 𝔐.lt b d ∨ b = d) : 𝔐.lt (𝔐.add a b) (𝔐.add c d) := by
  have h1 : 𝔐.lt (𝔐.add a b) (𝔐.add c b) := by
    rw [z2_add_comm h a b, z2_add_comm h c b]; exact z2_add_lt_add_left h b hac
  rcases hbd with hlt | rfl
  · exact z2_lt_trans h h1 (z2_add_lt_add_left h c hlt)
  · exact h1

lemma z2_add_lt_add_of_le_lt (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d : M}
    (hac : 𝔐.lt a c ∨ a = c) (hbd : 𝔐.lt b d) : 𝔐.lt (𝔐.add a b) (𝔐.add c d) := by
  rw [z2_add_comm h a b, z2_add_comm h c d]; exact z2_add_lt_add_of_lt_le h hbd hac

lemma z2_not_vlt_zero (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (x : M) : ¬ MVlt 𝔐 x 𝔐.zero := by
  rw [z2_vlt_iff_rhs h]
  rintro (⟨_, hne⟩ | ⟨_, _, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, ha, _⟩ |
    ⟨_, _, _, _, _, hp, _⟩ | ⟨_, _, _, _, _, ha, _⟩)
  · exact hne rfl
  · exact z2_mkPhi_ne_zero h hp rfl
  · exact z2_mkAdd_ne_zero h ha rfl
  · exact z2_mkPhi_ne_zero h hp rfl
  · exact z2_mkAdd_ne_zero h ha rfl

lemma z2_vlt_zero_iff (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] (y : M) :
    MVlt 𝔐 𝔐.zero y ↔ y ≠ 𝔐.zero := by
  rw [z2_vlt_iff_rhs h]
  constructor
  · rintro (⟨_, hne⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, ha, _⟩ | ⟨_, _, ha, _⟩)
    · exact hne
    · exact False.elim (z2_mkPhi_ne_zero h hp rfl)
    · exact False.elim (z2_mkPhi_ne_zero h hp rfl)
    · exact False.elim (z2_mkAdd_ne_zero h ha rfl)
    · exact False.elim (z2_mkAdd_ne_zero h ha rfl)
  · intro hne; exact Or.inl ⟨rfl, hne⟩

lemma z2_vlt_phi_phi (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d u v : M}
    (hu : MMkPhi 𝔐 a b u) (hv : MMkPhi 𝔐 c d v) :
    MVlt 𝔐 u v ↔
      (MVlt 𝔐 a c ∧ MVlt 𝔐 b v) ∨ (a = c ∧ MVlt 𝔐 b d) ∨ (MVlt 𝔐 c a ∧ MVlt 𝔐 u d) := by
  rw [z2_vlt_iff_rhs h]
  constructor
  · rintro (⟨h0, _⟩ | ⟨a', b', hu', c', d', hv', hpp⟩ | ⟨_, _, _, _, _, hv', _⟩ |
      ⟨_, _, hu', _⟩ | ⟨_, _, hu', _⟩)
    · exact False.elim (z2_mkPhi_ne_zero h hu h0)
    · obtain ⟨rfl, rfl⟩ := z2_mkPhi_inj h hu hu'
      obtain ⟨rfl, rfl⟩ := z2_mkPhi_inj h hv hv'
      exact hpp
    · exact False.elim (z2_mkPhi_ne_mkAdd h hv hv')
    · exact False.elim (z2_mkPhi_ne_mkAdd h hu hu')
    · exact False.elim (z2_mkPhi_ne_mkAdd h hu hu')
  · intro hpp; exact Or.inr (Or.inl ⟨a, b, hu, c, d, hv, hpp⟩)

lemma z2_vlt_phi_add (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d u v : M}
    (hu : MMkPhi 𝔐 a b u) (hv : MMkAdd 𝔐 c d v) :
    MVlt 𝔐 u v ↔ MVlt 𝔐 u c ∨ u = c := by
  rw [z2_vlt_iff_rhs h]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, _, _, _, _, hv', _⟩ | ⟨a', b', hu', c', d', hv', hpa⟩ |
      ⟨_, _, hu', _⟩ | ⟨_, _, hu', _⟩)
    · exact False.elim (z2_mkPhi_ne_zero h hu h0)
    · exact False.elim (z2_mkPhi_ne_mkAdd h hv' hv)
    · obtain ⟨rfl, rfl⟩ := z2_mkAdd_inj h hv hv'; exact hpa
    · exact False.elim (z2_mkPhi_ne_mkAdd h hu hu')
    · exact False.elim (z2_mkPhi_ne_mkAdd h hu hu')
  · intro hpa; exact Or.inr (Or.inr (Or.inl ⟨a, b, hu, c, d, hv, hpa⟩))

lemma z2_vlt_add_phi (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d u v : M}
    (hu : MMkAdd 𝔐 a b u) (hv : MMkPhi 𝔐 c d v) :
    MVlt 𝔐 u v ↔ MVlt 𝔐 a v := by
  rw [z2_vlt_iff_rhs h]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, _, hu', _⟩ | ⟨_, _, hu', _⟩ |
      ⟨a', b', hu', c', d', hv', hap⟩ | ⟨_, _, _, _, _, hv', _⟩)
    · exact False.elim (z2_mkAdd_ne_zero h hu h0)
    · exact False.elim (z2_mkPhi_ne_mkAdd h hu' hu)
    · exact False.elim (z2_mkPhi_ne_mkAdd h hu' hu)
    · obtain ⟨rfl, rfl⟩ := z2_mkAdd_inj h hu hu'; exact hap
    · exact False.elim (z2_mkPhi_ne_mkAdd h hv hv')
  · intro hap; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, hu, c, d, hv, hap⟩)))

lemma z2_vlt_add_add (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b c d u v : M}
    (hu : MMkAdd 𝔐 a b u) (hv : MMkAdd 𝔐 c d v) :
    MVlt 𝔐 u v ↔ MVlt 𝔐 a c ∨ (a = c ∧ MVlt 𝔐 b d) := by
  rw [z2_vlt_iff_rhs h]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, _, hu', _⟩ | ⟨_, _, hu', _⟩ |
      ⟨_, _, _, _, _, hv', _⟩ | ⟨a', b', hu', c', d', hv', haa⟩)
    · exact False.elim (z2_mkAdd_ne_zero h hu h0)
    · exact False.elim (z2_mkPhi_ne_mkAdd h hu' hu)
    · exact False.elim (z2_mkPhi_ne_mkAdd h hu' hu)
    · exact False.elim (z2_mkPhi_ne_mkAdd h hv' hv)
    · obtain ⟨rfl, rfl⟩ := z2_mkAdd_inj h hu hu'
      obtain ⟨rfl, rfl⟩ := z2_mkAdd_inj h hv hv'
      exact haa
  · intro haa; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, hu, c, d, hv, haa⟩)))

lemma z2_vnf_zero (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] : MVnf 𝔐 𝔐.zero :=
  (z2_vnf_iff h 𝔐.zero).mpr (Or.inl rfl)

lemma z2_vnf_phi_iff (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b s : M} (hs : MMkPhi 𝔐 a b s) :
    MVnf 𝔐 s ↔ MVnf 𝔐 a ∧ MVnf 𝔐 b ∧ ∀ e f : M, MMkPhi 𝔐 e f b → ¬ MVlt 𝔐 a e := by
  rw [z2_vnf_iff h s]
  constructor
  · rintro (h0 | ⟨a', b', hs', h1, h2, h3⟩ | ⟨_, _, hs', _⟩)
    · exact False.elim (z2_mkPhi_ne_zero h hs h0)
    · obtain ⟨rfl, rfl⟩ := z2_mkPhi_inj h hs hs'; exact ⟨h1, h2, h3⟩
    · exact False.elim (z2_mkPhi_ne_mkAdd h hs hs')
  · rintro ⟨h1, h2, h3⟩; exact Or.inr (Or.inl ⟨a, b, hs, h1, h2, h3⟩)

lemma z2_vnf_add_iff (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {a b s : M} (hs : MMkAdd 𝔐 a b s) :
    MVnf 𝔐 s ↔
      MVnf 𝔐 a ∧ MVnf 𝔐 b ∧ (∃ p q : M, MMkPhi 𝔐 p q a) ∧ b ≠ 𝔐.zero ∧
      ∀ hv : M, MVhead 𝔐 b hv → ¬ MVlt 𝔐 a hv := by
  rw [z2_vnf_iff h s]
  constructor
  · rintro (h0 | ⟨_, _, hs', _⟩ | ⟨a', b', hs', h1, h2, h3, h4, h5⟩)
    · exact False.elim (z2_mkAdd_ne_zero h hs h0)
    · exact False.elim (z2_mkPhi_ne_mkAdd h hs' hs)
    · obtain ⟨rfl, rfl⟩ := z2_mkAdd_inj h hs hs'; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact Or.inr (Or.inr ⟨a, b, hs, h1, h2, h3, h4, h5⟩)

lemma z2_vlt_irrefl (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] : ∀ x : M, ¬ MVlt 𝔐 x x := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let φ : Formula := .neg (fVlt (.var 0) (.var 0))
  refine z2_strong_ind h (mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun x => by
    simp only [φ, sat_neg]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVlt]
    simp [HenkinModel.evalT])) ?_
  intro x ih
  rcases z2_vterm_cases h x with rfl | ⟨a, b, hx⟩ | ⟨a, b, hx⟩
  · exact z2_not_vlt_zero h 𝔐.zero
  · rw [z2_vlt_phi_phi h hx hx]
    have ⟨ha, hb⟩ := z2_lt_mkPhi h hx
    rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
    · exact ih a ha h1
    · exact ih b hb h2
    · exact ih a ha h1
  · rw [z2_vlt_add_add h hx hx]
    have ⟨ha, hb⟩ := z2_lt_mkAdd h hx
    rintro (h1 | ⟨_, h2⟩)
    · exact ih a ha h1
    · exact ih b hb h2

lemma z2_vlt_asym (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {x y : M}
    (hxy : MVlt 𝔐 x y) : ¬ MVlt 𝔐 y x := by
  have hall : ∀ n : M, ∀ u v : M, 𝔐.add u v = n → MVlt 𝔐 u v → ¬ MVlt 𝔐 v u := by
    let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
    let φ : Formula :=
      .allN 1 (.allN 2 (.imp (.eq (.add (.var 1) (.var 2)) (.var 0))
        (.imp (fVlt (.var 1) (.var 2)) (.neg (fVlt (.var 2) (.var 1))))))
    refine z2_strong_ind h (mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun n => by
      simp only [φ, sat_neg, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVlt]
      simp [HenkinModel.evalT])) ?_
    intro n ih u v hsum huv hvu
    rcases z2_vterm_cases h u with rfl | ⟨a, b, hu⟩ | ⟨a, b, hu⟩
    · exact z2_not_vlt_zero h v hvu
    · rcases z2_vterm_cases h v with rfl | ⟨c, d, hv⟩ | ⟨c, d, hv⟩
      · exact z2_not_vlt_zero h u huv
      · rw [z2_vlt_phi_phi h hu hv] at huv
        rw [z2_vlt_phi_phi h hv hu] at hvu
        have ⟨ha, hb⟩ := z2_lt_mkPhi h hu; have ⟨hc, hd⟩ := z2_lt_mkPhi h hv
        rcases huv with ⟨hac, hbv⟩ | ⟨rfl, hbd⟩ | ⟨hca, hud⟩
        · rcases hvu with ⟨hca, _⟩ | ⟨rfl, _⟩ | ⟨_, hvb⟩
          · exact ih (𝔐.add a c) (hsum ▸ z2_add_lt_add_of_lt_le h ha (Or.inl hc)) a c rfl hac hca
          · exact z2_vlt_irrefl h c hac
          · exact ih (𝔐.add b v) (hsum ▸ z2_add_lt_add_of_lt_le h hb (Or.inr rfl)) b v rfl hbv hvb
        · rcases hvu with ⟨haa, _⟩ | ⟨_, hdb⟩ | ⟨haa, _⟩
          · exact z2_vlt_irrefl h a haa
          · exact ih (𝔐.add b d) (hsum ▸ z2_add_lt_add_of_lt_le h hb (Or.inl hd)) b d rfl hbd hdb
          · exact z2_vlt_irrefl h a haa
        · rcases hvu with ⟨_, hdu⟩ | ⟨rfl, _⟩ | ⟨hac, _⟩
          · exact ih (𝔐.add u d) (hsum ▸ z2_add_lt_add_of_le_lt h (Or.inr rfl) hd) u d rfl hud hdu
          · exact z2_vlt_irrefl h c hca
          · exact ih (𝔐.add c a) (by rw [← hsum, z2_add_comm h c a]; exact z2_add_lt_add_of_lt_le h ha (Or.inl hc)) c a rfl hca hac
      · rw [z2_vlt_phi_add h hu hv] at huv
        rw [z2_vlt_add_phi h hv hu] at hvu
        have ⟨hc, _⟩ := z2_lt_mkAdd h hv
        rcases huv with huc | rfl
        · exact ih (𝔐.add u c) (hsum ▸ z2_add_lt_add_of_le_lt h (Or.inr rfl) hc) u c rfl huc hvu
        · exact z2_vlt_irrefl h u hvu
    · rcases z2_vterm_cases h v with rfl | ⟨c, d, hv⟩ | ⟨c, d, hv⟩
      · exact z2_not_vlt_zero h u huv
      · rw [z2_vlt_add_phi h hu hv] at huv
        rw [z2_vlt_phi_add h hv hu] at hvu
        have ⟨ha, _⟩ := z2_lt_mkAdd h hu
        rcases hvu with hva | rfl
        · exact ih (𝔐.add a v) (hsum ▸ z2_add_lt_add_of_lt_le h ha (Or.inr rfl)) a v rfl huv hva
        · exact z2_vlt_irrefl h v huv
      · rw [z2_vlt_add_add h hu hv] at huv
        rw [z2_vlt_add_add h hv hu] at hvu
        have ⟨ha, hb⟩ := z2_lt_mkAdd h hu; have ⟨hc, hd⟩ := z2_lt_mkAdd h hv
        rcases huv with hac | ⟨rfl, hbd⟩
        · rcases hvu with hca | ⟨rfl, _⟩
          · exact ih (𝔐.add a c) (hsum ▸ z2_add_lt_add_of_lt_le h ha (Or.inl hc)) a c rfl hac hca
          · exact z2_vlt_irrefl h c hac
        · rcases hvu with haa | ⟨_, hdb⟩
          · exact z2_vlt_irrefl h a haa
          · exact ih (𝔐.add b d) (hsum ▸ z2_add_lt_add_of_lt_le h hb (Or.inl hd)) b d rfl hbd hdb
  exact hall (𝔐.add x y) x y rfl hxy

lemma z2_vlt_total (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {x y : M}
    (hx : MVnf 𝔐 x) (hy : MVnf 𝔐 y) : MVlt 𝔐 x y ∨ x = y ∨ MVlt 𝔐 y x := by
  have hall : ∀ n : M, ∀ u v : M, 𝔐.add u v = n → MVnf 𝔐 u → MVnf 𝔐 v →
      MVlt 𝔐 u v ∨ u = v ∨ MVlt 𝔐 v u := by
    let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
    let φ : Formula :=
      .allN 1 (.allN 2 (.imp (.eq (.add (.var 1) (.var 2)) (.var 0))
        (.imp (fVnf (.var 1)) (.imp (fVnf (.var 2))
          (fOr (fVlt (.var 1) (.var 2)) (fOr (.eq (.var 1) (.var 2)) (fVlt (.var 2) (.var 1))))))))
    refine z2_strong_ind h (mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun n => by
      simp only [φ, sat_or, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVnf, sat_fVlt]
      simp [HenkinModel.evalT])) ?_
    intro n ih u v hsum hnu hnv
    rcases z2_vterm_cases h u with rfl | ⟨a, b, hu⟩ | ⟨a, b, hu⟩
    · rcases z2_vterm_cases h v with rfl | ⟨c, d, hv⟩ | ⟨c, d, hv⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ((z2_vlt_zero_iff h v).mpr (z2_mkPhi_ne_zero h hv))
      · exact Or.inl ((z2_vlt_zero_iff h v).mpr (z2_mkAdd_ne_zero h hv))
    · rcases z2_vterm_cases h v with rfl | ⟨c, d, hv⟩ | ⟨c, d, hv⟩
      · exact Or.inr (Or.inr ((z2_vlt_zero_iff h u).mpr (z2_mkPhi_ne_zero h hu)))
      · obtain ⟨hna, hnb, hnab⟩ := (z2_vnf_phi_iff h hu).mp hnu
        obtain ⟨hnc, hnd, hncd⟩ := (z2_vnf_phi_iff h hv).mp hnv
        have ⟨ha, hb⟩ := z2_lt_mkPhi h hu; have ⟨hc, hd⟩ := z2_lt_mkPhi h hv
        rcases ih (𝔐.add a c) (hsum ▸ z2_add_lt_add_of_lt_le h ha (Or.inl hc)) a c rfl hna hnc with
          hac | rfl | hca
        · rcases ih (𝔐.add b v) (hsum ▸ z2_add_lt_add_of_lt_le h hb (Or.inr rfl)) b v rfl hnb hnv with
            hbv | rfl | hvb
          · exact Or.inl ((z2_vlt_phi_phi h hu hv).mpr (Or.inl ⟨hac, hbv⟩))
          · exact False.elim (hnab c d hv hac)
          · exact Or.inr (Or.inr ((z2_vlt_phi_phi h hv hu).mpr (Or.inr (Or.inr ⟨hac, hvb⟩))))
        · rcases ih (𝔐.add b d) (hsum ▸ z2_add_lt_add_of_lt_le h hb (Or.inl hd)) b d rfl hnb hnd with
            hbd | rfl | hdb
          · exact Or.inl ((z2_vlt_phi_phi h hu hv).mpr (Or.inr (Or.inl ⟨rfl, hbd⟩)))
          · exact Or.inr (Or.inl (z2_mkPhi_unique h hu hv))
          · exact Or.inr (Or.inr ((z2_vlt_phi_phi h hv hu).mpr (Or.inr (Or.inl ⟨rfl, hdb⟩))))
        · rcases ih (𝔐.add u d) (hsum ▸ z2_add_lt_add_of_le_lt h (Or.inr rfl) hd) u d rfl hnu hnd with
            hud | rfl | hdu
          · exact Or.inl ((z2_vlt_phi_phi h hu hv).mpr (Or.inr (Or.inr ⟨hca, hud⟩)))
          · exact False.elim (hncd a b hu hca)
          · exact Or.inr (Or.inr ((z2_vlt_phi_phi h hv hu).mpr (Or.inl ⟨hca, hdu⟩)))
      · obtain ⟨hnc, _, _, _, _⟩ := (z2_vnf_add_iff h hv).mp hnv
        have ⟨hc, _⟩ := z2_lt_mkAdd h hv
        rcases ih (𝔐.add u c) (hsum ▸ z2_add_lt_add_of_le_lt h (Or.inr rfl) hc) u c rfl hnu hnc with
          huc | rfl | hcu
        · exact Or.inl ((z2_vlt_phi_add h hu hv).mpr (Or.inl huc))
        · exact Or.inl ((z2_vlt_phi_add h hu hv).mpr (Or.inr rfl))
        · exact Or.inr (Or.inr ((z2_vlt_add_phi h hv hu).mpr hcu))
    · rcases z2_vterm_cases h v with rfl | ⟨c, d, hv⟩ | ⟨c, d, hv⟩
      · exact Or.inr (Or.inr ((z2_vlt_zero_iff h u).mpr (z2_mkAdd_ne_zero h hu)))
      · obtain ⟨hna, _, _, _, _⟩ := (z2_vnf_add_iff h hu).mp hnu
        have ⟨ha, _⟩ := z2_lt_mkAdd h hu
        rcases ih (𝔐.add a v) (hsum ▸ z2_add_lt_add_of_lt_le h ha (Or.inr rfl)) a v rfl hna hnv with
          hav | rfl | hva
        · exact Or.inl ((z2_vlt_add_phi h hu hv).mpr hav)
        · exact Or.inr (Or.inr ((z2_vlt_phi_add h hv hu).mpr (Or.inr rfl)))
        · exact Or.inr (Or.inr ((z2_vlt_phi_add h hv hu).mpr (Or.inl hva)))
      · obtain ⟨hna, hnb, _, _, _⟩ := (z2_vnf_add_iff h hu).mp hnu
        obtain ⟨hnc, hnd, _, _, _⟩ := (z2_vnf_add_iff h hv).mp hnv
        have ⟨ha, hb⟩ := z2_lt_mkAdd h hu; have ⟨hc, hd⟩ := z2_lt_mkAdd h hv
        rcases ih (𝔐.add a c) (hsum ▸ z2_add_lt_add_of_lt_le h ha (Or.inl hc)) a c rfl hna hnc with
          hac | rfl | hca
        · exact Or.inl ((z2_vlt_add_add h hu hv).mpr (Or.inl hac))
        · rcases ih (𝔐.add b d) (hsum ▸ z2_add_lt_add_of_lt_le h hb (Or.inl hd)) b d rfl hnb hnd with
            hbd | rfl | hdb
          · exact Or.inl ((z2_vlt_add_add h hu hv).mpr (Or.inr ⟨rfl, hbd⟩))
          · exact Or.inr (Or.inl (z2_mkAdd_unique h hu hv))
          · exact Or.inr (Or.inr ((z2_vlt_add_add h hv hu).mpr (Or.inr ⟨rfl, hdb⟩)))
        · exact Or.inr (Or.inr ((z2_vlt_add_add h hv hu).mpr (Or.inl hca)))
  exact hall (𝔐.add x y) x y rfl hx hy

lemma z2_vlt_trans (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {x y z : M}
    (hx : MVnf 𝔐 x) (hy : MVnf 𝔐 y) (hz : MVnf 𝔐 z)
    (hxy : MVlt 𝔐 x y) (hyz : MVlt 𝔐 y z) : MVlt 𝔐 x z := by
  have hsum3 : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : M},
      (𝔐.lt a₁ a₂ ∨ a₁ = a₂) → (𝔐.lt b₁ b₂ ∨ b₁ = b₂) → (𝔐.lt c₁ c₂ ∨ c₁ = c₂) →
      (𝔐.lt a₁ a₂ ∨ 𝔐.lt b₁ b₂ ∨ 𝔐.lt c₁ c₂) →
      𝔐.lt (𝔐.add (𝔐.add a₁ b₁) c₁) (𝔐.add (𝔐.add a₂ b₂) c₂) := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ ha hb hc hstrict
    rcases hstrict with ha' | hb' | hc'
    · exact z2_add_lt_add_of_lt_le h (z2_add_lt_add_of_lt_le h ha' hb) hc
    · exact z2_add_lt_add_of_lt_le h (z2_add_lt_add_of_le_lt h ha hb') hc
    · have hab : 𝔐.lt (𝔐.add a₁ b₁) (𝔐.add a₂ b₂) ∨ 𝔐.add a₁ b₁ = 𝔐.add a₂ b₂ := by
        rcases ha with ha' | rfl
        · exact Or.inl (z2_add_lt_add_of_lt_le h ha' hb)
        · rcases hb with hb' | rfl
          · exact Or.inl (z2_add_lt_add_of_le_lt h (Or.inr rfl) hb')
          · exact Or.inr rfl
      exact z2_add_lt_add_of_le_lt h hab hc'
  have hall : ∀ n : M, ∀ u v w : M, 𝔐.add (𝔐.add u v) w = n →
      MVnf 𝔐 u → MVnf 𝔐 v → MVnf 𝔐 w → MVlt 𝔐 u v → MVlt 𝔐 v w → MVlt 𝔐 u w := by
    let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
    let φ : Formula :=
      .allN 1 (.allN 2 (.allN 3
        (.imp (.eq (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 0))
          (.imp (fVnf (.var 1)) (.imp (fVnf (.var 2)) (.imp (fVnf (.var 3))
            (.imp (fVlt (.var 1) (.var 2)) (.imp (fVlt (.var 2) (.var 3)) (fVlt (.var 1) (.var 3))))))))))
    refine z2_strong_ind h (mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun n => by
      simp only [φ, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVnf, sat_fVlt]
      simp [HenkinModel.evalT])) ?_
    intro n ih u v w hsum hnu hnv hnw huv hvw
    rcases z2_vterm_cases h u with rfl | ⟨a, b, hu⟩ | ⟨a, b, hu⟩
    · refine (z2_vlt_zero_iff h w).mpr (fun hw0 => ?_)
      rw [hw0] at hvw; exact z2_not_vlt_zero h v hvw
    · rcases z2_vterm_cases h v with rfl | ⟨c, d, hv⟩ | ⟨c, d, hv⟩
      · exact False.elim (z2_not_vlt_zero h u huv)
      · rcases z2_vterm_cases h w with rfl | ⟨e, f, hw⟩ | ⟨e, f, hw⟩
        · exact False.elim (z2_not_vlt_zero h v hvw)
        · obtain ⟨hna, hnb, _⟩ := (z2_vnf_phi_iff h hu).mp hnu
          obtain ⟨hnc, hnd, _⟩ := (z2_vnf_phi_iff h hv).mp hnv
          obtain ⟨hne, hnf, _⟩ := (z2_vnf_phi_iff h hw).mp hnw
          have ⟨ha, hb⟩ := z2_lt_mkPhi h hu; have ⟨hc, hd⟩ := z2_lt_mkPhi h hv
          have ⟨he, hf⟩ := z2_lt_mkPhi h hw
          rw [z2_vlt_phi_phi h hu hv] at huv
          rw [z2_vlt_phi_phi h hv hw] at hvw
          have tr : ∀ {p q r : M}, 𝔐.lt (𝔐.add (𝔐.add p q) r) n →
              MVnf 𝔐 p → MVnf 𝔐 q → MVnf 𝔐 r → MVlt 𝔐 p q → MVlt 𝔐 q r → MVlt 𝔐 p r :=
            fun hlt => ih _ hlt _ _ _ rfl
          rcases huv with ⟨hac, hbv⟩ | ⟨rfl, hbd⟩ | ⟨hca, hud⟩
          · rcases hvw with ⟨hce, hdw⟩ | ⟨rfl, hdf⟩ | ⟨hec, hvf⟩
            · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inl ⟨?_, ?_⟩)
              · exact tr (hsum ▸ hsum3 (Or.inl ha) (Or.inl hc) (Or.inl he) (Or.inl ha)) hna hnc hne hac hce
              · exact tr (hsum ▸ hsum3 (Or.inl hb) (Or.inr rfl) (Or.inr rfl) (Or.inl hb)) hnb hnv hnw hbv
                  ((z2_vlt_phi_phi h hv hw).mpr (Or.inl ⟨hce, hdw⟩))
            · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inl ⟨hac, ?_⟩)
              exact tr (hsum ▸ hsum3 (Or.inl hb) (Or.inr rfl) (Or.inr rfl) (Or.inl hb)) hnb hnv hnw hbv
                ((z2_vlt_phi_phi h hv hw).mpr (Or.inr (Or.inl ⟨rfl, hdf⟩)))
            · have hbf : MVlt 𝔐 b f :=
                tr (hsum ▸ hsum3 (Or.inl hb) (Or.inr rfl) (Or.inl hf) (Or.inl hb)) hnb hnv hnf hbv hvf
              rcases z2_vlt_total h hna hne with hae | rfl | hea
              · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inl ⟨hae, ?_⟩)
                exact tr (hsum ▸ hsum3 (Or.inl hb) (Or.inr rfl) (Or.inr rfl) (Or.inl hb)) hnb hnv hnw hbv
                  ((z2_vlt_phi_phi h hv hw).mpr (Or.inr (Or.inr ⟨hec, hvf⟩)))
              · exact (z2_vlt_phi_phi h hu hw).mpr (Or.inr (Or.inl ⟨rfl, hbf⟩))
              · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inr (Or.inr ⟨hea, ?_⟩))
                exact tr (hsum ▸ hsum3 (Or.inr rfl) (Or.inr rfl) (Or.inl hf) (Or.inr (Or.inr hf))) hnu hnv hnf
                  ((z2_vlt_phi_phi h hu hv).mpr (Or.inl ⟨hac, hbv⟩)) hvf
          · rcases hvw with ⟨hae, hdw⟩ | ⟨rfl, hdf⟩ | ⟨hea, hvf⟩
            · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inl ⟨hae, ?_⟩)
              exact tr (hsum ▸ hsum3 (Or.inl hb) (Or.inl hd) (Or.inr rfl) (Or.inl hb)) hnb hnd hnw hbd hdw
            · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inr (Or.inl ⟨rfl, ?_⟩))
              exact tr (hsum ▸ hsum3 (Or.inl hb) (Or.inl hd) (Or.inl hf) (Or.inl hb)) hnb hnd hnf hbd hdf
            · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inr (Or.inr ⟨hea, ?_⟩))
              exact tr (hsum ▸ hsum3 (Or.inr rfl) (Or.inr rfl) (Or.inl hf) (Or.inr (Or.inr hf))) hnu hnv hnf
                ((z2_vlt_phi_phi h hu hv).mpr (Or.inr (Or.inl ⟨rfl, hbd⟩))) hvf
          · rcases hvw with ⟨hce, hdw⟩ | ⟨rfl, hdf⟩ | ⟨hec, hvf⟩
            · exact tr (hsum ▸ hsum3 (Or.inr rfl) (Or.inl hd) (Or.inr rfl) (Or.inr (Or.inl hd))) hnu hnd hnw hud hdw
            · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inr (Or.inr ⟨hca, ?_⟩))
              exact tr (hsum ▸ hsum3 (Or.inr rfl) (Or.inl hd) (Or.inl hf) (Or.inr (Or.inl hd))) hnu hnd hnf hud hdf
            · refine (z2_vlt_phi_phi h hu hw).mpr (Or.inr (Or.inr ⟨?_, ?_⟩))
              · have hlt : 𝔐.lt (𝔐.add (𝔐.add e c) a) n := by
                  have hperm : 𝔐.add (𝔐.add e c) a = 𝔐.add (𝔐.add a c) e := by
                    rw [z2_add_comm h e c, z2_add_assoc h, z2_add_comm h e a, ← z2_add_assoc h, z2_add_comm h c a]
                  rw [hperm]; exact hsum ▸ hsum3 (Or.inl ha) (Or.inl hc) (Or.inl he) (Or.inl ha)
                exact tr hlt hne hnc hna hec hca
              · exact tr (hsum ▸ hsum3 (Or.inr rfl) (Or.inr rfl) (Or.inl hf) (Or.inr (Or.inr hf))) hnu hnv hnf
                  ((z2_vlt_phi_phi h hu hv).mpr (Or.inr (Or.inr ⟨hca, hud⟩))) hvf
        · obtain ⟨hne, _, _, _, _⟩ := (z2_vnf_add_iff h hw).mp hnw
          have ⟨he, _⟩ := z2_lt_mkAdd h hw
          rw [z2_vlt_phi_add h hv hw] at hvw
          rw [z2_vlt_phi_add h hu hw]
          rcases hvw with hve | rfl
          · exact Or.inl (ih _ (hsum ▸ hsum3 (Or.inr rfl) (Or.inr rfl) (Or.inl he) (Or.inr (Or.inr he)))
              u v e rfl hnu hnv hne huv hve)
          · exact Or.inl huv
      · rcases z2_vterm_cases h w with rfl | ⟨e, f, hw⟩ | ⟨e, f, hw⟩
        · exact False.elim (z2_not_vlt_zero h v hvw)
        · obtain ⟨hnc, _, _, _, _⟩ := (z2_vnf_add_iff h hv).mp hnv
          have ⟨hc, _⟩ := z2_lt_mkAdd h hv
          rw [z2_vlt_phi_add h hu hv] at huv
          rw [z2_vlt_add_phi h hv hw] at hvw
          rcases huv with huc | rfl
          · exact ih _ (hsum ▸ hsum3 (Or.inr rfl) (Or.inl hc) (Or.inr rfl) (Or.inr (Or.inl hc)))
              u c w rfl hnu hnc hnw huc hvw
          · exact hvw
        · obtain ⟨hnc, _, _, _, _⟩ := (z2_vnf_add_iff h hv).mp hnv
          obtain ⟨hne, _, _, _, _⟩ := (z2_vnf_add_iff h hw).mp hnw
          have ⟨hc, _⟩ := z2_lt_mkAdd h hv; have ⟨he, _⟩ := z2_lt_mkAdd h hw
          rw [z2_vlt_phi_add h hu hv] at huv
          rw [z2_vlt_add_add h hv hw] at hvw
          rw [z2_vlt_phi_add h hu hw]
          rcases huv with huc | rfl
          · rcases hvw with hce | ⟨rfl, _⟩
            · exact Or.inl (ih _ (hsum ▸ hsum3 (Or.inr rfl) (Or.inl hc) (Or.inl he) (Or.inr (Or.inl hc)))
                u c e rfl hnu hnc hne huc hce)
            · exact Or.inl huc
          · rcases hvw with hce | ⟨rfl, _⟩
            · exact Or.inl hce
            · exact Or.inr rfl
    · rcases z2_vterm_cases h v with rfl | ⟨c, d, hv⟩ | ⟨c, d, hv⟩
      · exact False.elim (z2_not_vlt_zero h u huv)
      · rcases z2_vterm_cases h w with rfl | ⟨e, f, hw⟩ | ⟨e, f, hw⟩
        · exact False.elim (z2_not_vlt_zero h v hvw)
        · obtain ⟨hna, _, _, _, _⟩ := (z2_vnf_add_iff h hu).mp hnu
          have ⟨ha, _⟩ := z2_lt_mkAdd h hu
          rw [z2_vlt_add_phi h hu hv] at huv
          rw [z2_vlt_add_phi h hu hw]
          exact ih _ (hsum ▸ hsum3 (Or.inl ha) (Or.inr rfl) (Or.inr rfl) (Or.inl ha))
            a v w rfl hna hnv hnw huv hvw
        · obtain ⟨hna, _, _, _, _⟩ := (z2_vnf_add_iff h hu).mp hnu
          obtain ⟨hne, _, _, _, _⟩ := (z2_vnf_add_iff h hw).mp hnw
          have ⟨ha, _⟩ := z2_lt_mkAdd h hu; have ⟨he, _⟩ := z2_lt_mkAdd h hw
          rw [z2_vlt_add_phi h hu hv] at huv
          rw [z2_vlt_phi_add h hv hw] at hvw
          rw [z2_vlt_add_add h hu hw]
          rcases hvw with hve | rfl
          · exact Or.inl (ih _ (hsum ▸ hsum3 (Or.inl ha) (Or.inr rfl) (Or.inl he) (Or.inl ha))
              a v e rfl hna hnv hne huv hve)
          · exact Or.inl huv
      · rcases z2_vterm_cases h w with rfl | ⟨e, f, hw⟩ | ⟨e, f, hw⟩
        · exact False.elim (z2_not_vlt_zero h v hvw)
        · obtain ⟨hna, _, _, _, _⟩ := (z2_vnf_add_iff h hu).mp hnu
          obtain ⟨hnc, _, _, _, _⟩ := (z2_vnf_add_iff h hv).mp hnv
          have ⟨ha, _⟩ := z2_lt_mkAdd h hu; have ⟨hc, _⟩ := z2_lt_mkAdd h hv
          rw [z2_vlt_add_add h hu hv] at huv
          rw [z2_vlt_add_phi h hv hw] at hvw
          rw [z2_vlt_add_phi h hu hw]
          rcases huv with hac | ⟨rfl, _⟩
          · exact ih _ (hsum ▸ hsum3 (Or.inl ha) (Or.inl hc) (Or.inr rfl) (Or.inl ha))
              a c w rfl hna hnc hnw hac hvw
          · exact hvw
        · obtain ⟨hna, hnb, _, _, _⟩ := (z2_vnf_add_iff h hu).mp hnu
          obtain ⟨hnc, hnd, _, _, _⟩ := (z2_vnf_add_iff h hv).mp hnv
          obtain ⟨hne, hnf, _, _, _⟩ := (z2_vnf_add_iff h hw).mp hnw
          have ⟨ha, hb⟩ := z2_lt_mkAdd h hu; have ⟨hc, hd⟩ := z2_lt_mkAdd h hv
          have ⟨he, hf⟩ := z2_lt_mkAdd h hw
          rw [z2_vlt_add_add h hu hv] at huv
          rw [z2_vlt_add_add h hv hw] at hvw
          rw [z2_vlt_add_add h hu hw]
          rcases huv with hac | ⟨rfl, hbd⟩
          · rcases hvw with hce | ⟨rfl, _⟩
            · exact Or.inl (ih _ (hsum ▸ hsum3 (Or.inl ha) (Or.inl hc) (Or.inl he) (Or.inl ha))
                a c e rfl hna hnc hne hac hce)
            · exact Or.inl hac
          · rcases hvw with hae | ⟨rfl, hdf⟩
            · exact Or.inl hae
            · exact Or.inr ⟨rfl, ih _ (hsum ▸ hsum3 (Or.inl hb) (Or.inl hd) (Or.inl hf) (Or.inl hb))
                b d f rfl hnb hnd hnf hbd hdf⟩
  exact hall (𝔐.add (𝔐.add x y) z) x y z rfl hx hy hz hxy hyz

/-! #### Impredicative accessibility proof of `WF(fOrd)` in every `IsZ2Model` -/

/-- `fAcc t` says `t` lies in every `MVlt`-inductive set of normal forms (uses vars `3..31`, set var `1`;
requires `nMaxVar t ≤ 3`). -/
def fAcc (t : NTerm) : Formula :=
  .allS 1 (.imp
    (.allN 3 (.imp (fVnf (.var 3))
      (.imp (.allN 4 (.imp (fVnf (.var 4)) (.imp (fVlt (.var 4) (.var 3)) (.mem (.var 4) 1))))
            (.mem (.var 3) 1))))
    (.mem t 1))

def MAcc (𝔐 : HenkinModel M) (x : M) : Prop :=
  ∀ S : 𝔐.sets,
    (∀ a : M, MVnf 𝔐 a → (∀ b : M, MVnf 𝔐 b → MVlt 𝔐 b a → b ∈ S.1) → a ∈ S.1) →
    x ∈ S.1

lemma sat_fAcc (t : NTerm) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    𝔐.Sat (fAcc t) ρ σ ↔ MAcc 𝔐 (𝔐.evalT ρ t) := by
  unfold fAcc MAcc
  simp only [HenkinModel.Sat]
  refine forall_congr' fun S => imp_congr ?_ (by simp [Function.update])
  refine forall_congr' fun a => ?_
  simp only [sat_fVnf (t := .var 3) (by simp [nMaxVar])]
  refine imp_congr (by simp [HenkinModel.evalT]) ?_
  refine imp_congr ?_ (by simp [HenkinModel.evalT])
  refine forall_congr' fun b => ?_
  simp only [sat_fVnf (t := .var 4) (by simp [nMaxVar]),
             sat_fVlt (x := .var 4) (y := .var 3) (by simp [nMaxVar]) (by simp [nMaxVar])]
  simp [HenkinModel.evalT]

lemma z2_acc_intro {x : M} (hx : MVnf 𝔐 x)
    (hpred : ∀ b : M, MVnf 𝔐 b → MVlt 𝔐 b x → MAcc 𝔐 b) : MAcc 𝔐 x :=
  fun S hS => hS x hx (fun b hnb hbx => hpred b hnb hbx S hS)

lemma z2_acc_ind {P : M → Prop} (hP : MInSets 𝔐 P)
    (hstep : ∀ a : M, MVnf 𝔐 a → (∀ b : M, MVnf 𝔐 b → MVlt 𝔐 b a → P b) → P a)
    {x : M} (hx : MAcc 𝔐 x) : P x := by
  obtain ⟨S, hS, hSP⟩ := hP
  have hmem : x ∈ S := hx ⟨S, hS⟩ (fun a hna ih =>
    (hSP a).mpr (hstep a hna (fun b hnb hba => (hSP b).mp (ih b hnb hba))))
  exact (hSP x).mp hmem

lemma z2_acc_elim (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {x : M} (hx : MAcc 𝔐 x) :
    ∀ b : M, MVnf 𝔐 b → MVlt 𝔐 b x → MAcc 𝔐 b := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let P (a : M) : Prop := MAcc 𝔐 a ∧ ∀ b : M, MVnf 𝔐 b → MVlt 𝔐 b a → MAcc 𝔐 b
  let φP : Formula :=
    .and (fAcc (.var 0))
      (.allN 1 (.imp (fVnf (.var 1)) (.imp (fVlt (.var 1) (.var 0)) (fAcc (.var 1)))))
  have hP : MInSets 𝔐 P := mInSets_of_sat h φP 0 (fun _ => 𝔐.zero) σ (fun a => by
    simp only [φP, sat_and, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fAcc, sat_fVnf, sat_fVlt]
    simp [HenkinModel.evalT, P])
  exact (z2_acc_ind hP (fun a hna ih =>
    ⟨z2_acc_intro hna (fun b hnb hba => (ih b hnb hba).1),
     fun b hnb hba => (ih b hnb hba).1⟩) hx).2

lemma z2_acc_zero (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] : MAcc 𝔐 𝔐.zero :=
  z2_acc_intro (z2_vnf_zero h) (fun b _ hb0 => False.elim (z2_not_vlt_zero h b hb0))

lemma z2_mvhead_exists_and_vnf (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {x : M}
    (hx : MVnf 𝔐 x) (hx0 : x ≠ 𝔐.zero) :
    ∃ hv : M, MVhead 𝔐 x hv ∧ MVnf 𝔐 hv ∧ (x = hv ∨ ∃ b : M, MMkAdd 𝔐 hv b x) := by
  rcases z2_vterm_cases h x with rfl | ⟨p, q, hpq⟩ | ⟨p, q, hpq⟩
  · exact False.elim (hx0 rfl)
  · exact ⟨x, Or.inr (Or.inl ⟨⟨p, q, hpq⟩, rfl⟩), hx, Or.inl rfl⟩
  · obtain ⟨hnp, _, _, _, _⟩ := (z2_vnf_add_iff h hpq).mp hx
    exact ⟨p, Or.inr (Or.inr ⟨q, hpq⟩), hnp, Or.inr ⟨q, hpq⟩⟩

lemma z2_acc_ind' (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] {P : M → Prop} (hP : MInSets 𝔐 P)
    (hstep : ∀ a : M, MVnf 𝔐 a → MAcc 𝔐 a →
      (∀ b : M, MVnf 𝔐 b → MVlt 𝔐 b a → P b) → P a)
    {x : M} (hx : MAcc 𝔐 x) : P x := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  have hAcc : MInSets 𝔐 (MAcc 𝔐) := mInSets_of_sat h (fAcc (.var 0)) 0 (fun _ => 𝔐.zero) σ (fun a => by
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fAcc]
    simp [HenkinModel.evalT])
  exact (z2_acc_ind (mInSets_and h hAcc hP) (fun a hna ih =>
    have ha : MAcc 𝔐 a := z2_acc_intro hna (fun b hnb hba => (ih b hnb hba).1)
    ⟨ha, hstep a hna ha (fun b hnb hba => (ih b hnb hba).2)⟩) hx).2

lemma z2_acc_add (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] :
    ∀ a : M, MAcc 𝔐 a → ∀ b s : M, MMkAdd 𝔐 a b s → MVnf 𝔐 s → MAcc 𝔐 b → MAcc 𝔐 s := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let P1 (a : M) : Prop := ∀ b s : M, MMkAdd 𝔐 a b s → MVnf 𝔐 s → MAcc 𝔐 b → MAcc 𝔐 s
  let φ1 : Formula :=
    .allN 1 (.allN 2 (.imp (fMkAdd (.var 0) (.var 1) (.var 2) 28)
      (.imp (fVnf (.var 2)) (.imp (fAcc (.var 1)) (fAcc (.var 2))))))
  have hP1 : MInSets 𝔐 P1 := mInSets_of_sat h φ1 0 (fun _ => 𝔐.zero) σ (fun a => by
    simp only [φ1, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fMkAdd, sat_fVnf, sat_fAcc]
    simp [HenkinModel.evalT, P1])
  intro a ha
  refine z2_acc_ind' h hP1 (fun a hna haa ih1 => ?_) ha
  -- Helper: any NF term whose head is `< a` is accessible (by strong nat induction on the term).
  have hsmall : ∀ x : M, MVnf 𝔐 x → (∀ hv : M, MVhead 𝔐 x hv → MVlt 𝔐 hv a) → MAcc 𝔐 x := by
    let Q (x : M) : Prop := MVnf 𝔐 x → (∀ hv : M, MVhead 𝔐 x hv → MVlt 𝔐 hv a) → MAcc 𝔐 x
    let φQ : Formula :=
      .imp (fVnf (.var 0)) (.imp (.allN 2 (.imp (fVhead (.var 0) (.var 2)) (fVlt (.var 2) (.var 1))))
        (fAcc (.var 0)))
    have hQ : MInSets 𝔐 Q := mInSets_of_sat h φQ 0 (fun j => if j = 1 then a else 𝔐.zero) σ (fun x => by
      simp only [φQ, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVnf, sat_fVhead, sat_fVlt, sat_fAcc]
      simp [HenkinModel.evalT, Q])
    refine z2_strong_ind h hQ (fun x ihx hnx hhd => ?_)
    rcases z2_vterm_cases h x with rfl | ⟨p, q, hx⟩ | ⟨c, d, hx⟩
    · exact z2_acc_zero h
    · have hxa : MVlt 𝔐 x a := hhd x (Or.inr (Or.inl ⟨⟨p, q, hx⟩, rfl⟩))
      exact z2_acc_elim h haa x hnx hxa
    · obtain ⟨hnc, hnd, _, hd0, hle⟩ := (z2_vnf_add_iff h hx).mp hnx
      have hca : MVlt 𝔐 c a := hhd c (Or.inr (Or.inr ⟨d, hx⟩))
      have hd_acc : MAcc 𝔐 d := ihx d (z2_lt_mkAdd h hx).2 hnd (fun hv hhv => by
        have ⟨hv', hhv', hnhv', _⟩ := z2_mvhead_exists_and_vnf h hnd hd0
        -- Actually we just prove MVnf hv directly from hhv and hnd!
        have hnhv : MVnf 𝔐 hv := by
          rcases hhv with ⟨rfl, rfl⟩ | ⟨_, rfl⟩ | ⟨e, hadd⟩
          · exact z2_vnf_zero h
          · exact hnd
          · exact ((z2_vnf_add_iff h hadd).mp hnd).1
        rcases z2_vlt_total h hnhv hnc with hlt | rfl | hgt
        · exact z2_vlt_trans h hnhv hnc hna hlt hca
        · exact hca
        · exact False.elim (hle hv hhv hgt))
      exact ih1 c hnc hca d x hx hnx hd_acc
  -- Inner `MAcc` induction on `b`:
  let P2 (b : M) : Prop := ∀ s : M, MMkAdd 𝔐 a b s → MVnf 𝔐 s → MAcc 𝔐 s
  let φ2 : Formula :=
    .allN 1 (.imp (fMkAdd (.var 2) (.var 0) (.var 1) 28) (.imp (fVnf (.var 1)) (fAcc (.var 1))))
  have hP2 : MInSets 𝔐 P2 := mInSets_of_sat h φ2 0 (fun j => if j = 2 then a else 𝔐.zero) σ (fun b => by
    simp only [φ2, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fMkAdd, sat_fVnf, sat_fAcc]
    simp [HenkinModel.evalT, P2])
  intro b s hs hns hb
  refine z2_acc_ind' h hP2 (fun b hnb hbb ih2 s' hs' hns' => ?_) hb s hs hns
  refine z2_acc_intro hns' (fun t hnt hts => ?_)
  rcases z2_vterm_cases h t with rfl | ⟨p, q, ht⟩ | ⟨c, d, ht⟩
  · exact z2_acc_zero h
  · rw [z2_vlt_phi_add h ht hs'] at hts
    rcases hts with hta | rfl
    · exact z2_acc_elim h haa t hnt hta
    · exact haa
  · rw [z2_vlt_add_add h ht hs'] at hts
    rcases hts with hca | ⟨rfl, hdb⟩
    · refine hsmall t hnt (fun hv hhv => ?_)
      rcases hhv with ⟨h0, _⟩ | ⟨⟨p, q, hpq⟩, _⟩ | ⟨d', hadd⟩
      · exact False.elim (z2_mkAdd_ne_zero h ht h0)
      · exact False.elim (z2_mkPhi_ne_mkAdd h hpq ht)
      · obtain ⟨rfl, _⟩ := z2_mkAdd_inj h hadd ht
        exact hca
    · obtain ⟨_, hnd, _, _, _⟩ := (z2_vnf_add_iff h ht).mp hnt
      exact ih2 d hnd hdb t ht hnt

lemma z2_acc_phi (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] :
    ∀ a : M, MAcc 𝔐 a → ∀ b s : M, MMkPhi 𝔐 a b s → MVnf 𝔐 s → MAcc 𝔐 b → MAcc 𝔐 s := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let P1 (a : M) : Prop := ∀ b s : M, MMkPhi 𝔐 a b s → MVnf 𝔐 s → MAcc 𝔐 b → MAcc 𝔐 s
  let φ1 : Formula :=
    .allN 1 (.allN 2 (.imp (fMkPhi (.var 0) (.var 1) (.var 2) 28)
      (.imp (fVnf (.var 2)) (.imp (fAcc (.var 1)) (fAcc (.var 2))))))
  have hP1 : MInSets 𝔐 P1 := mInSets_of_sat h φ1 0 (fun _ => 𝔐.zero) σ (fun a => by
    simp only [φ1, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fMkPhi, sat_fVnf, sat_fAcc]
    simp [HenkinModel.evalT, P1])
  intro a ha
  refine z2_acc_ind' h hP1 (fun a hna haa ih1 => ?_) ha
  let P2 (b : M) : Prop := ∀ s : M, MMkPhi 𝔐 a b s → MVnf 𝔐 s → MAcc 𝔐 s
  let φ2 : Formula :=
    .allN 1 (.imp (fMkPhi (.var 2) (.var 0) (.var 1) 28) (.imp (fVnf (.var 1)) (fAcc (.var 1))))
  have hP2 : MInSets 𝔐 P2 := mInSets_of_sat h φ2 0 (fun j => if j = 2 then a else 𝔐.zero) σ (fun b => by
    simp only [φ2, HenkinModel.Sat]
    simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fMkPhi, sat_fVnf, sat_fAcc]
    simp [HenkinModel.evalT, P2])
  intro b s hs hns hb
  refine z2_acc_ind' h hP2 (fun b hnb hbb ih2 s' hs' hns' => ?_) hb s hs hns
  -- Show `∀ t, MVnf t → MVlt t s' → MAcc t` by strong nat induction on `t`!
  have hbelow : ∀ t : M, MVnf 𝔐 t → MVlt 𝔐 t s' → MAcc 𝔐 t := by
    let R (t : M) : Prop := MVnf 𝔐 t → MVlt 𝔐 t s' → MAcc 𝔐 t
    let φR : Formula := .imp (fVnf (.var 0)) (.imp (fVlt (.var 0) (.var 1)) (fAcc (.var 0)))
    have hR : MInSets 𝔐 R := mInSets_of_sat h φR 0 (fun j => if j = 1 then s' else 𝔐.zero) σ (fun t => by
      simp only [φR, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVnf, sat_fVlt, sat_fAcc]
      simp [HenkinModel.evalT, R])
    refine z2_strong_ind h hR (fun t iht hnt hts => ?_)
    rcases z2_vterm_cases h t with rfl | ⟨p, q, ht⟩ | ⟨p, q, ht⟩
    · exact z2_acc_zero h
    · obtain ⟨hnp, hnq, _⟩ := (z2_vnf_phi_iff h ht).mp hnt
      rw [z2_vlt_phi_phi h ht hs'] at hts
      rcases hts with ⟨hpa, hqs⟩ | ⟨rfl, hqb⟩ | ⟨_, htb⟩
      · have hq_acc : MAcc 𝔐 q := iht q (z2_lt_mkPhi h ht).2 hnq hqs
        exact ih1 p hnp hpa q t ht hnt hq_acc
      · exact ih2 q hnq hqb t ht hnt
      · exact z2_acc_elim h hbb t hnt htb
    · obtain ⟨hnp, hnq, _, hq0, hle⟩ := (z2_vnf_add_iff h ht).mp hnt
      rw [z2_vlt_add_phi h ht hs'] at hts
      have hp_acc : MAcc 𝔐 p := iht p (z2_lt_mkAdd h ht).1 hnp hts
      have hqs : MVlt 𝔐 q s' := by
        obtain ⟨hv, hhv, hnhv, hqcases⟩ := z2_mvhead_exists_and_vnf h hnq hq0
        have hhvs : MVlt 𝔐 hv s' := by
          rcases z2_vlt_total h hnhv hnp with hlt | rfl | hgt
          · exact z2_vlt_trans h hnhv hnp hns' hlt hts
          · exact hts
          · exact False.elim (hle hv hhv hgt)
        rcases hqcases with rfl | ⟨q2, hqadd⟩
        · exact hhvs
        · exact (z2_vlt_add_phi h hqadd hs').mpr hhvs
      have hq_acc : MAcc 𝔐 q := iht q (z2_lt_mkAdd h ht).2 hnq hqs
      exact z2_acc_add h p hp_acc q t ht hnt hq_acc
  exact z2_acc_intro hns' hbelow

lemma z2_acc_all_vnf (h : 𝔐.IsZ2Model) [Nonempty 𝔐.sets] :
    ∀ t : M, MVnf 𝔐 t → MAcc 𝔐 t := by
  let σ : ℕ → 𝔐.sets := fun _ => Classical.arbitrary _
  let φ : Formula := .imp (fVnf (.var 0)) (fAcc (.var 0))
  have hP : MInSets 𝔐 (fun t => MVnf 𝔐 t → MAcc 𝔐 t) :=
    mInSets_of_sat h φ 0 (fun _ => 𝔐.zero) σ (fun t => by
      simp only [φ, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVnf, sat_fAcc]
      simp [HenkinModel.evalT])
  refine z2_strong_ind h hP (fun t iht hnt => ?_)
  rcases z2_vterm_cases h t with rfl | ⟨a, b, ht⟩ | ⟨a, b, ht⟩
  · exact z2_acc_zero h
  · obtain ⟨hna, hnb, _⟩ := (z2_vnf_phi_iff h ht).mp hnt
    have ⟨ha, hb⟩ := z2_lt_mkPhi h ht
    exact z2_acc_phi h a (iht a ha hna) b t ht hnt (iht b hb hnb)
  · obtain ⟨hna, hnb, _, _, _⟩ := (z2_vnf_add_iff h ht).mp hnt
    have ⟨ha, hb⟩ := z2_lt_mkAdd h ht
    exact z2_acc_add h a (iht a ha hna) b t ht hnt (iht b hb hnb)

lemma z2_wf_fOrd : Z2Proves (wfSentence fOrd) := by
  intro M 𝔐 h ρ σ
  have : Nonempty 𝔐.sets := ⟨σ 0⟩
  unfold wfSentence
  simp only [HenkinModel.Sat, sat_exN, sat_and, sat_neg]
  intro X ⟨y0, hy0⟩
  simp only [HenkinModel.evalT, Function.update_self] at hy0 ⊢
  -- Normalize the goal: find `y ∈ X.1` with `∀ x, MOrd 𝔐 x y → x ∉ X.1`.
  suffices hmin : ∃ y : M, y ∈ X.1 ∧ ∀ x : M, MOrd 𝔐 x y → x ∉ X.1 by
    obtain ⟨y, hy, hleast⟩ := hmin
    refine ⟨y, hy, fun x hsat hx => ?_⟩
    rw [sat_fOrd] at hsat
    simp only [Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)] at hsat
    exact hleast x hsat hx
  by_cases hnon : ∃ n : M, ¬ MVnf 𝔐 n ∧ 𝔐.add n 𝔐.one ∈ X.1
  · -- Case 1: `X` meets the non-NF bottom block; take the least such `n` in `𝔐.lt`.
    let P (n : M) : Prop := ¬ MVnf 𝔐 n ∧ 𝔐.add n 𝔐.one ∈ X.1
    let φP : Formula := .and (.neg (fVnf (.var 0))) (.mem (tSucc (.var 0)) 0)
    have hP : MInSets 𝔐 P := mInSets_of_sat h φP 0 (fun _ => 𝔐.zero) (fun _ => X) (fun n => by
      simp only [φP, sat_and, sat_neg, HenkinModel.Sat]
      simp (disch := ((try simp only [nMaxVar]); omega)) only [sat_fVnf]
      simp [HenkinModel.evalT, tSucc, P])
    obtain ⟨n0, ⟨hn0_nnf, hn0_mem⟩, hn0_min⟩ := z2_least h hP hnon
    refine ⟨𝔐.add n0 𝔐.one, hn0_mem, fun x hord hx => ?_⟩
    obtain ⟨hx0, h0 | ⟨a, b, ha, hb, hcase⟩⟩ := hord
    · exact z2_add_one_ne_zero h n0 h0
    · obtain rfl : b = n0 := z2_add_one_inj h hb.symm
      rcases hcase with ⟨_, hnb, _⟩ | ⟨hna, hnb | hab⟩
      · exact hn0_nnf hnb
      · exact hn0_nnf hnb
      · exact hn0_min a hab ⟨hna, ha ▸ hx⟩
  · by_cases hnf : ∃ n : M, MVnf 𝔐 n ∧ 𝔐.add n 𝔐.one ∈ X.1
    · -- Case 2: `X` misses non-NF and meets NF; use `z2_acc_all_vnf` by contradiction!
      by_contra hno
      obtain ⟨n1, hn1_nf, hn1_mem⟩ := hnf
      let S (a : M) : Prop := 𝔐.add a 𝔐.one ∉ X.1
      have hS_in : MInSets 𝔐 S := mInSets_of_sat h (.neg (.mem (tSucc (.var 0)) 0))
        0 (fun _ => 𝔐.zero) (fun _ => X) (fun a => by
          simp [sat_neg, HenkinModel.Sat, HenkinModel.evalT, tSucc, S])
      obtain ⟨Sset, hSset, hSiff⟩ := hS_in
      have hacc_n1 : MAcc 𝔐 n1 := z2_acc_all_vnf h n1 hn1_nf
      have hmem_S : n1 ∈ Sset := hacc_n1 ⟨Sset, hSset⟩ (fun a hna ih => by
        refine (hSiff a).mpr (fun haX => hno ⟨𝔐.add a 𝔐.one, haX, fun x hord hx => ?_⟩)
        obtain ⟨hx0, h0 | ⟨u, v, hu, hv, hcase⟩⟩ := hord
        · exact z2_add_one_ne_zero h a h0
        · obtain rfl : v = a := z2_add_one_inj h hv.symm
          rcases hcase with ⟨hnu, _, huv⟩ | ⟨hnu, _⟩
          · exact (hSiff u).mp (ih u hnu huv) (hu ▸ hx)
          · exact hnon ⟨u, hnu, hu ▸ hx⟩)
      exact (hSiff n1).mp hmem_S hn1_mem
    · -- Case 3: `X` contains no successor, so `y0 = 0` is the unique element and minimal!
      have hy0_zero : y0 = 𝔐.zero := by
        rcases z2_cases h y0 with rfl | ⟨n, rfl⟩
        · rfl
        · by_cases hnn : MVnf 𝔐 n
          · exact False.elim (hnf ⟨n, hnn, hy0⟩)
          · exact False.elim (hnon ⟨n, hnn, hy0⟩)
      refine ⟨𝔐.zero, hy0_zero ▸ hy0, fun x hord hx => ?_⟩
      rcases z2_cases h x with rfl | ⟨n, rfl⟩
      · exact hord.1 rfl
      · by_cases hnn : MVnf 𝔐 n
        · exact hnf ⟨n, hnn, hx⟩
        · exact hnon ⟨n, hnn, hx⟩

end Z2Veblen

end WpPTO.S2

namespace WpPTO.S3

open OMA.S_wp_proof_theoretic_ordinal

/-! ### Part 1: Ground-constant two-sorted syntax, bijective `ℕ` coding, and `Primrec` tableau -/

inductive GTerm : Type
  | zero
  | one
  | var (i : ℕ)
  | cN (k : ℕ)
  | add (s t : GTerm)
  | mul (s t : GTerm)
  deriving DecidableEq

inductive GSet : Type
  | var (i : ℕ)
  | cS (k : ℕ)
  deriving DecidableEq

inductive GFormula : Type
  | falsum
  | eq (s t : GTerm)
  | lt (s t : GTerm)
  | mem (t : GTerm) (X : GSet)
  | imp (φ ψ : GFormula)
  | allN (i : ℕ) (φ : GFormula)
  | allS (i : ℕ) (φ : GFormula)
  deriving DecidableEq

def GTerm.isClosed : GTerm → Bool
  | .zero | .one | .cN _ => true
  | .var _ => false
  | .add s t | .mul s t => s.isClosed && t.isClosed

def GTerm.substN : GTerm → ℕ → GTerm → GTerm
  | .zero, _, _ => .zero
  | .one, _, _ => .one
  | .var j, i, u => if j = i then u else .var j
  | .cN k, _, _ => .cN k
  | .add s t, i, u => .add (s.substN i u) (t.substN i u)
  | .mul s t, i, u => .mul (s.substN i u) (t.substN i u)

def GTerm.maxCN : GTerm → ℕ
  | .zero | .one | .var _ => 0
  | .cN k => k + 1
  | .add s t | .mul s t => max s.maxCN t.maxCN

def GTerm.maxNVar : GTerm → ℕ
  | .zero | .one | .cN _ => 0
  | .var i => i + 1
  | .add s t | .mul s t => max s.maxNVar t.maxNVar

def GSet.maxCS : GSet → ℕ
  | .var _ => 0
  | .cS k => k + 1

def GSet.maxSVar : GSet → ℕ
  | .var i => i + 1
  | .cS _ => 0

def GFormula.substN : GFormula → ℕ → GTerm → GFormula
  | .falsum, _, _ => .falsum
  | .eq s t, i, u => .eq (s.substN i u) (t.substN i u)
  | .lt s t, i, u => .lt (s.substN i u) (t.substN i u)
  | .mem t X, i, u => .mem (t.substN i u) X
  | .imp φ ψ, i, u => .imp (φ.substN i u) (ψ.substN i u)
  | .allN j φ, i, u => if j = i then .allN j φ else .allN j (φ.substN i u)
  | .allS j φ, i, u => .allS j (φ.substN i u)

def GFormula.substS : GFormula → ℕ → GSet → GFormula
  | .falsum, _, _ => .falsum
  | .eq s t, _, _ => .eq s t
  | .lt s t, _, _ => .lt s t
  | .mem t X, i, Y => .mem t (match X with | .var j => if j = i then Y else .var j | .cS k => .cS k)
  | .imp φ ψ, i, Y => .imp (φ.substS i Y) (ψ.substS i Y)
  | .allN j φ, i, Y => .allN j (φ.substS i Y)
  | .allS j φ, i, Y => if j = i then .allS j φ else .allS j (φ.substS i Y)

def GFormula.maxCN : GFormula → ℕ
  | .falsum => 0
  | .eq s t | .lt s t => max s.maxCN t.maxCN
  | .mem t _ => t.maxCN
  | .imp φ ψ => max φ.maxCN ψ.maxCN
  | .allN _ φ | .allS _ φ => φ.maxCN

def GFormula.maxCS : GFormula → ℕ
  | .falsum | .eq _ _ | .lt _ _ => 0
  | .mem _ X => X.maxCS
  | .imp φ ψ => max φ.maxCS ψ.maxCS
  | .allN _ φ | .allS _ φ => φ.maxCS

def GFormula.maxNVar : GFormula → ℕ
  | .falsum => 0
  | .eq s t | .lt s t => max s.maxNVar t.maxNVar
  | .mem t _ => t.maxNVar
  | .imp φ ψ => max φ.maxNVar ψ.maxNVar
  | .allN i φ => max (i + 1) φ.maxNVar
  | .allS _ φ => φ.maxNVar

def GFormula.maxSVar : GFormula → ℕ
  | .falsum | .eq _ _ | .lt _ _ => 0
  | .mem _ X => X.maxSVar
  | .imp φ ψ => max φ.maxSVar ψ.maxSVar
  | .allN _ φ => φ.maxSVar
  | .allS i φ => max (i + 1) φ.maxSVar

def toGTerm : NTerm → GTerm
  | .var i => .var i
  | .zero => .zero
  | .one => .one
  | .add s t => .add (toGTerm s) (toGTerm t)
  | .mul s t => .mul (toGTerm s) (toGTerm t)

def ofGTerm : GTerm → NTerm
  | .var i => .var i
  | .zero => .zero
  | .one => .one
  | .cN _ => .zero
  | .add s t => .add (ofGTerm s) (ofGTerm t)
  | .mul s t => .mul (ofGTerm s) (ofGTerm t)

def toGFormula : Formula → GFormula
  | .eq s t => .eq (toGTerm s) (toGTerm t)
  | .lt s t => .lt (toGTerm s) (toGTerm t)
  | .mem t X => .mem (toGTerm t) (.var X)
  | .falsum => .falsum
  | .imp φ ψ => .imp (toGFormula φ) (toGFormula ψ)
  | .allN i φ => .allN i (toGFormula φ)
  | .allS i φ => .allS i (toGFormula φ)

def ofGFormula : GFormula → Formula
  | .falsum => .falsum
  | .eq s t => .eq (ofGTerm s) (ofGTerm t)
  | .lt s t => .lt (ofGTerm s) (ofGTerm t)
  | .mem t X => .mem (ofGTerm t) (match X with | .var i => i | .cS _ => 0)
  | .imp φ ψ => .imp (ofGFormula φ) (ofGFormula ψ)
  | .allN i φ => .allN i (ofGFormula φ)
  | .allS i φ => .allS i (ofGFormula φ)

def closeN : ℕ → GFormula → GFormula
  | 0, φ => φ
  | k + 1, φ => .allN k (closeN k φ)

def closeS : ℕ → GFormula → GFormula
  | 0, φ => φ
  | k + 1, φ => .allS k (closeS k φ)

def gfCloseAll (φ : GFormula) : GFormula :=
  closeS φ.maxSVar (closeN φ.maxNVar φ)

/-! #### Bijective `ℕ` encodings for `GTerm`, `GSet`, `GFormula` -/

def encGTerm : GTerm → ℕ
  | .zero => 0
  | .one => 1
  | .var i => 2 + 4 * i
  | .cN k => 3 + 4 * k
  | .add s t => 4 + 4 * Nat.pair (encGTerm s) (encGTerm t)
  | .mul s t => 5 + 4 * Nat.pair (encGTerm s) (encGTerm t)

def decGTerm : ℕ → GTerm
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let r := (n + 2) % 4
    let q := (n + 2) / 4
    if r = 2 then .var q
    else if r = 3 then .cN q
    else
      let p := Nat.unpair (q - 1)
      if r = 0 then .add (decGTerm p.1) (decGTerm p.2)
      else .mul (decGTerm p.1) (decGTerm p.2)
termination_by n => n
decreasing_by
  all_goals
    first
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

def encGSet : GSet → ℕ
  | .var i => 2 * i
  | .cS k => 2 * k + 1

def decGSet (n : ℕ) : GSet :=
  if n % 2 = 0 then .var (n / 2) else .cS (n / 2)

def encGForm : GFormula → ℕ
  | .falsum => 0
  | .eq s t => 1 + 6 * Nat.pair (encGTerm s) (encGTerm t)
  | .lt s t => 2 + 6 * Nat.pair (encGTerm s) (encGTerm t)
  | .mem t X => 3 + 6 * Nat.pair (encGTerm t) (encGSet X)
  | .imp φ ψ => 4 + 6 * Nat.pair (encGForm φ) (encGForm ψ)
  | .allN i φ => 5 + 6 * Nat.pair i (encGForm φ)
  | .allS i φ => 6 + 6 * Nat.pair i (encGForm φ)

def decGForm : ℕ → GFormula
  | 0 => .falsum
  | n + 1 =>
    let tag := n % 6
    let p := Nat.unpair (n / 6)
    if tag = 0 then .eq (decGTerm p.1) (decGTerm p.2)
    else if tag = 1 then .lt (decGTerm p.1) (decGTerm p.2)
    else if tag = 2 then .mem (decGTerm p.1) (decGSet p.2)
    else if tag = 3 then .imp (decGForm p.1) (decGForm p.2)
    else if tag = 4 then .allN p.1 (decGForm p.2)
    else .allS p.1 (decGForm p.2)
termination_by n => n
decreasing_by
  all_goals
    first
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

/-- Surjective enumeration of all closed `GTerm`s. -/
def decClosedTerm : ℕ → GTerm
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let r := n % 3
    let q := n / 3
    if r = 0 then .cN q
    else
      let p := Nat.unpair q
      if r = 1 then .add (decClosedTerm p.1) (decClosedTerm p.2)
      else .mul (decClosedTerm p.1) (decClosedTerm p.2)
termination_by n => n
decreasing_by
  all_goals
    first
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

/-! #### Fixed `Z₂` + equality axioms and comprehension scheme -/

def gfAnd (φ ψ : GFormula) : GFormula :=
  .imp (.imp φ (.imp ψ .falsum)) .falsum

def gfIff (φ ψ : GFormula) : GFormula :=
  gfAnd (.imp φ ψ) (.imp ψ φ)

def fixedZ2Axioms : List GFormula :=
  let x0 := GTerm.var 0; let x1 := GTerm.var 1; let x2 := GTerm.var 2; let x3 := GTerm.var 3
  let X0 := GSet.var 0
  [ -- 0..6: equality & congruence axioms
    .allN 0 (.eq x0 x0),
    .allN 0 (.allN 1 (.imp (.eq x0 x1) (.eq x1 x0))),
    .allN 0 (.allN 1 (.allN 2 (.imp (.eq x0 x1) (.imp (.eq x1 x2) (.eq x0 x2))))),
    .allN 0 (.allN 1 (.allN 2 (.allN 3
      (.imp (.eq x0 x2) (.imp (.eq x1 x3) (.eq (.add x0 x1) (.add x2 x3))))))),
    .allN 0 (.allN 1 (.allN 2 (.allN 3
      (.imp (.eq x0 x2) (.imp (.eq x1 x3) (.eq (.mul x0 x1) (.mul x2 x3))))))),
    .allN 0 (.allN 1 (.allN 2 (.allN 3
      (.imp (.eq x0 x2) (.imp (.eq x1 x3) (.imp (.lt x0 x1) (.lt x2 x3))))))),
    .allS 0 (.allN 0 (.allN 1 (.imp (.eq x0 x1) (.imp (.mem x0 X0) (.mem x1 X0))))),
    -- 7..16: basic Z2 axioms
    .allN 0 (.imp (.eq (.add x0 .one) .zero) .falsum),
    .allN 0 (.allN 1 (.imp (.eq (.add x0 .one) (.add x1 .one)) (.eq x0 x1))),
    .allN 0 (.eq (.add x0 .zero) x0),
    .allN 0 (.allN 1 (.eq (.add x0 (.add x1 .one)) (.add (.add x0 x1) .one))),
    .allN 0 (.eq (.mul x0 .zero) .zero),
    .allN 0 (.allN 1 (.eq (.mul x0 (.add x1 .one)) (.add (.mul x0 x1) x0))),
    .allN 0 (.imp (.lt x0 .zero) .falsum),
    .allN 0 (.allN 1 (.imp (.lt x0 (.add x1 .one)) (.imp (.imp (.lt x0 x1) .falsum) (.eq x0 x1)))),
    .allN 0 (.allN 1 (.imp (.lt x0 x1) (.lt x0 (.add x1 .one)))),
    .allN 0 (.allN 1 (.imp (.eq x0 x1) (.lt x0 (.add x1 .one)))),
    -- 17: induction axiom
    .allS 0 (.imp (.mem .zero X0)
      (.imp (.allN 0 (.imp (.mem x0 X0) (.mem (.add x0 .one) X0)))
            (.allN 0 (.mem x0 X0))))
  ]

def compAxiom (φ : Formula) (i : ℕ) : GFormula :=
  let g := toGFormula φ
  let sv := g.maxSVar
  let nv := max g.maxNVar (i + 1)
  let body := .imp (.allS sv (.imp (.allN i (gfIff (.mem (.var i) (.var sv)) g)) .falsum)) .falsum
  closeS sv (closeN nv body)

def z2Axiom (s : ℕ) : GFormula :=
  if h : s < fixedZ2Axioms.length then fixedZ2Axioms[s]
  else
    let p := Nat.unpair (s - fixedZ2Axioms.length)
    compAxiom (ofGFormula (decGForm p.1)) p.2

/-! #### Code-level operations (defined via `enc`/`dec` so bridge lemmas are 1-liners!) -/

def gtSubstNCode (i u s : ℕ) : ℕ := encGTerm ((decGTerm s).substN i (decGTerm u))
def gtMaxCNCode (s : ℕ) : ℕ := (decGTerm s).maxCN
def gtMaxNVarCode (s : ℕ) : ℕ := (decGTerm s).maxNVar
def gtEraseConstCode (s : ℕ) : ℕ := encGTerm (toGTerm (ofGTerm (decGTerm s)))
def closedTermCode (n : ℕ) : ℕ := encGTerm (decClosedTerm n)

def gfSubstNCode (i u f : ℕ) : ℕ := encGForm ((decGForm f).substN i (decGTerm u))
def gfSubstSCode (i X f : ℕ) : ℕ := encGForm ((decGForm f).substS i (decGSet X))
def gfMaxCNCode (f : ℕ) : ℕ := (decGForm f).maxCN
def gfMaxCSCode (f : ℕ) : ℕ := (decGForm f).maxCS
def gfMaxNVarCode (f : ℕ) : ℕ := (decGForm f).maxNVar
def gfMaxSVarCode (f : ℕ) : ℕ := (decGForm f).maxSVar
def gfEraseConstCode (f : ℕ) : ℕ := encGForm (toGFormula (ofGFormula (decGForm f)))

def closeNCode : ℕ → ℕ → ℕ
  | 0, f => f
  | k + 1, f => 5 + 6 * Nat.pair k (closeNCode k f)

def closeSCode : ℕ → ℕ → ℕ
  | 0, f => f
  | k + 1, f => 6 + 6 * Nat.pair k (closeSCode k f)

def fixedZ2AxiomCodes : List ℕ := fixedZ2Axioms.map encGForm

def z2AxiomCode (s : ℕ) : ℕ := encGForm (z2Axiom s)

def sfEnc (b : Bool) (fc : ℕ) : ℕ := 2 * fc + if b then 1 else 0

def isClosedBranch (b : List ℕ) : Bool :=
  b.foldl (fun acc x =>
    acc || (x == 1) ||
    b.foldl (fun acc2 y => acc2 || ((x / 2 == y / 2) && (x % 2 != y % 2))) false) false

def branchMaxCN (b : List ℕ) : ℕ :=
  b.foldl (fun acc x => max acc (gfMaxCNCode (x / 2))) 0

def branchMaxCS (b : List ℕ) : ℕ :=
  b.foldl (fun acc x => max acc (gfMaxCSCode (x / 2))) 0

def expandBranch (s : ℕ) (b : List ℕ) : List (List ℕ) :=
  let b1 := b ++ [sfEnc true (z2AxiomCode s)]
  let idx := (Nat.unpair s).1
  let j := (Nat.unpair (Nat.unpair s).2).1
  match b1[idx]? with
  | none => [b1]
  | some sf =>
    let sign := sf % 2 == 1
    let fc := sf / 2
    if fc = 0 then [b1]
    else
      let tag := (fc - 1) % 6
      let p := Nat.unpair ((fc - 1) / 6)
      if tag = 3 then
        if sign then [b1 ++ [sfEnc false p.1], b1 ++ [sfEnc true p.2]]
        else [b1 ++ [sfEnc true p.1, sfEnc false p.2]]
      else if tag = 4 then
        if sign then [b1 ++ [sfEnc true (gfSubstNCode p.1 (closedTermCode j) p.2)]]
        else
          let w := branchMaxCN b1
          [b1 ++ [sfEnc false (gfSubstNCode p.1 (3 + 4 * w) p.2)]]
      else if tag = 5 then
        if sign then [b1 ++ [sfEnc true (gfSubstSCode p.1 (2 * j + 1) p.2)]]
        else
          let w := branchMaxCS b1
          [b1 ++ [sfEnc false (gfSubstSCode p.1 (2 * w + 1) p.2)]]
      else [b1]

def stepBranches (s : ℕ) (bs : List (List ℕ)) : List (List ℕ) :=
  bs.flatMap fun b => if isClosedBranch b then [] else expandBranch s b

def runTableau (f_code : ℕ) : ℕ → List (List ℕ)
  | 0 => [[sfEnc false f_code]]
  | d + 1 => stepBranches d (runTableau f_code d)

def closedByDepth (f_code d : ℕ) : Bool :=
  (runTableau f_code d).isEmpty

/-! #### Bijection proofs (`dec_enc`, `enc_dec`) -/

lemma decGTerm_encGTerm (t : GTerm) : decGTerm (encGTerm t) = t := by
  induction t with
  | zero => simp [encGTerm, decGTerm]
  | one => simp [encGTerm, decGTerm]
  | var i =>
    have h4 : 2 + 4 * i = (4 * i) + 2 := by omega
    rw [encGTerm, h4, decGTerm]
    have hm : (4 * i + 2) % 4 = 2 := by omega
    have hd : (4 * i + 2) / 4 = i := by omega
    simp [hm, hd]
  | cN k =>
    have h4 : 3 + 4 * k = (4 * k + 1) + 2 := by omega
    rw [encGTerm, h4, decGTerm]
    have hm : (4 * k + 1 + 2) % 4 = 3 := by omega
    have hd : (4 * k + 1 + 2) / 4 = k := by omega
    simp [hm, hd]
  | add s t ihs iht =>
    set k := Nat.pair (encGTerm s) (encGTerm t)
    have h4 : 4 + 4 * k = (4 * k + 2) + 2 := by omega
    rw [encGTerm, h4, decGTerm]
    have hm : (4 * k + 2 + 2) % 4 = 0 := by omega
    have hd : (4 * k + 2 + 2) / 4 - 1 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, ihs, iht]
  | mul s t ihs iht =>
    set k := Nat.pair (encGTerm s) (encGTerm t)
    have h4 : 5 + 4 * k = (4 * k + 3) + 2 := by omega
    rw [encGTerm, h4, decGTerm]
    have hm : (4 * k + 3 + 2) % 4 = 1 := by omega
    have hd : (4 * k + 3 + 2) / 4 - 1 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, ihs, iht]

lemma encGTerm_decGTerm (n : ℕ) : encGTerm (decGTerm n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [decGTerm, encGTerm, decClosedTerm, GTerm.isClosed, closedTermCode]
    | 1 => simp [decGTerm, encGTerm, decClosedTerm, GTerm.isClosed, closedTermCode]
    | m + 2 =>
      rw [decGTerm]
      by_cases h2 : (m + 2) % 4 = 2
      · simp [h2, encGTerm]; omega
      · by_cases h3 : (m + 2) % 4 = 3
        · simp [h2, h3, encGTerm]; omega
        · set q := (m + 2) / 4
          set p := Nat.unpair (q - 1)
          have ha : p.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hb : p.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          have hpair : Nat.pair p.1 p.2 = q - 1 := Nat.pair_unpair (q - 1)
          by_cases h0 : (m + 2) % 4 = 0
          · simp [h2, h3, h0, encGTerm, q, p, ih _ ha, ih _ hb, hpair]; omega
          · simp [h2, h3, h0, encGTerm, q, p, ih _ ha, ih _ hb, hpair]; omega

lemma decGSet_encGSet (X : GSet) : decGSet (encGSet X) = X := by
  cases X with
  | var i => simp [encGSet, decGSet]
  | cS k =>
    have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    simp [encGSet, decGSet, hm, hd]

lemma encGSet_decGSet (n : ℕ) : encGSet (decGSet n) = n := by
  unfold decGSet
  by_cases h : n % 2 = 0
  · simp [h, encGSet]; omega
  · simp [h, encGSet]; omega

lemma decGForm_encGForm (φ : GFormula) : decGForm (encGForm φ) = φ := by
  induction φ with
  | falsum => simp [encGForm, decGForm]
  | eq s t =>
    set k := Nat.pair (encGTerm s) (encGTerm t)
    have h1 : 1 + 6 * k = (6 * k) + 1 := by omega
    rw [encGForm, h1, decGForm]
    have hm : (6 * k) % 6 = 0 := by omega
    have hd : (6 * k) / 6 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, decGTerm_encGTerm]
  | lt s t =>
    set k := Nat.pair (encGTerm s) (encGTerm t)
    have h1 : 2 + 6 * k = (6 * k + 1) + 1 := by omega
    rw [encGForm, h1, decGForm]
    have hm : (6 * k + 1) % 6 = 1 := by omega
    have hd : (6 * k + 1) / 6 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, decGTerm_encGTerm]
  | mem t X =>
    set k := Nat.pair (encGTerm t) (encGSet X)
    have h1 : 3 + 6 * k = (6 * k + 2) + 1 := by omega
    rw [encGForm, h1, decGForm]
    have hm : (6 * k + 2) % 6 = 2 := by omega
    have hd : (6 * k + 2) / 6 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, decGTerm_encGTerm, decGSet_encGSet]
  | imp φ ψ ihφ ihψ =>
    set k := Nat.pair (encGForm φ) (encGForm ψ)
    have h1 : 4 + 6 * k = (6 * k + 3) + 1 := by omega
    rw [encGForm, h1, decGForm]
    have hm : (6 * k + 3) % 6 = 3 := by omega
    have hd : (6 * k + 3) / 6 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, ihφ, ihψ]
  | allN i φ ih =>
    set k := Nat.pair i (encGForm φ)
    have h1 : 5 + 6 * k = (6 * k + 4) + 1 := by omega
    rw [encGForm, h1, decGForm]
    have hm : (6 * k + 4) % 6 = 4 := by omega
    have hd : (6 * k + 4) / 6 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, ih]
  | allS i φ ih =>
    set k := Nat.pair i (encGForm φ)
    have h1 : 6 + 6 * k = (6 * k + 5) + 1 := by omega
    rw [encGForm, h1, decGForm]
    have hm : (6 * k + 5) % 6 = 5 := by omega
    have hd : (6 * k + 5) / 6 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, ih]

lemma encGForm_decGForm (n : ℕ) : encGForm (decGForm n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [decGForm, encGForm]
    | m + 1 =>
      rw [decGForm]
      set tag := m % 6
      set p := Nat.unpair (m / 6)
      have ha : p.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hb : p.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      have hpair : Nat.pair p.1 p.2 = m / 6 := Nat.pair_unpair (m / 6)
      by_cases h0 : tag = 0
      · simp [tag, p, h0, encGForm, encGTerm_decGTerm, hpair]; omega
      · by_cases h1 : tag = 1
        · simp [tag, p, h0, h1, encGForm, encGTerm_decGTerm, hpair]; omega
        · by_cases h2 : tag = 2
          · simp [tag, p, h0, h1, h2, encGForm, encGTerm_decGTerm, encGSet_decGSet, hpair]; omega
          · by_cases h3 : tag = 3
            · simp [tag, p, h0, h1, h2, h3, encGForm, ih _ ha, ih _ hb, hpair]; omega
            · by_cases h4 : tag = 4
              · simp [tag, p, h0, h1, h2, h3, h4, encGForm, ih _ hb, hpair]; omega
              · simp [tag, p, h0, h1, h2, h3, h4, encGForm, ih _ hb, hpair]; omega

lemma decClosedTerm_isClosed (n : ℕ) : (decClosedTerm n).isClosed = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [decGTerm, encGTerm, decClosedTerm, GTerm.isClosed, closedTermCode]
    | 1 => simp [decGTerm, encGTerm, decClosedTerm, GTerm.isClosed, closedTermCode]
    | m + 2 =>
      rw [decClosedTerm]
      by_cases h0 : m % 3 = 0
      · simp [h0, GTerm.isClosed]
      · set p := Nat.unpair (m / 3)
        have ha : p.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have hb : p.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        by_cases h1 : m % 3 = 1
        · simp [h0, h1, GTerm.isClosed, p, ih _ ha, ih _ hb]
        · simp [h0, h1, GTerm.isClosed, p, ih _ ha, ih _ hb]

lemma decClosedTerm_surj (t : GTerm) (ht : t.isClosed = true) : ∃ n : ℕ, decClosedTerm n = t := by
  induction t with
  | zero => exact ⟨0, by simp [decClosedTerm]⟩
  | one => exact ⟨1, by simp [decClosedTerm]⟩
  | var _ => simp [GTerm.isClosed] at ht
  | cN k =>
    refine ⟨3 * k + 2, ?_⟩
    rw [decClosedTerm]
    have hm : (3 * k) % 3 = 0 := by omega
    have hd : (3 * k) / 3 = k := by omega
    simp [hm, hd]
  | add s t ihs iht =>
    simp only [GTerm.isClosed, Bool.and_eq_true] at ht
    obtain ⟨ns, hns⟩ := ihs ht.1; obtain ⟨nt, hnt⟩ := iht ht.2
    refine ⟨3 * Nat.pair ns nt + 1 + 2, ?_⟩
    rw [decClosedTerm]
    have hm : (3 * Nat.pair ns nt + 1) % 3 = 1 := by omega
    have hd : (3 * Nat.pair ns nt + 1) / 3 = Nat.pair ns nt := by omega
    simp [hm, hd, Nat.unpair_pair, hns, hnt]
  | mul s t ihs iht =>
    simp only [GTerm.isClosed, Bool.and_eq_true] at ht
    obtain ⟨ns, hns⟩ := ihs ht.1; obtain ⟨nt, hnt⟩ := iht ht.2
    refine ⟨3 * Nat.pair ns nt + 2 + 2, ?_⟩
    rw [decClosedTerm]
    have hm : (3 * Nat.pair ns nt + 2) % 3 = 2 := by omega
    have hd : (3 * Nat.pair ns nt + 2) / 3 = Nat.pair ns nt := by omega
    simp [hm, hd, Nat.unpair_pair, hns, hnt]

lemma closeNCode_eq (k : ℕ) (φ : GFormula) :
    closeNCode k (encGForm φ) = encGForm (closeN k φ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [closeNCode, closeN, encGForm, ih]

lemma closeSCode_eq (k : ℕ) (φ : GFormula) :
    closeSCode k (encGForm φ) = encGForm (closeS k φ) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [closeSCode, closeS, encGForm, ih]

/-! #### Primitive recursiveness of all code-level functions and `closedByDepth` -/

private lemma primrec_nat_strong_rec_helper {α : Type*} [Primcodable α] {f : α → ℕ → ℕ}
    {g : α × List ℕ → ℕ} (hg : Primrec g)
    (heq : ∀ a n, f a n = g (a, (List.range n).map (f a))) : Primrec₂ f := by
  have hrec : Primrec₂ (fun a n => (List.range n).map (f a)) := by
    have h0 : Primrec (fun _ : α => ([] : List ℕ)) := Primrec.const []
    have hs : Primrec₂ (fun (a : α) (p : ℕ × List ℕ) => p.2 ++ [g (a, p.2)]) :=
      Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
        (hg.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
    have hr := Primrec.nat_rec' (f := fun p : α × ℕ => p.2) (g := fun _ : α × ℕ => ([] : List ℕ))
      (h := fun (p : α × ℕ) (q : ℕ × List ℕ) => q.2 ++ [g (p.1, q.2)])
      Primrec.snd (Primrec.const [])
      (hs.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    refine hr.of_eq fun ⟨a, n⟩ => ?_
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton]
      dsimp only at ih
      rw [heq a k, ← ih]
  exact (hg.comp (Primrec.fst.pair hrec)).of_eq fun ⟨a, n⟩ => (heq a n).symm

private lemma primrec_nat_strong_rec1 {f : ℕ → ℕ} {g : List ℕ → ℕ} (hg : Primrec g)
    (heq : ∀ n, f n = g ((List.range n).map f)) : Primrec f := by
  have h2 : Primrec₂ (fun (_ : Unit) n => f n) :=
    primrec_nat_strong_rec_helper (hg.comp Primrec.snd) (fun _ n => heq n)
  exact h2.comp (Primrec.const ()) Primrec.id

private lemma map_range_getD {f : ℕ → ℕ} {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD, List.getElem?_map, List.getElem?_range hk]

private lemma primrec_max : Primrec₂ (max : ℕ → ℕ → ℕ) :=
  (Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
    fun ⟨a, b⟩ => by by_cases h : a ≤ b <;> simp [h] <;> omega

private lemma primrec_gtSubstNCode : Primrec (fun p : (ℕ × ℕ) × ℕ => gtSubstNCode p.1.1 p.1.2 p.2) := by
  refine primrec_nat_strong_rec_helper (f := fun (iu : ℕ × ℕ) s => gtSubstNCode iu.1 iu.2 s)
    (g := fun p : (ℕ × ℕ) × List ℕ =>
      let i := p.1.1; let u := p.1.2; let L := p.2; let s := L.length
      if s = 0 then 0
      else if s = 1 then 1
      else if s % 4 = 2 then if s / 4 = i then u else s
      else if s % 4 = 3 then s
      else
        let q := Nat.unpair (s / 4 - 1)
        let a := L.getD q.1 0
        let b := L.getD q.2 0
        if s % 4 = 0 then 4 + 4 * Nat.pair a b
        else 5 + 4 * Nat.pair a b) ?_ ?_
  · have hi : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    have hu : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    have hL : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2) := Primrec.snd
    have hs : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2.length) := Primrec.list_length.comp hL
    have hm : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2.length % 4) :=
      Primrec.nat_mod.comp hs (Primrec.const 4)
    have hd : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2.length / 4) :=
      Primrec.nat_div.comp hs (Primrec.const 4)
    have hq : Primrec (fun p : (ℕ × ℕ) × List ℕ => Nat.unpair (p.2.length / 4 - 1)) :=
      Primrec.unpair.comp (Primrec.nat_sub.comp hd (Primrec.const 1))
    have ha : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2.getD (Nat.unpair (p.2.length / 4 - 1)).1 0) :=
      (Primrec.list_getD 0).comp hL (Primrec.fst.comp hq)
    have hb : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2.getD (Nat.unpair (p.2.length / 4 - 1)).2 0) :=
      (Primrec.list_getD 0).comp hL (Primrec.snd.comp hq)
    have hpr : Primrec (fun p : (ℕ × ℕ) × List ℕ => Nat.pair (p.2.getD (Nat.unpair (p.2.length / 4 - 1)).1 0)
        (p.2.getD (Nat.unpair (p.2.length / 4 - 1)).2 0)) := Primrec₂.natPair.comp ha hb
    refine Primrec.ite (Primrec.eq.comp hs (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp hs (Primrec.const 1)) (Primrec.const 1) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2))
      (Primrec.ite (Primrec.eq.comp hd hi) hu hs) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3)) hs ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 4) hpr))
      (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 4) hpr))
  · intro ⟨i, u⟩ s
    simp only [List.length_map, List.length_range]
    match s with
    | 0 => simp [gtSubstNCode, gtMaxCNCode, gtMaxNVarCode, gtEraseConstCode, decGTerm, GTerm.substN, GTerm.maxCN, GTerm.maxNVar, ofGTerm, toGTerm, encGTerm]
    | 1 => simp [gtSubstNCode, gtMaxCNCode, gtMaxNVarCode, gtEraseConstCode, decGTerm, GTerm.substN, GTerm.maxCN, GTerm.maxNVar, ofGTerm, toGTerm, encGTerm]
    | m + 2 =>
      unfold gtSubstNCode
      rw [decGTerm]
      have hne0 : m + 2 ≠ 0 := by omega
      have hne1 : m + 2 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      by_cases h2 : (m + 2) % 4 = 2
      · simp only [h2, ↓reduceIte, GTerm.substN]
        split_ifs with heq
        · exact encGTerm_decGTerm u
        · simp [encGTerm]; omega
      · by_cases h3 : (m + 2) % 4 = 3
        · simp [h2, h3, GTerm.substN, encGTerm]; omega
        · set q := Nat.unpair ((m + 2) / 4 - 1)
          have ha : q.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hb : q.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          by_cases h0 : (m + 2) % 4 = 0
          · rw [map_range_getD ha, map_range_getD hb]
            simp [h2, h3, h0, GTerm.substN, encGTerm, q, gtSubstNCode]
          · rw [map_range_getD ha, map_range_getD hb]
            simp [h2, h3, h0, GTerm.substN, encGTerm, q, gtSubstNCode]

private lemma primrec_gtMaxCNCode : Primrec gtMaxCNCode := by
  refine primrec_nat_strong_rec1 (f := gtMaxCNCode)
    (g := fun L : List ℕ =>
      let s := L.length
      if s < 2 then 0
      else if s % 4 = 2 then 0
      else if s % 4 = 3 then s / 4 + 1
      else
        let q := Nat.unpair (s / 4 - 1)
        max (L.getD q.1 0) (L.getD q.2 0)) ?_ ?_
  · have hs : Primrec (fun L : List ℕ => L.length) := Primrec.list_length
    have hm := Primrec.nat_mod.comp hs (Primrec.const 4)
    have hd := Primrec.nat_div.comp hs (Primrec.const 4)
    have hq := Primrec.unpair.comp (Primrec.nat_sub.comp hd (Primrec.const 1))
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt hs (Primrec.const 2)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3)) (Primrec.succ.comp hd) ?_
    exact primrec_max.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp hq))
      ((Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp hq))
  · intro s
    simp only [List.length_map, List.length_range]
    match s with
    | 0 => simp [gtSubstNCode, gtMaxCNCode, gtMaxNVarCode, gtEraseConstCode, decGTerm, GTerm.substN, GTerm.maxCN, GTerm.maxNVar, ofGTerm, toGTerm, encGTerm]
    | 1 => simp [gtSubstNCode, gtMaxCNCode, gtMaxNVarCode, gtEraseConstCode, decGTerm, GTerm.substN, GTerm.maxCN, GTerm.maxNVar, ofGTerm, toGTerm, encGTerm]
    | m + 2 =>
      unfold gtMaxCNCode
      rw [decGTerm]
      have hge : ¬ m + 2 < 2 := by omega
      simp only [hge, ↓reduceIte]
      by_cases h2 : (m + 2) % 4 = 2
      · simp [h2, GTerm.maxCN]
      · by_cases h3 : (m + 2) % 4 = 3
        · simp [h2, h3, GTerm.maxCN]
        · set q := Nat.unpair ((m + 2) / 4 - 1)
          have ha : q.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hb : q.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          by_cases h0 : (m + 2) % 4 = 0
          · rw [map_range_getD ha, map_range_getD hb]
            simp [h2, h3, h0, GTerm.maxCN, q, gtMaxCNCode]
          · rw [map_range_getD ha, map_range_getD hb]
            simp [h2, h3, h0, GTerm.maxCN, q, gtMaxCNCode]

private lemma primrec_gtMaxNVarCode : Primrec gtMaxNVarCode := by
  refine primrec_nat_strong_rec1 (f := gtMaxNVarCode)
    (g := fun L : List ℕ =>
      let s := L.length
      if s < 2 then 0
      else if s % 4 = 2 then s / 4 + 1
      else if s % 4 = 3 then 0
      else
        let q := Nat.unpair (s / 4 - 1)
        max (L.getD q.1 0) (L.getD q.2 0)) ?_ ?_
  · have hs : Primrec (fun L : List ℕ => L.length) := Primrec.list_length
    have hm := Primrec.nat_mod.comp hs (Primrec.const 4)
    have hd := Primrec.nat_div.comp hs (Primrec.const 4)
    have hq := Primrec.unpair.comp (Primrec.nat_sub.comp hd (Primrec.const 1))
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt hs (Primrec.const 2)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2)) (Primrec.succ.comp hd) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3)) (Primrec.const 0) ?_
    exact primrec_max.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp hq))
      ((Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp hq))
  · intro s
    simp only [List.length_map, List.length_range]
    match s with
    | 0 => simp [gtSubstNCode, gtMaxCNCode, gtMaxNVarCode, gtEraseConstCode, decGTerm, GTerm.substN, GTerm.maxCN, GTerm.maxNVar, ofGTerm, toGTerm, encGTerm]
    | 1 => simp [gtSubstNCode, gtMaxCNCode, gtMaxNVarCode, gtEraseConstCode, decGTerm, GTerm.substN, GTerm.maxCN, GTerm.maxNVar, ofGTerm, toGTerm, encGTerm]
    | m + 2 =>
      unfold gtMaxNVarCode
      rw [decGTerm]
      have hge : ¬ m + 2 < 2 := by omega
      simp only [hge, ↓reduceIte]
      by_cases h2 : (m + 2) % 4 = 2
      · simp [h2, GTerm.maxNVar]
      · by_cases h3 : (m + 2) % 4 = 3
        · simp [h2, h3, GTerm.maxNVar]
        · set q := Nat.unpair ((m + 2) / 4 - 1)
          have ha : q.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hb : q.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          by_cases h0 : (m + 2) % 4 = 0
          · rw [map_range_getD ha, map_range_getD hb]
            simp [h2, h3, h0, GTerm.maxNVar, q, gtMaxNVarCode]
          · rw [map_range_getD ha, map_range_getD hb]
            simp [h2, h3, h0, GTerm.maxNVar, q, gtMaxNVarCode]

private lemma primrec_gtEraseConstCode : Primrec gtEraseConstCode := by
  refine primrec_nat_strong_rec1 (f := gtEraseConstCode)
    (g := fun L : List ℕ =>
      let s := L.length
      if s < 2 then s
      else if s % 4 = 2 then s
      else if s % 4 = 3 then 0
      else
        let q := Nat.unpair (s / 4 - 1)
        let pr := Nat.pair (L.getD q.1 0) (L.getD q.2 0)
        if s % 4 = 0 then 4 + 4 * pr else 5 + 4 * pr) ?_ ?_
  · have hs : Primrec (fun L : List ℕ => L.length) := Primrec.list_length
    have hm := Primrec.nat_mod.comp hs (Primrec.const 4)
    have hd := Primrec.nat_div.comp hs (Primrec.const 4)
    have hq := Primrec.unpair.comp (Primrec.nat_sub.comp hd (Primrec.const 1))
    have hpr := Primrec₂.natPair.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp hq))
      ((Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp hq))
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt hs (Primrec.const 2)) hs ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2)) hs ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 4) hpr))
      (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 4) hpr))
  · intro s
    simp only [List.length_map, List.length_range]
    match s with
    | 0 => simp [gtSubstNCode, gtMaxCNCode, gtMaxNVarCode, gtEraseConstCode, decGTerm, GTerm.substN, GTerm.maxCN, GTerm.maxNVar, ofGTerm, toGTerm, encGTerm]
    | 1 => simp [gtSubstNCode, gtMaxCNCode, gtMaxNVarCode, gtEraseConstCode, decGTerm, GTerm.substN, GTerm.maxCN, GTerm.maxNVar, ofGTerm, toGTerm, encGTerm]
    | m + 2 =>
      unfold gtEraseConstCode
      rw [decGTerm]
      have hge : ¬ m + 2 < 2 := by omega
      simp only [hge, ↓reduceIte]
      by_cases h2 : (m + 2) % 4 = 2
      · simp [h2, ofGTerm, toGTerm, encGTerm]; omega
      · by_cases h3 : (m + 2) % 4 = 3
        · simp [h2, h3, ofGTerm, toGTerm, encGTerm]
        · set q := Nat.unpair ((m + 2) / 4 - 1)
          have ha : q.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hb : q.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          by_cases h0 : (m + 2) % 4 = 0
          · rw [map_range_getD ha, map_range_getD hb]
            simp [h2, h3, h0, ofGTerm, toGTerm, encGTerm, q, gtEraseConstCode]
          · rw [map_range_getD ha, map_range_getD hb]
            simp [h2, h3, h0, ofGTerm, toGTerm, encGTerm, q, gtEraseConstCode]

private lemma primrec_closedTermCode : Primrec closedTermCode := by
  refine primrec_nat_strong_rec1 (f := closedTermCode)
    (g := fun L : List ℕ =>
      let n := L.length
      if n < 2 then n
      else
        let m := n - 2
        if m % 3 = 0 then 3 + 4 * (m / 3)
        else
          let p := Nat.unpair (m / 3)
          let pr := Nat.pair (L.getD p.1 0) (L.getD p.2 0)
          if m % 3 = 1 then 4 + 4 * pr else 5 + 4 * pr) ?_ ?_
  · have hn : Primrec (fun L : List ℕ => L.length) := Primrec.list_length
    have hm := Primrec.nat_sub.comp hn (Primrec.const 2)
    have hr := Primrec.nat_mod.comp hm (Primrec.const 3)
    have hq := Primrec.nat_div.comp hm (Primrec.const 3)
    have hp := Primrec.unpair.comp hq
    have hpr := Primrec₂.natPair.comp ((Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp hp))
      ((Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp hp))
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt hn (Primrec.const 2)) hn ?_
    refine Primrec.ite (Primrec.eq.comp hr (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 4) hq)) ?_
    refine Primrec.ite (Primrec.eq.comp hr (Primrec.const 1))
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 4) hpr))
      (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 4) hpr))
  · intro n
    simp only [List.length_map, List.length_range]
    match n with
    | 0 => simp [decGTerm, encGTerm, decClosedTerm, GTerm.isClosed, closedTermCode]
    | 1 => simp [decGTerm, encGTerm, decClosedTerm, GTerm.isClosed, closedTermCode]
    | m + 2 =>
      unfold closedTermCode
      rw [decClosedTerm]
      have hge : ¬ m + 2 < 2 := by omega
      have hsub : m + 2 - 2 = m := by omega
      simp only [hge, hsub, ↓reduceIte]
      by_cases h0 : m % 3 = 0
      · simp [h0, encGTerm]
      · set p := Nat.unpair (m / 3)
        have ha : p.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have hb : p.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        by_cases h1 : m % 3 = 1
        · rw [map_range_getD ha, map_range_getD hb]
          simp [h0, h1, encGTerm, p, closedTermCode]
        · rw [map_range_getD ha, map_range_getD hb]
          simp [h0, h1, encGTerm, p, closedTermCode]

private lemma primrec_gfSubstNCode : Primrec (fun p : (ℕ × ℕ) × ℕ => gfSubstNCode p.1.1 p.1.2 p.2) := by
  refine primrec_nat_strong_rec_helper (f := fun (iu : ℕ × ℕ) f => gfSubstNCode iu.1 iu.2 f)
    (g := fun p : (ℕ × ℕ) × List ℕ =>
      let i := p.1.1; let u := p.1.2; let L := p.2; let f := L.length
      if f = 0 then 0
      else
        let tag := (f - 1) % 6
        let q := Nat.unpair ((f - 1) / 6)
        if tag = 0 then 1 + 6 * Nat.pair (gtSubstNCode i u q.1) (gtSubstNCode i u q.2)
        else if tag = 1 then 2 + 6 * Nat.pair (gtSubstNCode i u q.1) (gtSubstNCode i u q.2)
        else if tag = 2 then 3 + 6 * Nat.pair (gtSubstNCode i u q.1) q.2
        else if tag = 3 then 4 + 6 * Nat.pair (L.getD q.1 0) (L.getD q.2 0)
        else if tag = 4 then if q.1 = i then f else 5 + 6 * Nat.pair q.1 (L.getD q.2 0)
        else 6 + 6 * Nat.pair q.1 (L.getD q.2 0)) ?_ ?_
  · have hi : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    have hu : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    have hiu : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1) := Primrec.fst
    have hL : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2) := Primrec.snd
    have hf := Primrec.list_length.comp hL
    have hm := Primrec.nat_sub.comp hf (Primrec.const 1)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
    have hq := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
    have hq1 := Primrec.fst.comp hq
    have hq2 := Primrec.snd.comp hq
    have hs1 := primrec_gtSubstNCode.comp (hiu.pair hq1)
    have hs2 := primrec_gtSubstNCode.comp (hiu.pair hq2)
    have hL1 := (Primrec.list_getD 0).comp hL hq1
    have hL2 := (Primrec.list_getD 0).comp hL hq2
    refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hs1 hs2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hs1 hs2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hs1 hq2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hL1 hL2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.ite (Primrec.eq.comp hq1 hi) hf
        (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hq1 hL2))))
      (Primrec.nat_add.comp (Primrec.const 6) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hq1 hL2)))
  · intro ⟨i, u⟩ f
    simp only [List.length_map, List.length_range]
    match f with
    | 0 => simp [gfSubstNCode, gfSubstSCode, gfMaxCNCode, gfMaxCSCode, gfMaxNVarCode, gfMaxSVarCode, gfEraseConstCode, decGForm, GFormula.substN, GFormula.substS, GFormula.maxCN, GFormula.maxCS, GFormula.maxNVar, GFormula.maxSVar, ofGFormula, toGFormula, encGForm]
    | m + 1 =>
      unfold gfSubstNCode
      rw [decGForm]
      set q := Nat.unpair (m / 6)
      have ha : q.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hb : q.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      have hne : m + 1 ≠ 0 := by omega
      have hsub : m + 1 - 1 = m := by omega
      simp only [hne, hsub, ↓reduceIte]
      by_cases h0 : m % 6 = 0
      · simp [h0, GFormula.substN, encGForm, gtSubstNCode, q]
      · by_cases h1 : m % 6 = 1
        · simp [h0, h1, GFormula.substN, encGForm, gtSubstNCode, q]
        · by_cases h2 : m % 6 = 2
          · simp [h0, h1, h2, GFormula.substN, encGForm, gtSubstNCode, encGSet_decGSet, q]
          · by_cases h3 : m % 6 = 3
            · rw [map_range_getD ha, map_range_getD hb]
              simp [h0, h1, h2, h3, GFormula.substN, encGForm, q, gfSubstNCode]
            · by_cases h4 : m % 6 = 4
              · have hstep : m % 6 ≠ 0 ∧ m % 6 ≠ 1 ∧ m % 6 ≠ 2 ∧ m % 6 ≠ 3 := by omega
                by_cases heq : q.1 = i
                · dsimp only [q] at heq
                  have hpu : Nat.pair i (Nat.unpair (m / 6)).2 = m / 6 := by
                    rw [← heq]; exact Nat.pair_unpair (m / 6)
                  simp [h0, h1, h2, h3, h4, GFormula.substN, heq, encGForm, encGForm_decGForm, hpu, q]; omega
                · rw [map_range_getD hb]; simp [h0, h1, h2, h3, h4, GFormula.substN, heq, encGForm, gfSubstNCode, q]
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, GFormula.substN, encGForm, q, gfSubstNCode]

private lemma primrec_gfSubstSCode : Primrec (fun p : (ℕ × ℕ) × ℕ => gfSubstSCode p.1.1 p.1.2 p.2) := by
  refine primrec_nat_strong_rec_helper (f := fun (iX : ℕ × ℕ) f => gfSubstSCode iX.1 iX.2 f)
    (g := fun p : (ℕ × ℕ) × List ℕ =>
      let i := p.1.1; let X := p.1.2; let L := p.2; let f := L.length
      if f = 0 then 0
      else
        let tag := (f - 1) % 6
        let q := Nat.unpair ((f - 1) / 6)
        if tag = 0 then f
        else if tag = 1 then f
        else if tag = 2 then
          let Y := if q.2 % 2 = 0 then if q.2 / 2 = i then X else q.2 else q.2
          3 + 6 * Nat.pair q.1 Y
        else if tag = 3 then 4 + 6 * Nat.pair (L.getD q.1 0) (L.getD q.2 0)
        else if tag = 4 then 5 + 6 * Nat.pair q.1 (L.getD q.2 0)
        else if q.1 = i then f else 6 + 6 * Nat.pair q.1 (L.getD q.2 0)) ?_ ?_
  · have hi : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    have hX : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    have hL : Primrec (fun p : (ℕ × ℕ) × List ℕ => p.2) := Primrec.snd
    have hf := Primrec.list_length.comp hL
    have hm := Primrec.nat_sub.comp hf (Primrec.const 1)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
    have hq := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
    have hq1 := Primrec.fst.comp hq
    have hq2 := Primrec.snd.comp hq
    have hL1 := (Primrec.list_getD 0).comp hL hq1
    have hL2 := (Primrec.list_getD 0).comp hL hq2
    have hY := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hq2 (Primrec.const 2)) (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp hq2 (Primrec.const 2)) hi) hX hq2) hq2
    refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hf ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hf ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hq1 hY))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hL1 hL2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hq1 hL2)))
      (Primrec.ite (Primrec.eq.comp hq1 hi) hf
        (Primrec.nat_add.comp (Primrec.const 6) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hq1 hL2))))
  · intro ⟨i, X⟩ f
    simp only [List.length_map, List.length_range]
    match f with
    | 0 => simp [gfSubstNCode, gfSubstSCode, gfMaxCNCode, gfMaxCSCode, gfMaxNVarCode, gfMaxSVarCode, gfEraseConstCode, decGForm, GFormula.substN, GFormula.substS, GFormula.maxCN, GFormula.maxCS, GFormula.maxNVar, GFormula.maxSVar, ofGFormula, toGFormula, encGForm]
    | m + 1 =>
      unfold gfSubstSCode
      rw [decGForm]
      set q := Nat.unpair (m / 6)
      have ha : q.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hb : q.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      have hne : m + 1 ≠ 0 := by omega
      have hsub : m + 1 - 1 = m := by omega
      simp only [hne, hsub, ↓reduceIte]
      by_cases h0 : m % 6 = 0
      · simp [h0, GFormula.substS, encGForm, encGTerm_decGTerm, q, Nat.pair_unpair]; omega
      · by_cases h1 : m % 6 = 1
        · simp [h0, h1, GFormula.substS, encGForm, encGTerm_decGTerm, q, Nat.pair_unpair]; omega
        · by_cases h2 : m % 6 = 2
          · simp only [h0, h1, h2, ↓reduceIte, GFormula.substS, encGForm, encGTerm_decGTerm, decGSet]
            have hr2 : ¬ (2 : ℕ) = 0 ∧ ¬ (2 : ℕ) = 1 := by decide
            simp only [hr2.1, hr2.2, ↓reduceIte, GFormula.substS, encGForm, encGTerm_decGTerm]
            by_cases hev : q.2 % 2 = 0
            · have h2q : 2 * (q.2 / 2) = q.2 := by omega
              by_cases heq : q.2 / 2 = i
              · dsimp only [q] at hev heq
                have hXeq : encGSet (if X % 2 = 0 then GSet.var (X / 2) else GSet.cS (X / 2)) = X := encGSet_decGSet X
                simp [hev, heq, hXeq, q]
              · simp [hev, heq, encGSet, h2q, q]
            · have h2q : 2 * (q.2 / 2) + 1 = q.2 := by omega
              simp [hev, encGSet, h2q, q]
          · by_cases h3 : m % 6 = 3
            · rw [map_range_getD ha, map_range_getD hb]
              simp [h0, h1, h2, h3, GFormula.substS, encGForm, q, gfSubstSCode]
            · by_cases h4 : m % 6 = 4
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, GFormula.substS, encGForm, q, gfSubstSCode]
              · by_cases heq : q.1 = i
                · dsimp only [q] at heq
                  have hpu : Nat.pair i (Nat.unpair (m / 6)).2 = m / 6 := by
                    rw [← heq]; exact Nat.pair_unpair (m / 6)
                  simp [h0, h1, h2, h3, h4, GFormula.substS, heq, encGForm, encGForm_decGForm, hpu, q]; omega
                · rw [map_range_getD hb]; simp [h0, h1, h2, h3, h4, GFormula.substS, heq, encGForm, gfSubstSCode, q]

private lemma primrec_gfMaxCNCode : Primrec gfMaxCNCode := by
  refine primrec_nat_strong_rec1 (f := gfMaxCNCode)
    (g := fun L : List ℕ =>
      let f := L.length
      if f = 0 then 0
      else
        let tag := (f - 1) % 6
        let q := Nat.unpair ((f - 1) / 6)
        if tag < 2 then max (gtMaxCNCode q.1) (gtMaxCNCode q.2)
        else if tag = 2 then gtMaxCNCode q.1
        else if tag = 3 then max (L.getD q.1 0) (L.getD q.2 0)
        else L.getD q.2 0) ?_ ?_
  · have hf := Primrec.list_length (α := ℕ)
    have hm := Primrec.nat_sub.comp hf (Primrec.const 1)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
    have hq := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
    have hq1 := Primrec.fst.comp hq
    have hq2 := Primrec.snd.comp hq
    have hL1 := (Primrec.list_getD 0).comp Primrec.id hq1
    have hL2 := (Primrec.list_getD 0).comp Primrec.id hq2
    refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt htag (Primrec.const 2))
      (primrec_max.comp (primrec_gtMaxCNCode.comp hq1) (primrec_gtMaxCNCode.comp hq2)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) (primrec_gtMaxCNCode.comp hq1) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (primrec_max.comp hL1 hL2) hL2
  · intro f
    simp only [List.length_map, List.length_range]
    match f with
    | 0 => simp [gfSubstNCode, gfSubstSCode, gfMaxCNCode, gfMaxCSCode, gfMaxNVarCode, gfMaxSVarCode, gfEraseConstCode, decGForm, GFormula.substN, GFormula.substS, GFormula.maxCN, GFormula.maxCS, GFormula.maxNVar, GFormula.maxSVar, ofGFormula, toGFormula, encGForm]
    | m + 1 =>
      unfold gfMaxCNCode; rw [decGForm]
      set q := Nat.unpair (m / 6)
      have ha : q.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hb : q.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      have hne : m + 1 ≠ 0 := by omega
      have hsub : m + 1 - 1 = m := by omega
      simp only [hne, hsub, ↓reduceIte]
      by_cases h0 : m % 6 = 0
      · have hlt : m % 6 < 2 := by omega
        simp [h0, hlt, GFormula.maxCN, gtMaxCNCode, q]
      · by_cases h1 : m % 6 = 1
        · have hlt : m % 6 < 2 := by omega
          simp [h0, h1, hlt, GFormula.maxCN, gtMaxCNCode, q]
        · have hge : ¬ m % 6 < 2 := by omega
          by_cases h2 : m % 6 = 2
          · simp [h0, h1, h2, hge, GFormula.maxCN, gtMaxCNCode, q]
          · by_cases h3 : m % 6 = 3
            · rw [map_range_getD ha, map_range_getD hb]
              simp [h0, h1, h2, h3, hge, GFormula.maxCN, q, gfMaxCNCode]
            · by_cases h4 : m % 6 = 4
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, hge, GFormula.maxCN, q, gfMaxCNCode]
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, hge, GFormula.maxCN, q, gfMaxCNCode]

private lemma primrec_gfMaxCSCode : Primrec gfMaxCSCode := by
  refine primrec_nat_strong_rec1 (f := gfMaxCSCode)
    (g := fun L : List ℕ =>
      let f := L.length
      if f = 0 then 0
      else
        let tag := (f - 1) % 6
        let q := Nat.unpair ((f - 1) / 6)
        if tag < 2 then 0
        else if tag = 2 then if q.2 % 2 = 0 then 0 else q.2 / 2 + 1
        else if tag = 3 then max (L.getD q.1 0) (L.getD q.2 0)
        else L.getD q.2 0) ?_ ?_
  · have hf := Primrec.list_length (α := ℕ)
    have hm := Primrec.nat_sub.comp hf (Primrec.const 1)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
    have hq := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
    have hq1 := Primrec.fst.comp hq
    have hq2 := Primrec.snd.comp hq
    have hL1 := (Primrec.list_getD 0).comp Primrec.id hq1
    have hL2 := (Primrec.list_getD 0).comp Primrec.id hq2
    refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt htag (Primrec.const 2)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hq2 (Primrec.const 2)) (Primrec.const 0))
        (Primrec.const 0) (Primrec.succ.comp (Primrec.nat_div.comp hq2 (Primrec.const 2)))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (primrec_max.comp hL1 hL2) hL2
  · intro f
    simp only [List.length_map, List.length_range]
    match f with
    | 0 => simp [gfSubstNCode, gfSubstSCode, gfMaxCNCode, gfMaxCSCode, gfMaxNVarCode, gfMaxSVarCode, gfEraseConstCode, decGForm, GFormula.substN, GFormula.substS, GFormula.maxCN, GFormula.maxCS, GFormula.maxNVar, GFormula.maxSVar, ofGFormula, toGFormula, encGForm]
    | m + 1 =>
      unfold gfMaxCSCode; rw [decGForm]
      set q := Nat.unpair (m / 6)
      have ha : q.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hb : q.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      have hne : m + 1 ≠ 0 := by omega
      have hsub : m + 1 - 1 = m := by omega
      simp only [hne, hsub, ↓reduceIte]
      by_cases h0 : m % 6 = 0
      · have hlt : m % 6 < 2 := by omega
        simp [h0, hlt, GFormula.maxCS]
      · by_cases h1 : m % 6 = 1
        · have hlt : m % 6 < 2 := by omega
          simp [h0, h1, hlt, GFormula.maxCS]
        · have hge : ¬ m % 6 < 2 := by omega
          by_cases h2 : m % 6 = 2
          · simp only [h0, h1, h2, hge, ↓reduceIte, GFormula.maxCS, decGSet]
            change (if q.2 % 2 = 0 then GSet.var (q.2 / 2) else GSet.cS (q.2 / 2)).maxCS =
              if q.2 % 2 = 0 then 0 else q.2 / 2 + 1
            by_cases hev : q.2 % 2 = 0 <;> simp [hev, GSet.maxCS]
          · by_cases h3 : m % 6 = 3
            · rw [map_range_getD ha, map_range_getD hb]
              simp [h0, h1, h2, h3, hge, GFormula.maxCS, q, gfMaxCSCode]
            · by_cases h4 : m % 6 = 4
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, hge, GFormula.maxCS, q, gfMaxCSCode]
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, hge, GFormula.maxCS, q, gfMaxCSCode]

private lemma primrec_gfMaxNVarCode : Primrec gfMaxNVarCode := by
  refine primrec_nat_strong_rec1 (f := gfMaxNVarCode)
    (g := fun L : List ℕ =>
      let f := L.length
      if f = 0 then 0
      else
        let tag := (f - 1) % 6
        let q := Nat.unpair ((f - 1) / 6)
        if tag < 2 then max (gtMaxNVarCode q.1) (gtMaxNVarCode q.2)
        else if tag = 2 then gtMaxNVarCode q.1
        else if tag = 3 then max (L.getD q.1 0) (L.getD q.2 0)
        else if tag = 4 then max (q.1 + 1) (L.getD q.2 0)
        else L.getD q.2 0) ?_ ?_
  · have hf := Primrec.list_length (α := ℕ)
    have hm := Primrec.nat_sub.comp hf (Primrec.const 1)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
    have hq := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
    have hq1 := Primrec.fst.comp hq
    have hq2 := Primrec.snd.comp hq
    have hL1 := (Primrec.list_getD 0).comp Primrec.id hq1
    have hL2 := (Primrec.list_getD 0).comp Primrec.id hq2
    refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt htag (Primrec.const 2))
      (primrec_max.comp (primrec_gtMaxNVarCode.comp hq1) (primrec_gtMaxNVarCode.comp hq2)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) (primrec_gtMaxNVarCode.comp hq1) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (primrec_max.comp hL1 hL2) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (primrec_max.comp (Primrec.succ.comp hq1) hL2) hL2
  · intro f
    simp only [List.length_map, List.length_range]
    match f with
    | 0 => simp [gfSubstNCode, gfSubstSCode, gfMaxCNCode, gfMaxCSCode, gfMaxNVarCode, gfMaxSVarCode, gfEraseConstCode, decGForm, GFormula.substN, GFormula.substS, GFormula.maxCN, GFormula.maxCS, GFormula.maxNVar, GFormula.maxSVar, ofGFormula, toGFormula, encGForm]
    | m + 1 =>
      unfold gfMaxNVarCode; rw [decGForm]
      set q := Nat.unpair (m / 6)
      have ha : q.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hb : q.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      have hne : m + 1 ≠ 0 := by omega
      have hsub : m + 1 - 1 = m := by omega
      simp only [hne, hsub, ↓reduceIte]
      by_cases h0 : m % 6 = 0
      · have hlt : m % 6 < 2 := by omega
        simp [h0, hlt, GFormula.maxNVar, gtMaxNVarCode, q]
      · by_cases h1 : m % 6 = 1
        · have hlt : m % 6 < 2 := by omega
          simp [h0, h1, hlt, GFormula.maxNVar, gtMaxNVarCode, q]
        · have hge : ¬ m % 6 < 2 := by omega
          by_cases h2 : m % 6 = 2
          · simp [h0, h1, h2, hge, GFormula.maxNVar, gtMaxNVarCode, q]
          · by_cases h3 : m % 6 = 3
            · rw [map_range_getD ha, map_range_getD hb]
              simp [h0, h1, h2, h3, hge, GFormula.maxNVar, q, gfMaxNVarCode]
            · by_cases h4 : m % 6 = 4
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, hge, GFormula.maxNVar, q, gfMaxNVarCode]
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, hge, GFormula.maxNVar, q, gfMaxNVarCode]

private lemma primrec_gfMaxSVarCode : Primrec gfMaxSVarCode := by
  refine primrec_nat_strong_rec1 (f := gfMaxSVarCode)
    (g := fun L : List ℕ =>
      let f := L.length
      if f = 0 then 0
      else
        let tag := (f - 1) % 6
        let q := Nat.unpair ((f - 1) / 6)
        if tag < 2 then 0
        else if tag = 2 then if q.2 % 2 = 0 then q.2 / 2 + 1 else 0
        else if tag = 3 then max (L.getD q.1 0) (L.getD q.2 0)
        else if tag = 4 then L.getD q.2 0
        else max (q.1 + 1) (L.getD q.2 0)) ?_ ?_
  · have hf := Primrec.list_length (α := ℕ)
    have hm := Primrec.nat_sub.comp hf (Primrec.const 1)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
    have hq := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
    have hq1 := Primrec.fst.comp hq
    have hq2 := Primrec.snd.comp hq
    have hL1 := (Primrec.list_getD 0).comp Primrec.id hq1
    have hL2 := (Primrec.list_getD 0).comp Primrec.id hq2
    refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt htag (Primrec.const 2)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hq2 (Primrec.const 2)) (Primrec.const 0))
        (Primrec.succ.comp (Primrec.nat_div.comp hq2 (Primrec.const 2))) (Primrec.const 0)) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (primrec_max.comp hL1 hL2) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hL2
      (primrec_max.comp (Primrec.succ.comp hq1) hL2)
  · intro f
    simp only [List.length_map, List.length_range]
    match f with
    | 0 => simp [gfSubstNCode, gfSubstSCode, gfMaxCNCode, gfMaxCSCode, gfMaxNVarCode, gfMaxSVarCode, gfEraseConstCode, decGForm, GFormula.substN, GFormula.substS, GFormula.maxCN, GFormula.maxCS, GFormula.maxNVar, GFormula.maxSVar, ofGFormula, toGFormula, encGForm]
    | m + 1 =>
      unfold gfMaxSVarCode; rw [decGForm]
      set q := Nat.unpair (m / 6)
      have ha : q.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hb : q.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      have hne : m + 1 ≠ 0 := by omega
      have hsub : m + 1 - 1 = m := by omega
      simp only [hne, hsub, ↓reduceIte]
      by_cases h0 : m % 6 = 0
      · have hlt : m % 6 < 2 := by omega
        simp [h0, hlt, GFormula.maxSVar]
      · by_cases h1 : m % 6 = 1
        · have hlt : m % 6 < 2 := by omega
          simp [h0, h1, hlt, GFormula.maxSVar]
        · have hge : ¬ m % 6 < 2 := by omega
          by_cases h2 : m % 6 = 2
          · simp only [h0, h1, h2, hge, ↓reduceIte, GFormula.maxSVar, decGSet]
            change (if q.2 % 2 = 0 then GSet.var (q.2 / 2) else GSet.cS (q.2 / 2)).maxSVar =
              if q.2 % 2 = 0 then q.2 / 2 + 1 else 0
            by_cases hev : q.2 % 2 = 0 <;> simp [hev, GSet.maxSVar]
          · by_cases h3 : m % 6 = 3
            · rw [map_range_getD ha, map_range_getD hb]
              simp [h0, h1, h2, h3, hge, GFormula.maxSVar, q, gfMaxSVarCode]
            · by_cases h4 : m % 6 = 4
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, hge, GFormula.maxSVar, q, gfMaxSVarCode]
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, hge, GFormula.maxSVar, q, gfMaxSVarCode]

private lemma primrec_gfEraseConstCode : Primrec gfEraseConstCode := by
  refine primrec_nat_strong_rec1 (f := gfEraseConstCode)
    (g := fun L : List ℕ =>
      let f := L.length
      if f = 0 then 0
      else
        let tag := (f - 1) % 6
        let q := Nat.unpair ((f - 1) / 6)
        if tag = 0 then 1 + 6 * Nat.pair (gtEraseConstCode q.1) (gtEraseConstCode q.2)
        else if tag = 1 then 2 + 6 * Nat.pair (gtEraseConstCode q.1) (gtEraseConstCode q.2)
        else if tag = 2 then
          let Y := if q.2 % 2 = 0 then q.2 else 0
          3 + 6 * Nat.pair (gtEraseConstCode q.1) Y
        else if tag = 3 then 4 + 6 * Nat.pair (L.getD q.1 0) (L.getD q.2 0)
        else if tag = 4 then 5 + 6 * Nat.pair q.1 (L.getD q.2 0)
        else 6 + 6 * Nat.pair q.1 (L.getD q.2 0)) ?_ ?_
  · have hf := Primrec.list_length (α := ℕ)
    have hm := Primrec.nat_sub.comp hf (Primrec.const 1)
    have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
    have hq := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
    have hq1 := Primrec.fst.comp hq
    have hq2 := Primrec.snd.comp hq
    have he1 := primrec_gtEraseConstCode.comp hq1
    have he2 := primrec_gtEraseConstCode.comp hq2
    have hL1 := (Primrec.list_getD 0).comp Primrec.id hq1
    have hL2 := (Primrec.list_getD 0).comp Primrec.id hq2
    have hY := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hq2 (Primrec.const 2)) (Primrec.const 0))
      hq2 (Primrec.const 0)
    refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp he1 he2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
      (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp he1 he2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2))
      (Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp he1 hY))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hL1 hL2))) ?_
    refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 4))
      (Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hq1 hL2)))
      (Primrec.nat_add.comp (Primrec.const 6) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hq1 hL2)))
  · intro f
    simp only [List.length_map, List.length_range]
    match f with
    | 0 => simp [gfSubstNCode, gfSubstSCode, gfMaxCNCode, gfMaxCSCode, gfMaxNVarCode, gfMaxSVarCode, gfEraseConstCode, decGForm, GFormula.substN, GFormula.substS, GFormula.maxCN, GFormula.maxCS, GFormula.maxNVar, GFormula.maxSVar, ofGFormula, toGFormula, encGForm]
    | m + 1 =>
      unfold gfEraseConstCode; rw [decGForm]
      set q := Nat.unpair (m / 6)
      have ha : q.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
      have hb : q.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
      have hne : m + 1 ≠ 0 := by omega
      have hsub : m + 1 - 1 = m := by omega
      simp only [hne, hsub, ↓reduceIte]
      by_cases h0 : m % 6 = 0
      · simp [h0, ofGFormula, toGFormula, encGForm, gtEraseConstCode, q]
      · by_cases h1 : m % 6 = 1
        · simp [h0, h1, ofGFormula, toGFormula, encGForm, gtEraseConstCode, q]
        · by_cases h2 : m % 6 = 2
          · simp only [h0, h1, h2, ↓reduceIte, ofGFormula, toGFormula, encGForm, gtEraseConstCode, decGSet]
            change 3 + 6 * Nat.pair (gtEraseConstCode q.1) (encGSet (GSet.var (match (if q.2 % 2 = 0 then GSet.var (q.2 / 2) else GSet.cS (q.2 / 2)) with | GSet.var i => i | GSet.cS _ => 0))) =
              3 + 6 * Nat.pair (gtEraseConstCode q.1) (if q.2 % 2 = 0 then q.2 else 0)
            by_cases hev : q.2 % 2 = 0
            · have h2q : 2 * (q.2 / 2) = q.2 := by omega
              simp [hev, encGSet, h2q]
            · simp [hev, encGSet]
          · by_cases h3 : m % 6 = 3
            · rw [map_range_getD ha, map_range_getD hb]
              simp [h0, h1, h2, h3, ofGFormula, toGFormula, encGForm, q, gfEraseConstCode]
            · by_cases h4 : m % 6 = 4
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, ofGFormula, toGFormula, encGForm, q, gfEraseConstCode]
              · rw [map_range_getD hb]
                simp [h0, h1, h2, h3, h4, ofGFormula, toGFormula, encGForm, q, gfEraseConstCode]

private lemma primrec_closeNCode : Primrec₂ closeNCode := by
  have hr := Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.1) (g := fun p : ℕ × ℕ => p.2)
    (h := fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => 5 + 6 * Nat.pair q.1 q.2)
    Primrec.fst Primrec.snd
    (Primrec.nat_add.comp (Primrec.const 5)
      (Primrec.nat_mul.comp (Primrec.const 6)
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
  refine hr.of_eq fun ⟨k, f⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [closeNCode, ← ih]

private lemma primrec_closeSCode : Primrec₂ closeSCode := by
  have hr := Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.1) (g := fun p : ℕ × ℕ => p.2)
    (h := fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => 6 + 6 * Nat.pair q.1 q.2)
    Primrec.fst Primrec.snd
    (Primrec.nat_add.comp (Primrec.const 6)
      (Primrec.nat_mul.comp (Primrec.const 6)
        (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
  refine hr.of_eq fun ⟨k, f⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [closeSCode, ← ih]

private lemma primrec_z2AxiomCode : Primrec z2AxiomCode := by
  have hfn : Primrec (fun s : ℕ =>
    if s < fixedZ2Axioms.length then fixedZ2AxiomCodes.getD s 0
    else
      let p := Nat.unpair (s - fixedZ2Axioms.length)
      let g := gfEraseConstCode p.1
      let i := p.2
      let sv := gfMaxSVarCode g
      let nv := max (gfMaxNVarCode g) (i + 1)
      let mem := 3 + 6 * Nat.pair (2 + 4 * i) (2 * sv)
      let imp1 := 4 + 6 * Nat.pair mem g
      let imp2 := 4 + 6 * Nat.pair g mem
      let iff := 4 + 6 * Nat.pair (4 + 6 * Nat.pair imp1 (4 + 6 * Nat.pair imp2 0)) 0
      let allI := 5 + 6 * Nat.pair i iff
      let body := 4 + 6 * Nat.pair (6 + 6 * Nat.pair sv (4 + 6 * Nat.pair allI 0)) 0
      closeSCode sv (closeNCode nv body)) := by
    have hp := Primrec.unpair.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const fixedZ2Axioms.length))
    have hg := primrec_gfEraseConstCode.comp (Primrec.fst.comp hp)
    have hi := Primrec.snd.comp hp
    have hsv := primrec_gfMaxSVarCode.comp hg
    have hnv := primrec_max.comp (primrec_gfMaxNVarCode.comp hg) (Primrec.succ.comp hi)
    have hvi := Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp (Primrec.const 4) hi)
    have hvs := Primrec.nat_mul.comp (Primrec.const 2) hsv
    have hmem := Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hvi hvs))
    have himp1 := Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hmem hg))
    have himp2 := Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hg hmem))
    have himp20 := Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp himp2 (Primrec.const 0)))
    have hnot := Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp himp1 himp20))
    have hiff := Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hnot (Primrec.const 0)))
    have hallI := Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hi hiff))
    have hallI0 := Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hallI (Primrec.const 0)))
    have hallS := Primrec.nat_add.comp (Primrec.const 6) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hsv hallI0))
    have hbody := Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) (Primrec₂.natPair.comp hallS (Primrec.const 0)))
    have hcomp := primrec_closeSCode.comp hsv (primrec_closeNCode.comp hnv hbody)
    exact Primrec.ite (PrimrecRel.comp Primrec.nat_lt Primrec.id (Primrec.const fixedZ2Axioms.length))
      ((Primrec.list_getD 0).comp (Primrec.const fixedZ2AxiomCodes) Primrec.id) hcomp
  refine hfn.of_eq fun s => ?_
  unfold z2AxiomCode z2Axiom
  by_cases hlt : s < fixedZ2Axioms.length
  · simp [hlt, fixedZ2AxiomCodes, List.getD]
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, compAxiom]
    set p := Nat.unpair (s - fixedZ2Axioms.length)
    set φ := toGFormula (ofGFormula (decGForm p.1))
    have hge : gfEraseConstCode p.1 = encGForm φ := rfl
    have hsv : gfMaxSVarCode (encGForm φ) = φ.maxSVar := by simp [gfMaxSVarCode, decGForm_encGForm]
    have hnv : gfMaxNVarCode (encGForm φ) = φ.maxNVar := by simp [gfMaxNVarCode, decGForm_encGForm]
    simp only [hge, hsv, hnv]
    rw [← closeSCode_eq, ← closeNCode_eq]
    rfl

private lemma primrec_sfEnc : Primrec₂ sfEnc :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (Primrec.const 1) (Primrec.const 0))).of_eq
    fun ⟨b, fc⟩ => by cases b <;> rfl

private lemma primrec_isClosedBranch : Primrec isClosedBranch := by
  have hinner : Primrec (fun p : (List ℕ × ℕ) × Bool × ℕ =>
      p.2.1 || ((p.1.2 / 2 == p.2.2 / 2) && (p.1.2 % 2 != p.2.2 % 2))) := by
    have hacc : Primrec (fun p : (List ℕ × ℕ) × Bool × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hx : Primrec (fun p : (List ℕ × ℕ) × Bool × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    have hy : Primrec (fun p : (List ℕ × ℕ) × Bool × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    have hq := Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp hx (Primrec.const 2))
      (Primrec.nat_div.comp hy (Primrec.const 2))) (Primrec.const true) (Primrec.const false)
    have hr := Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hx (Primrec.const 2))
      (Primrec.nat_mod.comp hy (Primrec.const 2))) (Primrec.const false) (Primrec.const true)
    have hand := Primrec.ite (Primrec.eq.comp hq (Primrec.const true)) hr (Primrec.const false)
    exact (Primrec.ite (Primrec.eq.comp hacc (Primrec.const true)) (Primrec.const true) hand).of_eq
      fun ⟨⟨_, x⟩, acc, y⟩ => by
        cases acc <;> by_cases h1 : x / 2 = y / 2 <;> by_cases h2 : x % 2 = y % 2 <;> simp [h1, h2]
  have hscan : Primrec (fun p : List ℕ × ℕ =>
      p.1.foldl (fun acc2 y => acc2 || ((p.2 / 2 == y / 2) && (p.2 % 2 != y % 2))) false) :=
    Primrec.list_foldl Primrec.fst (Primrec.const false) hinner.to₂
  have houter : Primrec (fun p : List ℕ × Bool × ℕ =>
      p.2.1 || (p.2.2 == 1) ||
      p.1.foldl (fun acc2 y => acc2 || ((p.2.2 / 2 == y / 2) && (p.2.2 % 2 != y % 2))) false) := by
    have hacc : Primrec (fun p : List ℕ × Bool × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hx : Primrec (fun p : List ℕ × Bool × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    have h1 := Primrec.ite (Primrec.eq.comp hx (Primrec.const 1)) (Primrec.const true) (Primrec.const false)
    have hs := hscan.comp (Primrec.fst.pair hx)
    have hor1 := Primrec.ite (Primrec.eq.comp hacc (Primrec.const true)) (Primrec.const true) h1
    exact (Primrec.ite (Primrec.eq.comp hor1 (Primrec.const true)) (Primrec.const true) hs).of_eq
      fun ⟨b, acc, x⟩ => by cases acc <;> by_cases hx1 : x = 1 <;> simp [hx1]
  exact Primrec.list_foldl Primrec.id (Primrec.const false) houter.to₂

private lemma primrec_branchMaxCN : Primrec branchMaxCN :=
  Primrec.list_foldl (α := List ℕ) (β := ℕ) (σ := ℕ) Primrec.id (Primrec.const 0)
    (Primrec.to₂ (primrec_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec_gfMaxCNCode.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)))))

private lemma primrec_branchMaxCS : Primrec branchMaxCS :=
  Primrec.list_foldl (α := List ℕ) (β := ℕ) (σ := ℕ) Primrec.id (Primrec.const 0)
    (Primrec.to₂ (primrec_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec_gfMaxCSCode.comp (Primrec.nat_div.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 2)))))

private lemma primrec_expandBranch : Primrec₂ expandBranch := by
  have hb1 : Primrec (fun p : ℕ × List ℕ => p.2 ++ [sfEnc true (z2AxiomCode p.1)]) :=
    Primrec.list_concat.comp Primrec.snd (primrec_sfEnc.comp (Primrec.const true) (primrec_z2AxiomCode.comp Primrec.fst))
  have hidx : Primrec (fun p : ℕ × List ℕ => (Nat.unpair p.1).1) := Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)
  have hj : Primrec (fun p : ℕ × List ℕ => (Nat.unpair (Nat.unpair p.1).2).1) :=
    Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
  have hopt : Primrec (fun p : ℕ × List ℕ => (p.2 ++ [sfEnc true (z2AxiomCode p.1)])[ (Nat.unpair p.1).1 ]?) :=
    Primrec.list_getElem?.comp hb1 hidx
  have hsingle : Primrec (fun p : ℕ × List ℕ => [p.2 ++ [sfEnc true (z2AxiomCode p.1)]]) :=
    Primrec.list_cons.comp hb1 (Primrec.const [])
  have hsome : Primrec (fun q : (ℕ × List ℕ) × ℕ =>
      let b1 := q.1.2 ++ [sfEnc true (z2AxiomCode q.1.1)]
      let j := (Nat.unpair (Nat.unpair q.1.1).2).1
      let sf := q.2
      let sign := sf % 2 == 1
      let fc := sf / 2
      if fc = 0 then [b1]
      else
        let tag := (fc - 1) % 6
        let p := Nat.unpair ((fc - 1) / 6)
        if tag = 3 then
          if sign then [b1 ++ [sfEnc false p.1], b1 ++ [sfEnc true p.2]]
          else [b1 ++ [sfEnc true p.1, sfEnc false p.2]]
        else if tag = 4 then
          if sign then [b1 ++ [sfEnc true (gfSubstNCode p.1 (closedTermCode j) p.2)]]
          else
            let w := branchMaxCN b1
            [b1 ++ [sfEnc false (gfSubstNCode p.1 (3 + 4 * w) p.2)]]
        else if tag = 5 then
          if sign then [b1 ++ [sfEnc true (gfSubstSCode p.1 (2 * j + 1) p.2)]]
          else
            let w := branchMaxCS b1
            [b1 ++ [sfEnc false (gfSubstSCode p.1 (2 * w + 1) p.2)]]
        else [b1]) := by
    have hb1' : Primrec (fun q : (ℕ × List ℕ) × ℕ => q.1.2 ++ [sfEnc true (z2AxiomCode q.1.1)]) :=
      hb1.comp Primrec.fst
    have hj' : Primrec (fun q : (ℕ × List ℕ) × ℕ => (Nat.unpair (Nat.unpair q.1.1).2).1) :=
      hj.comp Primrec.fst
    have hsf := Primrec.snd (α := ℕ × List ℕ) (β := ℕ)
    have hsign := Primrec.eq.comp (Primrec.nat_mod.comp hsf (Primrec.const 2)) (Primrec.const 1)
    have hfc := Primrec.nat_div.comp hsf (Primrec.const 2)
    have hfm := Primrec.nat_sub.comp hfc (Primrec.const 1)
    have htag := Primrec.nat_mod.comp hfm (Primrec.const 6)
    have hp := Primrec.unpair.comp (Primrec.nat_div.comp hfm (Primrec.const 6))
    have hp1 := Primrec.fst.comp hp
    have hp2 := Primrec.snd.comp hp
    have h1 := Primrec.list_cons.comp hb1' (Primrec.const [])
    have h3t := Primrec.list_cons.comp
      (Primrec.list_concat.comp hb1' (primrec_sfEnc.comp (Primrec.const false) hp1))
      (Primrec.list_cons.comp (Primrec.list_concat.comp hb1' (primrec_sfEnc.comp (Primrec.const true) hp2)) (Primrec.const []))
    have h3f := Primrec.list_cons.comp
      (Primrec.list_append.comp hb1'
        (Primrec.list_cons.comp (primrec_sfEnc.comp (Primrec.const true) hp1)
          (Primrec.list_cons.comp (primrec_sfEnc.comp (Primrec.const false) hp2) (Primrec.const []))))
      (Primrec.const [])
    have h4t := Primrec.list_cons.comp
      (Primrec.list_concat.comp hb1' (primrec_sfEnc.comp (Primrec.const true)
        (primrec_gfSubstNCode.comp ((hp1.pair (primrec_closedTermCode.comp hj')).pair hp2))))
      (Primrec.const [])
    have hwN := Primrec.nat_add.comp (Primrec.const 3) (Primrec.nat_mul.comp (Primrec.const 4) (primrec_branchMaxCN.comp hb1'))
    have h4f := Primrec.list_cons.comp
      (Primrec.list_concat.comp hb1' (primrec_sfEnc.comp (Primrec.const false)
        (primrec_gfSubstNCode.comp ((hp1.pair hwN).pair hp2))))
      (Primrec.const [])
    have h5t := Primrec.list_cons.comp
      (Primrec.list_concat.comp hb1' (primrec_sfEnc.comp (Primrec.const true)
        (primrec_gfSubstSCode.comp ((hp1.pair (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hj') (Primrec.const 1))).pair hp2))))
      (Primrec.const [])
    have hwS := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_branchMaxCS.comp hb1')) (Primrec.const 1)
    have h5f := Primrec.list_cons.comp
      (Primrec.list_concat.comp hb1' (primrec_sfEnc.comp (Primrec.const false)
        (primrec_gfSubstSCode.comp ((hp1.pair hwS).pair hp2))))
      (Primrec.const [])
    have hres := Primrec.ite (Primrec.eq.comp hfc (Primrec.const 0)) h1
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) (Primrec.ite hsign h3t h3f)
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) (Primrec.ite hsign h4t h4f)
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 5)) (Primrec.ite hsign h5t h5f) h1)))
    exact hres.of_eq fun ⟨⟨s, b⟩, sf⟩ => by
      by_cases hmod : sf % 2 = 1 <;> simp [hmod]
  exact (Primrec.option_casesOn hopt hsingle hsome.to₂).of_eq fun ⟨s, b⟩ => by
    unfold expandBranch
    dsimp only
    cases hget : (b ++ [sfEnc true (z2AxiomCode s)])[(Nat.unpair s).1]? <;> simp [hget]

private lemma primrec_stepBranches : Primrec₂ stepBranches :=
  (Primrec.list_flatMap (f := fun p : ℕ × List (List ℕ) => p.2)
    (g := fun (p : ℕ × List (List ℕ)) (b : List ℕ) =>
      if isClosedBranch b = true then [] else expandBranch p.1 b)
    Primrec.snd
    (Primrec.ite (Primrec.eq.comp (primrec_isClosedBranch.comp Primrec.snd) (Primrec.const true))
      (Primrec.const []) (primrec_expandBranch.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).of_eq
    fun ⟨s, bs⟩ => by
    unfold stepBranches; rfl

private lemma primrec_runTableau : Primrec₂ runTableau := by
  have hbase : Primrec (fun fc : ℕ => [[sfEnc false fc]]) :=
    Primrec.list_cons.comp (Primrec.list_cons.comp (primrec_sfEnc.comp (Primrec.const false) Primrec.id) (Primrec.const [])) (Primrec.const [])
  have hr := Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.2) (g := fun p : ℕ × ℕ => [[sfEnc false p.1]])
    (h := fun (_ : ℕ × ℕ) (q : ℕ × List (List ℕ)) => stepBranches q.1 q.2)
    Primrec.snd (hbase.comp Primrec.fst)
    (primrec_stepBranches.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine hr.of_eq fun ⟨fc, d⟩ => ?_
  induction d with
  | zero => rfl
  | succ d ih => simp [runTableau, ← ih]

lemma primrec_closedByDepth : Primrec₂ closedByDepth :=
  (Primrec.list_casesOn (f := fun p : ℕ × ℕ => runTableau p.1 p.2)
    (g := fun _ : ℕ × ℕ => true) (h := fun (_ : ℕ × ℕ) (_ : List ℕ × List (List ℕ)) => false)
    primrec_runTableau (Primrec.const true) (Primrec.const false)).of_eq
    fun ⟨fc, d⟩ => by
      unfold closedByDepth
      cases runTableau fc d <;> rfl

/-! ### Part 2: Ground semantics, tableau soundness, and completeness for `Z₂` -/

section Semantics

variable {M : Type} (𝔐 : HenkinModel M)

def GEvalT (cN : ℕ → M) (ρ : ℕ → M) : GTerm → M
  | .zero => 𝔐.zero
  | .one => 𝔐.one
  | .var i => ρ i
  | .cN k => cN k
  | .add s t => 𝔐.add (GEvalT cN ρ s) (GEvalT cN ρ t)
  | .mul s t => 𝔐.mul (GEvalT cN ρ s) (GEvalT cN ρ t)

def GEvalS (cS : ℕ → 𝔐.sets) (σ : ℕ → 𝔐.sets) : GSet → 𝔐.sets
  | .var i => σ i
  | .cS k => cS k

def GSat (cN : ℕ → M) (cS : ℕ → 𝔐.sets) : GFormula → (ℕ → M) → (ℕ → 𝔐.sets) → Prop
  | .falsum, _, _ => False
  | .eq s t, ρ, _ => GEvalT 𝔐 cN ρ s = GEvalT 𝔐 cN ρ t
  | .lt s t, ρ, _ => 𝔐.lt (GEvalT 𝔐 cN ρ s) (GEvalT 𝔐 cN ρ t)
  | .mem t X, ρ, σ => GEvalT 𝔐 cN ρ t ∈ (GEvalS 𝔐 cS σ X).1
  | .imp φ ψ, ρ, σ => GSat cN cS φ ρ σ → GSat cN cS ψ ρ σ
  | .allN i φ, ρ, σ => ∀ m : M, GSat cN cS φ (Function.update ρ i m) σ
  | .allS i φ, ρ, σ => ∀ X : 𝔐.sets, GSat cN cS φ ρ (Function.update σ i X)

lemma gevalT_toGTerm (cN ρ : ℕ → M) (t : NTerm) :
    GEvalT 𝔐 cN ρ (toGTerm t) = 𝔐.evalT ρ t := by
  induction t with
  | var _ | zero | one => rfl
  | add s t ihs iht => simp [toGTerm, GEvalT, HenkinModel.evalT, ihs, iht]
  | mul s t ihs iht => simp [toGTerm, GEvalT, HenkinModel.evalT, ihs, iht]

lemma gsat_toGFormula (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (φ : Formula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN cS (toGFormula φ) ρ σ ↔ 𝔐.Sat φ ρ σ := by
  induction φ generalizing ρ σ with
  | eq s t => simp [toGFormula, GSat, HenkinModel.Sat, gevalT_toGTerm]
  | lt s t => simp [toGFormula, GSat, HenkinModel.Sat, gevalT_toGTerm]
  | mem t X => simp [toGFormula, GSat, GEvalS, HenkinModel.Sat, gevalT_toGTerm]
  | falsum => rfl
  | imp φ ψ ihφ ihψ => simp [toGFormula, GSat, HenkinModel.Sat, ihφ, ihψ]
  | allN i φ ih => simp [toGFormula, GSat, HenkinModel.Sat, ih]
  | allS i φ ih => simp [toGFormula, GSat, HenkinModel.Sat, ih]

lemma gevalT_of_isClosed {t : GTerm} (ht : t.isClosed = true) (cN ρ₁ ρ₂ : ℕ → M) :
    GEvalT 𝔐 cN ρ₁ t = GEvalT 𝔐 cN ρ₂ t := by
  induction t with
  | zero | one | cN _ => rfl
  | var _ => simp [GTerm.isClosed] at ht
  | add s t ihs iht =>
    simp only [GTerm.isClosed, Bool.and_eq_true] at ht
    simp [GEvalT, ihs ht.1, iht ht.2]
  | mul s t ihs iht =>
    simp only [GTerm.isClosed, Bool.and_eq_true] at ht
    simp [GEvalT, ihs ht.1, iht ht.2]

lemma gevalT_substN (cN ρ : ℕ → M) (t : GTerm) (i : ℕ) (u : GTerm) :
    GEvalT 𝔐 cN ρ (t.substN i u) = GEvalT 𝔐 cN (Function.update ρ i (GEvalT 𝔐 cN ρ u)) t := by
  induction t with
  | zero | one | cN _ => rfl
  | var j =>
    by_cases h : j = i
    · subst h; simp [GTerm.substN, GEvalT]
    · simp [GTerm.substN, GEvalT, h]
  | add s t ihs iht => simp [GTerm.substN, GEvalT, ihs, iht]
  | mul s t ihs iht => simp [GTerm.substN, GEvalT, ihs, iht]

lemma gsat_substN {u : GTerm} (hu : u.isClosed = true) (cN : ℕ → M) (cS : ℕ → 𝔐.sets)
    (φ : GFormula) (i : ℕ) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN cS (φ.substN i u) ρ σ ↔ GSat 𝔐 cN cS φ (Function.update ρ i (GEvalT 𝔐 cN ρ u)) σ := by
  induction φ generalizing ρ σ with
  | falsum => rfl
  | eq s t => simp [GFormula.substN, GSat, gevalT_substN]
  | lt s t => simp [GFormula.substN, GSat, gevalT_substN]
  | mem t X => simp [GFormula.substN, GSat, gevalT_substN]
  | imp φ ψ ihφ ihψ => simp [GFormula.substN, GSat, ihφ, ihψ]
  | allN j φ ih =>
    by_cases hji : j = i
    · subst hji; simp [GFormula.substN, GSat]
    · simp only [GFormula.substN, hji, ↓reduceIte, GSat]
      refine forall_congr' fun m => ?_
      rw [ih (Function.update ρ j m) σ, gevalT_of_isClosed 𝔐 hu cN _ ρ,
        Function.update_comm (Ne.symm hji)]
  | allS j φ ih =>
    simp only [GFormula.substN, GSat]
    exact forall_congr' fun X => ih ρ (Function.update σ j X)

lemma gsat_substS (cN : ℕ → M) (cS : ℕ → 𝔐.sets)
    (φ : GFormula) (i k : ℕ) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN cS (φ.substS i (.cS k)) ρ σ ↔ GSat 𝔐 cN cS φ ρ (Function.update σ i (cS k)) := by
  induction φ generalizing ρ σ with
  | falsum | eq _ _ | lt _ _ => rfl
  | mem t X =>
    cases X with
    | var j =>
      by_cases hji : j = i
      · subst hji; simp [GFormula.substS, GSat, GEvalS]
      · simp [GFormula.substS, GSat, GEvalS, hji]
    | cS m => simp [GFormula.substS, GSat, GEvalS]
  | imp φ ψ ihφ ihψ => simp [GFormula.substS, GSat, ihφ, ihψ]
  | allN j φ ih =>
    simp only [GFormula.substS, GSat]
    exact forall_congr' fun m => ih (Function.update ρ j m) σ
  | allS j φ ih =>
    by_cases hji : j = i
    · subst hji; simp [GFormula.substS, GSat]
    · simp only [GFormula.substS, hji, ↓reduceIte, GSat]
      refine forall_congr' fun X => ?_
      rw [ih ρ (Function.update σ j X), Function.update_comm (Ne.symm hji)]

lemma gevalT_update_cN_of_le {t : GTerm} {w : ℕ} (hw : t.maxCN ≤ w) (cN ρ : ℕ → M) (m : M) :
    GEvalT 𝔐 (Function.update cN w m) ρ t = GEvalT 𝔐 cN ρ t := by
  induction t with
  | zero | one | var _ => rfl
  | cN k =>
    simp only [GTerm.maxCN] at hw
    simp [GEvalT, Function.update_of_ne (by omega : k ≠ w)]
  | add s t ihs iht =>
    simp only [GTerm.maxCN, Nat.max_le] at hw
    simp [GEvalT, ihs hw.1, iht hw.2]
  | mul s t ihs iht =>
    simp only [GTerm.maxCN, Nat.max_le] at hw
    simp [GEvalT, ihs hw.1, iht hw.2]

lemma gsat_update_cN_of_le {φ : GFormula} {w : ℕ} (hw : φ.maxCN ≤ w)
    (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (m : M) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 (Function.update cN w m) cS φ ρ σ ↔ GSat 𝔐 cN cS φ ρ σ := by
  induction φ generalizing ρ σ with
  | falsum => rfl
  | eq s t =>
    simp only [GFormula.maxCN, Nat.max_le] at hw
    simp [GSat, gevalT_update_cN_of_le 𝔐 hw.1, gevalT_update_cN_of_le 𝔐 hw.2]
  | lt s t =>
    simp only [GFormula.maxCN, Nat.max_le] at hw
    simp [GSat, gevalT_update_cN_of_le 𝔐 hw.1, gevalT_update_cN_of_le 𝔐 hw.2]
  | mem t X =>
    simp only [GFormula.maxCN] at hw
    simp [GSat, gevalT_update_cN_of_le 𝔐 hw]
  | imp φ ψ ihφ ihψ =>
    simp only [GFormula.maxCN, Nat.max_le] at hw
    simp [GSat, ihφ hw.1, ihψ hw.2]
  | allN i φ ih =>
    simp only [GFormula.maxCN] at hw
    simp [GSat, ih hw]
  | allS i φ ih =>
    simp only [GFormula.maxCN] at hw
    simp [GSat, ih hw]

lemma gsat_update_cS_of_le {φ : GFormula} {w : ℕ} (hw : φ.maxCS ≤ w)
    (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (X : 𝔐.sets) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN (Function.update cS w X) φ ρ σ ↔ GSat 𝔐 cN cS φ ρ σ := by
  induction φ generalizing ρ σ with
  | falsum | eq _ _ | lt _ _ => rfl
  | mem t Y =>
    cases Y with
    | var _ => rfl
    | cS k =>
      simp only [GFormula.maxCS, GSet.maxCS] at hw
      simp [GSat, GEvalS, Function.update_of_ne (by omega : k ≠ w)]
  | imp φ ψ ihφ ihψ =>
    simp only [GFormula.maxCS, Nat.max_le] at hw
    simp [GSat, ihφ hw.1, ihψ hw.2]
  | allN i φ ih => simp only [GFormula.maxCS] at hw; simp [GSat, ih hw]
  | allS i φ ih => simp only [GFormula.maxCS] at hw; simp [GSat, ih hw]

lemma gevalT_update_ρ_of_le {t : GTerm} {k : ℕ} (hk : t.maxNVar ≤ k) (cN ρ : ℕ → M) (m : M) :
    GEvalT 𝔐 cN (Function.update ρ k m) t = GEvalT 𝔐 cN ρ t := by
  induction t with
  | zero | one | cN _ => rfl
  | var j =>
    simp only [GTerm.maxNVar] at hk
    simp [GEvalT, Function.update_of_ne (by omega : j ≠ k)]
  | add s t ihs iht =>
    simp only [GTerm.maxNVar, Nat.max_le] at hk
    simp [GEvalT, ihs hk.1, iht hk.2]
  | mul s t ihs iht =>
    simp only [GTerm.maxNVar, Nat.max_le] at hk
    simp [GEvalT, ihs hk.1, iht hk.2]

lemma gsat_update_ρ_of_le {φ : GFormula} {k : ℕ} (hk : φ.maxNVar ≤ k)
    (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) (m : M) :
    GSat 𝔐 cN cS φ (Function.update ρ k m) σ ↔ GSat 𝔐 cN cS φ ρ σ := by
  induction φ generalizing ρ σ with
  | falsum => rfl
  | eq s t =>
    simp only [GFormula.maxNVar, Nat.max_le] at hk
    simp [GSat, gevalT_update_ρ_of_le 𝔐 hk.1, gevalT_update_ρ_of_le 𝔐 hk.2]
  | lt s t =>
    simp only [GFormula.maxNVar, Nat.max_le] at hk
    simp [GSat, gevalT_update_ρ_of_le 𝔐 hk.1, gevalT_update_ρ_of_le 𝔐 hk.2]
  | mem t X =>
    simp only [GFormula.maxNVar] at hk
    simp [GSat, gevalT_update_ρ_of_le 𝔐 hk]
  | imp φ ψ ihφ ihψ =>
    simp only [GFormula.maxNVar, Nat.max_le] at hk
    simp [GSat, ihφ hk.1, ihψ hk.2]
  | allN i φ ih =>
    simp only [GFormula.maxNVar, Nat.max_le] at hk
    simp only [GSat]
    refine forall_congr' fun a => ?_
    rw [Function.update_comm (by omega : k ≠ i), ih hk.2]
  | allS i φ ih =>
    simp only [GFormula.maxNVar] at hk
    simp [GSat, ih hk]

lemma gsat_update_σ_of_le {φ : GFormula} {k : ℕ} (hk : φ.maxSVar ≤ k)
    (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) (X : 𝔐.sets) :
    GSat 𝔐 cN cS φ ρ (Function.update σ k X) ↔ GSat 𝔐 cN cS φ ρ σ := by
  induction φ generalizing ρ σ with
  | falsum | eq _ _ | lt _ _ => rfl
  | mem t Y =>
    cases Y with
    | cS _ => rfl
    | var j =>
      simp only [GFormula.maxSVar, GSet.maxSVar] at hk
      simp [GSat, GEvalS, Function.update_of_ne (by omega : j ≠ k)]
  | imp φ ψ ihφ ihψ =>
    simp only [GFormula.maxSVar, Nat.max_le] at hk
    simp [GSat, ihφ hk.1, ihψ hk.2]
  | allN i φ ih => simp only [GFormula.maxSVar] at hk; simp [GSat, ih hk]
  | allS i φ ih =>
    simp only [GFormula.maxSVar, Nat.max_le] at hk
    simp only [GSat]
    refine forall_congr' fun Y => ?_
    rw [Function.update_comm (by omega : k ≠ i), ih hk.2]

lemma gsat_closeN_of_forall (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (k : ℕ) (φ : GFormula)
    (σ : ℕ → 𝔐.sets) (h : ∀ ρ, GSat 𝔐 cN cS φ ρ σ) :
    ∀ ρ, GSat 𝔐 cN cS (closeN k φ) ρ σ := by
  induction k with
  | zero => exact h
  | succ k ih => intro ρ m; exact ih (Function.update ρ k m)

lemma gsat_closeS_of_forall (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (k : ℕ) (φ : GFormula)
    (ρ : ℕ → M) (h : ∀ σ, GSat 𝔐 cN cS φ ρ σ) :
    ∀ σ, GSat 𝔐 cN cS (closeS k φ) ρ σ := by
  induction k with
  | zero => exact h
  | succ k ih => intro σ X; exact ih (Function.update σ k X)

lemma gsat_of_closeN (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (k : ℕ) (φ : GFormula)
    (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) (h : GSat 𝔐 cN cS (closeN k φ) ρ σ) :
    ∀ ρ' : ℕ → M, (∀ j, k ≤ j → ρ' j = ρ j) → GSat 𝔐 cN cS φ ρ' σ := by
  induction k generalizing ρ with
  | zero =>
    intro ρ' hagree
    have heq : ρ' = ρ := funext fun j => hagree j (Nat.zero_le j)
    exact heq ▸ h
  | succ k ih =>
    intro ρ' hagree
    have h1 := h (ρ' k)
    refine ih (Function.update ρ k (ρ' k)) h1 ρ' (fun j hj => ?_)
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Function.update_of_ne hjk]; exact hagree j (by omega)

lemma gsat_of_closeS (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (k : ℕ) (φ : GFormula)
    (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) (h : GSat 𝔐 cN cS (closeS k φ) ρ σ) :
    ∀ σ' : ℕ → 𝔐.sets, (∀ j, k ≤ j → σ' j = σ j) → GSat 𝔐 cN cS φ ρ σ' := by
  induction k generalizing σ with
  | zero =>
    intro σ' hagree
    have heq : σ' = σ := funext fun j => hagree j (Nat.zero_le j)
    exact heq ▸ h
  | succ k ih =>
    intro σ' hagree
    have h1 := h (σ' k)
    refine ih (Function.update σ k (σ' k)) h1 σ' (fun j hj => ?_)
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Function.update_of_ne hjk]; exact hagree j (by omega)

lemma gevalT_agree_ρ (cN : ℕ → M) {ρ₁ ρ₂ : ℕ → M} (t : GTerm)
    (ht : ∀ j < t.maxNVar, ρ₁ j = ρ₂ j) : GEvalT 𝔐 cN ρ₁ t = GEvalT 𝔐 cN ρ₂ t := by
  induction t with
  | zero | one | cN _ => rfl
  | var j => exact ht j (by simp [GTerm.maxNVar])
  | add s t ihs iht =>
    simp only [GTerm.maxNVar] at ht
    simp [GEvalT, ihs (fun j hj => ht j (lt_of_lt_of_le hj (le_max_left ..))),
      iht (fun j hj => ht j (lt_of_lt_of_le hj (le_max_right ..)))]
  | mul s t ihs iht =>
    simp only [GTerm.maxNVar] at ht
    simp [GEvalT, ihs (fun j hj => ht j (lt_of_lt_of_le hj (le_max_left ..))),
      iht (fun j hj => ht j (lt_of_lt_of_le hj (le_max_right ..)))]

lemma gsat_agree_ρ {φ : GFormula} (cN : ℕ → M) (cS : ℕ → 𝔐.sets)
    {ρ₁ ρ₂ : ℕ → M} (h : ∀ j < φ.maxNVar, ρ₁ j = ρ₂ j) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN cS φ ρ₁ σ ↔ GSat 𝔐 cN cS φ ρ₂ σ := by
  induction φ generalizing ρ₁ ρ₂ σ with
  | falsum => rfl
  | eq s t =>
    simp only [GFormula.maxNVar] at h
    rw [GSat, GSat, gevalT_agree_ρ 𝔐 cN s (fun j hj => h j (lt_of_lt_of_le hj (le_max_left ..))),
      gevalT_agree_ρ 𝔐 cN t (fun j hj => h j (lt_of_lt_of_le hj (le_max_right ..)))]
  | lt s t =>
    simp only [GFormula.maxNVar] at h
    rw [GSat, GSat, gevalT_agree_ρ 𝔐 cN s (fun j hj => h j (lt_of_lt_of_le hj (le_max_left ..))),
      gevalT_agree_ρ 𝔐 cN t (fun j hj => h j (lt_of_lt_of_le hj (le_max_right ..)))]
  | mem t X =>
    simp only [GFormula.maxNVar] at h
    rw [GSat, GSat, gevalT_agree_ρ 𝔐 cN t h]
  | imp φ ψ ihφ ihψ =>
    simp only [GFormula.maxNVar] at h
    simp only [GSat, ihφ (fun j hj => h j (lt_of_lt_of_le hj (le_max_left ..))) σ,
      ihψ (fun j hj => h j (lt_of_lt_of_le hj (le_max_right ..))) σ]
  | allN i φ ih =>
    simp only [GFormula.maxNVar] at h
    simp only [GSat]
    refine forall_congr' fun m => ih (fun j hj => ?_) σ
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, h j (lt_of_lt_of_le hj (le_max_right ..))]
  | allS i φ ih =>
    simp only [GFormula.maxNVar] at h
    simp only [GSat]
    exact forall_congr' fun X => ih h (Function.update σ i X)

lemma gsat_agree_σ {φ : GFormula} (cN : ℕ → M) (cS : ℕ → 𝔐.sets)
    (ρ : ℕ → M) {σ₁ σ₂ : ℕ → 𝔐.sets} (h : ∀ j < φ.maxSVar, σ₁ j = σ₂ j) :
    GSat 𝔐 cN cS φ ρ σ₁ ↔ GSat 𝔐 cN cS φ ρ σ₂ := by
  induction φ generalizing ρ σ₁ σ₂ with
  | falsum | eq _ _ | lt _ _ => rfl
  | mem t X =>
    cases X with
    | cS _ => rfl
    | var j => simp [GSat, GEvalS, h j (by simp [GFormula.maxSVar, GSet.maxSVar])]
  | imp φ ψ ihφ ihψ =>
    simp only [GFormula.maxSVar] at h
    simp [GSat, ihφ ρ (fun j hj => h j (lt_of_lt_of_le hj (le_max_left ..))),
      ihψ ρ (fun j hj => h j (lt_of_lt_of_le hj (le_max_right ..)))]
  | allN i φ ih =>
    simp only [GFormula.maxSVar] at h
    simp only [GSat]
    exact forall_congr' fun m => ih (Function.update ρ i m) h
  | allS i φ ih =>
    simp only [GFormula.maxSVar] at h
    simp only [GSat]
    refine forall_congr' fun X => ih ρ (fun j hj => ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, h j (lt_of_lt_of_le hj (le_max_right ..))]

lemma gsat_gfCloseAll (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (φ : GFormula)
    (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN cS (gfCloseAll φ) ρ σ ↔ ∀ ρ' σ', GSat 𝔐 cN cS φ ρ' σ' := by
  unfold gfCloseAll
  constructor
  · intro h ρ' σ'
    have h1 := gsat_of_closeS 𝔐 cN cS φ.maxSVar (closeN φ.maxNVar φ) ρ σ h
      (fun j => if j < φ.maxSVar then σ' j else σ j) (fun j hj => by simp [Nat.not_lt.mpr hj])
    have h2 := gsat_of_closeN 𝔐 cN cS φ.maxNVar φ ρ _ h1
      (fun j => if j < φ.maxNVar then ρ' j else ρ j) (fun j hj => by simp [Nat.not_lt.mpr hj])
    have h3 := (gsat_agree_ρ 𝔐 cN cS (ρ₂ := ρ') (fun j hj => by simp [hj]) _).mp h2
    exact (gsat_agree_σ 𝔐 cN cS ρ' (σ₂ := σ') (fun j hj => by simp [hj])).mp h3
  · intro h
    exact gsat_closeS_of_forall 𝔐 cN cS φ.maxSVar (closeN φ.maxNVar φ) ρ
      (fun σ' => gsat_closeN_of_forall 𝔐 cN cS φ.maxNVar φ σ' (fun ρ' => h ρ' σ') ρ) σ

lemma gsat_gfAnd (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (φ ψ : GFormula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN cS (gfAnd φ ψ) ρ σ ↔ GSat 𝔐 cN cS φ ρ σ ∧ GSat 𝔐 cN cS ψ ρ σ := by
  unfold gfAnd; simp only [GSat]; tauto

lemma gsat_gfIff (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (φ ψ : GFormula) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN cS (gfIff φ ψ) ρ σ ↔ (GSat 𝔐 cN cS φ ρ σ ↔ GSat 𝔐 cN cS ψ ρ σ) := by
  unfold gfIff; rw [gsat_gfAnd]; simp only [GSat]; tauto

/-! #### Soundness of `z2Axiom` and `closedByDepth` -/

lemma z2Axiom_valid (hZ2 : 𝔐.IsZ2Model) (s : ℕ) (cN : ℕ → M) (cS : ℕ → 𝔐.sets)
    (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) : GSat 𝔐 cN cS (z2Axiom s) ρ σ := by
  unfold z2Axiom
  split_ifs with hlt
  · have hlen : fixedZ2Axioms.length = 18 := rfl
    rw [hlen] at hlt
    match s with
    | 0 => intro a; simp [fixedZ2Axioms, GSat, GEvalT]
    | 1 => intro a b hab; simp [fixedZ2Axioms, GSat, GEvalT] at hab ⊢; exact hab.symm
    | 2 => intro a b c hab hbc; simp [fixedZ2Axioms, GSat, GEvalT] at hab hbc ⊢; exact hab.trans hbc
    | 3 => intro a b c d hac hbd; simp [fixedZ2Axioms, GSat, GEvalT] at hac hbd ⊢; rw [hac, hbd]
    | 4 => intro a b c d hac hbd; simp [fixedZ2Axioms, GSat, GEvalT] at hac hbd ⊢; rw [hac, hbd]
    | 5 => intro a b c d hac hbd h1; simp [fixedZ2Axioms, GSat, GEvalT] at hac hbd h1 ⊢; rwa [← hac, ← hbd]
    | 6 => intro X a b hab h1; simp [fixedZ2Axioms, GSat, GEvalT, GEvalS] at hab h1 ⊢; rwa [← hab]
    | 7 => intro a h1; simp [fixedZ2Axioms, GSat, GEvalT] at h1 ⊢; exact hZ2.1 a h1
    | 8 => intro a b h1; simp [fixedZ2Axioms, GSat, GEvalT] at h1 ⊢; exact hZ2.2.1 a b h1
    | 9 => intro a; simp [fixedZ2Axioms, GSat, GEvalT]; exact hZ2.2.2.1 a
    | 10 => intro a b; simp [fixedZ2Axioms, GSat, GEvalT]; exact hZ2.2.2.2.1 a b
    | 11 => intro a; simp [fixedZ2Axioms, GSat, GEvalT]; exact hZ2.2.2.2.2.1 a
    | 12 => intro a b; simp [fixedZ2Axioms, GSat, GEvalT]; exact hZ2.2.2.2.2.2.1 a b
    | 13 => intro a h1; simp [fixedZ2Axioms, GSat, GEvalT] at h1 ⊢; exact hZ2.2.2.2.2.2.2.1 a h1
    | 14 =>
      intro a b h1 h2
      simp [fixedZ2Axioms, GSat, GEvalT] at h1 h2 ⊢
      exact ((hZ2.2.2.2.2.2.2.2.1 a b).mp h1).resolve_left h2
    | 15 =>
      intro a b h1; simp [fixedZ2Axioms, GSat, GEvalT] at h1 ⊢
      exact (hZ2.2.2.2.2.2.2.2.1 a b).mpr (Or.inl h1)
    | 16 =>
      intro a b h1; simp [fixedZ2Axioms, GSat, GEvalT] at h1 ⊢
      exact (hZ2.2.2.2.2.2.2.2.1 a b).mpr (Or.inr h1)
    | 17 =>
      intro X h0 hstep n
      simp [fixedZ2Axioms, GSat, GEvalT, GEvalS] at h0 hstep ⊢
      exact hZ2.2.2.2.2.2.2.2.2.1 X.1 X.2 h0 hstep n
    | n + 18 => omega
  · unfold compAxiom
    set φ := ofGFormula (decGForm (Nat.unpair (s - fixedZ2Axioms.length)).1)
    set i := (Nat.unpair (s - fixedZ2Axioms.length)).2
    set g := toGFormula φ
    refine gsat_closeS_of_forall 𝔐 cN cS g.maxSVar _ ρ (fun σ' =>
      gsat_closeN_of_forall 𝔐 cN cS (max g.maxNVar (i + 1)) _ σ' (fun ρ' => ?_) ρ) σ
    intro hall
    obtain ⟨X, hX, hXiff⟩ := hZ2.2.2.2.2.2.2.2.2.2 φ i ρ' σ'
    refine hall ⟨X, hX⟩ (fun m => ?_)
    rw [gsat_gfIff, GSat, GEvalT, GEvalS]
    simp only [Function.update_self]
    rw [gsat_update_σ_of_le 𝔐 (le_refl g.maxSVar), gsat_toGFormula]
    exact hXiff m

def BranchSat (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) (b : List ℕ) : Prop :=
  ∀ x ∈ b, if x % 2 = 1 then GSat 𝔐 cN cS (decGForm (x / 2)) ρ σ
           else ¬ GSat 𝔐 cN cS (decGForm (x / 2)) ρ σ

lemma branchSat_sfEnc_iff (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets)
    (sign : Bool) (fc : ℕ) :
    (if (sfEnc sign fc) % 2 = 1 then GSat 𝔐 cN cS (decGForm (sfEnc sign fc / 2)) ρ σ
     else ¬ GSat 𝔐 cN cS (decGForm (sfEnc sign fc / 2)) ρ σ) ↔
    (if sign then GSat 𝔐 cN cS (decGForm fc) ρ σ else ¬ GSat 𝔐 cN cS (decGForm fc) ρ σ) := by
  cases sign
  · simp [sfEnc]
  · have hm : (2 * fc + 1) % 2 = 1 := by omega
    have hd : (2 * fc + 1) / 2 = fc := by omega
    simp [sfEnc, hm, hd]

lemma isClosedBranch_iff (b : List ℕ) :
    isClosedBranch b = true ↔
      (1 ∈ b ∨ ∃ x ∈ b, ∃ y ∈ b, x / 2 = y / 2 ∧ x % 2 ≠ y % 2) := by
  have hfold_or : ∀ (l : List ℕ) (p : ℕ → Bool) (init : Bool),
      l.foldl (fun acc a => acc || p a) init = true ↔ (init = true ∨ ∃ a ∈ l, p a = true) := by
    intro l p init
    induction l generalizing init with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp]
      tauto
  unfold isClosedBranch
  have hassoc : (fun acc x => acc || (x == 1) ||
      b.foldl (fun acc2 y => acc2 || ((x / 2 == y / 2) && (x % 2 != y % 2))) false) =
      (fun acc x => acc || ((x == 1) ||
      b.foldl (fun acc2 y => acc2 || ((x / 2 == y / 2) && (x % 2 != y % 2))) false)) := by
    funext acc x; exact Bool.or_assoc ..
  rw [hassoc, hfold_or]
  simp only [Bool.false_eq_true, false_or, Bool.or_eq_true, beq_iff_eq]
  have hinner : ∀ x : ℕ,
      b.foldl (fun acc2 y => acc2 || ((x / 2 == y / 2) && (x % 2 != y % 2))) false = true ↔
      ∃ y ∈ b, x / 2 = y / 2 ∧ x % 2 ≠ y % 2 := by
    intro x
    rw [hfold_or]
    simp [Bool.and_eq_true, bne_iff_ne]
  simp only [hinner]
  constructor
  · rintro ⟨x, hx, rfl | hy⟩
    · exact Or.inl hx
    · exact Or.inr ⟨x, hx, hy⟩
  · rintro (h1 | ⟨x, hx, hy⟩)
    · exact ⟨1, h1, Or.inl rfl⟩
    · exact ⟨x, hx, Or.inr hy⟩

lemma branchSat_not_closed {cN : ℕ → M} {cS : ℕ → 𝔐.sets} {ρ : ℕ → M} {σ : ℕ → 𝔐.sets}
    {b : List ℕ} (hb : BranchSat 𝔐 cN cS ρ σ b) : isClosedBranch b = false := by
  by_contra hne
  have hcl : isClosedBranch b = true := by cases h : isClosedBranch b <;> simp_all
  rcases (isClosedBranch_iff b).mp hcl with h1 | ⟨x, hx, y, hy, hq, hr⟩
  · have hsat := hb 1 h1
    simp [decGForm, GSat] at hsat
  · have hx' := hb x hx
    have hy' := hb y hy
    rw [hq] at hx'
    by_cases hx1 : x % 2 = 1
    · have hy1 : y % 2 ≠ 1 := by omega
      simp [hx1] at hx'; simp [hy1] at hy'; exact hy' hx'
    · have hy1 : y % 2 = 1 := by omega
      simp [hx1] at hx'; simp [hy1] at hy'; exact hx' hy'

lemma foldl_max_ge (f : ℕ → ℕ) (l : List ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
    ∀ x ∈ l, f x ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.mem_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    exact ⟨le_trans (le_max_left ..) h1, fun x hx => by
      rcases hx with rfl | hx
      · exact le_trans (le_max_right ..) h1
      · exact h2 x hx⟩

lemma branchMaxCN_ge {b : List ℕ} {x : ℕ} (hx : x ∈ b) :
    (decGForm (x / 2)).maxCN ≤ branchMaxCN b :=
  (foldl_max_ge (fun y => gfMaxCNCode (y / 2)) b 0).2 x hx

lemma branchMaxCS_ge {b : List ℕ} {x : ℕ} (hx : x ∈ b) :
    (decGForm (x / 2)).maxCS ≤ branchMaxCS b :=
  (foldl_max_ge (fun y => gfMaxCSCode (y / 2)) b 0).2 x hx

lemma expandBranch_sound (hZ2 : 𝔐.IsZ2Model) {cN : ℕ → M} {cS : ℕ → 𝔐.sets}
    {ρ : ℕ → M} {σ : ℕ → 𝔐.sets} {b : List ℕ} (hb : BranchSat 𝔐 cN cS ρ σ b) (s : ℕ) :
    ∃ cN' cS', ∃ b' ∈ expandBranch s b, BranchSat 𝔐 cN' cS' ρ σ b' := by
  set b1 := b ++ [sfEnc true (z2AxiomCode s)]
  have hb1 : BranchSat 𝔐 cN cS ρ σ b1 := by
    intro x hx
    simp only [b1, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hb x hx
    · rw [branchSat_sfEnc_iff]
      simp only [↓reduceIte, z2AxiomCode, decGForm_encGForm]
      exact z2Axiom_valid 𝔐 hZ2 s cN cS ρ σ
  unfold expandBranch
  dsimp only
  cases hget : b1[(Nat.unpair s).1]? with
  | none => exact ⟨cN, cS, b1, by simp [b1], hb1⟩
  | some sf =>
    have hsf_mem : sf ∈ b1 := List.mem_of_getElem? hget
    have hsf_sat := hb1 sf hsf_mem
    by_cases hfc0 : sf / 2 = 0
    · exact ⟨cN, cS, b1, by simp [b1, hfc0], hb1⟩
    · set fc := sf / 2
      set m := fc - 1
      have hfc_eq : fc = m + 1 := by omega
      have hdec_fc : decGForm fc = decGForm (m + 1) := by rw [hfc_eq]
      set p := Nat.unpair (m / 6)
      by_cases ht3 : m % 6 = 3
      · have himp : decGForm fc = .imp (decGForm p.1) (decGForm p.2) := by
          rw [hdec_fc, decGForm]; simp [ht3, p]
        by_cases hsign : sf % 2 = 1
        · simp only [hsign, ↓reduceIte, himp, GSat] at hsf_sat
          by_cases ha : GSat 𝔐 cN cS (decGForm p.1) ρ σ
          · refine ⟨cN, cS, b1 ++ [sfEnc true p.2], by simp [b1, hfc0, ht3, hsign, m, fc, p], ?_⟩
            intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hb1 x hx
            · rw [branchSat_sfEnc_iff]; exact hsf_sat ha
          · refine ⟨cN, cS, b1 ++ [sfEnc false p.1], by simp [b1, hfc0, ht3, hsign, m, fc, p], ?_⟩
            intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hb1 x hx
            · rw [branchSat_sfEnc_iff]; exact ha
        · simp only [hsign, ↓reduceIte, himp, GSat] at hsf_sat
          have hfa : GSat 𝔐 cN cS (decGForm p.1) ρ σ ∧ ¬ GSat 𝔐 cN cS (decGForm p.2) ρ σ := by
            by_contra hneg; exact hsf_sat fun ha => by by_contra hnb; exact hneg ⟨ha, hnb⟩
          refine ⟨cN, cS, b1 ++ [sfEnc true p.1, sfEnc false p.2],
            by simp [b1, hfc0, ht3, hsign, m, fc, p], ?_⟩
          intro x hx; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with hx | rfl | rfl
          · exact hb1 x hx
          · rw [branchSat_sfEnc_iff]; exact hfa.1
          · rw [branchSat_sfEnc_iff]; exact hfa.2
      · by_cases ht4 : m % 6 = 4
        · have hallN : decGForm fc = .allN p.1 (decGForm p.2) := by
            rw [hdec_fc, decGForm]; simp [ht4, p]
          by_cases hsign : sf % 2 = 1
          · simp only [hsign, ↓reduceIte, hallN, GSat] at hsf_sat
            set j := (Nat.unpair (Nat.unpair s).2).1
            refine ⟨cN, cS, b1 ++ [sfEnc true (gfSubstNCode p.1 (closedTermCode j) p.2)],
              by simp [b1, hfc0, ht3, ht4, hsign, m, fc, p, j], ?_⟩
            intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hb1 x hx
            · rw [branchSat_sfEnc_iff]
              simp only [↓reduceIte, gfSubstNCode, closedTermCode, decGForm_encGForm, decGTerm_encGTerm]
              rw [gsat_substN 𝔐 (decClosedTerm_isClosed j)]
              exact hsf_sat _
          · simp only [hsign, ↓reduceIte, hallN, GSat] at hsf_sat
            have hex : ∃ m0 : M, ¬ GSat 𝔐 cN cS (decGForm p.2) (Function.update ρ p.1 m0) σ := by
              by_contra hneg; exact hsf_sat fun m0 => by by_contra hnm; exact hneg ⟨m0, hnm⟩
            obtain ⟨m0, hm0⟩ := hex
            set w := branchMaxCN b1
            refine ⟨Function.update cN w m0, cS,
              b1 ++ [sfEnc false (gfSubstNCode p.1 (3 + 4 * w) p.2)],
              by simp [b1, hfc0, ht3, ht4, hsign, m, fc, p, w], ?_⟩
            have hb1' : BranchSat 𝔐 (Function.update cN w m0) cS ρ σ b1 := by
              intro y hy
              have hle : (decGForm (y / 2)).maxCN ≤ w := branchMaxCN_ge hy
              have hy0 := hb1 y hy
              split_ifs at hy0 ⊢
              · exact (gsat_update_cN_of_le 𝔐 hle cN cS m0 ρ σ).mpr hy0
              · intro h'; exact hy0 ((gsat_update_cN_of_le 𝔐 hle cN cS m0 ρ σ).mp h')
            intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
            rcases hx with hx | rfl
            · exact hb1' x hx
            · rw [branchSat_sfEnc_iff]
              simp only [Bool.false_eq_true, ↓reduceIte, gfSubstNCode, decGForm_encGForm]
              have hcw : decGTerm (3 + 4 * w) = .cN w := by
                have := decGTerm_encGTerm (.cN w); simpa [encGTerm] using this
              rw [hcw, gsat_substN 𝔐 (by rfl : (GTerm.cN w).isClosed = true)]
              have hle_body : (decGForm p.2).maxCN ≤ w := by
                have := branchMaxCN_ge hsf_mem; rw [show sf / 2 = fc from rfl, hallN] at this; exact this
              simp only [GEvalT, Function.update_self]
              rw [gsat_update_cN_of_le 𝔐 hle_body cN cS m0]
              exact hm0
        · by_cases ht5 : m % 6 = 5
          · have hallS : decGForm fc = .allS p.1 (decGForm p.2) := by
              rw [hdec_fc, decGForm]; simp [ht5, p]
            by_cases hsign : sf % 2 = 1
            · simp only [hsign, ↓reduceIte, hallS, GSat] at hsf_sat
              set j := (Nat.unpair (Nat.unpair s).2).1
              refine ⟨cN, cS, b1 ++ [sfEnc true (gfSubstSCode p.1 (2 * j + 1) p.2)],
                by simp [b1, hfc0, ht3, ht4, ht5, hsign, m, fc, p, j], ?_⟩
              intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hb1 x hx
              · rw [branchSat_sfEnc_iff]
                simp only [↓reduceIte, gfSubstSCode, decGForm_encGForm]
                have hcj : decGSet (2 * j + 1) = .cS j := by
                  have := decGSet_encGSet (.cS j); simpa [encGSet] using this
                rw [hcj, gsat_substS 𝔐]
                exact hsf_sat _
            · simp only [hsign, ↓reduceIte, hallS, GSat] at hsf_sat
              have hex : ∃ X0 : 𝔐.sets, ¬ GSat 𝔐 cN cS (decGForm p.2) ρ (Function.update σ p.1 X0) := by
                by_contra hneg; exact hsf_sat fun X0 => by by_contra hnX; exact hneg ⟨X0, hnX⟩
              obtain ⟨X0, hX0⟩ := hex
              set w := branchMaxCS b1
              refine ⟨cN, Function.update cS w X0,
                b1 ++ [sfEnc false (gfSubstSCode p.1 (2 * w + 1) p.2)],
                by simp [b1, hfc0, ht3, ht4, ht5, hsign, m, fc, p, w], ?_⟩
              have hb1' : BranchSat 𝔐 cN (Function.update cS w X0) ρ σ b1 := by
                intro y hy
                have hle : (decGForm (y / 2)).maxCS ≤ w := branchMaxCS_ge hy
                have hy0 := hb1 y hy
                split_ifs at hy0 ⊢
                · exact (gsat_update_cS_of_le 𝔐 hle cN cS X0 ρ σ).mpr hy0
                · intro h'; exact hy0 ((gsat_update_cS_of_le 𝔐 hle cN cS X0 ρ σ).mp h')
              intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
              rcases hx with hx | rfl
              · exact hb1' x hx
              · rw [branchSat_sfEnc_iff]
                simp only [Bool.false_eq_true, ↓reduceIte, gfSubstSCode, decGForm_encGForm]
                have hcw : decGSet (2 * w + 1) = .cS w := by
                  have := decGSet_encGSet (.cS w); simpa [encGSet] using this
                rw [hcw, gsat_substS 𝔐]
                have hle_body : (decGForm p.2).maxCS ≤ w := by
                  have := branchMaxCS_ge hsf_mem; rw [show sf / 2 = fc from rfl, hallS] at this; exact this
                simp only [Function.update_self]
                rw [gsat_update_cS_of_le 𝔐 hle_body cN cS X0]
                exact hX0
          · exact ⟨cN, cS, b1, by simp [b1, hfc0, ht3, ht4, ht5, m, fc], hb1⟩

lemma tableau_sound {φ : GFormula} {d : ℕ} (hcl : closedByDepth (encGForm φ) d = true)
    (hZ2 : 𝔐.IsZ2Model) (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets) :
    GSat 𝔐 cN cS φ ρ σ := by
  by_contra hnsat
  have hex : ∀ k : ℕ, ∃ cN' cS', ∃ b ∈ runTableau (encGForm φ) k, BranchSat 𝔐 cN' cS' ρ σ b := by
    intro k
    induction k with
    | zero =>
      refine ⟨cN, cS, [sfEnc false (encGForm φ)], by simp [runTableau], ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      rw [branchSat_sfEnc_iff]
      simpa [decGForm_encGForm] using hnsat
    | succ k ih =>
      obtain ⟨cN', cS', b, hb_mem, hb_sat⟩ := ih
      have hopen : isClosedBranch b = false := branchSat_not_closed 𝔐 hb_sat
      obtain ⟨cN'', cS'', b', hb'_mem, hb'_sat⟩ := expandBranch_sound 𝔐 hZ2 hb_sat k
      refine ⟨cN'', cS'', b', ?_, hb'_sat⟩
      simp only [runTableau, stepBranches, List.mem_flatMap]
      exact ⟨b, hb_mem, by simpa [hopen] using hb'_mem⟩
  obtain ⟨_, _, b, hb, _⟩ := hex d
  unfold closedByDepth at hcl
  cases hr : runTableau (encGForm φ) d with
  | nil => rw [hr] at hb; simp at hb
  | cons _ _ => rw [hr] at hcl; simp at hcl

end Semantics

/-! #### Completeness via König's lemma and closed-term Henkin model -/

def runFrom (s : ℕ) (b : List ℕ) : ℕ → List (List ℕ)
  | 0 => [b]
  | k + 1 => stepBranches (s + k) (runFrom s b k)

lemma stepBranches_flatMap (s : ℕ) (bs : List (List ℕ)) (f : List ℕ → List (List ℕ)) :
    stepBranches s (bs.flatMap f) = bs.flatMap (fun b => stepBranches s (f b)) := by
  simp [stepBranches, List.flatMap_assoc]

lemma runFrom_flatMap (s : ℕ) (bs : List (List ℕ)) (k : ℕ) :
    (bs.flatMap (fun b => runFrom s b k)) =
      Nat.rec bs (fun m acc => stepBranches (s + m) acc) k := by
  induction k with
  | zero => simp [runFrom]
  | succ k ih =>
    simp only [runFrom, ← ih]
    rw [stepBranches_flatMap]

lemma runTableau_eq_runFrom (fc d : ℕ) :
    runTableau fc d = runFrom 0 [sfEnc false fc] d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [runTableau, runFrom, ih]

lemma runFrom_succ_left (s : ℕ) (b : List ℕ) (k : ℕ) :
    runFrom s b (k + 1) = (stepBranches s [b]).flatMap (fun b' => runFrom (s + 1) b' k) := by
  induction k with
  | zero => simp [runFrom, stepBranches]
  | succ k ih =>
    change stepBranches (s + (k + 1)) (runFrom s b (k + 1)) = _
    rw [ih, stepBranches_flatMap]
    congr 1; funext b'
    have hadd : s + (k + 1) = s + 1 + k := by omega
    rw [hadd]; rfl

lemma runFrom_nil_mono {s : ℕ} {b : List ℕ} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (hnil : runFrom s b k₁ = []) : runFrom s b k₂ = [] := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact hnil
  | succ d ih =>
    change stepBranches (s + (k₁ + d)) (runFrom s b (k₁ + d)) = []
    rw [ih]; rfl

def InfOpen (s : ℕ) (b : List ℕ) : Prop :=
  ∀ k : ℕ, runFrom s b k ≠ []

lemma infOpen_step {s : ℕ} {b : List ℕ} (h : InfOpen s b) :
    isClosedBranch b = false ∧ ∃ b' ∈ expandBranch s b, InfOpen (s + 1) b' := by
  have hopen : isClosedBranch b = false := by
    by_contra hne
    have hcl : isClosedBranch b = true := by cases h' : isClosedBranch b <;> simp_all
    have h1 := h 1
    simp [runFrom, stepBranches, hcl] at h1
  refine ⟨hopen, ?_⟩
  by_contra hno
  push Not at hno
  have hex : ∀ b' ∈ expandBranch s b, ∃ k : ℕ, runFrom (s + 1) b' k = [] := by
    intro b' hb'
    have := hno b' hb'
    unfold InfOpen at this
    push Not at this
    exact this
  have hbound : ∀ l : List (List ℕ), (∀ b' ∈ l, ∃ k, runFrom (s + 1) b' k = []) →
      ∃ K : ℕ, ∀ b' ∈ l, runFrom (s + 1) b' K = [] := by
    intro l hl
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons a t ih =>
      obtain ⟨k1, hk1⟩ := hl a (by simp)
      obtain ⟨k2, hk2⟩ := ih (fun b' hb' => hl b' (by simp [hb']))
      refine ⟨max k1 k2, fun b' hb' => ?_⟩
      simp only [List.mem_cons] at hb'
      rcases hb' with rfl | hb'
      · exact runFrom_nil_mono (le_max_left ..) hk1
      · exact runFrom_nil_mono (le_max_right ..) (hk2 b' hb')
  obtain ⟨K, hK⟩ := hbound (expandBranch s b) hex
  have hnil : runFrom s b (K + 1) = [] := by
    rw [runFrom_succ_left]
    simp only [stepBranches, List.flatMap_cons, List.flatMap_nil, List.append_nil, hopen, Bool.false_eq_true, ↓reduceIte]
    rw [List.flatMap_eq_nil_iff]
    exact hK
  exact h (K + 1) hnil

lemma expandBranch_prefix {s : ℕ} {b b' : List ℕ} (hb' : b' ∈ expandBranch s b) :
    ∃ tail : List ℕ, b' = (b ++ [sfEnc true (z2AxiomCode s)]) ++ tail := by
  unfold expandBranch at hb'
  dsimp only at hb'
  cases hget : (b ++ [sfEnc true (z2AxiomCode s)])[(Nat.unpair s).1]? with
  | none =>
    simp only [hget, List.mem_singleton] at hb'
    exact ⟨[], by simpa using hb'⟩
  | some sf =>
    simp only [hget] at hb'
    split_ifs at hb' <;> simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb'
    all_goals
      try (rcases hb' with rfl | rfl <;> exact ⟨_, rfl⟩)
      try (subst hb'; exact ⟨[], by simp⟩)
      try (subst hb'; exact ⟨_, rfl⟩)

/-! #### Simultaneous closed substitution for Truth Lemma -/

def GTerm.substAll (ρ : ℕ → GTerm) : GTerm → GTerm
  | .zero => .zero
  | .one => .one
  | .cN k => .cN k
  | .var i => ρ i
  | .add s t => .add (s.substAll ρ) (t.substAll ρ)
  | .mul s t => .mul (s.substAll ρ) (t.substAll ρ)

def GFormula.substAll (ρ : ℕ → GTerm) (σ : ℕ → GSet) : GFormula → GFormula
  | .falsum => .falsum
  | .eq s t => .eq (s.substAll ρ) (t.substAll ρ)
  | .lt s t => .lt (s.substAll ρ) (t.substAll ρ)
  | .mem t X => .mem (t.substAll ρ) (match X with | .var i => σ i | .cS k => .cS k)
  | .imp φ ψ => .imp (φ.substAll ρ σ) (ψ.substAll ρ σ)
  | .allN i φ => .allN i (φ.substAll (Function.update ρ i (.var i)) σ)
  | .allS i φ => .allS i (φ.substAll ρ (Function.update σ i (.var i)))

lemma gterm_substN_of_isClosed {t : GTerm} (ht : t.isClosed = true) (i : ℕ) (u : GTerm) :
    t.substN i u = t := by
  induction t with
  | zero | one | cN _ => rfl
  | var _ => simp [GTerm.isClosed] at ht
  | add s t ihs iht =>
    simp only [GTerm.isClosed, Bool.and_eq_true] at ht
    simp [GTerm.substN, ihs ht.1, iht ht.2]
  | mul s t ihs iht =>
    simp only [GTerm.isClosed, Bool.and_eq_true] at ht
    simp [GTerm.substN, ihs ht.1, iht ht.2]

lemma gterm_substAll_isClosed {ρ : ℕ → GTerm} (hρ : ∀ j, (ρ j).isClosed = true) (t : GTerm) :
    (t.substAll ρ).isClosed = true := by
  induction t with
  | zero | one | cN _ => rfl
  | var i => exact hρ i
  | add s t ihs iht => simp [GTerm.substAll, GTerm.isClosed, ihs, iht]
  | mul s t ihs iht => simp [GTerm.substAll, GTerm.isClosed, ihs, iht]

lemma gterm_substAll_substN {ρ : ℕ → GTerm} {i : ℕ} {u : GTerm}
    (hρ : ∀ j, j ≠ i → (ρ j).substN i u = ρ j) (t : GTerm) :
    (t.substAll (Function.update ρ i (.var i))).substN i u = t.substAll (Function.update ρ i u) := by
  induction t with
  | zero | one | cN _ => rfl
  | var j =>
    by_cases hji : j = i
    · subst hji; simp [GTerm.substAll, GTerm.substN]
    · simp only [GTerm.substAll, Function.update_of_ne hji]
      exact hρ j hji
  | add s t ihs iht => simp [GTerm.substAll, GTerm.substN, ihs, iht]
  | mul s t ihs iht => simp [GTerm.substAll, GTerm.substN, ihs, iht]

lemma gform_substAll_substN {ρ : ℕ → GTerm} {σ : ℕ → GSet} {i : ℕ} {u : GTerm}
    (hρ : ∀ j, j ≠ i → (ρ j).substN i u = ρ j) (φ : GFormula) :
    (φ.substAll (Function.update ρ i (.var i)) σ).substN i u = φ.substAll (Function.update ρ i u) σ := by
  induction φ generalizing ρ σ with
  | falsum => rfl
  | eq s t => simp [GFormula.substAll, GFormula.substN, gterm_substAll_substN hρ]
  | lt s t => simp [GFormula.substAll, GFormula.substN, gterm_substAll_substN hρ]
  | mem t X => simp [GFormula.substAll, GFormula.substN, gterm_substAll_substN hρ]
  | imp φ ψ ihφ ihψ => simp [GFormula.substAll, GFormula.substN, ihφ hρ, ihψ hρ]
  | allN j φ ih =>
    by_cases hji : j = i
    · subst hji; simp [GFormula.substAll, GFormula.substN]
    · simp only [GFormula.substAll, GFormula.substN, hji, ↓reduceIte]
      have hcomm : ∀ (a b : GTerm),
          Function.update (Function.update ρ i a) j b = Function.update (Function.update ρ j b) i a := by
        intro a b; funext k
        by_cases h1 : k = j
        · subst h1; simp [hji]
        · by_cases h2 : k = i
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [hcomm (.var i) (.var j), hcomm u (.var j)]
      congr 1
      refine ih (fun k hki => ?_)
      by_cases hkj : k = j
      · subst hkj; simp [GTerm.substN, hji]
      · simp [Function.update_of_ne hkj, hρ k hki]
  | allS j φ ih => simp [GFormula.substAll, GFormula.substN, ih hρ]

lemma gform_substAll_substS {ρ : ℕ → GTerm} {σ : ℕ → GSet} {i : ℕ} {Y : GSet}
    (hσ : ∀ j, j ≠ i → σ j ≠ .var i) (φ : GFormula) :
    (φ.substAll ρ (Function.update σ i (.var i))).substS i Y = φ.substAll ρ (Function.update σ i Y) := by
  induction φ generalizing ρ σ with
  | falsum | eq _ _ | lt _ _ => rfl
  | mem t X =>
    cases X with
    | cS _ => rfl
    | var j =>
      by_cases hji : j = i
      · subst hji; simp [GFormula.substAll, GFormula.substS]
      · simp only [GFormula.substAll, GFormula.substS, Function.update_of_ne hji]
        cases hX : σ j with
        | cS _ => rfl
        | var m =>
          have hmi : m ≠ i := fun h => hσ j hji (h ▸ hX)
          simp [hmi]
  | imp φ ψ ihφ ihψ => simp [GFormula.substAll, GFormula.substS, ihφ hσ, ihψ hσ]
  | allN j φ ih => simp [GFormula.substAll, GFormula.substS, ih hσ]
  | allS j φ ih =>
    by_cases hji : j = i
    · subst hji; simp [GFormula.substAll, GFormula.substS]
    · simp only [GFormula.substAll, GFormula.substS, hji, ↓reduceIte]
      have hcomm : ∀ (a b : GSet),
          Function.update (Function.update σ i a) j b = Function.update (Function.update σ j b) i a := by
        intro a b; funext k
        by_cases h1 : k = j
        · subst h1; simp [hji]
        · by_cases h2 : k = i
          · subst h2; simp [h1]
          · simp [h1, h2]
      rw [hcomm (.var i) (.var j), hcomm Y (.var j)]
      congr 1
      refine ih (fun k hki => ?_)
      by_cases hkj : k = j
      · subst hkj; simp [hji]
      · simp [Function.update_of_ne hkj, hσ k hki]

lemma gterm_substAll_id_of_lt {t : GTerm} {ρ : ℕ → GTerm}
    (h : ∀ j < t.maxNVar, ρ j = .var j) : t.substAll ρ = t := by
  induction t with
  | zero | one | cN _ => rfl
  | var i => exact h i (by simp [GTerm.maxNVar])
  | add s t ihs iht =>
    simp only [GTerm.maxNVar] at h
    simp [GTerm.substAll, ihs (fun j hj => h j (lt_of_lt_of_le hj (le_max_left ..))),
      iht (fun j hj => h j (lt_of_lt_of_le hj (le_max_right ..)))]
  | mul s t ihs iht =>
    simp only [GTerm.maxNVar] at h
    simp [GTerm.substAll, ihs (fun j hj => h j (lt_of_lt_of_le hj (le_max_left ..))),
      iht (fun j hj => h j (lt_of_lt_of_le hj (le_max_right ..)))]

lemma gform_substAll_id_of_lt {φ : GFormula} {ρ : ℕ → GTerm} {σ : ℕ → GSet}
    (hρ : ∀ j < φ.maxNVar, ρ j = .var j) (hσ : ∀ j < φ.maxSVar, σ j = .var j) :
    φ.substAll ρ σ = φ := by
  induction φ generalizing ρ σ with
  | falsum => rfl
  | eq s t =>
    simp only [GFormula.maxNVar] at hρ
    simp [GFormula.substAll, gterm_substAll_id_of_lt (fun j hj => hρ j (lt_of_lt_of_le hj (le_max_left ..))),
      gterm_substAll_id_of_lt (fun j hj => hρ j (lt_of_lt_of_le hj (le_max_right ..)))]
  | lt s t =>
    simp only [GFormula.maxNVar] at hρ
    simp [GFormula.substAll, gterm_substAll_id_of_lt (fun j hj => hρ j (lt_of_lt_of_le hj (le_max_left ..))),
      gterm_substAll_id_of_lt (fun j hj => hρ j (lt_of_lt_of_le hj (le_max_right ..)))]
  | mem t X =>
    simp only [GFormula.maxNVar] at hρ
    simp only [GFormula.maxSVar] at hσ
    cases X with
    | cS _ => simp [GFormula.substAll, gterm_substAll_id_of_lt hρ]
    | var j => simp [GFormula.substAll, gterm_substAll_id_of_lt hρ, hσ j (by simp [GSet.maxSVar])]
  | imp φ ψ ihφ ihψ =>
    simp only [GFormula.maxNVar] at hρ; simp only [GFormula.maxSVar] at hσ
    simp [GFormula.substAll,
      ihφ (fun j hj => hρ j (lt_of_lt_of_le hj (le_max_left ..))) (fun j hj => hσ j (lt_of_lt_of_le hj (le_max_left ..))),
      ihψ (fun j hj => hρ j (lt_of_lt_of_le hj (le_max_right ..))) (fun j hj => hσ j (lt_of_lt_of_le hj (le_max_right ..)))]
  | allN i φ ih =>
    simp only [GFormula.maxNVar] at hρ; simp only [GFormula.maxSVar] at hσ
    simp only [GFormula.substAll]
    congr 1
    refine ih (fun j hj => ?_) hσ
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hρ j (lt_of_lt_of_le hj (le_max_right ..))]
  | allS i φ ih =>
    simp only [GFormula.maxNVar] at hρ; simp only [GFormula.maxSVar] at hσ
    simp only [GFormula.substAll]
    congr 1
    refine ih hρ (fun j hj => ?_)
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, hσ j (lt_of_lt_of_le hj (le_max_right ..))]

lemma gform_substAll_closeN {k : ℕ} {φ : GFormula} {ρ : ℕ → GTerm} {σ : ℕ → GSet}
    (hρ : ∀ j, k ≤ j → j < φ.maxNVar → ρ j = .var j) (hσ : ∀ j < φ.maxSVar, σ j = .var j) :
    (closeN k φ).substAll ρ σ = closeN k φ := by
  induction k generalizing ρ with
  | zero => exact gform_substAll_id_of_lt (fun j hj => hρ j (Nat.zero_le j) hj) hσ
  | succ k ih =>
    simp only [closeN, GFormula.substAll]
    congr 1
    refine ih (fun j hkj hj => ?_)
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, hρ j (by omega) hj]

lemma gform_substAll_closeS_closeN_gen {kS kN : ℕ} {φ : GFormula} {ρ : ℕ → GTerm} {σ : ℕ → GSet}
    (hN : ∀ j, kN ≤ j → j < φ.maxNVar → ρ j = .var j)
    (hS : ∀ j, kS ≤ j → j < φ.maxSVar → σ j = .var j) :
    (closeS kS (closeN kN φ)).substAll ρ σ = closeS kS (closeN kN φ) := by
  induction kS generalizing σ with
  | zero => exact gform_substAll_closeN hN (fun j hj => hS j (Nat.zero_le j) hj)
  | succ kS ih =>
    simp only [closeS, GFormula.substAll]
    congr 1
    refine ih (fun j hkj hj => ?_)
    by_cases hjk : j = kS
    · subst hjk; simp
    · simp [Function.update_of_ne hjk, hS j (by omega) hj]

lemma gform_substAll_closeS_closeN {kS kN : ℕ} {φ : GFormula}
    (hS : φ.maxSVar ≤ kS) (hN : φ.maxNVar ≤ kN) (ρ : ℕ → GTerm) (σ : ℕ → GSet) :
    (closeS kS (closeN kN φ)).substAll ρ σ = closeS kS (closeN kN φ) :=
  gform_substAll_closeS_closeN_gen (fun _ h1 h2 => by omega) (fun _ h1 h2 => by omega)

lemma gform_substAll_gfCloseAll (φ : GFormula) (ρ : ℕ → GTerm) (σ : ℕ → GSet) :
    (gfCloseAll φ).substAll ρ σ = gfCloseAll φ :=
  gform_substAll_closeS_closeN (le_refl _) (le_refl _) ρ σ

lemma gform_substAll_closeN_of_eq {k : ℕ} {φ : GFormula} {ρ : ℕ → GTerm} {σ : ℕ → GSet}
    (h : ∀ ρ' : ℕ → GTerm, (∀ j < k, ρ' j = .var j) → φ.substAll ρ' σ = φ)
    (hinit : ∀ j, k ≤ j → True) : (closeN k φ).substAll ρ σ = closeN k φ := by
  have hgen : ∀ n : ℕ, ∀ ρ₁ : ℕ → GTerm,
      (∀ ρ' : ℕ → GTerm, (∀ j < n, ρ' j = .var j) → (∀ j, n ≤ j → ρ' j = ρ₁ j) → φ.substAll ρ' σ = φ) →
      (closeN n φ).substAll ρ₁ σ = closeN n φ := by
    intro n; induction n with
    | zero => intro ρ₁ h1; exact h1 ρ₁ (fun _ hj => by omega) (fun _ _ => rfl)
    | succ n ih =>
      intro ρ₁ h1
      simp only [closeN, GFormula.substAll]; congr 1
      refine ih (Function.update ρ₁ n (.var n)) (fun ρ' hlt hge => h1 ρ' (fun j hj => ?_) (fun j hj => ?_))
      · by_cases hjn : j = n
        · subst hjn; rw [hge j (le_refl j)]; simp
        · exact hlt j (by omega)
      · rw [hge j (by omega), Function.update_of_ne (by omega)]
  exact hgen k ρ (fun ρ' hlt _ => h ρ' hlt)

lemma gform_substAll_closeS_of_eq {k : ℕ} {φ : GFormula} {ρ : ℕ → GTerm} {σ : ℕ → GSet}
    (h : ∀ σ' : ℕ → GSet, (∀ j < k, σ' j = .var j) → φ.substAll ρ σ' = φ) :
    (closeS k φ).substAll ρ σ = closeS k φ := by
  have hgen : ∀ n : ℕ, ∀ σ₁ : ℕ → GSet,
      (∀ σ' : ℕ → GSet, (∀ j < n, σ' j = .var j) → (∀ j, n ≤ j → σ' j = σ₁ j) → φ.substAll ρ σ' = φ) →
      (closeS n φ).substAll ρ σ₁ = closeS n φ := by
    intro n; induction n with
    | zero => intro σ₁ h1; exact h1 σ₁ (fun _ hj => by omega) (fun _ _ => rfl)
    | succ n ih =>
      intro σ₁ h1
      simp only [closeS, GFormula.substAll]; congr 1
      refine ih (Function.update σ₁ n (.var n)) (fun σ' hlt hge => h1 σ' (fun j hj => ?_) (fun j hj => ?_))
      · by_cases hjn : j = n
        · subst hjn; rw [hge j (le_refl j)]; simp
        · exact hlt j (by omega)
      · rw [hge j (by omega), Function.update_of_ne (by omega)]
  exact hgen k σ (fun σ' hlt _ => h σ' hlt)

lemma gform_substAll_z2Axiom (s : ℕ) (ρ : ℕ → GTerm) (σ : ℕ → GSet) :
    (z2Axiom s).substAll ρ σ = z2Axiom s := by
  unfold z2Axiom
  split_ifs with hlt
  · have hlen : fixedZ2Axioms.length = 18 := rfl
    rw [hlen] at hlt
    match s with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 =>
      simp [fixedZ2Axioms, GFormula.substAll, GTerm.substAll]
    | n + 18 => omega
  · unfold compAxiom
    set g := toGFormula (ofGFormula (decGForm (Nat.unpair (s - fixedZ2Axioms.length)).1))
    set i := (Nat.unpair (s - fixedZ2Axioms.length)).2
    refine gform_substAll_closeS_of_eq (fun σ' hσ' => gform_substAll_closeN_of_eq (fun ρ' hρ' => ?_) (fun _ _ => trivial))
    simp only [GFormula.substAll, gfIff, gfAnd, GTerm.substAll]
    have hg : g.substAll (Function.update ρ' i (.var i)) (Function.update σ' g.maxSVar (.var g.maxSVar)) = g := by
      refine gform_substAll_id_of_lt (fun j hj => ?_) (fun j hj => ?_)
      · by_cases hji : j = i
        · subst hji; simp
        · rw [Function.update_of_ne hji]; exact hρ' j (lt_of_lt_of_le hj (le_max_left ..))
      · rw [Function.update_of_ne (by omega : j ≠ g.maxSVar)]; exact hσ' j hj
    dsimp only [g, i] at hg
    simp [hg]

/-! #### Hintikka branch extraction and closed-term Henkin model -/

abbrev ClosedGTerm := {t : GTerm // t.isClosed = true}

structure HintikkaSet (fc0 : ℕ) where
  β : Set ℕ
  mem_f0 : sfEnc false fc0 ∈ β
  mem_ax : ∀ s, sfEnc true (z2AxiomCode s) ∈ β
  no_falsum : sfEnc true 0 ∉ β
  cons : ∀ fc, ¬ (sfEnc true fc ∈ β ∧ sfEnc false fc ∈ β)
  imp_t : ∀ φ ψ, sfEnc true (encGForm (.imp φ ψ)) ∈ β →
    sfEnc false (encGForm φ) ∈ β ∨ sfEnc true (encGForm ψ) ∈ β
  imp_f : ∀ φ ψ, sfEnc false (encGForm (.imp φ ψ)) ∈ β →
    sfEnc true (encGForm φ) ∈ β ∧ sfEnc false (encGForm ψ) ∈ β
  allN_t : ∀ i φ, sfEnc true (encGForm (.allN i φ)) ∈ β →
    ∀ t : ClosedGTerm, sfEnc true (encGForm (φ.substN i t.1)) ∈ β
  allN_f : ∀ i φ, sfEnc false (encGForm (.allN i φ)) ∈ β →
    ∃ w : ℕ, sfEnc false (encGForm (φ.substN i (.cN w))) ∈ β
  allS_t : ∀ i φ, sfEnc true (encGForm (.allS i φ)) ∈ β →
    ∀ k : ℕ, sfEnc true (encGForm (φ.substS i (.cS k))) ∈ β
  allS_f : ∀ i φ, sfEnc false (encGForm (.allS i φ)) ∈ β →
    ∃ w : ℕ, sfEnc false (encGForm (φ.substS i (.cS w))) ∈ β

lemma exists_hintikka_of_not_closed {fc0 : ℕ} (hno : ∀ d, closedByDepth fc0 d ≠ true) :
    Nonempty (HintikkaSet fc0) := by
  have hinf0 : InfOpen 0 [sfEnc false fc0] := by
    intro k
    rw [← runTableau_eq_runFrom]
    have hfk : closedByDepth fc0 k = false := by cases h : closedByDepth fc0 k <;> simp_all
    unfold closedByDepth at hfk
    intro hnil; rw [hnil] at hfk; simp at hfk
  let recB : (s : ℕ) → {b : List ℕ // InfOpen s b} :=
    Nat.rec ⟨[sfEnc false fc0], hinf0⟩ fun s prev =>
      let hex := (infOpen_step prev.2).2
      ⟨Classical.choose hex, (Classical.choose_spec hex).2⟩
  let B (s : ℕ) : List ℕ := (recB s).1
  have hB0 : B 0 = [sfEnc false fc0] := rfl
  have hB_open : ∀ s, isClosedBranch (B s) = false := fun s => (infOpen_step (recB s).2).1
  have hB_step : ∀ s, B (s + 1) ∈ expandBranch s (B s) := fun s =>
    (Classical.choose_spec (infOpen_step (recB s).2).2).1
  have hB_prefix : ∀ s₁ s₂, s₁ ≤ s₂ → ∃ tail, B s₂ = B s₁ ++ tail := by
    intro s₁ s₂ hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    induction d with
    | zero => exact ⟨[], by simp⟩
    | succ d ih =>
      obtain ⟨t1, ht1⟩ := ih
      obtain ⟨t2, ht2⟩ := expandBranch_prefix (hB_step (s₁ + d))
      refine ⟨t1 ++ [sfEnc true (z2AxiomCode (s₁ + d))] ++ t2, ?_⟩
      rw [← Nat.add_assoc, ht2, ht1]; simp [List.append_assoc]
  let β : Set ℕ := {sf | ∃ s, sf ∈ B s}
  have hfair : ∀ sf ∈ β, ∀ j : ℕ, ∃ s : ℕ,
      (B s ++ [sfEnc true (z2AxiomCode s)])[(Nat.unpair s).1]? = some sf ∧
      (Nat.unpair (Nat.unpair s).2).1 = j := by
    rintro sf ⟨s0, hs0⟩ j
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hs0
    let s := Nat.pair idx (Nat.pair j s0)
    have hs_ge : s0 ≤ s := le_trans (Nat.right_le_pair j s0) (Nat.right_le_pair idx _)
    obtain ⟨tail, ht⟩ := hB_prefix s0 s hs_ge
    refine ⟨s, ?_, by simp [s, Nat.unpair_pair]⟩
    have h1 : (Nat.unpair s).1 = idx := by simp [s, Nat.unpair_pair]
    rw [h1, ht, List.append_assoc, List.getElem?_append_left hidx_lt, List.getElem?_eq_getElem hidx_lt, hidx_eq]
  refine ⟨⟨β, ⟨0, by simp [hB0]⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro s; obtain ⟨tail, ht⟩ := expandBranch_prefix (hB_step s); exact ⟨s + 1, by rw [ht]; simp⟩
  · rintro ⟨s, hs⟩
    have hcl : isClosedBranch (B s) = true := (isClosedBranch_iff (B s)).mpr (Or.inl hs)
    rw [hB_open s] at hcl; simp at hcl
  · rintro fc ⟨⟨s1, h1⟩, ⟨s2, h2⟩⟩
    obtain ⟨t1, ht1⟩ := hB_prefix s1 (max s1 s2) (le_max_left ..)
    obtain ⟨t2, ht2⟩ := hB_prefix s2 (max s1 s2) (le_max_right ..)
    have h1' : sfEnc true fc ∈ B (max s1 s2) := by rw [ht1]; simp [h1]
    have h2' : sfEnc false fc ∈ B (max s1 s2) := by rw [ht2]; simp [h2]
    have hcl : isClosedBranch (B (max s1 s2)) = true :=
      (isClosedBranch_iff _).mpr (Or.inr ⟨sfEnc true fc, h1', sfEnc false fc, h2',
        by simp [sfEnc]; omega, by simp [sfEnc]⟩)
    rw [hB_open (max s1 s2)] at hcl; simp at hcl
  · intro φ ψ hmem
    obtain ⟨s, hget, _⟩ := hfair _ hmem 0
    have hstep := hB_step s
    unfold expandBranch at hstep; dsimp only at hstep; rw [hget] at hstep
    set fc := encGForm (.imp φ ψ)
    have hq : sfEnc true fc / 2 = fc := by simp [sfEnc]; omega
    have hr : sfEnc true fc % 2 = 1 := by simp [sfEnc]
    have hne : fc ≠ 0 := by simp [fc, encGForm]
    have htag : (fc - 1) % 6 = 3 := by simp [fc, encGForm]
    have hdiv : (fc - 1) / 6 = Nat.pair (encGForm φ) (encGForm ψ) := by simp [fc, encGForm]; omega
    simp only [hq, hr, hne, ↓reduceIte, htag, hdiv, Nat.unpair_pair, beq_self_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hstep
    rcases hstep with h1 | h2
    · exact Or.inl ⟨s + 1, by rw [h1]; simp⟩
    · exact Or.inr ⟨s + 1, by rw [h2]; simp⟩
  · intro φ ψ hmem
    obtain ⟨s, hget, _⟩ := hfair _ hmem 0
    have hstep := hB_step s
    unfold expandBranch at hstep; dsimp only at hstep; rw [hget] at hstep
    set fc := encGForm (.imp φ ψ)
    have hq : sfEnc false fc / 2 = fc := by simp [sfEnc]
    have hr : sfEnc false fc % 2 ≠ 1 := by simp [sfEnc]
    have hne : fc ≠ 0 := by simp [fc, encGForm]
    have htag : (fc - 1) % 6 = 3 := by simp [fc, encGForm]
    have hdiv : (fc - 1) / 6 = Nat.pair (encGForm φ) (encGForm ψ) := by simp [fc, encGForm]; omega
    simp only [hq, beq_iff_eq, hr, hne, ↓reduceIte, htag, hdiv, Nat.unpair_pair,
      List.mem_singleton] at hstep
    exact ⟨⟨s + 1, by rw [hstep]; simp⟩, ⟨s + 1, by rw [hstep]; simp⟩⟩
  · intro i φ hmem t
    obtain ⟨j, hj⟩ := decClosedTerm_surj t.1 t.2
    obtain ⟨s, hget, hj_eq⟩ := hfair _ hmem j
    have hstep := hB_step s
    unfold expandBranch at hstep; dsimp only at hstep; rw [hget, hj_eq] at hstep
    set fc := encGForm (.allN i φ)
    have hq : sfEnc true fc / 2 = fc := by simp [sfEnc]; omega
    have hr : sfEnc true fc % 2 = 1 := by simp [sfEnc]
    have hne : fc ≠ 0 := by simp [fc, encGForm]
    have htag : (fc - 1) % 6 = 4 := by simp [fc, encGForm]
    have hdiv : (fc - 1) / 6 = Nat.pair i (encGForm φ) := by simp [fc, encGForm]; omega
    simp only [hq, hr, hne, ↓reduceIte, htag, hdiv, Nat.unpair_pair, beq_self_eq_true,
      (by decide : ¬ (4 : ℕ) = 3), List.mem_singleton] at hstep
    have hcode : gfSubstNCode i (closedTermCode j) (encGForm φ) = encGForm (φ.substN i t.1) := by
      simp [gfSubstNCode, closedTermCode, decGForm_encGForm, decGTerm_encGTerm, hj]
    exact ⟨s + 1, by rw [hstep, hcode]; simp⟩
  · intro i φ hmem
    obtain ⟨s, hget, _⟩ := hfair _ hmem 0
    have hstep := hB_step s
    unfold expandBranch at hstep; dsimp only at hstep; rw [hget] at hstep
    set fc := encGForm (.allN i φ)
    have hq : sfEnc false fc / 2 = fc := by simp [sfEnc]
    have hr : sfEnc false fc % 2 ≠ 1 := by simp [sfEnc]
    have hne : fc ≠ 0 := by simp [fc, encGForm]
    have htag : (fc - 1) % 6 = 4 := by simp [fc, encGForm]
    have hdiv : (fc - 1) / 6 = Nat.pair i (encGForm φ) := by simp [fc, encGForm]; omega
    simp only [hq, beq_iff_eq, hr, hne, ↓reduceIte, htag, hdiv, Nat.unpair_pair,
      (by decide : ¬ (4 : ℕ) = 3), List.mem_singleton] at hstep
    set w := branchMaxCN (B s ++ [sfEnc true (z2AxiomCode s)])
    have hcode : gfSubstNCode i (3 + 4 * w) (encGForm φ) = encGForm (φ.substN i (.cN w)) := by
      have hcw : decGTerm (3 + 4 * w) = .cN w := by
        have := decGTerm_encGTerm (.cN w); simpa [encGTerm] using this
      simp [gfSubstNCode, decGForm_encGForm, hcw]
    exact ⟨w, s + 1, by rw [hstep, hcode]; simp⟩
  · intro i φ hmem k
    obtain ⟨s, hget, hk_eq⟩ := hfair _ hmem k
    have hstep := hB_step s
    unfold expandBranch at hstep; dsimp only at hstep; rw [hget, hk_eq] at hstep
    set fc := encGForm (.allS i φ)
    have hq : sfEnc true fc / 2 = fc := by simp [sfEnc]; omega
    have hr : sfEnc true fc % 2 = 1 := by simp [sfEnc]
    have hne : fc ≠ 0 := by simp [fc, encGForm]
    have htag : (fc - 1) % 6 = 5 := by simp [fc, encGForm]
    have hdiv : (fc - 1) / 6 = Nat.pair i (encGForm φ) := by simp [fc, encGForm]; omega
    simp only [hq, hr, hne, ↓reduceIte, htag, hdiv, Nat.unpair_pair, beq_self_eq_true,
      (by decide : ¬ (5 : ℕ) = 3), (by decide : ¬ (5 : ℕ) = 4), List.mem_singleton] at hstep
    have hcode : gfSubstSCode i (2 * k + 1) (encGForm φ) = encGForm (φ.substS i (.cS k)) := by
      have hck : decGSet (2 * k + 1) = .cS k := by
        have := decGSet_encGSet (.cS k); simpa [encGSet] using this
      simp [gfSubstSCode, decGForm_encGForm, hck]
    exact ⟨s + 1, by rw [hstep, hcode]; simp⟩
  · intro i φ hmem
    obtain ⟨s, hget, _⟩ := hfair _ hmem 0
    have hstep := hB_step s
    unfold expandBranch at hstep; dsimp only at hstep; rw [hget] at hstep
    set fc := encGForm (.allS i φ)
    have hq : sfEnc false fc / 2 = fc := by simp [sfEnc]
    have hr : sfEnc false fc % 2 ≠ 1 := by simp [sfEnc]
    have hne : fc ≠ 0 := by simp [fc, encGForm]
    have htag : (fc - 1) % 6 = 5 := by simp [fc, encGForm]
    have hdiv : (fc - 1) / 6 = Nat.pair i (encGForm φ) := by simp [fc, encGForm]; omega
    simp only [hq, beq_iff_eq, hr, hne, ↓reduceIte, htag, hdiv, Nat.unpair_pair,
      (by decide : ¬ (5 : ℕ) = 3), (by decide : ¬ (5 : ℕ) = 4), List.mem_singleton] at hstep
    set w := branchMaxCS (B s ++ [sfEnc true (z2AxiomCode s)])
    have hcode : gfSubstSCode i (2 * w + 1) (encGForm φ) = encGForm (φ.substS i (.cS w)) := by
      have hcw : decGSet (2 * w + 1) = .cS w := by
        have := decGSet_encGSet (.cS w); simpa [encGSet] using this
      simp [gfSubstSCode, decGForm_encGForm, hcw]
    exact ⟨w, s + 1, by rw [hstep, hcode]; simp⟩

lemma model_of_hintikka {f0 : GFormula} (H : HintikkaSet (encGForm f0))
    (hclosed : ∀ ρ σ, f0.substAll ρ σ = f0) :
    ∃ (M : Type) (𝔐 : HenkinModel M) (cN : ℕ → M) (cS : ℕ → 𝔐.sets) (ρ : ℕ → M) (σ : ℕ → 𝔐.sets),
      𝔐.IsZ2Model ∧ ¬ GSat 𝔐 cN cS f0 ρ σ := by
  have hβ_mp : ∀ φ ψ, sfEnc true (encGForm (.imp φ ψ)) ∈ H.β → sfEnc true (encGForm φ) ∈ H.β →
      sfEnc true (encGForm ψ) ∈ H.β := fun φ ψ himp hφ =>
    (H.imp_t φ ψ himp).resolve_left (fun hf => H.cons (encGForm φ) ⟨hφ, hf⟩)
  let eqRel (a b : ClosedGTerm) : Prop := sfEnc true (encGForm (.eq a.1 b.1)) ∈ H.β
  have hax_eq : ∀ s (φ : GFormula), z2Axiom s = φ → sfEnc true (encGForm φ) ∈ H.β :=
    fun s φ h => h ▸ H.mem_ax s
  have heq_refl : ∀ a : ClosedGTerm, eqRel a a := fun a => by
    have h0 := H.allN_t 0 (.eq (.var 0) (.var 0)) (hax_eq 0 _ rfl) a
    simpa [GFormula.substN, GTerm.substN] using h0
  have heq_symm : ∀ {a b : ClosedGTerm}, eqRel a b → eqRel b a := fun {a b} hab => by
    have h1 := H.allN_t 0 _ (hax_eq 1 (.allN 0 (.allN 1 (.imp (.eq (.var 0) (.var 1)) (.eq (.var 1) (.var 0))))) rfl) a
    simp only [GFormula.substN, GTerm.substN, (by decide : ¬ (1 : ℕ) = 0), ↓reduceIte] at h1
    have h1' := H.allN_t 1 _ h1 b
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, ↓reduceIte] at h1'
    exact hβ_mp _ _ h1' hab
  have heq_trans : ∀ {a b c : ClosedGTerm}, eqRel a b → eqRel b c → eqRel a c := fun {a b c} hab hbc => by
    have h2 := H.allN_t 0 _ (hax_eq 2 (.allN 0 (.allN 1 (.allN 2 (.imp (.eq (.var 0) (.var 1)) (.imp (.eq (.var 1) (.var 2)) (.eq (.var 0) (.var 2))))))) rfl) a
    simp only [GFormula.substN, GTerm.substN, (by decide : ¬ (1 : ℕ) = 0), (by decide : ¬ (2 : ℕ) = 0), ↓reduceIte] at h2
    have h2' := H.allN_t 1 _ h2 b
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, (by decide : ¬ (2 : ℕ) = 1), ↓reduceIte] at h2'
    have h2'' := H.allN_t 2 _ h2' c
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, gterm_substN_of_isClosed b.2, ↓reduceIte] at h2''
    exact hβ_mp _ _ (hβ_mp _ _ h2'' hab) hbc
  have heq_add : ∀ {a b c d : ClosedGTerm}, eqRel a c → eqRel b d →
      eqRel ⟨.add a.1 b.1, by simp [GTerm.isClosed, a.2, b.2]⟩
            ⟨.add c.1 d.1, by simp [GTerm.isClosed, c.2, d.2]⟩ := fun {a b c d} hac hbd => by
    have h3 := H.allN_t 0 _ (hax_eq 3 (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) (.eq (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))))))) rfl) a
    simp only [GFormula.substN, GTerm.substN, (by decide : ¬ (1 : ℕ) = 0), (by decide : ¬ (2 : ℕ) = 0), (by decide : ¬ (3 : ℕ) = 0), ↓reduceIte] at h3
    have h3' := H.allN_t 1 _ h3 b
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, (by decide : ¬ (2 : ℕ) = 1), (by decide : ¬ (3 : ℕ) = 1), ↓reduceIte] at h3'
    have h3'' := H.allN_t 2 _ h3' c
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, gterm_substN_of_isClosed b.2, (by decide : ¬ (3 : ℕ) = 2), ↓reduceIte] at h3''
    have h3''' := H.allN_t 3 _ h3'' d
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, gterm_substN_of_isClosed b.2, gterm_substN_of_isClosed c.2, ↓reduceIte] at h3'''
    exact hβ_mp _ _ (hβ_mp _ _ h3''' hac) hbd
  have heq_mul : ∀ {a b c d : ClosedGTerm}, eqRel a c → eqRel b d →
      eqRel ⟨.mul a.1 b.1, by simp [GTerm.isClosed, a.2, b.2]⟩
            ⟨.mul c.1 d.1, by simp [GTerm.isClosed, c.2, d.2]⟩ := fun {a b c d} hac hbd => by
    have h4 := H.allN_t 0 _ (hax_eq 4 (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) (.eq (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))))))) rfl) a
    simp only [GFormula.substN, GTerm.substN, (by decide : ¬ (1 : ℕ) = 0), (by decide : ¬ (2 : ℕ) = 0), (by decide : ¬ (3 : ℕ) = 0), ↓reduceIte] at h4
    have h4' := H.allN_t 1 _ h4 b
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, (by decide : ¬ (2 : ℕ) = 1), (by decide : ¬ (3 : ℕ) = 1), ↓reduceIte] at h4'
    have h4'' := H.allN_t 2 _ h4' c
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, gterm_substN_of_isClosed b.2, (by decide : ¬ (3 : ℕ) = 2), ↓reduceIte] at h4''
    have h4''' := H.allN_t 3 _ h4'' d
    simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, gterm_substN_of_isClosed b.2, gterm_substN_of_isClosed c.2, ↓reduceIte] at h4'''
    exact hβ_mp _ _ (hβ_mp _ _ h4''' hac) hbd
  have heq_lt : ∀ {a b c d : ClosedGTerm}, eqRel a c → eqRel b d →
      sfEnc true (encGForm (.lt a.1 b.1)) ∈ H.β → sfEnc true (encGForm (.lt c.1 d.1)) ∈ H.β :=
    fun {a b c d} hac hbd hlt => by
      have h5 := H.allN_t 0 _ (hax_eq 5 (.allN 0 (.allN 1 (.allN 2 (.allN 3 (.imp (.eq (.var 0) (.var 2)) (.imp (.eq (.var 1) (.var 3)) (.imp (.lt (.var 0) (.var 1)) (.lt (.var 2) (.var 3))))))))) rfl) a
      simp only [GFormula.substN, GTerm.substN, (by decide : ¬ (1 : ℕ) = 0), (by decide : ¬ (2 : ℕ) = 0), (by decide : ¬ (3 : ℕ) = 0), ↓reduceIte] at h5
      have h5' := H.allN_t 1 _ h5 b
      simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, (by decide : ¬ (2 : ℕ) = 1), (by decide : ¬ (3 : ℕ) = 1), ↓reduceIte] at h5'
      have h5'' := H.allN_t 2 _ h5' c
      simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, gterm_substN_of_isClosed b.2, (by decide : ¬ (3 : ℕ) = 2), ↓reduceIte] at h5''
      have h5''' := H.allN_t 3 _ h5'' d
      simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, gterm_substN_of_isClosed b.2, gterm_substN_of_isClosed c.2, ↓reduceIte] at h5'''
      exact hβ_mp _ _ (hβ_mp _ _ (hβ_mp _ _ h5''' hac) hbd) hlt
  have heq_mem : ∀ {k : ℕ} {a b : ClosedGTerm}, eqRel a b →
      sfEnc true (encGForm (.mem a.1 (.cS k))) ∈ H.β → sfEnc true (encGForm (.mem b.1 (.cS k))) ∈ H.β :=
    fun {k a b} hab hmem => by
      have h6 := H.allS_t 0 _ (hax_eq 6 (.allS 0 (.allN 0 (.allN 1 (.imp (.eq (.var 0) (.var 1)) (.imp (.mem (.var 0) (.var 0)) (.mem (.var 1) (.var 0))))))) rfl) k
      simp only [GFormula.substS, ↓reduceIte] at h6
      have h6' := H.allN_t 0 _ h6 a
      simp only [GFormula.substN, GTerm.substN, (by decide : ¬ (1 : ℕ) = 0), ↓reduceIte] at h6'
      have h6'' := H.allN_t 1 _ h6' b
      simp only [GFormula.substN, GTerm.substN, gterm_substN_of_isClosed a.2, ↓reduceIte] at h6''
      exact hβ_mp _ _ (hβ_mp _ _ h6'' hab) hmem
  let st : Setoid ClosedGTerm := ⟨eqRel, ⟨heq_refl, heq_symm, heq_trans⟩⟩
  let M := Quotient st
  let mkQ (t : ClosedGTerm) : M := Quotient.mk st t
  let setOfK (k : ℕ) : Set M :=
    {q | Quotient.lift (fun a : ClosedGTerm => sfEnc true (encGForm (.mem a.1 (.cS k))) ∈ H.β)
      (fun a b hab => propext ⟨heq_mem hab, heq_mem (heq_symm hab)⟩) q}
  let 𝔐 : HenkinModel M := {
    zero := mkQ ⟨.zero, rfl⟩
    one := mkQ ⟨.one, rfl⟩
    add := Quotient.lift₂ (fun a b : ClosedGTerm => mkQ ⟨.add a.1 b.1, by simp [GTerm.isClosed, a.2, b.2]⟩)
      (fun a b c d hac hbd => Quotient.sound (heq_add hac hbd))
    mul := Quotient.lift₂ (fun a b : ClosedGTerm => mkQ ⟨.mul a.1 b.1, by simp [GTerm.isClosed, a.2, b.2]⟩)
      (fun a b c d hac hbd => Quotient.sound (heq_mul hac hbd))
    lt := Quotient.lift₂ (fun a b : ClosedGTerm => sfEnc true (encGForm (.lt a.1 b.1)) ∈ H.β)
      (fun a b c d hac hbd => propext ⟨heq_lt hac hbd, heq_lt (heq_symm hac) (heq_symm hbd)⟩)
    sets := Set.range setOfK
  }
  let cN_tm : ℕ → M := fun k => mkQ ⟨.cN k, rfl⟩
  let cS_tm : ℕ → 𝔐.sets := fun k => ⟨setOfK k, k, rfl⟩
  have hgeval : ∀ (ρt : ℕ → ClosedGTerm) (t : GTerm),
      GEvalT 𝔐 cN_tm (fun i => mkQ (ρt i)) t =
        mkQ ⟨t.substAll (fun i => (ρt i).1), gterm_substAll_isClosed (fun i => (ρt i).2) t⟩ := by
    intro ρt t
    induction t with
    | zero | one | var _ | cN _ => rfl
    | add s t ihs iht =>
      change 𝔐.add (GEvalT 𝔐 cN_tm _ s) (GEvalT 𝔐 cN_tm _ t) = _
      rw [ihs, iht]; rfl
    | mul s t ihs iht =>
      change 𝔐.mul (GEvalT 𝔐 cN_tm _ s) (GEvalT 𝔐 cN_tm _ t) = _
      rw [ihs, iht]; rfl
  have htruth : ∀ (φ : GFormula) (ρt : ℕ → ClosedGTerm) (σk : ℕ → ℕ),
      (sfEnc true (encGForm (φ.substAll (fun i => (ρt i).1) (fun i => .cS (σk i)))) ∈ H.β →
        GSat 𝔐 cN_tm cS_tm φ (fun i => mkQ (ρt i)) (fun i => cS_tm (σk i))) ∧
      (sfEnc false (encGForm (φ.substAll (fun i => (ρt i).1) (fun i => .cS (σk i)))) ∈ H.β →
        ¬ GSat 𝔐 cN_tm cS_tm φ (fun i => mkQ (ρt i)) (fun i => cS_tm (σk i))) := by
    intro φ
    induction φ with
    | falsum =>
      intro ρt σk
      exact ⟨fun h => False.elim (H.no_falsum h), fun _ h => h⟩
    | eq s t =>
      intro ρt σk
      simp only [GFormula.substAll, GSat, hgeval]
      exact ⟨fun h => Quotient.sound h, fun hf heq => H.cons _ ⟨Quotient.exact heq, hf⟩⟩
    | lt s t =>
      intro ρt σk
      simp only [GFormula.substAll, GSat, hgeval]
      exact ⟨fun h => h, fun hf h => H.cons _ ⟨h, hf⟩⟩
    | mem t X =>
      intro ρt σk
      cases X with
      | var i =>
        simp only [GFormula.substAll, GSat, GEvalS, hgeval]
        exact ⟨fun h => h, fun hf h => H.cons _ ⟨h, hf⟩⟩
      | cS k =>
        simp only [GFormula.substAll, GSat, GEvalS, hgeval]
        exact ⟨fun h => h, fun hf h => H.cons _ ⟨h, hf⟩⟩
    | imp φ ψ ihφ ihψ =>
      intro ρt σk
      simp only [GFormula.substAll, GSat]
      constructor
      · intro h hφ
        rcases H.imp_t _ _ h with hf | ht
        · exact False.elim ((ihφ ρt σk).2 hf hφ)
        · exact (ihψ ρt σk).1 ht
      · intro hf himp
        obtain ⟨htφ, hfψ⟩ := H.imp_f _ _ hf
        exact (ihψ ρt σk).2 hfψ (himp ((ihφ ρt σk).1 htφ))
    | allN i φ ih =>
      intro ρt σk
      have hsub : ∀ (u : ClosedGTerm),
          (φ.substAll (Function.update (fun j => (ρt j).1) i (.var i)) (fun j => .cS (σk j))).substN i u.1 =
          φ.substAll (fun j => (Function.update ρt i u j).1) (fun j => .cS (σk j)) := by
        intro u
        rw [gform_substAll_substN (fun j _ => gterm_substN_of_isClosed (ρt j).2 i u.1)]
        congr 1; funext j; by_cases hji : j = i <;> simp [hji]
      have hupd : ∀ (u : ClosedGTerm),
          Function.update (fun j => mkQ (ρt j)) i (mkQ u) = fun j => mkQ (Function.update ρt i u j) := by
        intro u; funext j; by_cases hji : j = i <;> simp [hji]
      constructor
      · intro ht m
        obtain ⟨u, rfl⟩ := Quotient.exists_rep m
        have h1 := H.allN_t i _ ht u
        rw [hsub u] at h1
        rw [hupd u]
        exact (ih (Function.update ρt i u) σk).1 h1
      · intro hf hall
        obtain ⟨w, hw⟩ := H.allN_f i _ hf
        let u : ClosedGTerm := ⟨.cN w, rfl⟩
        rw [hsub u] at hw
        have hsat := hall (mkQ u)
        rw [hupd u] at hsat
        exact (ih (Function.update ρt i u) σk).2 hw hsat
    | allS i φ ih =>
      intro ρt σk
      have hsub : ∀ (k : ℕ),
          (φ.substAll (fun j => (ρt j).1) (Function.update (fun j => .cS (σk j)) i (.var i))).substS i (.cS k) =
          φ.substAll (fun j => (ρt j).1) (fun j => .cS (Function.update σk i k j)) := by
        intro k
        rw [gform_substAll_substS (fun j _ => by simp)]
        congr 1; funext j; by_cases hji : j = i <;> simp [hji]
      have hupd : ∀ (k : ℕ),
          Function.update (fun j => cS_tm (σk j)) i (cS_tm k) = fun j => cS_tm (Function.update σk i k j) := by
        intro k; funext j; by_cases hji : j = i <;> simp [hji]
      constructor
      · intro ht X
        obtain ⟨k, hk⟩ := X.2
        have hXeq : X = cS_tm k := Subtype.ext hk.symm
        rw [hXeq, hupd k]
        have h1 := H.allS_t i _ ht k
        rw [hsub k] at h1
        exact (ih ρt (Function.update σk i k)).1 h1
      · intro hf hall
        obtain ⟨w, hw⟩ := H.allS_f i _ hf
        rw [hsub w] at hw
        have hsat := hall (cS_tm w)
        rw [hupd w] at hsat
        exact (ih ρt (Function.update σk i w)).2 hw hsat
  let ρ0 : ℕ → ClosedGTerm := fun _ => ⟨.zero, rfl⟩
  let σ0 : ℕ → ℕ := fun _ => 0
  have hax_sat : ∀ s, GSat 𝔐 cN_tm cS_tm (z2Axiom s) (fun i => mkQ (ρ0 i)) (fun i => cS_tm (σ0 i)) := by
    intro s
    have hmem : sfEnc true (encGForm ((z2Axiom s).substAll (fun i => (ρ0 i).1) (fun i => .cS (σ0 i)))) ∈ H.β := by
      rw [gform_substAll_z2Axiom]; exact H.mem_ax s
    exact (htruth (z2Axiom s) ρ0 σ0).1 hmem
  have hM_Z2 : 𝔐.IsZ2Model := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; exact hax_sat 7 n
    · intro m n h1; exact hax_sat 8 m n h1
    · intro m; exact hax_sat 9 m
    · intro m n; exact hax_sat 10 m n
    · intro m; exact hax_sat 11 m
    · intro m n; exact hax_sat 12 m n
    · intro m; exact hax_sat 13 m
    · intro m n
      constructor
      · intro h1; by_cases hlt : 𝔐.lt m n
        · exact Or.inl hlt
        · exact Or.inr (hax_sat 14 m n h1 hlt)
      · rintro (h1 | h1)
        · exact hax_sat 15 m n h1
        · exact hax_sat 16 m n h1
    · intro X hX h0 hstep n
      exact hax_sat 17 ⟨X, hX⟩ h0 hstep n
    · intro φ i ρ σ
      have hof : ofGFormula (toGFormula φ) = φ := by
        have hterm : ∀ t : NTerm, ofGTerm (toGTerm t) = t := by
          intro t; induction t with
          | var _ | zero | one => rfl
          | add _ _ ih1 ih2 => simp [toGTerm, ofGTerm, ih1, ih2]
          | mul _ _ ih1 ih2 => simp [toGTerm, ofGTerm, ih1, ih2]
        induction φ with
        | eq _ _ | lt _ _ | mem _ _ => simp [toGFormula, ofGFormula, hterm]
        | falsum => rfl
        | imp _ _ ih1 ih2 => simp [toGFormula, ofGFormula, ih1, ih2]
        | allN _ _ ih | allS _ _ ih => simp [toGFormula, ofGFormula, ih]
      let s := fixedZ2Axioms.length + Nat.pair (encGForm (toGFormula φ)) i
      have hax : z2Axiom s = compAxiom φ i := by
        unfold z2Axiom
        have hnotlt : ¬ s < fixedZ2Axioms.length := by omega
        have hsub : s - fixedZ2Axioms.length = Nat.pair (encGForm (toGFormula φ)) i := by omega
        simp [hnotlt, hsub, Nat.unpair_pair, decGForm_encGForm, hof]
      have hsat := hax_sat s
      rw [hax] at hsat
      unfold compAxiom at hsat
      set g := toGFormula φ
      have h1 := gsat_of_closeS 𝔐 cN_tm cS_tm g.maxSVar _ _ _ hsat
        (fun j => if j < g.maxSVar then σ j else cS_tm (σ0 j)) (fun j hj => by simp [Nat.not_lt.mpr hj])
      have h2 := gsat_of_closeN 𝔐 cN_tm cS_tm (max g.maxNVar (i + 1)) _ _ _ h1
        (fun j => if j < max g.maxNVar (i + 1) then ρ j else mkQ (ρ0 j)) (fun j hj => by simp [Nat.not_lt.mpr hj])
      have hex : ∃ X : 𝔐.sets, ∀ m : M,
          m ∈ X.1 ↔ GSat 𝔐 cN_tm cS_tm g
            (Function.update (fun j => if j < max g.maxNVar (i + 1) then ρ j else mkQ (ρ0 j)) i m)
            (fun j => if j < g.maxSVar then σ j else cS_tm (σ0 j)) := by
        by_contra hnone
        push Not at hnone
        refine h2 fun X hall => ?_
        obtain ⟨m, hm⟩ := hnone X
        have hm' := hall m
        rw [gsat_gfIff, GSat, GEvalT, GEvalS] at hm'
        simp only [Function.update_self] at hm'
        rw [gsat_update_σ_of_le 𝔐 (le_refl g.maxSVar)] at hm'
        tauto
      obtain ⟨X, hX⟩ := hex
      refine ⟨X.1, X.2, fun m => ?_⟩
      rw [hX m]
      have hρeq : GSat 𝔐 cN_tm cS_tm g
          (Function.update (fun j => if j < max g.maxNVar (i + 1) then ρ j else mkQ (ρ0 j)) i m)
          (fun j => if j < g.maxSVar then σ j else cS_tm (σ0 j)) ↔
          GSat 𝔐 cN_tm cS_tm g (Function.update ρ i m) σ := by
        rw [gsat_agree_ρ 𝔐 cN_tm cS_tm (ρ₂ := Function.update ρ i m) (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp
          · have hlt : j < max g.maxNVar (i + 1) := lt_of_lt_of_le hj (le_max_left ..)
            rw [Function.update_of_ne hji, Function.update_of_ne hji, if_pos hlt])]
        exact gsat_agree_σ 𝔐 cN_tm cS_tm _ (fun j hj => by simp [hj])
      rw [hρeq, gsat_toGFormula]
  refine ⟨M, 𝔐, cN_tm, cS_tm, fun i => mkQ (ρ0 i), fun i => cS_tm (σ0 i), hM_Z2, ?_⟩
  have hmem : sfEnc false (encGForm (f0.substAll (fun i => (ρ0 i).1) (fun i => .cS (σ0 i)))) ∈ H.β := by
    rw [hclosed]; exact H.mem_f0
  exact (htruth f0 ρ0 σ0).2 hmem

lemma tableau_complete (ψ : Formula) (hZ2 : Z2Proves ψ) :
    ∃ d : ℕ, closedByDepth (encGForm (gfCloseAll (toGFormula ψ))) d = true := by
  by_contra hno
  push Not at hno
  obtain ⟨H⟩ := exists_hintikka_of_not_closed hno
  obtain ⟨M, 𝔐, cN, cS, ρ, σ, hM_Z2, hnot⟩ :=
    model_of_hintikka H (gform_substAll_gfCloseAll (toGFormula ψ))
  apply hnot
  rw [gsat_gfCloseAll]
  intro ρ' σ'
  rw [gsat_toGFormula]
  exact hZ2 M 𝔐 hM_Z2 ρ' σ'

end WpPTO.S3


namespace WpPTO.S4

open OMA.S_wp_proof_theoretic_ordinal

/-! ### Self-contained test harness mirroring `s3`'s `encGForm`/`decGForm` interface
(When assembled into the final file, these come directly from `s3`.) -/

def encNTermCode : NTerm → ℕ
  | .zero => 0
  | .one => 1
  | .var i => 2 + 4 * i
  | .add s t => 4 + 4 * Nat.pair (encNTermCode s) (encNTermCode t)
  | .mul s t => 5 + 4 * Nat.pair (encNTermCode s) (encNTermCode t)

def encArithCode : Formula → ℕ
  | .falsum => 0
  | .eq s t => 1 + 6 * Nat.pair (encNTermCode s) (encNTermCode t)
  | .lt s t => 2 + 6 * Nat.pair (encNTermCode s) (encNTermCode t)
  | .mem t X => 3 + 6 * Nat.pair (encNTermCode t) (2 * X)
  | .imp φ ψ => 4 + 6 * Nat.pair (encArithCode φ) (encArithCode ψ)
  | .allN i φ => 5 + 6 * Nat.pair i (encArithCode φ)
  | .allS i φ => 6 + 6 * Nat.pair i (encArithCode φ)

/-! ### Part 4: Evaluation game, Kleene-Brouwer tree, and `z2Ordinal < omega1CK` -/

/-! #### 4.1 Environment lookup, term evaluation, and worklist-based `Primrec` game checker -/

def lookupEnv (env : List ℕ) (v : ℕ) : ℕ :=
  env.foldr (fun entry acc => if (Nat.unpair entry).1 = v then (Nat.unpair entry).2 else acc) 0

def evalTermCode (env : List ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let r := (n + 2) % 4
    let q := (n + 2) / 4
    if r = 2 then lookupEnv env q
    else if r = 3 then 0
    else
      let p := Nat.unpair (q - 1)
      if r = 0 then evalTermCode env p.1 + evalTermCode env p.2
      else evalTermCode env p.1 * evalTermCode env p.2
termination_by n => n
decreasing_by
  all_goals
    first
    | exact lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
    | exact lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

def pushPath (step path : ℕ) : ℕ :=
  Nat.pair step path + 1

/-- One worklist item: `Nat.pair (Nat.pair fc path) (Nat.pair (if pol then 1 else 0) (Encodable.encode env))`.
Actually we can keep `State := ℕ × List ℕ × ℕ × Bool` directly since `Primcodable` has products and lists! -/
abbrev EvalState := ℕ × List ℕ × ℕ × Bool

def expandEvalState (s : List ℕ) (i : ℕ) (st : EvalState) : Option (List EvalState) :=
  let fc := st.1
  let env := st.2.1
  let path := st.2.2.1
  let pol := st.2.2.2
  if fc = 0 then
    if pol then none else some []
  else
    let tag := (fc - 1) % 6
    let p := Nat.unpair ((fc - 1) / 6)
    if tag = 0 then
      let v := decide (evalTermCode env p.1 = evalTermCode env p.2)
      if v = pol then some [] else none
    else if tag = 1 then
      let v := decide (evalTermCode env p.1 < evalTermCode env p.2)
      if v = pol then some [] else none
    else if tag = 3 then
      if pol then
        let key := Nat.pair (i + 1) path
        match s[key]? with
        | none => some []
        | some entry =>
          let choice := (Nat.unpair entry).2
          if choice % 2 = 0 then some [(p.1, env, pushPath 0 path, false)]
          else some [(p.2, env, pushPath 1 path, true)]
      else
        some [(p.1, env, pushPath 0 path, true), (p.2, env, pushPath 1 path, false)]
    else if tag = 4 then
      if pol then
        some ((List.range s.length).map fun n =>
          (p.2, Nat.pair p.1 n :: env, pushPath n path, true))
      else
        let key := Nat.pair (i + 1) path
        match s[key]? with
        | none => some []
        | some entry =>
          let n := (Nat.unpair entry).2
          some [(p.2, Nat.pair p.1 n :: env, pushPath 0 path, false)]
    else none

def stepWorklist (s : List ℕ) (i : ℕ) (w : Option (List EvalState)) : Option (List EvalState) :=
  match w with
  | none => none
  | some l =>
    l.foldl (fun acc st =>
      match acc with
      | none => none
      | some out =>
        match expandEvalState s i st with
        | none => none
        | some res => some (out ++ res)) (some [])

def iterWorklist (s : List ℕ) (i : ℕ) : ℕ → Option (List EvalState) → Option (List EvalState)
  | 0, w => w
  | k + 1, w => stepWorklist s i (iterWorklist s i k w)

def runEvalCode (s : List ℕ) (i fc : ℕ) (env : List ℕ) : Bool :=
  match iterWorklist s i (fc + 1) (some [(fc, env, 0, true)]) with
  | some [] => true
  | _ => false

def inTreeCode (fc : ℕ) (s : List ℕ) : Bool :=
  (List.range s.length).foldl (fun acc i =>
    acc &&
    if i + 1 < s.length then
      let aNext := (Nat.unpair (s.getD (i + 1) 0)).1
      let aCur := (Nat.unpair (s.getD i 0)).1
      runEvalCode s i fc [Nat.pair 0 aNext, Nat.pair 1 aCur]
    else true) true

/-! #### 4.2 Direct recursive `evalCheck` on arithmetical `Formula` and equivalence with `runEvalCode` -/

def evalCheck (s : List ℕ) (i : ℕ) : Formula → List ℕ → ℕ → Bool → Bool
  | .falsum, _, _, pol => !pol
  | .eq t₁ t₂, env, _, pol =>
    decide (standardModel.evalT (lookupEnv env) t₁ = standardModel.evalT (lookupEnv env) t₂) == pol
  | .lt t₁ t₂, env, _, pol =>
    decide (standardModel.evalT (lookupEnv env) t₁ < standardModel.evalT (lookupEnv env) t₂) == pol
  | .mem _ _, _, _, _ => false
  | .allS _ _, _, _, _ => false
  | .imp α β, env, path, pol =>
    if pol then
      let key := Nat.pair (i + 1) path
      match s[key]? with
      | none => true
      | some entry =>
        if (Nat.unpair entry).2 % 2 = 0 then evalCheck s i α env (pushPath 0 path) false
        else evalCheck s i β env (pushPath 1 path) true
    else
      evalCheck s i α env (pushPath 0 path) true && evalCheck s i β env (pushPath 1 path) false
  | .allN v α, env, path, pol =>
    if pol then
      (List.range s.length).all fun n =>
        evalCheck s i α (Nat.pair v n :: env) (pushPath n path) true
    else
      let key := Nat.pair (i + 1) path
      match s[key]? with
      | none => true
      | some entry =>
        let n := (Nat.unpair entry).2
        evalCheck s i α (Nat.pair v n :: env) (pushPath 0 path) false

/-! #### 4.3 Kleene-Brouwer ordering on `List ℕ` -/

def kbLtBool : List ℕ → List ℕ → Bool
  | [], _ => false
  | _ :: _, [] => true
  | a :: as, b :: bs =>
    if a < b then true
    else if a = b then kbLtBool as bs
    else false

def kbLt (s t : List ℕ) : Prop := kbLtBool s t = true

/-! #### 4.4 Equivalence proofs (`evalTermCode`, `runEvalCode ↔ evalCheck`) -/

lemma lookupEnv_nil (v : ℕ) : lookupEnv [] v = 0 := rfl

lemma lookupEnv_cons (v val : ℕ) (env : List ℕ) (j : ℕ) :
    lookupEnv (Nat.pair v val :: env) j = Function.update (lookupEnv env) v val j := by
  unfold lookupEnv
  simp only [List.foldr_cons, Nat.unpair_pair]
  by_cases h : v = j
  · subst h; simp
  · simp [h, Function.update_of_ne (Ne.symm h)]

lemma lookupEnv_pair01 (b a : ℕ) :
    lookupEnv [Nat.pair 0 b, Nat.pair 1 a] = Function.update (Function.update (fun _ => 0) 0 b) 1 a := by
  funext j
  rw [lookupEnv_cons]
  by_cases h0 : j = 0
  · subst h0; simp
  · rw [Function.update_of_ne h0, lookupEnv_cons]
    by_cases h1 : j = 1
    · subst h1; simp
    · simp [lookupEnv, h0, h1]

lemma evalTermCode_encNTermCode (env : List ℕ) (t : NTerm) :
    evalTermCode env (encNTermCode t) = standardModel.evalT (lookupEnv env) t := by
  induction t with
  | zero => simp [encNTermCode, evalTermCode, HenkinModel.evalT, standardModel]
  | one => simp [encNTermCode, evalTermCode, HenkinModel.evalT, standardModel]
  | var i =>
    have h4 : 2 + 4 * i = (4 * i) + 2 := by omega
    rw [encNTermCode, h4, evalTermCode]
    have hm : (4 * i + 2) % 4 = 2 := by omega
    have hd : (4 * i + 2) / 4 = i := by omega
    simp [hm, hd, HenkinModel.evalT]
  | add s t ihs iht =>
    set k := Nat.pair (encNTermCode s) (encNTermCode t)
    have h4 : 4 + 4 * k = (4 * k + 2) + 2 := by omega
    rw [encNTermCode, h4, evalTermCode]
    have hm : (4 * k + 2 + 2) % 4 = 0 := by omega
    have hd : (4 * k + 2 + 2) / 4 - 1 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, ihs, iht, HenkinModel.evalT, standardModel]
  | mul s t ihs iht =>
    set k := Nat.pair (encNTermCode s) (encNTermCode t)
    have h4 : 5 + 4 * k = (4 * k + 3) + 2 := by omega
    rw [encNTermCode, h4, evalTermCode]
    have hm : (4 * k + 3 + 2) % 4 = 1 := by omega
    have hd : (4 * k + 3 + 2) / 4 - 1 = k := by omega
    simp [hm, hd, k, Nat.unpair_pair, ihs, iht, HenkinModel.evalT, standardModel]

lemma stepWorklist_nil (s : List ℕ) (i : ℕ) : stepWorklist s i (some []) = some [] := rfl
lemma stepWorklist_none (s : List ℕ) (i : ℕ) : stepWorklist s i none = none := rfl

lemma iterWorklist_nil (s : List ℕ) (i k : ℕ) : iterWorklist s i k (some []) = some [] := by
  induction k with | zero => rfl | succ k ih => simp [iterWorklist, ih, stepWorklist_nil]

lemma iterWorklist_none (s : List ℕ) (i k : ℕ) : iterWorklist s i k none = none := by
  induction k with | zero => rfl | succ k ih => simp [iterWorklist, ih, stepWorklist_none]

lemma iterWorklist_succ_left (s : List ℕ) (i k : ℕ) (w : Option (List EvalState)) :
    iterWorklist s i (k + 1) w = iterWorklist s i k (stepWorklist s i w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change stepWorklist s i (iterWorklist s i (k + 1) w) = stepWorklist s i (iterWorklist s i k (stepWorklist s i w))
    rw [ih]

lemma stepWorklist_append (s : List ℕ) (i : ℕ) (l₁ l₂ : List EvalState) :
    stepWorklist s i (some (l₁ ++ l₂)) =
      match stepWorklist s i (some l₁), stepWorklist s i (some l₂) with
      | some r₁, some r₂ => some (r₁ ++ r₂)
      | _, _ => none := by
  have hfold : ∀ (l : List EvalState) (init : List EvalState),
      l.foldl (fun acc st => match acc with
        | none => none
        | some out => match expandEvalState s i st with | none => none | some res => some (out ++ res)) (some init) =
      match l.foldl (fun acc st => match acc with
        | none => none
        | some out => match expandEvalState s i st with | none => none | some res => some (out ++ res)) (some []) with
      | none => none
      | some r => some (init ++ r) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      cases hex : expandEvalState s i a with
      | none =>
        have hnone : ∀ (m : List EvalState),
            m.foldl (fun acc st => match acc with
              | none => none
              | some out => match expandEvalState s i st with | none => none | some res => some (out ++ res)) none = none := by
          intro m; induction m with | nil => rfl | cons _ _ ihm => exact ihm
        simp [hnone]
      | some res =>
        rw [ih (init ++ res), ih ([] ++ res)]
        cases hrest : t.foldl _ (some []) with
        | none => rfl
        | some r => simp [List.append_assoc]
  dsimp only [stepWorklist]
  rw [List.foldl_append]
  cases h1 : l₁.foldl _ (some []) with
  | none =>
    have hnone : ∀ (m : List EvalState),
        m.foldl (fun acc st => match acc with
          | none => none
          | some out => match expandEvalState s i st with | none => none | some res => some (out ++ res)) none = none := by
      intro m; induction m with | nil => rfl | cons _ _ ihm => exact ihm
    simp [hnone]
  | some r₁ =>
    rw [hfold l₂ r₁]
    cases h2 : l₂.foldl _ (some []) <;> rfl

lemma iterWorklist_append_eq_nil (s : List ℕ) (i k : ℕ) (l₁ l₂ : List EvalState) :
    iterWorklist s i k (some (l₁ ++ l₂)) = some [] ↔
      iterWorklist s i k (some l₁) = some [] ∧ iterWorklist s i k (some l₂) = some [] := by
  induction k generalizing l₁ l₂ with
  | zero => simp [iterWorklist]
  | succ k ih =>
    rw [iterWorklist_succ_left, iterWorklist_succ_left, iterWorklist_succ_left, stepWorklist_append]
    cases h1 : stepWorklist s i (some l₁) with
    | none => simp [iterWorklist_none]
    | some r₁ =>
      cases h2 : stepWorklist s i (some l₂) with
      | none => simp [iterWorklist_none]
      | some r₂ => exact ih r₁ r₂

lemma iterWorklist_all_eq_nil (s : List ℕ) (i k : ℕ) (l : List EvalState) :
    iterWorklist s i k (some l) = some [] ↔ ∀ st ∈ l, iterWorklist s i k (some [st]) = some [] := by
  induction l with
  | nil => simp [iterWorklist_nil]
  | cons a t ih =>
    change iterWorklist s i k (some ([a] ++ t)) = some [] ↔ _
    rw [iterWorklist_append_eq_nil, ih]
    simp

lemma iterWorklist_single_iff_evalCheck (s : List ℕ) (i : ℕ) (φ : Formula) (harith : φ.IsArithmetical) :
    ∀ (k : ℕ), encArithCode φ < k → ∀ (env : List ℕ) (path : ℕ) (pol : Bool),
      (iterWorklist s i k (some [(encArithCode φ, env, path, pol)]) = some []) ↔
        evalCheck s i φ env path pol = true := by
  induction φ with
  | mem _ _ => exact False.elim harith
  | allS _ _ _ => exact False.elim harith
  | falsum =>
    intro k hk env path pol
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [iterWorklist_succ_left]
    cases pol <;> simp [stepWorklist, expandEvalState, encArithCode, iterWorklist_nil, iterWorklist_none, evalCheck]
  | eq t₁ t₂ =>
    intro k hk env path pol
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [iterWorklist_succ_left]
    have hne : encArithCode (.eq t₁ t₂) ≠ 0 := by simp [encArithCode]
    have htag : (encArithCode (.eq t₁ t₂) - 1) % 6 = 0 := by simp [encArithCode]
    have hdiv : (encArithCode (.eq t₁ t₂) - 1) / 6 = Nat.pair (encNTermCode t₁) (encNTermCode t₂) := by
      simp [encArithCode]
    simp only [stepWorklist, List.foldl_cons, List.foldl_nil, expandEvalState, hne, ↓reduceIte,
      htag, hdiv, Nat.unpair_pair, evalTermCode_encNTermCode, evalCheck, beq_iff_eq]
    split_ifs with heq
    · simp [iterWorklist_nil, heq]
    · simp [iterWorklist_none, heq]
  | lt t₁ t₂ =>
    intro k hk env path pol
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [iterWorklist_succ_left]
    have hne : encArithCode (.lt t₁ t₂) ≠ 0 := by simp [encArithCode]
    have htag : (encArithCode (.lt t₁ t₂) - 1) % 6 = 1 := by simp [encArithCode]
    have hdiv : (encArithCode (.lt t₁ t₂) - 1) / 6 = Nat.pair (encNTermCode t₁) (encNTermCode t₂) := by
      simp [encArithCode]; omega
    simp only [stepWorklist, List.foldl_cons, List.foldl_nil, expandEvalState, hne, ↓reduceIte,
      htag, hdiv, Nat.unpair_pair, evalTermCode_encNTermCode, evalCheck, beq_iff_eq,
      (by decide : ¬ (1 : ℕ) = 0)]
    split_ifs with heq
    · simp [iterWorklist_nil, heq]
    · simp [iterWorklist_none, heq]
  | imp α β ihα ihβ =>
    intro k hk env path pol
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hα_lt : encArithCode α < k' := by
      have h1 : encArithCode α ≤ Nat.pair (encArithCode α) (encArithCode β) := Nat.left_le_pair ..
      simp only [encArithCode] at hk; omega
    have hβ_lt : encArithCode β < k' := by
      have h1 : encArithCode β ≤ Nat.pair (encArithCode α) (encArithCode β) := Nat.right_le_pair ..
      simp only [encArithCode] at hk; omega
    rw [iterWorklist_succ_left]
    have hne : encArithCode (.imp α β) ≠ 0 := by simp [encArithCode]
    have htag : (encArithCode (.imp α β) - 1) % 6 = 3 := by simp [encArithCode]
    have hdiv : (encArithCode (.imp α β) - 1) / 6 = Nat.pair (encArithCode α) (encArithCode β) := by
      simp [encArithCode]; omega
    simp only [stepWorklist, List.foldl_cons, List.foldl_nil, expandEvalState, hne, ↓reduceIte,
      htag, hdiv, Nat.unpair_pair, (by decide : ¬ (3 : ℕ) = 0), (by decide : ¬ (3 : ℕ) = 1),
      evalCheck, List.nil_append]
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      rw [show [(encArithCode α, env, pushPath 0 path, true), (encArithCode β, env, pushPath 1 path, false)] =
          [(encArithCode α, env, pushPath 0 path, true)] ++ [(encArithCode β, env, pushPath 1 path, false)] from rfl,
          iterWorklist_append_eq_nil, ihα harith.1 k' hα_lt, ihβ harith.2 k' hβ_lt]
    · simp only [↓reduceIte]
      cases hget : s[Nat.pair (i + 1) path]? with
      | none => simp [iterWorklist_nil]
      | some entry =>
        by_cases hev : (Nat.unpair entry).2 % 2 = 0
        · simp only [hev, ↓reduceIte]; exact ihα harith.1 k' hα_lt env (pushPath 0 path) false
        · simp only [hev, ↓reduceIte]; exact ihβ harith.2 k' hβ_lt env (pushPath 1 path) true
  | allN v α ihα =>
    intro k hk env path pol
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hα_lt : encArithCode α < k' := by
      have h1 : encArithCode α ≤ Nat.pair v (encArithCode α) := Nat.right_le_pair ..
      simp only [encArithCode] at hk; omega
    rw [iterWorklist_succ_left]
    have hne : encArithCode (.allN v α) ≠ 0 := by simp [encArithCode]
    have htag : (encArithCode (.allN v α) - 1) % 6 = 4 := by simp [encArithCode]
    have hdiv : (encArithCode (.allN v α) - 1) / 6 = Nat.pair v (encArithCode α) := by
      simp [encArithCode]; omega
    simp only [stepWorklist, List.foldl_cons, List.foldl_nil, expandEvalState, hne, ↓reduceIte,
      htag, hdiv, Nat.unpair_pair, (by decide : ¬ (4 : ℕ) = 0), (by decide : ¬ (4 : ℕ) = 1),
      (by decide : ¬ (4 : ℕ) = 3), evalCheck, List.nil_append]
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hget : s[Nat.pair (i + 1) path]? with
      | none => simp [iterWorklist_nil]
      | some entry => exact ihα harith k' hα_lt _ (pushPath 0 path) false
    · simp only [↓reduceIte]
      rw [iterWorklist_all_eq_nil, List.all_eq_true]
      constructor
      · intro h n hn
        exact (ihα harith k' hα_lt (Nat.pair v n :: env) (pushPath n path) true).mp
          (h _ (List.mem_map_of_mem hn))
      · intro h st hst
        simp only [List.mem_map] at hst
        obtain ⟨n, hn, rfl⟩ := hst
        exact (ihα harith k' hα_lt (Nat.pair v n :: env) (pushPath n path) true).mpr (h n hn)

lemma runEvalCode_iff_evalCheck (s : List ℕ) (i : ℕ) {φ : Formula} (harith : φ.IsArithmetical)
    (env : List ℕ) :
    runEvalCode s i (encArithCode φ) env = true ↔ evalCheck s i φ env 0 true = true := by
  unfold runEvalCode
  have h := iterWorklist_single_iff_evalCheck s i φ harith (encArithCode φ + 1) (Nat.lt_succ_self _) env 0 true
  rw [← h]
  cases iterWorklist s i (encArithCode φ + 1) (some [(encArithCode φ, env, 0, true)]) with
  | none => simp
  | some l => cases l <;> simp

lemma inTreeCode_iff {φ : Formula} (harith : φ.IsArithmetical) (s : List ℕ) :
    inTreeCode (encArithCode φ) s = true ↔
      ∀ i : ℕ, i + 1 < s.length →
        evalCheck s i φ [Nat.pair 0 (Nat.unpair (s.getD (i + 1) 0)).1,
                         Nat.pair 1 (Nat.unpair (s.getD i 0)).1] 0 true = true := by
  have hfold_and : ∀ (l : List ℕ) (p : ℕ → Bool) (init : Bool),
      l.foldl (fun acc x => acc && p x) init = true ↔ init = true ∧ ∀ x ∈ l, p x = true := by
    intro l p init
    induction l generalizing init with
    | nil => simp
    | cons a t ih =>
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto
  unfold inTreeCode
  rw [hfold_and]
  simp only [true_and, List.mem_range]
  constructor
  · intro h i hi
    have h1 := h i (by omega)
    simp only [hi, ↓reduceIte] at h1
    exact (runEvalCode_iff_evalCheck s i harith _).mp h1
  · intro h i hi
    by_cases h1 : i + 1 < s.length
    · simp only [h1, ↓reduceIte]
      exact (runEvalCode_iff_evalCheck s i harith _).mpr (h i h1)
    · simp [h1]

/-! #### 4.5 Prefix-closedness, game soundness (no infinite branch), and Skolem completeness -/

lemma evalCheck_prefix {s t : List ℕ} (hpre : s <+: t) (i : ℕ) (φ : Formula) (harith : φ.IsArithmetical) :
    ∀ (env : List ℕ) (path : ℕ) (pol : Bool),
      evalCheck t i φ env path pol = true → evalCheck s i φ env path pol = true := by
  obtain ⟨tail, rfl⟩ := hpre
  induction φ with
  | mem _ _ => exact False.elim harith
  | allS _ _ _ => exact False.elim harith
  | falsum | eq _ _ | lt _ _ => intro env path pol h; exact h
  | imp α β ihα ihβ =>
    intro env path pol h
    cases pol
    · simp only [evalCheck, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
      exact ⟨ihα harith.1 _ _ _ h.1, ihβ harith.2 _ _ _ h.2⟩
    · simp only [evalCheck, ↓reduceIte] at h ⊢
      cases hs : s[Nat.pair (i + 1) path]? with
      | none => rfl
      | some entry =>
        have hlt : Nat.pair (i + 1) path < s.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hs; cases hs
        have ht : (s ++ tail)[Nat.pair (i + 1) path]? = some entry := by
          rw [List.getElem?_append_left hlt, hs]
        rw [ht] at h
        dsimp only at h ⊢
        split_ifs at h ⊢
        · exact ihα harith.1 _ _ _ h
        · exact ihβ harith.2 _ _ _ h
  | allN v α ihα =>
    intro env path pol h
    cases pol
    · simp only [evalCheck, Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases hs : s[Nat.pair (i + 1) path]? with
      | none => rfl
      | some entry =>
        have hlt : Nat.pair (i + 1) path < s.length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hs; cases hs
        have ht : (s ++ tail)[Nat.pair (i + 1) path]? = some entry := by
          rw [List.getElem?_append_left hlt, hs]
        rw [ht] at h
        exact ihα harith _ _ _ h
    · simp only [evalCheck, ↓reduceIte, List.all_eq_true, List.mem_range] at h ⊢
      intro n hn
      exact ihα harith _ _ _ (h n (by simp; omega))

lemma inTreeCode_prefix {φ : Formula} (harith : φ.IsArithmetical) {s t : List ℕ}
    (hpre : s <+: t) (ht : inTreeCode (encArithCode φ) t = true) :
    inTreeCode (encArithCode φ) s = true := by
  rw [inTreeCode_iff harith] at ht ⊢
  obtain ⟨tail, rfl⟩ := hpre
  intro i hi
  have h1 := ht i (by simp; omega)
  have hget1 : (s ++ tail).getD (i + 1) 0 = s.getD (i + 1) 0 := by
    simp [List.getD, List.getElem?_append_left hi]
  have hget0 : (s ++ tail).getD i 0 = s.getD i 0 := by
    simp [List.getD, List.getElem?_append_left (by omega : i < s.length)]
  rw [hget1, hget0] at h1
  exact evalCheck_prefix ⟨tail, rfl⟩ i φ harith _ _ _ h1

lemma evalCheck_sound_of_branch {f : ℕ → ℕ} (i : ℕ) (φ : Formula) (harith : φ.IsArithmetical) :
    ∀ (env : List ℕ) (path : ℕ) (pol : Bool),
      (∀ L : ℕ, evalCheck ((List.range L).map f) i φ env path pol = true) →
      (if pol then standardModel.Sat φ (lookupEnv env) (fun _ => ⟨Set.univ, trivial⟩)
       else ¬ standardModel.Sat φ (lookupEnv env) (fun _ => ⟨Set.univ, trivial⟩)) := by
  induction φ with
  | mem _ _ => exact False.elim harith
  | allS _ _ _ => exact False.elim harith
  | falsum =>
    intro env path pol hall
    have h0 := hall 0
    cases pol <;> simp [evalCheck, HenkinModel.Sat] at h0 ⊢
  | eq t₁ t₂ =>
    intro env path pol hall
    have h0 := hall 0
    cases pol <;> simp [evalCheck, HenkinModel.Sat] at h0 ⊢ <;> exact h0
  | lt t₁ t₂ =>
    intro env path pol hall
    have h0 := hall 0
    cases pol
    · simp only [evalCheck, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, decide_eq_false_iff_not] at h0
      exact h0
    · simp only [evalCheck, ↓reduceIte, beq_iff_eq, decide_eq_true_eq] at h0
      exact h0
  | imp α β ihα ihβ =>
    intro env path pol hall
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, HenkinModel.Sat]
      have hα := ihα harith.1 env (pushPath 0 path) true (fun L => by
        have h := hall L; simp only [evalCheck, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h; exact h.1)
      have hβ := ihβ harith.2 env (pushPath 1 path) false (fun L => by
        have h := hall L; simp only [evalCheck, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h; exact h.2)
      simp only [↓reduceIte, Bool.false_eq_true] at hα hβ
      exact fun himp => hβ (himp hα)
    · simp only [↓reduceIte, HenkinModel.Sat]
      set key := Nat.pair (i + 1) path
      by_cases hev : (Nat.unpair (f key)).2 % 2 = 0
      · have hα := ihα harith.1 env (pushPath 0 path) false (fun L => by
          have h := hall (max L (key + 1))
          have hk : key < max L (key + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
          have hget : ((List.range (max L (key + 1))).map f)[key]? = some (f key) := by
            simp [List.getElem?_map, List.getElem?_range hk]
          simp only [evalCheck, ↓reduceIte, key, hget, hev] at h
          exact evalCheck_prefix (by
            have hle : L ≤ max L (key + 1) := le_max_left ..
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
            rw [hd, List.range_add, List.map_append]
            exact ⟨_, rfl⟩) i α harith.1 _ _ _ h)
        simp only [Bool.false_eq_true, ↓reduceIte] at hα
        exact fun ha => False.elim (hα ha)
      · have hβ := ihβ harith.2 env (pushPath 1 path) true (fun L => by
          have h := hall (max L (key + 1))
          have hk : key < max L (key + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
          have hget : ((List.range (max L (key + 1))).map f)[key]? = some (f key) := by
            simp [List.getElem?_map, List.getElem?_range hk]
          simp only [evalCheck, ↓reduceIte, key, hget, hev] at h
          exact evalCheck_prefix (by
            have hle : L ≤ max L (key + 1) := le_max_left ..
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
            rw [hd, List.range_add, List.map_append]
            exact ⟨_, rfl⟩) i β harith.2 _ _ _ h)
        simp only [↓reduceIte] at hβ
        exact fun _ => hβ
  | allN v α ihα =>
    intro env path pol hall
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, HenkinModel.Sat]
      set key := Nat.pair (i + 1) path
      set n0 := (Nat.unpair (f key)).2
      have hα := ihα harith (Nat.pair v n0 :: env) (pushPath 0 path) false (fun L => by
        have h := hall (max L (key + 1))
        have hk : key < max L (key + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
        have hget : ((List.range (max L (key + 1))).map f)[key]? = some (f key) := by
          simp [List.getElem?_map, List.getElem?_range hk]
        simp only [evalCheck, Bool.false_eq_true, ↓reduceIte, key, hget] at h
        exact evalCheck_prefix (by
          have hle : L ≤ max L (key + 1) := le_max_left ..
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          rw [hd, List.range_add, List.map_append]
          exact ⟨_, rfl⟩) i α harith _ _ _ h)
      simp only [Bool.false_eq_true, ↓reduceIte] at hα
      intro hfor
      apply hα
      have h1 := hfor n0
      have hupd : lookupEnv (Nat.pair v n0 :: env) = Function.update (lookupEnv env) v n0 :=
        funext (lookupEnv_cons v n0 env)
      rwa [hupd]
    · simp only [↓reduceIte, HenkinModel.Sat]
      intro n
      have hα := ihα harith (Nat.pair v n :: env) (pushPath n path) true (fun L => by
        have h := hall (max L (n + 1))
        simp only [evalCheck, ↓reduceIte, List.all_eq_true, List.mem_range, List.length_map, List.length_range] at h
        have hn : n < max L (n + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right ..)
        exact evalCheck_prefix (by
          have hle : L ≤ max L (n + 1) := le_max_left ..
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          rw [hd, List.range_add, List.map_append]
          exact ⟨_, rfl⟩) i α harith _ _ _ (h n hn))
      simp only [↓reduceIte] at hα
      have hupd : lookupEnv (Nat.pair v n :: env) = Function.update (lookupEnv env) v n :=
        funext (lookupEnv_cons v n env)
      rwa [hupd] at hα

lemma no_inf_branch_of_wf {φ : Formula} (harith : φ.IsArithmetical)
    (hwf : WellFounded fun a b : ℕ =>
      standardModel.Sat φ (Function.update (Function.update (fun _ => 0) 0 a) 1 b) (fun _ => ⟨Set.univ, trivial⟩))
    (f : ℕ → ℕ) (hf : ∀ L : ℕ, inTreeCode (encArithCode φ) ((List.range L).map f) = true) : False := by
  have hrel : ∀ i : ℕ,
      standardModel.Sat φ
        (Function.update (Function.update (fun _ => 0) 0 (Nat.unpair (f (i + 1))).1) 1 (Nat.unpair (f i)).1)
        (fun _ => ⟨Set.univ, trivial⟩) := by
    intro i
    have hsat := evalCheck_sound_of_branch (f := f) i φ harith
      [Nat.pair 0 (Nat.unpair (f (i + 1))).1, Nat.pair 1 (Nat.unpair (f i)).1] 0 true (fun L => by
        have h := (inTreeCode_iff harith _).mp (hf (max L (i + 2))) i (by simp)
        have h1 : ((List.range (max L (i + 2))).map f).getD (i + 1) 0 = f (i + 1) := by
          simp [List.getD, List.getElem?_map, List.getElem?_range (by omega : i + 1 < max L (i + 2))]
        have h0 : ((List.range (max L (i + 2))).map f).getD i 0 = f i := by
          simp [List.getD, List.getElem?_map, List.getElem?_range (by omega : i < max L (i + 2))]
        rw [h1, h0] at h
        exact evalCheck_prefix (by
          have hle : L ≤ max L (i + 2) := le_max_left ..
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
          rw [hd, List.range_add, List.map_append]
          exact ⟨_, rfl⟩) i φ harith _ _ _ h)
    simp only [↓reduceIte, lookupEnv_pair01] at hsat
    exact hsat
  have hno : ∀ x : ℕ, ∀ i : ℕ, (Nat.unpair (f i)).1 = x → False := by
    intro x
    refine WellFounded.induction (C := fun x => ∀ i : ℕ, (Nat.unpair (f i)).1 = x → False) hwf x (fun y ih i hi => ?_)
    exact ih (Nat.unpair (f (i + 1))).1 (hi ▸ hrel i) (i + 1) rfl
  exact hno (Nat.unpair (f 0)).1 0 rfl

/-! #### 4.6 Kleene-Brouwer well-order on any prefix-closed tree with no infinite branch -/

lemma kbLt_irrefl (s : List ℕ) : ¬ kbLt s s := by
  unfold kbLt
  induction s with
  | nil => simp [kbLtBool]
  | cons a t ih => simp [kbLtBool, ih]

lemma kbLt_trans {s t u : List ℕ} (h1 : kbLt s t) (h2 : kbLt t u) : kbLt s u := by
  unfold kbLt at *
  induction s generalizing t u with
  | nil => simp [kbLtBool] at h1
  | cons a as ih =>
    cases t with
    | nil => simp [kbLtBool] at h2
    | cons b bs =>
      cases u with
      | nil => simp [kbLtBool]
      | cons c cs =>
        simp only [kbLtBool] at h1 h2 ⊢
        by_cases hab : a < b
        · simp only [hab, ↓reduceIte] at h1
          by_cases hbc : b < c
          · have hac : a < c := lt_trans hab hbc; simp [hac]
          · simp only [hbc, ↓reduceIte] at h2
            by_cases hbeq : b = c
            · subst hbeq; simp [hab]
            · simp [hbeq] at h2
        · simp only [hab, ↓reduceIte] at h1
          by_cases haeq : a = b
          · subst haeq
            simp only [↓reduceIte] at h1
            by_cases hbc : a < c
            · simp [hbc]
            · simp only [hbc, ↓reduceIte] at h2 ⊢
              by_cases hbeq : a = c
              · subst hbeq; simp only [↓reduceIte] at h2 ⊢; exact ih h1 h2
              · simp [hbeq] at h2
          · simp [haeq] at h1

lemma kbLt_trichotomous (s t : List ℕ) : kbLt s t ∨ s = t ∨ kbLt t s := by
  unfold kbLt
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inr (Or.inr (by simp [kbLtBool]))
  | cons a as ih =>
    cases t with
    | nil => exact Or.inl (by simp [kbLtBool])
    | cons b bs =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (by simp [kbLtBool, hab])
      · rcases ih bs with h1 | rfl | h2
        · exact Or.inl (by simp [kbLtBool, h1])
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simp [kbLtBool, h2]))
      · exact Or.inr (Or.inr (by simp [kbLtBool, hba]))

lemma kbLt_append_self (s : List ℕ) (x : ℕ) : kbLt (s ++ [x]) s := by
  unfold kbLt
  induction s with
  | nil => simp [kbLtBool]
  | cons a t ih => simp [kbLtBool, ih]

lemma kbLt_append_left (p s t : List ℕ) : kbLt (p ++ s) (p ++ t) ↔ kbLt s t := by
  unfold kbLt
  induction p with
  | nil => rfl
  | cons a ps ih => simp [kbLtBool, ih]

lemma wf_kb_of_no_inf_branch (T : List ℕ → Prop)
    (hpre : ∀ s t, s <+: t → T t → T s)
    (hnoinf : ∀ f : ℕ → ℕ, ¬ ∀ L : ℕ, T ((List.range L).map f)) :
    WellFounded (fun s t : {l : List ℕ // T l} => kbLt s.1 t.1) := by
  by_contra hnotwf
  let R := fun s t : {l : List ℕ // T l} => kbLt s.1 t.1
  let Bad (p : List ℕ) : Prop := ∃ s : {l : List ℕ // T l}, p <+: s.1 ∧ ¬ Acc R s
  let Inv (p : List ℕ) : Prop := Bad p ∧ ∀ s : {l : List ℕ // T l}, kbLt s.1 p → ¬ p <+: s.1 → Acc R s
  have hInv_nil : Inv [] := by
    have hex : ∃ s : {l : List ℕ // T l}, ¬ Acc R s := by
      by_contra hall; push Not at hall; exact hnotwf ⟨hall⟩
    obtain ⟨s, hs⟩ := hex
    exact ⟨⟨s, List.nil_prefix, hs⟩, fun s _ hnp => False.elim (hnp (List.nil_prefix))⟩
  have hInv_step : ∀ p : List ℕ, Inv p → ∃ a : ℕ, Inv (p ++ [a]) := by
    intro p ⟨⟨s0, hs0_pre, hs0_nacc⟩, hleft⟩
    have hex_a : ∃ a : ℕ, Bad (p ++ [a]) := by
      by_contra hnone
      push Not at hnone
      have hp_eq : s0.1 = p := by
        obtain ⟨tail, htail⟩ := hs0_pre
        cases tail with
        | nil => simpa using htail.symm
        | cons a rest =>
          exact False.elim (hnone a ⟨s0, ⟨rest, by simpa [List.append_assoc] using htail⟩, hs0_nacc⟩)
      apply hs0_nacc
      refine Acc.intro s0 fun t ht => ?_
      have htp : kbLt t.1 p := hp_eq ▸ ht
      by_cases hpt : p <+: t.1
      · obtain ⟨tail, htail⟩ := hpt
        cases tail with
        | nil =>
          have heq : t.1 = p := by simpa using htail.symm
          exact False.elim (kbLt_irrefl p (heq ▸ htp))
        | cons a rest =>
          by_contra hnacc
          exact hnone a ⟨t, ⟨rest, by simpa [List.append_assoc] using htail⟩, hnacc⟩
      · exact hleft t htp hpt
    classical
    let a0 := Nat.find hex_a
    have ha0_bad : Bad (p ++ [a0]) := Nat.find_spec hex_a
    have ha0_min : ∀ a < a0, ¬ Bad (p ++ [a]) := fun a ha => Nat.find_min hex_a ha
    refine ⟨a0, ha0_bad, fun s hs_lt hs_npre => ?_⟩
    by_cases hps : p <+: s.1
    · obtain ⟨tail, htail⟩ := hps
      cases tail with
      | nil =>
        have heq : s.1 = p := by simpa using htail.symm
        exact False.elim (kbLt_irrefl p (kbLt_trans (heq ▸ hs_lt) (kbLt_append_self p a0)))
      | cons a rest =>
        have hs_eq : s.1 = p ++ (a :: rest) := htail.symm
        rw [hs_eq, kbLt_append_left] at hs_lt
        have hlt_a : a < a0 := by
          unfold kbLt kbLtBool at hs_lt
          by_cases h1 : a < a0
          · exact h1
          · by_cases h2 : a = a0
            · subst h2
              exact False.elim (hs_npre ⟨rest, by simpa [List.append_assoc] using htail⟩)
            · simp [h1, h2] at hs_lt
        by_contra hnacc
        exact ha0_min a hlt_a ⟨s, ⟨rest, by simpa [List.append_assoc] using htail⟩, hnacc⟩
    · exact hleft s (kbLt_trans hs_lt (kbLt_append_self p a0)) hps
  let recP : ℕ → {p : List ℕ // Inv p} :=
    Nat.rec ⟨[], hInv_nil⟩ fun _ prev =>
      let hex := hInv_step prev.1 prev.2
      ⟨prev.1 ++ [Classical.choose hex], Classical.choose_spec hex⟩
  let f (n : ℕ) : ℕ := Classical.choose (hInv_step (recP n).1 (recP n).2)
  have hrec_eq : ∀ L : ℕ, (recP L).1 = (List.range L).map f := by
    intro L
    induction L with
    | zero => rfl
    | succ L ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton, ← ih]
      rfl
  refine hnoinf f fun L => ?_
  obtain ⟨s, hs_pre, _⟩ := (recP L).2.1
  rw [hrec_eq L] at hs_pre
  exact hpre _ s.1 hs_pre s.2

/-! #### 4.7 Classical Skolem strategies for arithmetical formulas and `Good` tree nodes -/

def pathSteps : ℕ → List ℕ
  | 0 => []
  | m + 1 => (Nat.unpair m).1 :: pathSteps (Nat.unpair m).2
termination_by n => n
decreasing_by exact lt_of_le_of_lt (Nat.unpair_right_le m) (Nat.lt_succ_self m)

lemma pathSteps_pushPath (s p : ℕ) : pathSteps (pushPath s p) = s :: pathSteps p := by
  unfold pushPath
  rw [pathSteps]
  simp [Nat.unpair_pair]

def PathExtends (p q : ℕ) : Prop := (pathSteps p) <:+ (pathSteps q)

lemma pathExtends_refl (p : ℕ) : PathExtends p p := List.suffix_refl _

lemma pathExtends_step {s p q : ℕ} (h : PathExtends (pushPath s p) q) : PathExtends p q := by
  unfold PathExtends at *
  rw [pathSteps_pushPath] at h
  exact (List.suffix_cons s (pathSteps p)).trans h

lemma pathExtends_push_ne_self (s p : ℕ) : ¬ PathExtends (pushPath s p) p := by
  unfold PathExtends
  rw [pathSteps_pushPath]
  intro h
  have hlen := h.length_le
  simp at hlen

lemma pathExtends_push_getElem {s p q : ℕ} (h : PathExtends (pushPath s p) q) :
    (pathSteps q).reverse[(pathSteps p).length]? = some s := by
  unfold PathExtends at h
  rw [pathSteps_pushPath] at h
  obtain ⟨pre, hpre⟩ := h
  have hrev : (pathSteps q).reverse = (pathSteps p).reverse ++ (s :: pre.reverse) := by
    rw [← hpre, List.reverse_append, List.reverse_cons, List.append_assoc]; rfl
  rw [hrev, List.getElem?_append_right (by simp)]
  simp

def ValidStrat (W : ℕ → ℕ) (i : ℕ) : Formula → List ℕ → ℕ → Bool → Prop
  | .falsum, _, _, pol => pol = false
  | .eq t₁ t₂, env, _, pol =>
    decide (standardModel.evalT (lookupEnv env) t₁ = standardModel.evalT (lookupEnv env) t₂) = pol
  | .lt t₁ t₂, env, _, pol =>
    decide (standardModel.evalT (lookupEnv env) t₁ < standardModel.evalT (lookupEnv env) t₂) = pol
  | .mem _ _, _, _, _ => False
  | .allS _ _, _, _, _ => False
  | .imp α β, env, path, pol =>
    if pol then
      if (W (Nat.pair (i + 1) path)) % 2 = 0 then ValidStrat W i α env (pushPath 0 path) false
      else ValidStrat W i β env (pushPath 1 path) true
    else
      ValidStrat W i α env (pushPath 0 path) true ∧ ValidStrat W i β env (pushPath 1 path) false
  | .allN v α, env, path, pol =>
    if pol then
      ∀ n : ℕ, ValidStrat W i α (Nat.pair v n :: env) (pushPath n path) true
    else
      ValidStrat W i α (Nat.pair v (W (Nat.pair (i + 1) path)) :: env) (pushPath 0 path) false

lemma validStrat_congr {W₁ W₂ : ℕ → ℕ} (i : ℕ) (φ : Formula) (harith : φ.IsArithmetical) :
    ∀ (env : List ℕ) (path : ℕ) (pol : Bool),
      (∀ q : ℕ, PathExtends path q → W₁ (Nat.pair (i + 1) q) = W₂ (Nat.pair (i + 1) q)) →
      ValidStrat W₁ i φ env path pol → ValidStrat W₂ i φ env path pol := by
  induction φ with
  | mem _ _ => exact False.elim harith
  | allS _ _ _ => exact False.elim harith
  | falsum | eq _ _ | lt _ _ => intro _ _ _ _ h; exact h
  | imp α β ihα ihβ =>
    intro env path pol hagree hv
    cases pol
    · simp only [ValidStrat, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      exact ⟨ihα harith.1 _ _ _ (fun q hq => hagree q (pathExtends_step hq)) hv.1,
             ihβ harith.2 _ _ _ (fun q hq => hagree q (pathExtends_step hq)) hv.2⟩
    · simp only [ValidStrat, ↓reduceIte] at hv ⊢
      rw [← hagree path (pathExtends_refl path)]
      split_ifs at hv ⊢
      · exact ihα harith.1 _ _ _ (fun q hq => hagree q (pathExtends_step hq)) hv
      · exact ihβ harith.2 _ _ _ (fun q hq => hagree q (pathExtends_step hq)) hv
  | allN v α ihα =>
    intro env path pol hagree hv
    cases pol
    · simp only [ValidStrat, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      rw [← hagree path (pathExtends_refl path)]
      exact ihα harith _ _ _ (fun q hq => hagree q (pathExtends_step hq)) hv
    · simp only [ValidStrat, ↓reduceIte] at hv ⊢
      intro n
      exact ihα harith _ _ _ (fun q hq => hagree q (pathExtends_step hq)) (hv n)

lemma exists_validStrat_of_sat (i : ℕ) (φ : Formula) (harith : φ.IsArithmetical) :
    ∀ (env : List ℕ) (path : ℕ) (pol : Bool),
      (if pol then standardModel.Sat φ (lookupEnv env) (fun _ => ⟨Set.univ, trivial⟩)
       else ¬ standardModel.Sat φ (lookupEnv env) (fun _ => ⟨Set.univ, trivial⟩)) →
      ∃ W : ℕ → ℕ, ValidStrat W i φ env path pol := by
  induction φ with
  | mem _ _ => exact False.elim harith
  | allS _ _ _ => exact False.elim harith
  | falsum =>
    intro env path pol hsat
    cases pol
    · exact ⟨fun _ => 0, rfl⟩
    · exact False.elim hsat
  | eq t₁ t₂ =>
    intro env path pol hsat
    refine ⟨fun _ => 0, ?_⟩
    cases pol <;> simp [ValidStrat, HenkinModel.Sat] at hsat ⊢ <;> exact hsat
  | lt t₁ t₂ =>
    intro env path pol hsat
    refine ⟨fun _ => 0, ?_⟩
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, HenkinModel.Sat] at hsat
      simp only [ValidStrat, decide_eq_false_iff_not]; exact hsat
    · simp only [↓reduceIte, HenkinModel.Sat] at hsat
      simp only [ValidStrat, decide_eq_true_eq]; exact hsat
  | imp α β ihα ihβ =>
    intro env path pol hsat
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, HenkinModel.Sat] at hsat
      have hαβ : standardModel.Sat α (lookupEnv env) (fun _ => ⟨Set.univ, trivial⟩) ∧
          ¬ standardModel.Sat β (lookupEnv env) (fun _ => ⟨Set.univ, trivial⟩) := by
        by_contra hneg; exact hsat fun ha => by by_contra hnb; exact hneg ⟨ha, hnb⟩
      obtain ⟨W0, hW0⟩ := ihα harith.1 env (pushPath 0 path) true hαβ.1
      obtain ⟨W1, hW1⟩ := ihβ harith.2 env (pushPath 1 path) false hαβ.2
      let W (k : ℕ) : ℕ :=
        if (pathSteps (Nat.unpair k).2).reverse[(pathSteps path).length]? = some 0 then W0 k else W1 k
      refine ⟨W, ?_⟩
      simp only [ValidStrat, Bool.false_eq_true, ↓reduceIte]
      refine ⟨validStrat_congr i α harith.1 _ _ _ (fun q hq => ?_) hW0,
              validStrat_congr i β harith.2 _ _ _ (fun q hq => ?_) hW1⟩
      · simp [W, Nat.unpair_pair, pathExtends_push_getElem hq]
      · simp [W, Nat.unpair_pair, pathExtends_push_getElem hq]
    · simp only [↓reduceIte, HenkinModel.Sat] at hsat
      by_cases hα : standardModel.Sat α (lookupEnv env) (fun _ => ⟨Set.univ, trivial⟩)
      · obtain ⟨W1, hW1⟩ := ihβ harith.2 env (pushPath 1 path) true (hsat hα)
        refine ⟨Function.update W1 (Nat.pair (i + 1) path) 1, ?_⟩
        simp only [ValidStrat, ↓reduceIte, Function.update_self, Nat.one_mod, one_ne_zero]
        refine validStrat_congr i β harith.2 _ _ _ (fun q hq => ?_) hW1
        have hne : Nat.pair (i + 1) q ≠ Nat.pair (i + 1) path := fun h =>
          pathExtends_push_ne_self 1 path ((Nat.pair_eq_pair.mp h).2 ▸ hq)
        rw [Function.update_of_ne hne]
      · obtain ⟨W0, hW0⟩ := ihα harith.1 env (pushPath 0 path) false hα
        refine ⟨Function.update W0 (Nat.pair (i + 1) path) 0, ?_⟩
        simp only [ValidStrat, ↓reduceIte, Function.update_self, Nat.zero_mod]
        refine validStrat_congr i α harith.1 _ _ _ (fun q hq => ?_) hW0
        have hne : Nat.pair (i + 1) q ≠ Nat.pair (i + 1) path := fun h =>
          pathExtends_push_ne_self 0 path ((Nat.pair_eq_pair.mp h).2 ▸ hq)
        rw [Function.update_of_ne hne]
  | allN v α ihα =>
    intro env path pol hsat
    cases pol
    · simp only [Bool.false_eq_true, ↓reduceIte, HenkinModel.Sat] at hsat
      have hex : ∃ n0 : ℕ, ¬ standardModel.Sat α (Function.update (lookupEnv env) v n0)
          (fun _ => ⟨Set.univ, trivial⟩) := by
        by_contra hneg; exact hsat fun n => by by_contra hnn; exact hneg ⟨n, hnn⟩
      obtain ⟨n0, hn0⟩ := hex
      have hupd : lookupEnv (Nat.pair v n0 :: env) = Function.update (lookupEnv env) v n0 :=
        funext (lookupEnv_cons v n0 env)
      obtain ⟨W0, hW0⟩ := ihα harith (Nat.pair v n0 :: env) (pushPath 0 path) false (by simpa [hupd] using hn0)
      refine ⟨Function.update W0 (Nat.pair (i + 1) path) n0, ?_⟩
      simp only [ValidStrat, Bool.false_eq_true, ↓reduceIte, Function.update_self]
      refine validStrat_congr i α harith _ _ _ (fun q hq => ?_) hW0
      have hne : Nat.pair (i + 1) q ≠ Nat.pair (i + 1) path := fun h =>
        pathExtends_push_ne_self 0 path ((Nat.pair_eq_pair.mp h).2 ▸ hq)
      rw [Function.update_of_ne hne]
    · simp only [↓reduceIte, HenkinModel.Sat] at hsat
      have hall : ∀ n : ℕ, ∃ Wn : ℕ → ℕ, ValidStrat Wn i α (Nat.pair v n :: env) (pushPath n path) true := by
        intro n
        have hupd : lookupEnv (Nat.pair v n :: env) = Function.update (lookupEnv env) v n :=
          funext (lookupEnv_cons v n env)
        exact ihα harith (Nat.pair v n :: env) (pushPath n path) true (by simpa [hupd] using hsat n)
      let W (k : ℕ) : ℕ :=
        let n := ((pathSteps (Nat.unpair k).2).reverse[(pathSteps path).length]?).getD 0
        Classical.choose (hall n) k
      refine ⟨W, fun n => ?_⟩
      refine validStrat_congr i α harith _ _ _ (fun q hq => ?_) (Classical.choose_spec (hall n))
      dsimp only [W]
      rw [Nat.unpair_pair, pathExtends_push_getElem hq]

lemma validStrat_imp_evalCheck {W : ℕ → ℕ} {s : List ℕ} {i : ℕ} (φ : Formula) (harith : φ.IsArithmetical)
    (hmatch : ∀ p : ℕ, ∀ entry : ℕ, s[Nat.pair (i + 1) p]? = some entry →
      (Nat.unpair entry).2 = W (Nat.pair (i + 1) p)) :
    ∀ (env : List ℕ) (path : ℕ) (pol : Bool),
      ValidStrat W i φ env path pol → evalCheck s i φ env path pol = true := by
  induction φ with
  | mem _ _ => exact False.elim harith
  | allS _ _ _ => exact False.elim harith
  | falsum => intro _ _ pol hv; subst hv; rfl
  | eq t₁ t₂ => intro env _ pol hv; simp only [evalCheck, beq_iff_eq]; exact hv
  | lt t₁ t₂ => intro env _ pol hv; simp only [evalCheck, beq_iff_eq]; exact hv
  | imp α β ihα ihβ =>
    intro env path pol hv
    cases pol
    · simp only [ValidStrat, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [evalCheck, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      exact ⟨ihα harith.1 _ _ _ hv.1, ihβ harith.2 _ _ _ hv.2⟩
    · simp only [ValidStrat, ↓reduceIte] at hv
      simp only [evalCheck, ↓reduceIte]
      cases hget : s[Nat.pair (i + 1) path]? with
      | none => rfl
      | some entry =>
        dsimp only
        rw [hmatch path entry hget]
        split_ifs at hv ⊢
        · exact ihα harith.1 _ _ _ hv
        · exact ihβ harith.2 _ _ _ hv
  | allN v α ihα =>
    intro env path pol hv
    cases pol
    · simp only [ValidStrat, Bool.false_eq_true, ↓reduceIte] at hv
      simp only [evalCheck, Bool.false_eq_true, ↓reduceIte]
      cases hget : s[Nat.pair (i + 1) path]? with
      | none => rfl
      | some entry =>
        dsimp only
        rw [hmatch path entry hget]
        exact ihα harith _ _ _ hv
    · simp only [ValidStrat, ↓reduceIte] at hv
      simp only [evalCheck, ↓reduceIte, List.all_eq_true, List.mem_range]
      intro n _
      exact ihα harith _ _ _ (hv n)

/-! #### 4.8 `Primrec` proofs for `lookupEnv`, `evalTermCode`, `inTreeCode`, `kbLtFold` -/

private lemma primrec_nat_strong_rec_h {α : Type*} [Primcodable α] {f : α → ℕ → ℕ}
    {g : α × List ℕ → ℕ} (hg : Primrec g)
    (heq : ∀ a n, f a n = g (a, (List.range n).map (f a))) : Primrec₂ f := by
  have hs : Primrec₂ (fun (a : α) (p : ℕ × List ℕ) => p.2 ++ [g (a, p.2)]) :=
    Primrec.list_concat.comp (Primrec.snd.comp Primrec.snd)
      (hg.comp (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
  have hr := Primrec.nat_rec' (f := fun p : α × ℕ => p.2) (g := fun _ : α × ℕ => ([] : List ℕ))
    (h := fun (p : α × ℕ) (q : ℕ × List ℕ) => q.2 ++ [g (p.1, q.2)])
    Primrec.snd (Primrec.const [])
    (hs.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
  have hrec : Primrec₂ (fun a n => (List.range n).map (f a)) := hr.of_eq fun ⟨a, n⟩ => by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton]
      dsimp only at ih
      rw [heq a k, ← ih]
  exact (hg.comp (Primrec.fst.pair hrec)).of_eq fun ⟨a, n⟩ => (heq a n).symm

private lemma map_range_getD' {f : ℕ → ℕ} {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD, List.getElem?_map, List.getElem?_range hk]

private lemma primrec_lookupEnv : Primrec₂ lookupEnv := by
  have hstep : Primrec (fun p : (List ℕ × ℕ) × ℕ × ℕ =>
      if (Nat.unpair p.2.1).1 = p.1.2 then (Nat.unpair p.2.1).2 else p.2.2) := by
    have hv : Primrec (fun p : (List ℕ × ℕ) × ℕ × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    have hentry : Primrec (fun p : (List ℕ × ℕ) × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hacc : Primrec (fun p : (List ℕ × ℕ) × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    have hu := Primrec.unpair.comp hentry
    exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hu) hv) (Primrec.snd.comp hu) hacc
  exact Primrec.list_foldr Primrec.fst (Primrec.const 0) hstep.to₂

private lemma primrec_evalTermCode : Primrec₂ evalTermCode := by
  refine primrec_nat_strong_rec_h (f := evalTermCode)
    (g := fun p : List ℕ × List ℕ =>
      let env := p.1; let L := p.2; let n := L.length
      if n = 0 then 0
      else if n = 1 then 1
      else if n % 4 = 2 then lookupEnv env (n / 4)
      else if n % 4 = 3 then 0
      else
        let q := Nat.unpair (n / 4 - 1)
        if n % 4 = 0 then L.getD q.1 0 + L.getD q.2 0
        else L.getD q.1 0 * L.getD q.2 0) ?_ ?_
  · have henv : Primrec (fun p : List ℕ × List ℕ => p.1) := Primrec.fst
    have hL : Primrec (fun p : List ℕ × List ℕ => p.2) := Primrec.snd
    have hn := Primrec.list_length.comp hL
    have hm := Primrec.nat_mod.comp hn (Primrec.const 4)
    have hd := Primrec.nat_div.comp hn (Primrec.const 4)
    have hq := Primrec.unpair.comp (Primrec.nat_sub.comp hd (Primrec.const 1))
    have ha := (Primrec.list_getD 0).comp hL (Primrec.fst.comp hq)
    have hb := (Primrec.list_getD 0).comp hL (Primrec.snd.comp hq)
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) (Primrec.const 1) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2)) (primrec_lookupEnv.comp henv hd) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3)) (Primrec.const 0) ?_
    exact Primrec.ite (Primrec.eq.comp hm (Primrec.const 0))
      (Primrec.nat_add.comp ha hb) (Primrec.nat_mul.comp ha hb)
  · intro env n
    simp only [List.length_map, List.length_range]
    match n with
    | 0 => simp [evalTermCode]
    | 1 => simp [evalTermCode]
    | m + 2 =>
      rw [evalTermCode]
      have hne0 : m + 2 ≠ 0 := by omega
      have hne1 : m + 2 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      by_cases h2 : (m + 2) % 4 = 2
      · simp [h2]
      · by_cases h3 : (m + 2) % 4 = 3
        · simp [h2, h3]
        · set q := Nat.unpair ((m + 2) / 4 - 1)
          have ha : q.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hb : q.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          by_cases h0 : (m + 2) % 4 = 0
          · simp only [h2, h3, h0, ↓reduceIte]; rw [map_range_getD' ha, map_range_getD' hb]
          · simp only [h2, h3, h0, ↓reduceIte]; rw [map_range_getD' ha, map_range_getD' hb]

private lemma primrec_pushPath : Primrec₂ pushPath :=
  Primrec.succ.comp Primrec₂.natPair

private lemma primrec_expandEvalState : Primrec (fun p : (List ℕ × ℕ) × EvalState => expandEvalState p.1.1 p.1.2 p.2) := by
  have hs : Primrec (fun p : (List ℕ × ℕ) × EvalState => p.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun p : (List ℕ × ℕ) × EvalState => p.1.2) := Primrec.snd.comp Primrec.fst
  have hfc : Primrec (fun p : (List ℕ × ℕ) × EvalState => p.2.1) := Primrec.fst.comp Primrec.snd
  have henv : Primrec (fun p : (List ℕ × ℕ) × EvalState => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hpath : Primrec (fun p : (List ℕ × ℕ) × EvalState => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hpol : Primrec (fun p : (List ℕ × ℕ) × EvalState => p.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hpolT := Primrec.eq.comp hpol (Primrec.const true)
  have hsomeNil : Primrec (fun _ : (List ℕ × ℕ) × EvalState => (some ([] : List EvalState))) := Primrec.const (some [])
  have hnone : Primrec (fun _ : (List ℕ × ℕ) × EvalState => (none : Option (List EvalState))) := Primrec.const none
  have hm := Primrec.nat_sub.comp hfc (Primrec.const 1)
  have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
  have hp := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
  have hp1 := Primrec.fst.comp hp
  have hp2 := Primrec.snd.comp hp
  have hev1 := primrec_evalTermCode.comp henv hp1
  have hev2 := primrec_evalTermCode.comp henv hp2
  have hkey := Primrec₂.natPair.comp (Primrec.succ.comp hi) hpath
  have hopt := Primrec.list_getElem?.comp hs hkey
  -- tag = 0 (eq)
  have hvEq := Primrec.ite (Primrec.eq.comp hev1 hev2) (Primrec.const true) (Primrec.const false)
  have h0 := Primrec.ite (Primrec.eq.comp hvEq hpol) hsomeNil hnone
  -- tag = 1 (lt)
  have hvLt := Primrec.ite (PrimrecRel.comp Primrec.nat_lt hev1 hev2) (Primrec.const true) (Primrec.const false)
  have h1 := Primrec.ite (Primrec.eq.comp hvLt hpol) hsomeNil hnone
  -- tag = 3 (imp)
  have h3t_some : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ =>
      let p := Nat.unpair ((q.1.2.1 - 1) / 6)
      let env := q.1.2.2.1
      let path := q.1.2.2.2.1
      if (Nat.unpair q.2).2 % 2 = 0 then some [(p.1, env, pushPath 0 path, false)]
      else some [(p.2, env, pushPath 1 path, true)]) := by
    have hp1' : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ => (Nat.unpair ((q.1.2.1 - 1) / 6)).1) := hp1.comp Primrec.fst
    have hp2' : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ => (Nat.unpair ((q.1.2.1 - 1) / 6)).2) := hp2.comp Primrec.fst
    have henv' : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ => q.1.2.2.1) := henv.comp Primrec.fst
    have hpath' : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ => q.1.2.2.2.1) := hpath.comp Primrec.fst
    have hchoice : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ => (Nat.unpair q.2).2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hL := Primrec.option_some.comp (Primrec.list_cons.comp
      (hp1'.pair (henv'.pair ((primrec_pushPath.comp (Primrec.const 0) hpath').pair (Primrec.const false))))
      (Primrec.const []))
    have hR := Primrec.option_some.comp (Primrec.list_cons.comp
      (hp2'.pair (henv'.pair ((primrec_pushPath.comp (Primrec.const 1) hpath').pair (Primrec.const true))))
      (Primrec.const []))
    exact Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hchoice (Primrec.const 2)) (Primrec.const 0)) hL hR
  have h3t := Primrec.option_casesOn hopt hsomeNil h3t_some.to₂
  have h3f := Primrec.option_some.comp (Primrec.list_cons.comp
    (hp1.pair (henv.pair ((primrec_pushPath.comp (Primrec.const 0) hpath).pair (Primrec.const true))))
    (Primrec.list_cons.comp
      (hp2.pair (henv.pair ((primrec_pushPath.comp (Primrec.const 1) hpath).pair (Primrec.const false))))
      (Primrec.const [])))
  have h3 := Primrec.ite hpolT h3t h3f
  -- tag = 4 (allN)
  have h4t_elem : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ =>
      let p := Nat.unpair ((q.1.2.1 - 1) / 6)
      (p.2, Nat.pair p.1 q.2 :: q.1.2.2.1, pushPath q.2 q.1.2.2.2.1, true)) :=
    (hp2.comp Primrec.fst).pair
      ((Primrec.list_cons.comp (Primrec₂.natPair.comp (hp1.comp Primrec.fst) Primrec.snd) (henv.comp Primrec.fst)).pair
        ((primrec_pushPath.comp Primrec.snd (hpath.comp Primrec.fst)).pair (Primrec.const true)))
  have h4t := Primrec.option_some.comp (Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp hs)) h4t_elem.to₂)
  have h4f_some : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ =>
      let p := Nat.unpair ((q.1.2.1 - 1) / 6)
      let n := (Nat.unpair q.2).2
      some [(p.2, Nat.pair p.1 n :: q.1.2.2.1, pushPath 0 q.1.2.2.2.1, false)]) := by
    have hn : Primrec (fun q : ((List ℕ × ℕ) × EvalState) × ℕ => (Nat.unpair q.2).2) :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    exact Primrec.option_some.comp (Primrec.list_cons.comp
      ((hp2.comp Primrec.fst).pair
        ((Primrec.list_cons.comp (Primrec₂.natPair.comp (hp1.comp Primrec.fst) hn) (henv.comp Primrec.fst)).pair
          ((primrec_pushPath.comp (Primrec.const 0) (hpath.comp Primrec.fst)).pair (Primrec.const false))))
      (Primrec.const []))
  have h4f := Primrec.option_casesOn hopt hsomeNil h4f_some.to₂
  have h4 := Primrec.ite hpolT h4t h4f
  have hall := Primrec.ite (Primrec.eq.comp hfc (Primrec.const 0)) (Primrec.ite hpolT hnone hsomeNil)
    (Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) h0
      (Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) h1
        (Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) h3
          (Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) h4 hnone))))
  refine hall.of_eq fun ⟨⟨s, i⟩, fc, env, path, pol⟩ => ?_
  unfold expandEvalState
  dsimp only
  by_cases hfc0 : fc = 0
  · simp [hfc0]
  · simp only [hfc0, ↓reduceIte]
    by_cases ht0 : (fc - 1) % 6 = 0
    · simp only [ht0, ↓reduceIte]
      by_cases heq : evalTermCode env (Nat.unpair ((fc - 1) / 6)).1 = evalTermCode env (Nat.unpair ((fc - 1) / 6)).2 <;>
        simp [heq]
    · by_cases ht1 : (fc - 1) % 6 = 1
      · simp only [ht0, ht1, ↓reduceIte]
        by_cases hlt : evalTermCode env (Nat.unpair ((fc - 1) / 6)).1 < evalTermCode env (Nat.unpair ((fc - 1) / 6)).2 <;>
          simp [hlt]
      · by_cases ht3 : (fc - 1) % 6 = 3
        · simp only [ht0, ht1, ht3, ↓reduceIte]
          cases pol
          · simp
          · simp only [↓reduceIte]
            cases hget : s[Nat.pair (i + 1) path]? <;> simp
        · by_cases ht4 : (fc - 1) % 6 = 4
          · simp only [ht0, ht1, ht3, ht4, ↓reduceIte]
            cases pol
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hget : s[Nat.pair (i + 1) path]? <;> simp
            · simp
          · simp [ht0, ht1, ht3, ht4]

private def stepOne (s : List ℕ) (i : ℕ) (acc : Option (List EvalState)) (st : EvalState) :
    Option (List EvalState) :=
  match acc with
  | none => none
  | some out =>
    match expandEvalState s i st with
    | none => none
    | some res => some (out ++ res)

private lemma primrec_stepOne :
    Primrec (fun p : (List ℕ × ℕ) × Option (List EvalState) × EvalState => stepOne p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hacc : Primrec (fun p : (List ℕ × ℕ) × Option (List EvalState) × EvalState => p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hexp : Primrec (fun p : ((List ℕ × ℕ) × Option (List EvalState) × EvalState) × List EvalState =>
      expandEvalState p.1.1.1 p.1.1.2 p.1.2.2) :=
    primrec_expandEvalState.comp
      ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have happ : Primrec (fun q : (((List ℕ × ℕ) × Option (List EvalState) × EvalState) × List EvalState) × List EvalState =>
      some (q.1.2 ++ q.2)) :=
    Primrec.option_some.comp (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  have hsome : Primrec (fun p : ((List ℕ × ℕ) × Option (List EvalState) × EvalState) × List EvalState =>
      match expandEvalState p.1.1.1 p.1.1.2 p.1.2.2 with
      | none => none
      | some res => some (p.2 ++ res)) :=
    (Primrec.option_casesOn hexp (Primrec.const none) happ.to₂).of_eq fun ⟨⟨⟨s, i⟩, acc, st⟩, out⟩ => by
      cases expandEvalState s i st <;> rfl
  exact (Primrec.option_casesOn hacc (Primrec.const none) hsome.to₂).of_eq fun ⟨⟨s, i⟩, acc, st⟩ => by
    unfold stepOne; cases acc <;> rfl

private lemma primrec_stepWorklist :
    Primrec (fun p : (List ℕ × ℕ) × Option (List EvalState) => stepWorklist p.1.1 p.1.2 p.2) := by
  have hfold : Primrec (fun p : (List ℕ × ℕ) × List EvalState =>
      p.2.foldl (fun acc st => stepOne p.1.1 p.1.2 acc st) (some [])) :=
    Primrec.list_foldl Primrec.snd (Primrec.const (some []))
      (primrec_stepOne.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
  have hsome_w : Primrec (fun q : ((List ℕ × ℕ) × Option (List EvalState)) × List EvalState =>
      q.2.foldl (fun acc st => stepOne q.1.1.1 q.1.1.2 acc st) (some [])) :=
    hfold.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  exact (Primrec.option_casesOn Primrec.snd (Primrec.const none) hsome_w.to₂).of_eq fun ⟨⟨s, i⟩, w⟩ => by
    cases w <;> rfl

private lemma primrec_iterWorklist :
    Primrec (fun p : (List ℕ × ℕ) × ℕ × Option (List EvalState) => iterWorklist p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hr := Primrec.nat_rec'
    (f := fun p : (List ℕ × ℕ) × ℕ × Option (List EvalState) => p.2.1)
    (g := fun p : (List ℕ × ℕ) × ℕ × Option (List EvalState) => p.2.2)
    (h := fun (p : (List ℕ × ℕ) × ℕ × Option (List EvalState)) (q : ℕ × Option (List EvalState)) =>
      stepWorklist p.1.1 p.1.2 q.2)
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    (Primrec.to₂ (primrec_stepWorklist.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))))
  refine hr.of_eq fun ⟨⟨s, i⟩, k, w⟩ => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [iterWorklist, ← ih]

private lemma primrec_runEvalCode :
    Primrec (fun p : (List ℕ × ℕ) × ℕ × List ℕ => runEvalCode p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hsi : Primrec (fun p : (List ℕ × ℕ) × ℕ × List ℕ => p.1) := Primrec.fst
  have hfc : Primrec (fun p : (List ℕ × ℕ) × ℕ × List ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have henv : Primrec (fun p : (List ℕ × ℕ) × ℕ × List ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  have hinit : Primrec (fun p : (List ℕ × ℕ) × ℕ × List ℕ =>
      some [(p.2.1, p.2.2, 0, true)]) :=
    Primrec.option_some.comp (Primrec.list_cons.comp
      (hfc.pair (henv.pair ((Primrec.const 0).pair (Primrec.const true)))) (Primrec.const []))
  have hiter := primrec_iterWorklist.comp (hsi.pair ((Primrec.succ.comp hfc).pair hinit))
  have hsome : Primrec (fun q : ((List ℕ × ℕ) × ℕ × List ℕ) × List EvalState =>
      match q.2 with | [] => true | _ :: _ => false) :=
    (Primrec.list_casesOn (f := fun q : ((List ℕ × ℕ) × ℕ × List ℕ) × List EvalState => q.2)
      (g := fun _ => true) (h := fun _ _ => false)
      Primrec.snd (Primrec.const true) (Primrec.const false)).of_eq fun ⟨_, l⟩ => by cases l <;> rfl
  exact (Primrec.option_casesOn hiter (Primrec.const false) hsome.to₂).of_eq fun ⟨⟨s, i⟩, fc, env⟩ => by
    unfold runEvalCode
    cases iterWorklist s i (fc + 1) (some [(fc, env, 0, true)]) with
    | none => rfl
    | some l => cases l <;> rfl

lemma primrec_inTreeCode : Primrec₂ inTreeCode := by
  have hstep : Primrec (fun p : (ℕ × List ℕ) × Bool × ℕ =>
      p.2.1 &&
      if p.2.2 + 1 < p.1.2.length then
        let aNext := (Nat.unpair (p.1.2.getD (p.2.2 + 1) 0)).1
        let aCur := (Nat.unpair (p.1.2.getD p.2.2 0)).1
        runEvalCode p.1.2 p.2.2 p.1.1 [Nat.pair 0 aNext, Nat.pair 1 aCur]
      else true) := by
    have hfc : Primrec (fun p : (ℕ × List ℕ) × Bool × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    have hs : Primrec (fun p : (ℕ × List ℕ) × Bool × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    have hacc : Primrec (fun p : (ℕ × List ℕ) × Bool × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
    have hi : Primrec (fun p : (ℕ × List ℕ) × Bool × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
    have haN := Primrec.fst.comp (Primrec.unpair.comp ((Primrec.list_getD 0).comp hs (Primrec.succ.comp hi)))
    have haC := Primrec.fst.comp (Primrec.unpair.comp ((Primrec.list_getD 0).comp hs hi))
    have henv := Primrec.list_cons.comp (Primrec₂.natPair.comp (Primrec.const 0) haN)
      (Primrec.list_cons.comp (Primrec₂.natPair.comp (Primrec.const 1) haC) (Primrec.const []))
    have hrun := primrec_runEvalCode.comp ((hs.pair hi).pair (hfc.pair henv))
    have hcond := Primrec.ite (PrimrecRel.comp Primrec.nat_lt (Primrec.succ.comp hi) (Primrec.list_length.comp hs))
      hrun (Primrec.const true)
    exact (Primrec.ite (Primrec.eq.comp hacc (Primrec.const true)) hcond (Primrec.const false)).of_eq
      fun ⟨⟨fc, s⟩, acc, i⟩ => by cases acc <;> simp
  exact Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    (Primrec.const true) hstep.to₂

def kbLtFold (s t : List ℕ) : Bool :=
  (List.range (min s.length t.length)).foldr (fun k acc =>
    if s.getD k 0 < t.getD k 0 then true
    else if s.getD k 0 = t.getD k 0 then acc
    else false) (decide (t.length < s.length))

lemma kbLtFold_eq_kbLtBool (s t : List ℕ) : kbLtFold s t = kbLtBool s t := by
  have hshift : ∀ (n : ℕ) (a b : ℕ) (as bs : List ℕ) (init : Bool),
      (List.range (n + 1)).foldr (fun k acc =>
        if (a :: as).getD k 0 < (b :: bs).getD k 0 then true
        else if (a :: as).getD k 0 = (b :: bs).getD k 0 then acc
        else false) init =
      if a < b then true
      else if a = b then
        (List.range n).foldr (fun k acc =>
          if as.getD k 0 < bs.getD k 0 then true
          else if as.getD k 0 = bs.getD k 0 then acc
          else false) init
      else false := by
    intro n a b as bs init
    have hrg : List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrg, List.foldr_cons, List.foldr_map]
    simp [List.getD]
    rfl
  unfold kbLtFold
  induction s generalizing t with
  | nil => simp [kbLtBool]
  | cons a as ih =>
    cases t with
    | nil => simp [kbLtBool]
    | cons b bs =>
      have hmin : min (a :: as).length (b :: bs).length = min as.length bs.length + 1 := by
        simp [Nat.succ_min_succ]
      rw [hmin, hshift]
      simp only [List.length_cons, Nat.add_lt_add_iff_right]
      rw [ih bs]
      rfl

lemma primrec_kbLtBool : Primrec₂ kbLtBool := by
  have hmin : Primrec₂ (min : ℕ → ℕ → ℕ) :=
    (Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd) Primrec.fst Primrec.snd).of_eq
      fun ⟨a, b⟩ => by by_cases h : a ≤ b <;> simp [h] <;> omega
  have hlen : Primrec (fun p : List ℕ × List ℕ => min p.1.length p.2.length) :=
    hmin.comp ((Primrec.list_length (α := ℕ)).comp Primrec.fst) ((Primrec.list_length (α := ℕ)).comp Primrec.snd)
  have hinit : Primrec (fun p : List ℕ × List ℕ => decide (p.2.length < p.1.length)) :=
    (Primrec.ite (PrimrecRel.comp Primrec.nat_lt (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)) (Primrec.const true) (Primrec.const false)).of_eq
      fun ⟨s, t⟩ => by by_cases h : t.length < s.length <;> simp [h]
  have hstep : Primrec (fun p : (List ℕ × List ℕ) × ℕ × Bool =>
      if p.1.1.getD p.2.1 0 < p.1.2.getD p.2.1 0 then true
      else if p.1.1.getD p.2.1 0 = p.1.2.getD p.2.1 0 then p.2.2
      else false) := by
    have hs : Primrec (fun p : (List ℕ × List ℕ) × ℕ × Bool => p.1.1) := Primrec.fst.comp Primrec.fst
    have ht : Primrec (fun p : (List ℕ × List ℕ) × ℕ × Bool => p.1.2) := Primrec.snd.comp Primrec.fst
    have hk : Primrec (fun p : (List ℕ × List ℕ) × ℕ × Bool => p.2.1) := Primrec.fst.comp Primrec.snd
    have hacc : Primrec (fun p : (List ℕ × List ℕ) × ℕ × Bool => p.2.2) := Primrec.snd.comp Primrec.snd
    have hsk := (Primrec.list_getD 0).comp hs hk
    have htk := (Primrec.list_getD 0).comp ht hk
    exact Primrec.ite (PrimrecRel.comp Primrec.nat_lt hsk htk) (Primrec.const true)
      (Primrec.ite (Primrec.eq.comp hsk htk) hacc (Primrec.const false))
  exact (Primrec.list_foldr (Primrec.list_range.comp hlen) hinit hstep.to₂).of_eq
    fun ⟨s, t⟩ => kbLtFold_eq_kbLtBool s t

/-! #### 4.9 Universal `Primrec` well-order `rAllTop` and `z2Ordinal < omega1CK` -/

section UpperBound

variable (isArithCode : ℕ → Bool)
variable (closedWF : ℕ → ℕ → Bool)
variable (decArith : ℕ → Formula)

def validPair (isArithCode : ℕ → Bool) (closedWF : ℕ → ℕ → Bool) (k : ℕ) : Bool :=
  let p := Nat.unpair k
  isArithCode p.1 && closedWF p.1 p.2

def isValidNode (isArithCode : ℕ → Bool) (closedWF : ℕ → ℕ → Bool) (k node : ℕ) : Bool :=
  validPair isArithCode closedWF k &&
    match (Encodable.decode₂ (List ℕ) node) with
    | none => false
    | some l => inTreeCode (Nat.unpair k).1 l

def rAllTopBool (isArithCode : ℕ → Bool) (closedWF : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  if x = 0 then false
  else if y = 0 then true
  else
    let mx := x - 1; let my := y - 1
    let px := Nat.unpair mx; let py := Nat.unpair my
    let vx := isValidNode isArithCode closedWF px.1 px.2
    let vy := isValidNode isArithCode closedWF py.1 py.2
    if !vx && !vy then decide (mx < my)
    else if !vx && vy then true
    else if vx && !vy then false
    else if px.1 < py.1 then true
    else if px.1 = py.1 then
      match Encodable.decode₂ (List ℕ) px.2, Encodable.decode₂ (List ℕ) py.2 with
      | some lx, some ly => kbLtBool lx ly
      | _, _ => false
    else false

def rAllTop (isArithCode : ℕ → Bool) (closedWF : ℕ → ℕ → Bool) (x y : ℕ) : Prop :=
  rAllTopBool isArithCode closedWF x y = true

lemma primrec_rAllTopBool (hA : Primrec isArithCode) (hC : Primrec₂ closedWF) :
    Primrec₂ (rAllTopBool isArithCode closedWF) := by
  have hVP : Primrec (validPair isArithCode closedWF) := by
    have hp := Primrec.unpair
    have ha := hA.comp (Primrec.fst.comp hp)
    have hc := hC.comp (Primrec.fst.comp hp) (Primrec.snd.comp hp)
    exact (Primrec.ite (Primrec.eq.comp ha (Primrec.const true)) hc (Primrec.const false)).of_eq fun k => by
      unfold validPair; cases h : isArithCode (Nat.unpair k).1 <;> simp [h]
  have hVN : Primrec₂ (isValidNode isArithCode closedWF) := by
    have hv : Primrec (fun p : ℕ × ℕ => validPair isArithCode closedWF p.1) := hVP.comp Primrec.fst
    have hdec : Primrec (fun p : ℕ × ℕ => Encodable.decode₂ (List ℕ) p.2) :=
      (Primrec.decode₂ (α := List ℕ)).comp Primrec.snd
    have hsome : Primrec (fun q : (ℕ × ℕ) × List ℕ => inTreeCode (Nat.unpair q.1.1).1 q.2) :=
      primrec_inTreeCode.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst))) Primrec.snd
    have hopt := Primrec.option_casesOn hdec (Primrec.const false) hsome.to₂
    exact (Primrec.ite (Primrec.eq.comp hv (Primrec.const true)) hopt (Primrec.const false)).of_eq fun ⟨k, node⟩ => by
      unfold isValidNode
      cases h1 : validPair isArithCode closedWF k <;> cases h2 : Encodable.decode₂ (List ℕ) node <;> simp [h1, h2]
  have hx : Primrec (fun p : ℕ × ℕ => p.1) := Primrec.fst
  have hy : Primrec (fun p : ℕ × ℕ => p.2) := Primrec.snd
  have hmx := Primrec.nat_sub.comp hx (Primrec.const 1)
  have hmy := Primrec.nat_sub.comp hy (Primrec.const 1)
  have hpx := Primrec.unpair.comp hmx
  have hpy := Primrec.unpair.comp hmy
  have hpx1 := Primrec.fst.comp hpx; have hpx2 := Primrec.snd.comp hpx
  have hpy1 := Primrec.fst.comp hpy; have hpy2 := Primrec.snd.comp hpy
  have hvx := hVN.comp hpx1 hpx2
  have hvy := hVN.comp hpy1 hpy2
  have hvxT := Primrec.eq.comp hvx (Primrec.const true)
  have hvyT := Primrec.eq.comp hvy (Primrec.const true)
  have hmlt := Primrec.ite (PrimrecRel.comp Primrec.nat_lt hmx hmy) (Primrec.const true) (Primrec.const false)
  have hdecX := (Primrec.decode₂ (α := List ℕ)).comp hpx2
  have hdecY := (Primrec.decode₂ (α := List ℕ)).comp hpy2
  have hkb_some : Primrec (fun q : (ℕ × ℕ) × List ℕ =>
      match Encodable.decode₂ (List ℕ) (Nat.unpair (q.1.2 - 1)).2 with
      | none => false
      | some ly => kbLtBool q.2 ly) :=
    (Primrec.option_casesOn (hdecY.comp Primrec.fst) (Primrec.const false)
      (Primrec.to₂ (primrec_kbLtBool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq
      fun ⟨⟨_, y⟩, lx⟩ => by cases Encodable.decode₂ (List ℕ) (Nat.unpair (y - 1)).2 <;> rfl
  have hkb := Primrec.option_casesOn hdecX (Primrec.const false) hkb_some.to₂
  have hboth := Primrec.ite (PrimrecRel.comp Primrec.nat_lt hpx1 hpy1) (Primrec.const true)
    (Primrec.ite (Primrec.eq.comp hpx1 hpy1) hkb (Primrec.const false))
  have hbody := Primrec.ite hvxT (Primrec.ite hvyT hboth (Primrec.const false))
    (Primrec.ite hvyT (Primrec.const true) hmlt)
  exact (Primrec.ite (Primrec.eq.comp hx (Primrec.const 0)) (Primrec.const false)
    (Primrec.ite (Primrec.eq.comp hy (Primrec.const 0)) (Primrec.const true) hbody)).of_eq fun ⟨x, y⟩ => by
    unfold rAllTopBool
    by_cases hx0 : x = 0
    · simp [hx0]
    · by_cases hy0 : y = 0
      · simp [hx0, hy0]
      · simp only [hx0, hy0, ↓reduceIte]
        cases isValidNode isArithCode closedWF (Nat.unpair (x - 1)).1 (Nat.unpair (x - 1)).2 <;>
        cases isValidNode isArithCode closedWF (Nat.unpair (y - 1)).1 (Nat.unpair (y - 1)).2
        · by_cases hlt : x - 1 < y - 1 <;> simp [hlt]
        · simp
        · simp
        · simp only [Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte, Bool.and_false]
          by_cases h1 : (Nat.unpair (x - 1)).1 < (Nat.unpair (y - 1)).1
          · simp [h1]
          · by_cases h2 : (Nat.unpair (x - 1)).1 = (Nat.unpair (y - 1)).1
            · simp only [h1, h2, ↓reduceIte]
              cases Encodable.decode₂ (List ℕ) (Nat.unpair (x - 1)).2 <;>
              cases Encodable.decode₂ (List ℕ) (Nat.unpair (y - 1)).2 <;> rfl
            · simp [h1, h2]

lemma isWellOrder_rAllTop
    (hvalid_wf : ∀ fc d : ℕ, isArithCode fc = true → closedWF fc d = true →
      ∃ φ : Formula, φ.IsArithmetical ∧ encArithCode φ = fc ∧
        WellFounded fun a b : ℕ =>
          standardModel.Sat φ (Function.update (Function.update (fun _ => 0) 0 a) 1 b)
            (fun _ => ⟨Set.univ, trivial⟩)) :
    IsWellOrder ℕ (rAllTop isArithCode closedWF) := by
  let R := rAllTop isArithCode closedWF
  have hdec_of_valid : ∀ k node, isValidNode isArithCode closedWF k node = true →
      ∃ l : List ℕ, Encodable.decode₂ (List ℕ) node = some l ∧ inTreeCode (Nat.unpair k).1 l = true := by
    intro k node hv
    unfold isValidNode at hv
    simp only [Bool.and_eq_true] at hv
    cases hd : Encodable.decode₂ (List ℕ) node with
    | none => rw [hd] at hv; simp at hv
    | some l => rw [hd] at hv; exact ⟨l, rfl, hv.2⟩
  -- 1. Transitivity:
  have htrans : IsTrans ℕ R := ⟨fun x y z hxy hyz => by
    unfold R rAllTop rAllTopBool at hxy hyz ⊢
    by_cases hx0 : x = 0
    · simp [hx0] at hxy
    · by_cases hy0 : y = 0
      · simp [hy0] at hyz
      · by_cases hz0 : z = 0
        · simp [hx0, hz0]
        · simp only [hx0, hy0, hz0, ↓reduceIte] at hxy hyz ⊢
          set mx := x - 1; set my := y - 1; set mz := z - 1
          set px := Nat.unpair mx; set py := Nat.unpair my; set pz := Nat.unpair mz
          cases hvx : isValidNode isArithCode closedWF px.1 px.2 <;>
          cases hvy : isValidNode isArithCode closedWF py.1 py.2 <;>
          cases hvz : isValidNode isArithCode closedWF pz.1 pz.2 <;>
          simp only [hvx, hvy, hvz, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte] at hxy hyz ⊢
          · simp only [decide_eq_true_eq] at hxy hyz ⊢; exact lt_trans hxy hyz
          · split_ifs at hxy hyz ⊢
            all_goals try omega
            all_goals try (simp at hxy; done)
            all_goals try (simp at hyz; done)
            obtain ⟨lx, hlx, _⟩ := hdec_of_valid px.1 px.2 hvx
            obtain ⟨ly, hly, _⟩ := hdec_of_valid py.1 py.2 hvy
            obtain ⟨lz, hlz, _⟩ := hdec_of_valid pz.1 pz.2 hvz
            simp only [hlx, hly, hlz] at hxy hyz ⊢
            exact kbLt_trans hxy hyz⟩
  -- 2. Trichotomy:
  have htrich : Std.Trichotomous R := ⟨fun x y hxy hyx => by
    unfold R rAllTop rAllTopBool at hxy hyx
    by_cases hx0 : x = 0
    · by_cases hy0 : y = 0
      · rw [hx0, hy0]
      · simp [hx0, hy0] at hyx
    · by_cases hy0 : y = 0
      · simp [hx0, hy0] at hxy
      · simp only [hx0, hy0, ↓reduceIte] at hxy hyx
        set mx := x - 1; set my := y - 1
        set px := Nat.unpair mx; set py := Nat.unpair my
        have hm_eq : mx = my → x = y := by omega
        cases hvx : isValidNode isArithCode closedWF px.1 px.2 <;>
        cases hvy : isValidNode isArithCode closedWF py.1 py.2 <;>
        simp only [hvx, hvy, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hxy hyx
        · simp only [decide_eq_true_eq] at hxy hyx
          exact hm_eq (by omega)
        · simp at hxy
        · simp at hyx
        · rcases lt_trichotomy px.1 py.1 with hlt | heq | hgt
          · simp [hlt] at hxy
          · simp only [heq, lt_irrefl, ↓reduceIte] at hxy hyx
            obtain ⟨lx, hlx, _⟩ := hdec_of_valid px.1 px.2 hvx
            obtain ⟨ly, hly, _⟩ := hdec_of_valid py.1 py.2 hvy
            simp only [hlx, hly] at hxy hyx
            rcases kbLt_trichotomous lx ly with h1 | rfl | h2
            · exact False.elim (hxy h1)
            · have hnode : px.2 = py.2 := by
                have h1 := (Encodable.decode₂_eq_some.mp hlx)
                have h2 := (Encodable.decode₂_eq_some.mp hly)
                rw [← h1, h2]
              have hpair : mx = my := by
                rw [← Nat.pair_unpair mx, ← Nat.pair_unpair my]
                exact congrArg₂ Nat.pair heq hnode
              exact hm_eq hpair
            · exact False.elim (hyx h2)
          · simp [hgt] at hyx⟩
  -- 3. Well-foundedness:
  have hwf : WellFounded R := by
    -- First, every invalid successor `m + 1` is `Acc R`:
    have hacc_inv : ∀ m : ℕ, isValidNode isArithCode closedWF (Nat.unpair m).1 (Nat.unpair m).2 = false →
        Acc R (m + 1) := by
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro hinv
        refine Acc.intro (m + 1) fun x hx => ?_
        unfold R rAllTop rAllTopBool at hx
        cases x with
        | zero => simp at hx
        | succ mx =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hinv,
            Bool.not_false, Bool.and_true, Bool.and_false] at hx
          cases hvx : isValidNode isArithCode closedWF (Nat.unpair mx).1 (Nat.unpair mx).2
          · simp only [hvx, Bool.not_false, ↓reduceIte, decide_eq_true_eq] at hx
            exact ih mx hx hvx
          · simp only [hvx, Bool.not_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte] at hx
    -- Next, every valid successor `Nat.pair k node + 1` is `Acc R` (by strong induction on `k`, then `wf_kb`):
    have hacc_val : ∀ k : ℕ, ∀ node : ℕ, isValidNode isArithCode closedWF k node = true →
        Acc R (Nat.pair k node + 1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro node hval
        have hvp : validPair isArithCode closedWF k = true := by
          unfold isValidNode at hval; simp only [Bool.and_eq_true] at hval; exact hval.1
        have hvp' : isArithCode (Nat.unpair k).1 = true ∧ closedWF (Nat.unpair k).1 (Nat.unpair k).2 = true := by
          unfold validPair at hvp; simpa [Bool.and_eq_true] using hvp
        obtain ⟨φ, harith, hfc, hwf_φ⟩ := hvalid_wf _ _ hvp'.1 hvp'.2
        have hwf_kb : WellFounded (fun s t : {l : List ℕ // inTreeCode (Nat.unpair k).1 l = true} => kbLt s.1 t.1) :=
          wf_kb_of_no_inf_branch (fun l => inTreeCode (Nat.unpair k).1 l = true)
            (fun s t hpre ht => hfc ▸ inTreeCode_prefix harith hpre (hfc.symm ▸ ht))
            (fun f hf => no_inf_branch_of_wf harith hwf_φ f (fun L => hfc ▸ hf L))
        have hacc_l : ∀ s : {l : List ℕ // inTreeCode (Nat.unpair k).1 l = true},
            Acc R (Nat.pair k (Encodable.encode s.1) + 1) := by
          intro s
          refine WellFounded.induction (C := fun s => Acc R (Nat.pair k (Encodable.encode s.1) + 1))
            hwf_kb s fun s ihs => ?_
          refine Acc.intro _ fun x hx => ?_
          unfold R rAllTop rAllTopBool at hx
          cases x with
          | zero => simp at hx
          | succ mx =>
            have hvs : isValidNode isArithCode closedWF k (Encodable.encode s.1) = true := by
              simp [isValidNode, hvp, Encodable.decode₂_encode, s.2]
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair, hvs,
              Bool.not_true, Bool.and_false, Bool.and_true] at hx
            cases hvx : isValidNode isArithCode closedWF (Nat.unpair mx).1 (Nat.unpair mx).2
            · exact hacc_inv mx hvx
            · simp only [hvx, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hx
              by_cases hlt : (Nat.unpair mx).1 < k
              · rw [← Nat.pair_unpair mx]
                exact ihk _ hlt _ hvx
              · by_cases heq : (Nat.unpair mx).1 = k
                · simp only [hlt, heq, ↓reduceIte, Encodable.decode₂_encode] at hx
                  obtain ⟨lx, hlx, htx⟩ := hdec_of_valid _ _ hvx
                  rw [heq] at htx
                  rw [hlx] at hx
                  simp only [lt_irrefl, ↓reduceIte] at hx
                  have hnode : (Nat.unpair mx).2 = Encodable.encode lx :=
                    (Encodable.decode₂_eq_some.mp hlx).symm
                  have hmx_eq : mx = Nat.pair k (Encodable.encode lx) := by
                    rw [← Nat.pair_unpair mx, heq, hnode]
                  rw [hmx_eq]
                  exact ihs ⟨lx, htx⟩ hx
                · simp [hlt, heq] at hx
        obtain ⟨l, hl, htl⟩ := hdec_of_valid k node hval
        have hnode : node = Encodable.encode l := (Encodable.decode₂_eq_some.mp hl).symm
        rw [hnode]
        exact hacc_l ⟨l, htl⟩
    have hacc_succ : ∀ m : ℕ, Acc R (m + 1) := fun m => by
      cases hv : isValidNode isArithCode closedWF (Nat.unpair m).1 (Nat.unpair m).2
      · exact hacc_inv m hv
      · rw [← Nat.pair_unpair m]; exact hacc_val _ _ hv
    refine ⟨fun x => ?_⟩
    cases x with
    | zero =>
      refine Acc.intro 0 fun y hy => ?_
      cases y with
      | zero => unfold R rAllTop rAllTopBool at hy; simp at hy
      | succ m => exact hacc_succ m
    | succ m => exact hacc_succ m
  exact { wf := hwf }

/-- Key bound: for any arithmetical `φ` defining a well-order `r` with `closedWF fc d = true`,
`Ordinal.type r ≤ Ordinal.typein (rAllTop ...) 0`. -/
lemma type_le_typein_zero_rAllTop
    {r : ℕ → ℕ → Prop} (hr : IsWellOrder ℕ r) {φ : Formula} (harith : φ.IsArithmetical)
    (hdef : Defines φ r) {d : ℕ}
    (hA : isArithCode (encArithCode φ) = true)
    (hC : closedWF (encArithCode φ) d = true)
    (hWO : IsWellOrder ℕ (rAllTop isArithCode closedWF)) :
    @Ordinal.type ℕ r hr ≤ @Ordinal.typein ℕ (rAllTop isArithCode closedWF) hWO 0 := by
  let R := rAllTop isArithCode closedWF
  let fc := encArithCode φ
  let k := Nat.pair fc d
  have hvp : validPair isArithCode closedWF k = true := by
    simp [validPair, k, fc, Nat.unpair_pair, hA, hC]
  -- Classical Skolem strategy for every pair `(b, a)` with `r b a`:
  have hstrat_ex : ∀ (b a : ℕ), r b a →
      ∃ W : ℕ → ℕ, ∀ i : ℕ, ValidStrat (fun q => W (Nat.unpair q).2) i φ [Nat.pair 0 b, Nat.pair 1 a] 0 true := by
    intro b a hba
    have hsat : standardModel.Sat φ (lookupEnv [Nat.pair 0 b, Nat.pair 1 a]) (fun _ => ⟨Set.univ, trivial⟩) := by
      rw [lookupEnv_pair01]
      exact (hdef b a (fun _ => 0) (fun _ => ⟨Set.univ, trivial⟩)).mpr hba
    obtain ⟨W0, hW0⟩ := exists_validStrat_of_sat 0 φ harith [Nat.pair 0 b, Nat.pair 1 a] 0 true hsat
    refine ⟨fun p => W0 (Nat.pair 1 p), fun i => ?_⟩
    -- Notice `ValidStrat (fun q => W (Nat.unpair q).2) i` uses only `W p = W0 (Nat.pair 1 p)`!
    have htr : ∀ (ψ : Formula) (ha : ψ.IsArithmetical) (env : List ℕ) (path : ℕ) (pol : Bool),
        ValidStrat W0 0 ψ env path pol →
        ValidStrat (fun q => W0 (Nat.pair 1 (Nat.unpair q).2)) i ψ env path pol := by
      intro ψ ha
      induction ψ with
      | mem _ _ => exact False.elim ha
      | allS _ _ _ => exact False.elim ha
      | falsum | eq _ _ | lt _ _ => intro _ _ _ h; exact h
      | imp α β ihα ihβ =>
        intro env path pol hv
        cases pol
        · simp only [ValidStrat, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          exact ⟨ihα ha.1 _ _ _ hv.1, ihβ ha.2 _ _ _ hv.2⟩
        · simp only [ValidStrat, ↓reduceIte, Nat.unpair_pair] at hv ⊢
          split_ifs at hv ⊢
          · exact ihα ha.1 _ _ _ hv
          · exact ihβ ha.2 _ _ _ hv
      | allN v α ihα =>
        intro env path pol hv
        cases pol
        · simp only [ValidStrat, Bool.false_eq_true, ↓reduceIte, Nat.unpair_pair] at hv ⊢
          exact ihα ha _ _ _ hv
        · simp only [ValidStrat, ↓reduceIte] at hv ⊢
          intro n; exact ihα ha _ _ _ (hv n)
    exact htr φ harith [Nat.pair 0 b, Nat.pair 1 a] 0 true hW0
  classical
  let strat (b a : ℕ) (p : ℕ) : ℕ :=
    if h : r b a then Classical.choose (hstrat_ex b a h) p else 0
  have hstrat_valid : ∀ (b a : ℕ), r b a → ∀ i : ℕ,
      ValidStrat (fun q => strat b a (Nat.unpair q).2) i φ [Nat.pair 0 b, Nat.pair 1 a] 0 true := by
    intro b a hba i
    have h1 := Classical.choose_spec (hstrat_ex b a hba) i
    simpa [strat, hba] using h1
  -- Define `Good s`: non-empty, decreasing in `r`, and strategy-consistent!
  let Good (s : List ℕ) : Prop :=
    0 < s.length ∧
    (∀ i : ℕ, i + 1 < s.length →
      r (Nat.unpair (s.getD (i + 1) 0)).1 (Nat.unpair (s.getD i 0)).1) ∧
    (∀ i p : ℕ, ∀ entry : ℕ, i + 1 < s.length → s[Nat.pair (i + 1) p]? = some entry →
      (Nat.unpair entry).2 = strat (Nat.unpair (s.getD (i + 1) 0)).1 (Nat.unpair (s.getD i 0)).1 p)
  have hgood_inTree : ∀ s : List ℕ, Good s → inTreeCode fc s = true := by
    intro s ⟨_, hdec, hmatch⟩
    rw [inTreeCode_iff harith]
    intro i hi
    exact validStrat_imp_evalCheck φ harith
      (fun p entry hget => by simpa [Nat.unpair_pair] using hmatch i p entry hi hget)
      _ 0 true (hstrat_valid _ _ (hdec i hi) i)
  have hgood_extend : ∀ (s : List ℕ) (b : ℕ), Good s →
      r b (Nat.unpair (s.getD (s.length - 1) 0)).1 →
      ∃ w : ℕ, Good (s ++ [Nat.pair b w]) := by
    intro s b ⟨hlen, hdec, hmatch⟩ hrb
    set L := s.length
    set c := (Nat.unpair L).1
    set p0 := (Nat.unpair L).2
    let w : ℕ :=
      if c = 0 then 0
      else
        let i0 := c - 1
        let aNext := if i0 + 1 = L then b else (Nat.unpair (s.getD (i0 + 1) 0)).1
        let aCur := (Nat.unpair (s.getD i0 0)).1
        strat aNext aCur p0
    refine ⟨w, by simp, ?_, ?_⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i + 1 < L
      · have h1 : (s ++ [Nat.pair b w]).getD (i + 1) 0 = s.getD (i + 1) 0 := by
          simp [List.getD, List.getElem?_append_left hilt]
        have h0 : (s ++ [Nat.pair b w]).getD i 0 = s.getD i 0 := by
          simp [List.getD, List.getElem?_append_left (by omega : i < s.length)]
        rw [h1, h0]; exact hdec i hilt
      · have heq : i + 1 = L := by omega
        have hi_eq : i = L - 1 := by omega
        have h1 : (s ++ [Nat.pair b w]).getD (i + 1) 0 = Nat.pair b w := by
          rw [heq]; simp [List.getD, L]
        have h0 : (s ++ [Nat.pair b w]).getD i 0 = s.getD (L - 1) 0 := by
          rw [hi_eq]; simp [List.getD, List.getElem?_append_left (by omega : L - 1 < s.length)]
        rw [h1, h0, Nat.unpair_pair]; exact hrb
    · intro i p entry hi hget
      simp only [List.length_append, List.length_singleton] at hi
      have hkey_lt : Nat.pair (i + 1) p < L + 1 := by
        by_contra hge
        rw [List.getElem?_eq_none (by simp [L]; omega)] at hget; cases hget
      by_cases hklt : Nat.pair (i + 1) p < L
      · have hilt : i + 1 < L := lt_of_le_of_lt (Nat.left_le_pair (i + 1) p) hklt
        rw [List.getElem?_append_left hklt] at hget
        have h1 : (s ++ [Nat.pair b w]).getD (i + 1) 0 = s.getD (i + 1) 0 := by
          simp [List.getD, List.getElem?_append_left hilt]
        have h0 : (s ++ [Nat.pair b w]).getD i 0 = s.getD i 0 := by
          simp [List.getD, List.getElem?_append_left (by omega : i < s.length)]
        rw [h1, h0]; exact hmatch i p entry hilt hget
      · have hkeq : Nat.pair (i + 1) p = L := by omega
        have hgetL : (s ++ [Nat.pair b w])[L]? = some (Nat.pair b w) := by simp [L]
        rw [hkeq, hgetL] at hget
        injection hget with hentry; subst hentry
        rw [Nat.unpair_pair]
        have hc : c = i + 1 := by simp [c, ← hkeq, Nat.unpair_pair]
        have hp : p0 = p := by simp [p0, ← hkeq, Nat.unpair_pair]
        have hc0 : c ≠ 0 := by omega
        have hi0 : c - 1 = i := by omega
        have h0 : (s ++ [Nat.pair b w]).getD i 0 = s.getD i 0 := by
          simp [List.getD, List.getElem?_append_left (by omega : i < s.length)]
        rw [h0]
        by_cases heqL : i + 1 = L
        · have h1 : (s ++ [Nat.pair b w]).getD (i + 1) 0 = Nat.pair b w := by
            rw [heqL]; simp [List.getD, L]
          rw [h1, Nat.unpair_pair]
          simp only [w, hc0, ↓reduceIte, hi0, hp, heqL]
        · have h1 : (s ++ [Nat.pair b w]).getD (i + 1) 0 = s.getD (i + 1) 0 := by
            simp [List.getD, List.getElem?_append_left (by omega : i + 1 < s.length)]
          rw [h1]
          simp only [w, hc0, ↓reduceIte, hi0, hp, heqL]
  -- Embed `Good` nodes into `rAllTop`:
  let embed (s : List ℕ) : ℕ := Nat.pair k (Encodable.encode s) + 1
  have hembed_lt : ∀ {s t : List ℕ}, Good s → Good t → kbLt s t → R (embed s) (embed t) := by
    intro s t hs ht hkb
    have hvs : isValidNode isArithCode closedWF k (Encodable.encode s) = true := by
      simp [isValidNode, hvp, Encodable.decode₂_encode, k, Nat.unpair_pair, hgood_inTree s hs]
    have hvt : isValidNode isArithCode closedWF k (Encodable.encode t) = true := by
      simp [isValidNode, hvp, Encodable.decode₂_encode, k, Nat.unpair_pair, hgood_inTree t ht]
    unfold R rAllTop rAllTopBool embed
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair, hvs, hvt,
      Bool.not_true, Bool.and_false, Bool.false_eq_true, lt_irrefl, Encodable.decode₂_encode]
    exact hkb
  -- Transfinite induction on `r`: for every `a` and `Good` node `s` ending in `a`,
  -- `typein r a ≤ typein R (embed s)`!
  have hind : ∀ a : ℕ, ∀ s : List ℕ, Good s → (Nat.unpair (s.getD (s.length - 1) 0)).1 = a →
      @Ordinal.typein ℕ r hr a ≤ @Ordinal.typein ℕ R hWO (embed s) := by
    intro a
    refine WellFounded.induction
      (C := fun a => ∀ s : List ℕ, Good s → (Nat.unpair (s.getD (s.length - 1) 0)).1 = a →
        @Ordinal.typein ℕ r hr a ≤ @Ordinal.typein ℕ R hWO (embed s))
      hr.wf a fun a ih s hs hlast => ?_
    by_contra hlt
    push Not at hlt
    have hlt_type : @Ordinal.typein ℕ R hWO (embed s) < @Ordinal.type ℕ r hr :=
      lt_trans hlt (@Ordinal.typein_lt_type ℕ r hr a)
    let b := (@Ordinal.enum ℕ r hr) ⟨@Ordinal.typein ℕ R hWO (embed s), hlt_type⟩
    have hb_typein : @Ordinal.typein ℕ r hr b = @Ordinal.typein ℕ R hWO (embed s) :=
      @Ordinal.typein_enum ℕ r hr _ hlt_type
    have hba : r b a := (@Ordinal.typein_lt_typein ℕ r hr b a).mp (hb_typein.symm ▸ hlt)
    obtain ⟨w, hgs'⟩ := hgood_extend s b hs (hlast.symm ▸ hba)
    have hlast' : (Nat.unpair ((s ++ [Nat.pair b w]).getD ((s ++ [Nat.pair b w]).length - 1) 0)).1 = b := by
      simp [List.getD, Nat.unpair_pair]
    have hih := ih b hba (s ++ [Nat.pair b w]) hgs' hlast'
    have hstep : @Ordinal.typein ℕ R hWO (embed (s ++ [Nat.pair b w])) < @Ordinal.typein ℕ R hWO (embed s) :=
      (@Ordinal.typein_lt_typein ℕ R hWO _ _).mpr (hembed_lt hgs' hs (kbLt_append_self s _))
    exact lt_irrefl _ (lt_of_le_of_lt (hb_typein ▸ hih) hstep)
  -- For every `a`, `[Nat.pair a 0]` is `Good`, so `typein r a ≤ typein R (embed [Nat.pair a 0]) < typein R 0`!
  have hbound : ∀ a : ℕ, @Ordinal.typein ℕ r hr a < @Ordinal.typein ℕ R hWO 0 := by
    intro a
    have hgs0 : Good [Nat.pair a 0] := ⟨by simp, fun i hi => by simp at hi, fun i _ _ hi _ => by simp at hi⟩
    have h1 := hind a [Nat.pair a 0] hgs0 (by simp [List.getD, Nat.unpair_pair])
    have h2 : R (embed [Nat.pair a 0]) 0 := by unfold R rAllTop rAllTopBool embed; simp
    exact lt_of_le_of_lt h1 ((@Ordinal.typein_lt_typein ℕ R hWO _ _).mpr h2)
  by_contra hgt
  push Not at hgt
  have h1 := hbound ((@Ordinal.enum ℕ r hr) ⟨@Ordinal.typein ℕ R hWO 0, hgt⟩)
  rw [@Ordinal.typein_enum ℕ r hr _ hgt] at h1
  exact lt_irrefl _ h1

end UpperBound

end WpPTO.S4


namespace WpPTO.Main

open OMA.S_wp_proof_theoretic_ordinal Ordinal

/-! ### Bridge 1: `standardModel`, `Defines fOrd rVeblenTop`, and `Γ₀ < z2Ordinal` -/

lemma standardModel_isZ2Model : standardModel.IsZ2Model := by
  refine ⟨fun n => by dsimp [standardModel]; omega,
    fun m n h => by dsimp [standardModel] at h; omega,
    fun _ => rfl,
    fun m n => by dsimp [standardModel]; omega,
    fun m => by simp [standardModel],
    fun m n => by dsimp [standardModel]; ring,
    fun m => by dsimp [standardModel]; omega,
    fun m n => by dsimp [standardModel]; omega, ?_, ?_⟩
  · intro X _ h0 hs n
    induction n with
    | zero => exact h0
    | succ k ih => exact hs k ih
  · intro φ i ρ σ
    exact ⟨{m | standardModel.Sat φ (Function.update ρ i m) σ}, trivial, fun _ => Iff.rfl⟩

lemma mCpair_std (a b z : ℕ) : S2.MCpair standardModel a b z ↔ z = S1.cpair a b := by
  unfold S2.MCpair S2.mTwo
  change (1 + 1) * z = (a + b) * (a + b + 1) + (1 + 1) * b ↔ z = S1.cpair a b
  have h := S1.cpair_mul_two a b
  omega

lemma mMkPhi_std (a b t : ℕ) : S2.MMkPhi standardModel a b t ↔ t = S1.mkPhi a b := by
  unfold S2.MMkPhi S2.mTwo S1.mkPhi
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkeq := (mCpair_std a b k).mp hk
    change (1 + 1) * k + 1 = 2 * S1.cpair a b + 1; omega
  · rintro rfl
    refine ⟨S1.cpair a b, (mCpair_std a b _).mpr rfl, ?_⟩
    change 2 * S1.cpair a b + 1 = (1 + 1) * S1.cpair a b + 1; omega

lemma mMkAdd_std (a b t : ℕ) : S2.MMkAdd standardModel a b t ↔ t = S1.mkAdd a b := by
  unfold S2.MMkAdd S2.mTwo S1.mkAdd
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hkeq := (mCpair_std a b k).mp hk
    change (1 + 1) * k + (1 + 1) = 2 * S1.cpair a b + 2; omega
  · rintro rfl
    refine ⟨S1.cpair a b, (mCpair_std a b _).mpr rfl, ?_⟩
    change 2 * S1.cpair a b + 2 = (1 + 1) * S1.cpair a b + (1 + 1); omega

lemma mVhead_std (t h : ℕ) : S2.MVhead standardModel t h ↔ h = S1.vhead t := by
  unfold S2.MVhead
  have hz : standardModel.zero = 0 := rfl
  rcases S1.vterm_cases t with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
  · rw [hz]
    simp only [S1.vhead, ↓reduceIte, mMkPhi_std, mMkAdd_std]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨⟨p, q, hp⟩, _⟩ | ⟨d, ha⟩)
      · rfl
      · unfold S1.mkPhi at hp; omega
      · unfold S1.mkAdd at ha; omega
    · rintro rfl; exact Or.inl ⟨trivial, rfl⟩
  · rw [hz, S1.vhead_mkPhi]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, rfl⟩ | ⟨d, ha⟩)
      · exact False.elim (by unfold S1.mkPhi at h0; omega)
      · rfl
      · rw [mMkAdd_std] at ha; unfold S1.mkPhi S1.mkAdd at ha; omega
    · rintro rfl
      exact Or.inr (Or.inl ⟨⟨a, b, (mMkPhi_std a b _).mpr rfl⟩, rfl⟩)
  · rw [hz, S1.vhead_mkAdd]
    constructor
    · rintro (⟨h0, _⟩ | ⟨⟨p, q, hp⟩, _⟩ | ⟨d, ha⟩)
      · exact False.elim (by unfold S1.mkAdd at h0; omega)
      · rw [mMkPhi_std] at hp; unfold S1.mkPhi S1.mkAdd at hp; omega
      · rw [mMkAdd_std] at ha
        have hcp : S1.cpair a b = S1.cpair h d := by unfold S1.mkAdd at ha; omega
        exact (S1.cpair_inj hcp).1.symm
    · rintro rfl
      exact Or.inr (Or.inr ⟨b, (mMkAdd_std h b _).mpr rfl⟩)

lemma mVlt_std : ∀ x y : ℕ, S2.MVlt standardModel x y ↔ S1.vlt x y = true := by
  have hall : ∀ n : ℕ, ∀ x y : ℕ, x + y = n → (S2.MVlt standardModel x y ↔ S1.vlt x y = true) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x y hsum
      have : Nonempty standardModel.sets := ⟨⟨Set.univ, trivial⟩⟩
      rcases S1.vterm_cases x with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
      · rw [S1.vlt_zero_left]
        rw [show (0 : ℕ) = standardModel.zero from rfl,
            S2.z2_vlt_zero_iff standardModel_isZ2Model]
        simp [standardModel]
      · rcases S1.vterm_cases y with rfl | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩
        · rw [S1.vlt_zero_right]
          exact ⟨fun h => False.elim (S2.z2_not_vlt_zero standardModel_isZ2Model _ h), fun h => by simp at h⟩
        · rw [S2.z2_vlt_phi_phi standardModel_isZ2Model ((mMkPhi_std a b _).mpr rfl) ((mMkPhi_std c d _).mpr rfl),
              S1.vlt_mkPhi_mkPhi]
          have ha := S1.lt_mkPhi_left a b; have hb := S1.lt_mkPhi_right a b
          have hc := S1.lt_mkPhi_left c d; have hd := S1.lt_mkPhi_right c d
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rw [ih (a + c) (by omega) a c rfl, ih (b + S1.mkPhi c d) (by omega) b _ rfl,
              ih (b + d) (by omega) b d rfl, ih (c + a) (by omega) c a rfl,
              ih (S1.mkPhi a b + d) (by omega) _ d rfl, or_assoc]
        · rw [S2.z2_vlt_phi_add standardModel_isZ2Model ((mMkPhi_std a b _).mpr rfl) ((mMkAdd_std c d _).mpr rfl),
              S1.vlt_mkPhi_mkAdd]
          have hc := S1.lt_mkAdd_left c d
          simp only [Bool.or_eq_true, beq_iff_eq]
          rw [ih (S1.mkPhi a b + c) (by omega) _ c rfl]
      · rcases S1.vterm_cases y with rfl | ⟨c, d, rfl⟩ | ⟨c, d, rfl⟩
        · rw [S1.vlt_zero_right]
          exact ⟨fun h => False.elim (S2.z2_not_vlt_zero standardModel_isZ2Model _ h), fun h => by simp at h⟩
        · rw [S2.z2_vlt_add_phi standardModel_isZ2Model ((mMkAdd_std a b _).mpr rfl) ((mMkPhi_std c d _).mpr rfl),
              S1.vlt_mkAdd_mkPhi]
          have ha := S1.lt_mkAdd_left a b
          exact ih (a + S1.mkPhi c d) (by omega) a _ rfl
        · rw [S2.z2_vlt_add_add standardModel_isZ2Model ((mMkAdd_std a b _).mpr rfl) ((mMkAdd_std c d _).mpr rfl),
              S1.vlt_mkAdd_mkAdd]
          have ha := S1.lt_mkAdd_left a b; have hb := S1.lt_mkAdd_right a b
          have hc := S1.lt_mkAdd_left c d; have hd := S1.lt_mkAdd_right c d
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
          rw [ih (a + c) (by omega) a c rfl, ih (b + d) (by omega) b d rfl]
  exact fun x y => hall (x + y) x y rfl

lemma mVnf_std : ∀ t : ℕ, S2.MVnf standardModel t ↔ S1.vnf t = true := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have : Nonempty standardModel.sets := ⟨⟨Set.univ, trivial⟩⟩
    rcases S1.vterm_cases t with rfl | ⟨a, b, rfl⟩ | ⟨a, b, rfl⟩
    · rw [S1.vnf_zero]
      exact ⟨fun _ => rfl, fun _ => S2.z2_vnf_zero standardModel_isZ2Model⟩
    · rw [S2.z2_vnf_phi_iff standardModel_isZ2Model ((mMkPhi_std a b _).mpr rfl), S1.vnf_mkPhi]
      have ha := S1.lt_mkPhi_left a b; have hb := S1.lt_mkPhi_right a b
      rw [ih a ha, ih b hb]
      simp only [Bool.and_eq_true, mMkPhi_std, mVlt_std]
      rcases S1.vterm_cases b with rfl | ⟨e, f, rfl⟩ | ⟨e, f, rfl⟩
      · simp only [Nat.zero_mod, (by decide : ¬ (0 : ℕ) = 1), ↓reduceIte, and_true]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun _ _ he => by unfold S1.mkPhi at he; omega⟩⟩
      · have hmod : S1.mkPhi e f % 2 = 1 := by unfold S1.mkPhi; omega
        have hdiv : (S1.mkPhi e f - 1) / 2 = S1.cpair e f := by unfold S1.mkPhi; omega
        simp only [hmod, ↓reduceIte, hdiv, S1.cunpair_cpair, Bool.not_eq_true', Bool.eq_false_iff]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3 e f rfl⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨h1, h2, fun e' f' heq => ?_⟩
          have hcp : S1.cpair e f = S1.cpair e' f' := by unfold S1.mkPhi at heq; omega
          have hinj := S1.cpair_inj hcp
          rw [← hinj.1]; exact h3
      · have hmod : S1.mkAdd e f % 2 ≠ 1 := by unfold S1.mkAdd; omega
        simp only [hmod, ↓reduceIte, and_true]
        exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, fun _ _ he => by unfold S1.mkPhi S1.mkAdd at he; omega⟩⟩
    · rw [S2.z2_vnf_add_iff standardModel_isZ2Model ((mMkAdd_std a b _).mpr rfl), S1.vnf_mkAdd]
      have ha := S1.lt_mkAdd_left a b; have hb := S1.lt_mkAdd_right a b
      rw [ih a ha, ih b hb]
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, bne_iff_ne,
        mMkPhi_std, mVhead_std, mVlt_std, S1.isPhi_iff]
      constructor
      · rintro ⟨h1, h2, ⟨p, q, hp⟩, hb0, hhd⟩
        exact ⟨⟨⟨⟨h1, h2⟩, ⟨p, q, hp⟩⟩, hb0⟩, hhd (S1.vhead b) rfl⟩
      · rintro ⟨⟨⟨⟨h1, h2⟩, ⟨p, q, hp⟩⟩, hb0⟩, hhd⟩
        exact ⟨h1, h2, ⟨p, q, hp⟩, hb0, fun hv hveq => hveq ▸ hhd⟩

lemma defines_fOrd : Defines S2.fOrd S1.rVeblenTop := by
  intro a b ρ σ
  rw [S2.sat_fOrd]
  have h0 : Function.update (Function.update ρ 0 a) 1 b 0 = a := by
    rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), Function.update_self]
  have h1 : Function.update (Function.update ρ 0 a) 1 b 1 = b := Function.update_self ..
  rw [h0, h1]
  unfold S2.MOrd S1.rVeblenTop
  have hz : standardModel.zero = 0 := rfl
  have ho : standardModel.one = 1 := rfl
  cases a with
  | zero =>
    rw [hz]; simp
  | succ a' =>
    cases b with
    | zero =>
      rw [hz]; simp
    | succ b' =>
      change (a' + 1 ≠ 0 ∧ (b' + 1 = 0 ∨ ∃ u v : ℕ, a' + 1 = u + 1 ∧ b' + 1 = v + 1 ∧
        (S2.MVnf standardModel u ∧ S2.MVnf standardModel v ∧ S2.MVlt standardModel u v ∨
         ¬ S2.MVnf standardModel u ∧ (S2.MVnf standardModel v ∨ u < v)))) ↔ _
      have hne1 : a' + 1 ≠ 0 := by omega
      have hne2 : b' + 1 ≠ 0 := by omega
      simp only [hne2, false_or, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨_, u, v, rfl, rfl, hcase⟩
        simp only [mVnf_std, mVlt_std] at hcase
        rcases hcase with ⟨hu, hv, hlt⟩ | ⟨hnu, hv | hlt⟩
        · simp [hu, hv, hlt]
        · simp [hnu, hv]
        · simp [hnu, hlt]
      · intro h
        refine ⟨hne1, a', b', rfl, rfl, ?_⟩
        simp only [mVnf_std, mVlt_std]
        by_cases ha : S1.vnf a' = true
        · simp only [ha, ↓reduceIte] at h
          exact Or.inl ⟨ha, h.1, h.2⟩
        · simp only [ha] at h
          exact Or.inr ⟨ha, h⟩

lemma bddAbove_ordTypes {S : Set Ordinal.{0}}
    (hS : ∀ o ∈ S, ∃ (r : ℕ → ℕ → Prop) (h : IsWellOrder ℕ r), @Ordinal.type ℕ r h = o) :
    BddAbove S := by
  refine ⟨(Cardinal.aleph 1).ord, fun o ho => ?_⟩
  obtain ⟨r, hr, rfl⟩ := hS o ho
  have hcard : (@Ordinal.type ℕ r hr).card < Cardinal.aleph 1 := by
    rw [Ordinal.card_type, Cardinal.mk_nat, ← Cardinal.aleph_zero]
    exact Cardinal.aleph_lt_aleph.mpr (by norm_num)
  exact le_of_lt (Cardinal.lt_ord.mpr hcard)

lemma gamma0_lt_z2Ordinal : Γ₀ < z2Ordinal := by
  have hbdd : BddAbove {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r) (φ : Formula),
      φ.IsArithmetical ∧ Defines φ r ∧ Z2Proves (wfSentence φ) ∧ @Ordinal.type ℕ r h.1 = o} :=
    bddAbove_ordTypes (fun _ ⟨r, h, _, _, _, _, ho⟩ => ⟨r, h.1, ho⟩)
  have hmem : @Ordinal.type ℕ S1.rVeblenTop S1.isWellOrder_rVeblenTop ∈
      {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r) (φ : Formula),
        φ.IsArithmetical ∧ Defines φ r ∧ Z2Proves (wfSentence φ) ∧ @Ordinal.type ℕ r h.1 = o} :=
    ⟨S1.rVeblenTop, ⟨S1.isWellOrder_rVeblenTop, S1.computablePred_rVeblenTop⟩,
     S2.fOrd, S2.isArith_fOrd, defines_fOrd, S2.z2_wf_fOrd, rfl⟩
  exact lt_of_lt_of_le S1.gamma0_lt_type_rVeblenTop (le_csSup hbdd hmem)

/-! ### Bridge 2: `isPureArithCode`, `wfCloseCode`, and `z2Ordinal < omega1CK` -/

def isPureArithGTerm : S3.GTerm → Bool
  | .zero | .one | .var _ => true
  | .cN _ => false
  | .add s t | .mul s t => isPureArithGTerm s && isPureArithGTerm t

def isPureArithGForm : S3.GFormula → Bool
  | .falsum => true
  | .eq s t | .lt s t => isPureArithGTerm s && isPureArithGTerm t
  | .mem _ _ | .allS _ _ => false
  | .imp φ ψ => isPureArithGForm φ && isPureArithGForm ψ
  | .allN _ φ => isPureArithGForm φ

def isPureArithGTermCode (s : ℕ) : ℕ := if isPureArithGTerm (S3.decGTerm s) then 1 else 0
def isPureArithGFormCodeN (f : ℕ) : ℕ := if isPureArithGForm (S3.decGForm f) then 1 else 0
def isPureArithCode (f : ℕ) : Bool := isPureArithGForm (S3.decGForm f)

def gfNeg (φ : S3.GFormula) : S3.GFormula := .imp φ .falsum
def gfExN (i : ℕ) (φ : S3.GFormula) : S3.GFormula := gfNeg (.allN i (gfNeg φ))
def gfWfSentence (g : S3.GFormula) : S3.GFormula :=
  .allS 0 (.imp (gfExN 1 (.mem (.var 1) (.var 0)))
    (gfExN 1 (S3.gfAnd (.mem (.var 1) (.var 0)) (.allN 0 (.imp g (gfNeg (.mem (.var 0) (.var 0))))))))

def wfCloseCode (fc : ℕ) : ℕ :=
  S3.encGForm (S3.gfCloseAll (gfWfSentence (S3.decGForm fc)))

def closedWF (fc d : ℕ) : Bool :=
  S3.closedByDepth (wfCloseCode fc) d

lemma encNTermCode_eq (t : NTerm) : S4.encNTermCode t = S3.encGTerm (S3.toGTerm t) := by
  induction t with
  | zero | one | var _ => rfl
  | add _ _ ih1 ih2 => simp [S4.encNTermCode, S3.toGTerm, S3.encGTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [S4.encNTermCode, S3.toGTerm, S3.encGTerm, ih1, ih2]

lemma encArithCode_eq (φ : Formula) : S4.encArithCode φ = S3.encGForm (S3.toGFormula φ) := by
  induction φ with
  | falsum => rfl
  | eq _ _ => simp [S4.encArithCode, S3.toGFormula, S3.encGForm, encNTermCode_eq]
  | lt _ _ => simp [S4.encArithCode, S3.toGFormula, S3.encGForm, encNTermCode_eq]
  | mem _ _ => simp [S4.encArithCode, S3.toGFormula, S3.encGForm, S3.encGSet, encNTermCode_eq]
  | imp _ _ ih1 ih2 => simp [S4.encArithCode, S3.toGFormula, S3.encGForm, ih1, ih2]
  | allN _ _ ih => simp [S4.encArithCode, S3.toGFormula, S3.encGForm, ih]
  | allS _ _ ih => simp [S4.encArithCode, S3.toGFormula, S3.encGForm, ih]

lemma isPureArithGTerm_toGTerm (t : NTerm) : isPureArithGTerm (S3.toGTerm t) = true := by
  induction t with
  | zero | one | var _ => rfl
  | add _ _ ih1 ih2 => simp [S3.toGTerm, isPureArithGTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [S3.toGTerm, isPureArithGTerm, ih1, ih2]

lemma isPureArithGForm_toGFormula {φ : Formula} (h : φ.IsArithmetical) :
    isPureArithGForm (S3.toGFormula φ) = true := by
  induction φ with
  | falsum => rfl
  | eq _ _ | lt _ _ => simp [S3.toGFormula, isPureArithGForm, isPureArithGTerm_toGTerm]
  | mem _ _ | allS _ _ _ => exact False.elim h
  | imp _ _ ih1 ih2 => simp [S3.toGFormula, isPureArithGForm, ih1 h.1, ih2 h.2]
  | allN _ _ ih => simp [S3.toGFormula, isPureArithGForm, ih h]

lemma toGTerm_ofGTerm_of_pure {t : S3.GTerm} (h : isPureArithGTerm t = true) :
    S3.toGTerm (S3.ofGTerm t) = t := by
  induction t with
  | zero | one | var _ => rfl
  | cN _ => simp [isPureArithGTerm] at h
  | add _ _ ih1 ih2 =>
    simp only [isPureArithGTerm, Bool.and_eq_true] at h
    simp [S3.ofGTerm, S3.toGTerm, ih1 h.1, ih2 h.2]
  | mul _ _ ih1 ih2 =>
    simp only [isPureArithGTerm, Bool.and_eq_true] at h
    simp [S3.ofGTerm, S3.toGTerm, ih1 h.1, ih2 h.2]

lemma ofGFormula_of_pure {g : S3.GFormula} (h : isPureArithGForm g = true) :
    (S3.ofGFormula g).IsArithmetical ∧ S3.toGFormula (S3.ofGFormula g) = g := by
  induction g with
  | falsum => exact ⟨trivial, rfl⟩
  | eq s t =>
    simp only [isPureArithGForm, Bool.and_eq_true] at h
    exact ⟨trivial, by simp [S3.ofGFormula, S3.toGFormula, toGTerm_ofGTerm_of_pure h.1, toGTerm_ofGTerm_of_pure h.2]⟩
  | lt s t =>
    simp only [isPureArithGForm, Bool.and_eq_true] at h
    exact ⟨trivial, by simp [S3.ofGFormula, S3.toGFormula, toGTerm_ofGTerm_of_pure h.1, toGTerm_ofGTerm_of_pure h.2]⟩
  | mem _ _ | allS _ _ _ => simp [isPureArithGForm] at h
  | imp φ ψ ihφ ihψ =>
    simp only [isPureArithGForm, Bool.and_eq_true] at h
    obtain ⟨a1, e1⟩ := ihφ h.1; obtain ⟨a2, e2⟩ := ihψ h.2
    exact ⟨⟨a1, a2⟩, by simp [S3.ofGFormula, S3.toGFormula, e1, e2]⟩
  | allN i φ ih =>
    obtain ⟨a1, e1⟩ := ih h
    exact ⟨a1, by simp [S3.ofGFormula, S3.toGFormula, e1]⟩

lemma gfWfSentence_toGFormula (φ : Formula) :
    gfWfSentence (S3.toGFormula φ) = S3.toGFormula (wfSentence φ) := rfl

private lemma primrec_strong1 {f : ℕ → ℕ} {g : List ℕ → ℕ} (hg : Primrec g)
    (heq : ∀ n, f n = g ((List.range n).map f)) : Primrec f := by
  have hs : Primrec (fun p : ℕ × List ℕ => p.2 ++ [g p.2]) :=
    Primrec.list_concat.comp Primrec.snd (hg.comp Primrec.snd)
  have hr := Primrec.nat_rec₁ ([] : List ℕ) hs.to₂
  have hrec : Primrec (fun n => (List.range n).map f) := hr.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.range_succ, List.map_append, List.map_singleton]
      rw [heq k, ← ih]
  exact (hg.comp hrec).of_eq fun n => (heq n).symm

private lemma map_range_getD_m {f : ℕ → ℕ} {n k : ℕ} (hk : k < n) :
    ((List.range n).map f).getD k 0 = f k := by
  simp [List.getD, List.getElem?_map, List.getElem?_range hk]

private lemma primrec_isPureArithGTermCode : Primrec isPureArithGTermCode := by
  refine primrec_strong1 (f := isPureArithGTermCode)
    (g := fun L : List ℕ =>
      let s := L.length
      if s < 2 then 1
      else if s % 4 = 2 then 1
      else if s % 4 = 3 then 0
      else
        let q := Nat.unpair (s / 4 - 1)
        if L.getD q.1 0 = 1 then L.getD q.2 0 else 0) ?_ ?_
  · have hs := Primrec.list_length (α := ℕ)
    have hm := Primrec.nat_mod.comp hs (Primrec.const 4)
    have hd := Primrec.nat_div.comp hs (Primrec.const 4)
    have hq := Primrec.unpair.comp (Primrec.nat_sub.comp hd (Primrec.const 1))
    have ha := (Primrec.list_getD 0).comp Primrec.id (Primrec.fst.comp hq)
    have hb := (Primrec.list_getD 0).comp Primrec.id (Primrec.snd.comp hq)
    refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt hs (Primrec.const 2)) (Primrec.const 1) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 2)) (Primrec.const 1) ?_
    refine Primrec.ite (Primrec.eq.comp hm (Primrec.const 3)) (Primrec.const 0) ?_
    exact Primrec.ite (Primrec.eq.comp ha (Primrec.const 1)) hb (Primrec.const 0)
  · intro s
    simp only [List.length_map, List.length_range]
    match s with
    | 0 => simp [isPureArithGTermCode, S3.decGTerm, isPureArithGTerm]
    | 1 => simp [isPureArithGTermCode, S3.decGTerm, isPureArithGTerm]
    | m + 2 =>
      unfold isPureArithGTermCode; rw [S3.decGTerm]
      have hge : ¬ m + 2 < 2 := by omega
      simp only [hge, ↓reduceIte]
      by_cases h2 : (m + 2) % 4 = 2
      · simp [h2, isPureArithGTerm]
      · by_cases h3 : (m + 2) % 4 = 3
        · simp [h3, isPureArithGTerm]
        · set q := Nat.unpair ((m + 2) / 4 - 1)
          have ha : q.1 < m + 2 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
          have hb : q.2 < m + 2 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
          rw [map_range_getD_m ha, map_range_getD_m hb]
          by_cases h0 : (m + 2) % 4 = 0
          · simp [h0, isPureArithGTerm, q]
            cases isPureArithGTerm (S3.decGTerm (Nat.unpair ((m + 2) / 4 - 1)).1) <;>
            cases isPureArithGTerm (S3.decGTerm (Nat.unpair ((m + 2) / 4 - 1)).2) <;> rfl
          · simp [h2, h3, h0, isPureArithGTerm, q]
            cases isPureArithGTerm (S3.decGTerm (Nat.unpair ((m + 2) / 4 - 1)).1) <;>
            cases isPureArithGTerm (S3.decGTerm (Nat.unpair ((m + 2) / 4 - 1)).2) <;> rfl

private lemma primrec_isPureArithCode : Primrec isPureArithCode := by
  have hN : Primrec isPureArithGFormCodeN := by
    refine primrec_strong1 (f := isPureArithGFormCodeN)
      (g := fun L : List ℕ =>
        let f := L.length
        if f = 0 then 1
        else
          let tag := (f - 1) % 6
          let q := Nat.unpair ((f - 1) / 6)
          if tag < 2 then if isPureArithGTermCode q.1 = 1 then isPureArithGTermCode q.2 else 0
          else if tag = 3 then if L.getD q.1 0 = 1 then L.getD q.2 0 else 0
          else if tag = 4 then L.getD q.2 0
          else 0) ?_ ?_
    · have hf := Primrec.list_length (α := ℕ)
      have hm := Primrec.nat_sub.comp hf (Primrec.const 1)
      have htag := Primrec.nat_mod.comp hm (Primrec.const 6)
      have hq := Primrec.unpair.comp (Primrec.nat_div.comp hm (Primrec.const 6))
      have hq1 := Primrec.fst.comp hq; have hq2 := Primrec.snd.comp hq
      have ht1 := primrec_isPureArithGTermCode.comp hq1
      have ht2 := primrec_isPureArithGTermCode.comp hq2
      have hL1 := (Primrec.list_getD 0).comp Primrec.id hq1
      have hL2 := (Primrec.list_getD 0).comp Primrec.id hq2
      refine Primrec.ite (Primrec.eq.comp hf (Primrec.const 0)) (Primrec.const 1) ?_
      refine Primrec.ite (PrimrecRel.comp Primrec.nat_lt htag (Primrec.const 2))
        (Primrec.ite (Primrec.eq.comp ht1 (Primrec.const 1)) ht2 (Primrec.const 0)) ?_
      refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3))
        (Primrec.ite (Primrec.eq.comp hL1 (Primrec.const 1)) hL2 (Primrec.const 0)) ?_
      exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hL2 (Primrec.const 0)
    · intro f
      simp only [List.length_map, List.length_range]
      match f with
      | 0 => simp [isPureArithGFormCodeN, S3.decGForm, isPureArithGForm]
      | m + 1 =>
        unfold isPureArithGFormCodeN; rw [S3.decGForm]
        set q := Nat.unpair (m / 6)
        have ha : q.1 < m + 1 := lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)
        have hb : q.2 < m + 1 := lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)
        have hne : m + 1 ≠ 0 := by omega
        have hsub : m + 1 - 1 = m := by omega
        simp only [hne, hsub, ↓reduceIte]
        by_cases h0 : m % 6 = 0
        · simp [h0, isPureArithGForm, isPureArithGTermCode]
          cases isPureArithGTerm (S3.decGTerm (Nat.unpair (m / 6)).1) <;>
          cases isPureArithGTerm (S3.decGTerm (Nat.unpair (m / 6)).2) <;> rfl
        · by_cases h1 : m % 6 = 1
          · simp [h1, isPureArithGForm, isPureArithGTermCode]
            cases isPureArithGTerm (S3.decGTerm (Nat.unpair (m / 6)).1) <;>
            cases isPureArithGTerm (S3.decGTerm (Nat.unpair (m / 6)).2) <;> rfl
          · have hge : ¬ m % 6 < 2 := by omega
            by_cases h2 : m % 6 = 2
            · simp [h2, isPureArithGForm]
            · by_cases h3 : m % 6 = 3
              · rw [map_range_getD_m ha, map_range_getD_m hb]
                simp [h3, isPureArithGForm, q]
                cases isPureArithGForm (S3.decGForm (Nat.unpair (m / 6)).1) <;>
                cases isPureArithGForm (S3.decGForm (Nat.unpair (m / 6)).2) <;> rfl
              · by_cases h4 : m % 6 = 4
                · rw [map_range_getD_m hb]
                  simp [h4, isPureArithGForm, q]
                · simp [h0, h1, h2, h3, h4, hge, isPureArithGForm]
  exact (Primrec.ite (Primrec.eq.comp hN (Primrec.const 1)) (Primrec.const true) (Primrec.const false)).of_eq
    fun f => by unfold isPureArithCode isPureArithGFormCodeN; cases isPureArithGForm (S3.decGForm f) <;> rfl

private lemma primrec_wfCloseCode : Primrec wfCloseCode := by
  let cNegMem0 : ℕ := S3.encGForm (gfNeg (.mem (.var 0) (.var 0)))
  let cMem1 : ℕ := S3.encGForm (.mem (.var 1) (.var 0))
  let cExN1 : ℕ := S3.encGForm (gfExN 1 (.mem (.var 1) (.var 0)))
  let encImp (a b : ℕ) : ℕ := 4 + 6 * Nat.pair a b
  let encAllN (i a : ℕ) : ℕ := 5 + 6 * Nat.pair i a
  let encAllS (i a : ℕ) : ℕ := 6 + 6 * Nat.pair i a
  let wfOfCode (fc : ℕ) : ℕ :=
    encAllS 0 (encImp cExN1
      (encImp (encAllN 1 (encImp (encImp (encImp cMem1 (encImp (encAllN 0 (encImp fc cNegMem0)) 0)) 0) 0)) 0))
  have hwf_p : Primrec wfOfCode := by
    have pImp : Primrec₂ encImp :=
      Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 6) Primrec₂.natPair)
    have pAllN : Primrec₂ encAllN :=
      Primrec.nat_add.comp (Primrec.const 5) (Primrec.nat_mul.comp (Primrec.const 6) Primrec₂.natPair)
    have pAllS : Primrec₂ encAllS :=
      Primrec.nat_add.comp (Primrec.const 6) (Primrec.nat_mul.comp (Primrec.const 6) Primrec₂.natPair)
    have h0 := pImp.comp Primrec.id (Primrec.const cNegMem0)
    have h1 := pAllN.comp (Primrec.const 0) h0
    have h2 := pImp.comp (pImp.comp (Primrec.const cMem1) (pImp.comp h1 (Primrec.const 0))) (Primrec.const 0)
    have h3 := pImp.comp (pAllN.comp (Primrec.const 1) (pImp.comp h2 (Primrec.const 0))) (Primrec.const 0)
    exact pAllS.comp (Primrec.const 0) (pImp.comp (Primrec.const cExN1) h3)
  have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
    (Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd) Primrec.snd Primrec.fst).of_eq
      fun ⟨a, b⟩ => by by_cases h : a ≤ b; simp [h]; simp [h]; omega
  have hnv : Primrec (fun fc : ℕ => (gfWfSentence (S3.decGForm fc)).maxNVar) := by
    have h1 : Primrec (fun fc : ℕ => max 2 (S3.gfMaxNVarCode fc)) :=
      hmax.comp (Primrec.const 2) S3.primrec_gfMaxNVarCode
    refine h1.of_eq fun fc => ?_
    simp [gfWfSentence, gfExN, gfNeg, S3.gfAnd, S3.GFormula.maxNVar, S3.GTerm.maxNVar, S3.gfMaxNVarCode]
    omega
  have hsv : Primrec (fun fc : ℕ => (gfWfSentence (S3.decGForm fc)).maxSVar) := by
    have h1 : Primrec (fun fc : ℕ => max 1 (S3.gfMaxSVarCode fc)) :=
      hmax.comp (Primrec.const 1) S3.primrec_gfMaxSVarCode
    refine h1.of_eq fun fc => ?_
    simp [gfWfSentence, gfExN, gfNeg, S3.gfAnd, S3.GFormula.maxSVar, S3.GSet.maxSVar, S3.gfMaxSVarCode]
    omega
  exact (S3.primrec_closeSCode.comp hsv (S3.primrec_closeNCode.comp hnv hwf_p)).of_eq fun fc => by
    unfold wfCloseCode S3.gfCloseAll
    have hgen : ∀ g : S3.GFormula, wfOfCode (S3.encGForm g) = S3.encGForm (gfWfSentence g) := fun _ => rfl
    have hwf_eq : wfOfCode fc = S3.encGForm (gfWfSentence (S3.decGForm fc)) := by
      rw [← hgen (S3.decGForm fc), S3.encGForm_decGForm]
    rw [hwf_eq, S3.closeNCode_eq, S3.closeSCode_eq]

private lemma primrec_closedWF : Primrec₂ closedWF :=
  S3.primrec_closedByDepth.comp (primrec_wfCloseCode.comp Primrec.fst) Primrec.snd

private lemma wf_of_sat_wfSentence {φ : Formula} (harith : φ.IsArithmetical)
    (hsat : standardModel.Sat (wfSentence φ) (fun _ => 0) (fun _ => ⟨Set.univ, trivial⟩)) :
    WellFounded fun a b : ℕ =>
      standardModel.Sat φ (Function.update (Function.update (fun _ => 0) 0 a) 1 b)
        (fun _ => ⟨Set.univ, trivial⟩) := by
  let rφ (a b : ℕ) : Prop :=
    standardModel.Sat φ (Function.update (Function.update (fun _ => 0) 0 a) 1 b)
      (fun _ => ⟨Set.univ, trivial⟩)
  have hsat_arith_σ : ∀ (ρ : ℕ → ℕ) (σ₁ σ₂ : ℕ → standardModel.sets),
      standardModel.Sat φ ρ σ₁ ↔ standardModel.Sat φ ρ σ₂ := by
    have hgen : ∀ (ψ : Formula), ψ.IsArithmetical → ∀ (ρ : ℕ → ℕ) (σ₁ σ₂ : ℕ → standardModel.sets),
        standardModel.Sat ψ ρ σ₁ ↔ standardModel.Sat ψ ρ σ₂ := by
      intro ψ ha
      induction ψ with
      | falsum | eq _ _ | lt _ _ => intros; rfl
      | mem _ _ | allS _ _ _ => exact False.elim ha
      | imp α β ih1 ih2 =>
        intro ρ σ₁ σ₂
        rw [HenkinModel.Sat, HenkinModel.Sat, ih1 ha.1 ρ σ₁ σ₂, ih2 ha.2 ρ σ₁ σ₂]
      | allN i α ih =>
        intro ρ σ₁ σ₂
        simp only [HenkinModel.Sat]
        exact forall_congr' fun m => ih ha _ σ₁ σ₂
    exact hgen φ harith
  simp only [wfSentence, Formula.exN, Formula.and, Formula.neg, HenkinModel.Sat, HenkinModel.evalT] at hsat
  refine ⟨fun n => ?_⟩
  by_contra hnacc
  let S : Set ℕ := {m | ¬ Acc rφ m}
  let uS : standardModel.sets := ⟨Set.univ, trivial⟩
  let sS : standardModel.sets := ⟨S, trivial⟩
  have hne : ∃ m : ℕ, m ∈ S := ⟨n, hnacc⟩
  have hstep := hsat sS (fun hall => by
    obtain ⟨m, hm⟩ := hne
    exact hall m (by
      change (Function.update (fun _ => uS) 0 sS 0).1
        (Function.update (fun _ => 0) 1 m 1)
      simp only [Function.update_self]
      exact hm))
  apply hstep
  intro y hy
  apply hy
  intro h1
  have hyS : y ∈ S := by
    change (Function.update (fun _ => uS) 0 sS 0).1
      (Function.update (fun _ => 0) 1 y 1) at h1
    simp only [Function.update_self] at h1
    exact h1
  intro hall
  apply hyS
  refine Acc.intro y fun x hxy => ?_
  by_contra hxna
  have hx1 : standardModel.Sat φ
      (Function.update (Function.update (fun _ => 0) 1 y) 0 x)
      (Function.update (fun _ => uS) 0 sS) := by
    have hupd : Function.update (Function.update (fun _ : ℕ => 0) 1 y) 0 x =
        Function.update (Function.update (fun _ : ℕ => 0) 0 x) 1 y :=
      Function.update_comm (by decide : (1 : ℕ) ≠ 0) y x (fun _ => 0)
    rw [hupd, hsat_arith_σ _ _ (fun _ => uS)]
    exact hxy
  exact hall x hx1 (by
    change (Function.update (fun _ => uS) 0 sS 0).1
      (Function.update (Function.update (fun _ => 0) 1 y) 0 x 0)
    simp only [Function.update_self]
    exact hxna)

private lemma sat_of_closed_gfCloseAll {ψ : Formula} {d : ℕ}
    (hcl : S3.closedByDepth (S3.encGForm (S3.gfCloseAll (S3.toGFormula ψ))) d = true) :
    standardModel.Sat ψ (fun _ => 0) (fun _ => ⟨Set.univ, trivial⟩) := by
  have hsat_cl := S3.tableau_sound (𝔐 := standardModel) hcl standardModel_isZ2Model
    (fun _ => 0) (fun _ => ⟨Set.univ, trivial⟩) (fun _ => 0) (fun _ => ⟨Set.univ, trivial⟩)
  rw [S3.gsat_gfCloseAll] at hsat_cl
  exact (S3.gsat_toGFormula standardModel _ _ ψ _ _).mp
    (hsat_cl (fun _ => 0) (fun _ => ⟨Set.univ, trivial⟩))

lemma wf_of_closedWF (fc d : ℕ) (hp : isPureArithCode fc = true) (hcl : closedWF fc d = true) :
    ∃ φ : Formula, φ.IsArithmetical ∧ S4.encArithCode φ = fc ∧
      WellFounded fun a b : ℕ =>
        standardModel.Sat φ (Function.update (Function.update (fun _ => 0) 0 a) 1 b)
          (fun _ => ⟨Set.univ, trivial⟩) := by
  generalize hφ : S3.ofGFormula (S3.decGForm fc) = φ
  obtain ⟨harith, hto⟩ := ofGFormula_of_pure hp
  rw [hφ] at harith hto
  have henc : S4.encArithCode φ = fc := by
    rw [encArithCode_eq, hto, S3.encGForm_decGForm]
  refine ⟨φ, harith, henc, ?_⟩
  have hwf_code : wfCloseCode fc = S3.encGForm (S3.gfCloseAll (S3.toGFormula (wfSentence φ))) := by
    unfold wfCloseCode
    exact congrArg (fun x => S3.encGForm (S3.gfCloseAll x)) (by rw [← hto, gfWfSentence_toGFormula])
  rw [closedWF, hwf_code] at hcl
  exact wf_of_sat_wfSentence harith (sat_of_closed_gfCloseAll hcl)

lemma z2Ordinal_lt_omega1CK : z2Ordinal < omega1CK := by
  let R := S4.rAllTop isPureArithCode closedWF
  have hWO : IsWellOrder ℕ R := S4.isWellOrder_rAllTop isPureArithCode closedWF wf_of_closedWF
  have hComp : ComputablePred (fun p : ℕ × ℕ => R p.1 p.2) := by
    have hp : Primrec (fun p : ℕ × ℕ => S4.rAllTopBool isPureArithCode closedWF p.1 p.2) :=
      S4.primrec_rAllTopBool isPureArithCode closedWF primrec_isPureArithCode primrec_closedWF
    have hpp : PrimrecPred (fun p : ℕ × ℕ => S4.rAllTopBool isPureArithCode closedWF p.1 p.2 = true) :=
      ⟨inferInstance, hp.of_eq (fun p => by simp)⟩
    exact hpp.computablePred
  have hle_typein : z2Ordinal ≤ @Ordinal.typein ℕ R hWO 0 := by
    refine csSup_le' ?_
    rintro o ⟨r, hr, φ, harith, hdef, hprov, rfl⟩
    obtain ⟨d, hd⟩ := S3.tableau_complete (wfSentence φ) hprov
    have hA : isPureArithCode (S4.encArithCode φ) = true := by
      unfold isPureArithCode
      rw [encArithCode_eq, S3.decGForm_encGForm]
      exact isPureArithGForm_toGFormula harith
    have hC : closedWF (S4.encArithCode φ) d = true := by
      unfold closedWF wfCloseCode
      rw [encArithCode_eq, S3.decGForm_encGForm, gfWfSentence_toGFormula]
      exact hd
    exact S4.type_le_typein_zero_rAllTop isPureArithCode closedWF hr.1 harith hdef hA hC hWO
  have hbdd_ck : BddAbove {o | ∃ (r : ℕ → ℕ → Prop) (h : IsComputableWellOrder r), @Ordinal.type ℕ r h.1 = o} :=
    bddAbove_ordTypes (fun _ ⟨r, h, ho⟩ => ⟨r, h.1, ho⟩)
  have hle_ck : @Ordinal.type ℕ R hWO ≤ omega1CK :=
    le_csSup hbdd_ck ⟨R, ⟨hWO, hComp⟩, rfl⟩
  exact lt_of_le_of_lt hle_typein (lt_of_lt_of_le (@Ordinal.typein_lt_type ℕ R hWO 0) hle_ck)

end WpPTO.Main

theorem OMA.solution : type_of% @OMA.S_wp_proof_theoretic_ordinal.main :=
  ⟨WpPTO.Main.gamma0_lt_z2Ordinal, WpPTO.Main.z2Ordinal_lt_omega1CK⟩
