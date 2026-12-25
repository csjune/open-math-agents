import OMAStatements.S_knotted_polygon_growth_rate_equals_unknot

-- Reduction knotted-polygon-growth-rate-equals-unknot.R1 of Do knotted ring polymers have the same growth rate as unknotted ones?
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_knotted_polygon_growth_rate_equals_unknot_R1

open Filter Topology OMA.S_knotted_polygon_growth_rate_equals_unknot

/-- H1 (Soteros–Sumners–Whittington concatenation lower bound): every lattice knot type `q` admits
an even length shift `2 * m` and constant `C > 0` such that unknotted polygons embed into polygons
of type `q` up to multiplicity `C` for all large even lengths. -/
def H1 : Prop :=
  ∀ (n₀ : ℕ) (q : Fin n₀ → Fin 3 → ℤ), q ∈ polygons n₀ →
    ∃ (m C : ℕ), 0 < C ∧
      ∀ᶠ k : ℕ in atTop, knotCount (2 * k) square ≤ C * knotCount (2 * (k + m)) q

/-- H2 (open upper growth-rate bound): the upper growth rate of lattice polygons of any fixed knot
type `q` does not exceed the unknot growth rate `μ₀`. -/
def H2 : Prop :=
  ∀ (n₀ : ℕ) (q : Fin n₀ → Fin 3 → ℤ), q ∈ polygons n₀ → ∀ μ₀ : ℝ,
    Tendsto (fun k : ℕ => (knotCount (2 * k) square : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))))
      atTop (𝓝 μ₀) →
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k : ℕ in atTop,
        (knotCount (2 * k) q : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤ μ₀ + ε

section

private lemma finRotate_val_lt {n j : ℕ} (hj : j + 1 < n) :
    finRotate n ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨j + 1, hj⟩ := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  ext
  change (j + (1 : Fin n).val) % n = j + 1
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt hj]

private lemma finRotate_val_last {n : ℕ} (hn : 1 ≤ n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m => exact finRotate_last'

private lemma polygons_finite (n : ℕ) : (polygons n).Finite := by
  have hbound : ∀ w ∈ polygons n, ∀ (j : ℕ) (hj : j < n) (c : Fin 3),
      |w ⟨j, hj⟩ c| ≤ (j : ℤ) := by
    intro w hw j
    induction j with
    | zero =>
      intro hj c
      have hw0 : w ⟨0, hj⟩ = 0 := hw.2.2.1 ⟨0, hj⟩ rfl
      simp [hw0]
    | succ j ih =>
      intro hj c
      have hj' : j < n := Nat.lt_of_succ_lt hj
      have hadj : Adjacent (w ⟨j, hj'⟩) (w ⟨j + 1, hj⟩) := by
        simpa [finRotate_val_lt hj] using hw.2.2.2 ⟨j, hj'⟩
      have hstep : |w ⟨j, hj'⟩ c - w ⟨j + 1, hj⟩ c| ≤ 1 := by
        have hle : |w ⟨j, hj'⟩ c - w ⟨j + 1, hj⟩ c| ≤
            ∑ d : Fin 3, |w ⟨j, hj'⟩ d - w ⟨j + 1, hj⟩ d| :=
          Finset.single_le_sum (f := fun d => |w ⟨j, hj'⟩ d - w ⟨j + 1, hj⟩ d|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
        exact hle.trans hadj.le
      have hih := ih hj' c
      have htri : |w ⟨j + 1, hj⟩ c| ≤ |w ⟨j, hj'⟩ c| + |w ⟨j, hj'⟩ c - w ⟨j + 1, hj⟩ c| := by
        calc
          |w ⟨j + 1, hj⟩ c| = |w ⟨j, hj'⟩ c - (w ⟨j, hj'⟩ c - w ⟨j + 1, hj⟩ c)| := by
            congr 1; ring
          _ ≤ |w ⟨j, hj'⟩ c| + |w ⟨j, hj'⟩ c - w ⟨j + 1, hj⟩ c| :=
            abs_sub (w ⟨j, hj'⟩ c) (w ⟨j, hj'⟩ c - w ⟨j + 1, hj⟩ c)
      push_cast
      linarith
  have hsub : polygons n ⊆
      (Set.univ : Set (Fin n)).pi fun _ =>
        (Set.univ : Set (Fin 3)).pi fun _ => Set.Icc (-(n : ℤ)) (n : ℤ) := by
    intro w hw i _ c _
    have hb := hbound w hw i.val i.isLt c
    have hi : (i.val : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr i.isLt.le
    rw [abs_le] at hb
    exact ⟨by linarith, by linarith⟩
  have hfin : ((Set.univ : Set (Fin n)).pi fun _ =>
      (Set.univ : Set (Fin 3)).pi fun _ => Set.Icc (-(n : ℤ)) (n : ℤ)).Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc (-(n : ℤ)) (n : ℤ)
  exact hfin.subset hsub

private lemma rect_mem_polygons {k : ℕ} (hk : 2 ≤ k) :
    (fun i : Fin (2 * k) =>
      if i.val < k then ![(i.val : ℤ), 0, 0]
      else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]) ∈ polygons (2 * k) := by
  set r : Fin (2 * k) → Fin 3 → ℤ := fun i =>
    if i.val < k then ![(i.val : ℤ), 0, 0]
    else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]
  have hr0_lt : ∀ i : Fin (2 * k), i.val < k → r i 0 = (i.val : ℤ) := by
    intro i hi; simp [r, hi]
  have hr0_ge : ∀ i : Fin (2 * k), ¬ i.val < k → r i 0 = ((2 * k - 1 - i.val : ℕ) : ℤ) := by
    intro i hi; simp [r, hi]
  have hr1_lt : ∀ i : Fin (2 * k), i.val < k → r i 1 = 0 := by
    intro i hi; simp [r, hi]
  have hr1_ge : ∀ i : Fin (2 * k), ¬ i.val < k → r i 1 = 1 := by
    intro i hi; simp [r, hi]
  have hr2 : ∀ i : Fin (2 * k), r i 2 = 0 := by
    intro i; by_cases hi : i.val < k <;> simp [r, hi]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := congrFun hij 1
    have h0 := congrFun hij 0
    ext
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · rw [hr0_lt i hi, hr0_lt j hj] at h0; omega
    · rw [hr1_lt i hi, hr1_ge j hj] at h1; omega
    · rw [hr1_ge i hi, hr1_lt j hj] at h1; omega
    · rw [hr0_ge i hi, hr0_ge j hj] at h0
      have hi2 := i.isLt
      have hj2 := j.isLt
      omega
  · intro i hi0
    have hlt : i.val < k := by omega
    ext c
    fin_cases c
    · change r i 0 = 0; rw [hr0_lt i hlt, hi0]; rfl
    · change r i 1 = 0; exact hr1_lt i hlt
    · change r i 2 = 0; exact hr2 i
  · intro i
    unfold Adjacent
    rw [Fin.sum_univ_three, hr2, hr2, sub_self, abs_zero, add_zero]
    by_cases h1 : i.val + 1 < k
    · have hi : i.val < k := by omega
      have hrot : finRotate (2 * k) i = ⟨i.val + 1, by omega⟩ := by
        simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) (by omega)
      rw [hrot, hr0_lt i hi, hr0_lt ⟨i.val + 1, by omega⟩ h1,
        hr1_lt i hi, hr1_lt ⟨i.val + 1, by omega⟩ h1]
      have hdiff : ((i.val : ℤ) - ((i.val + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
      rw [hdiff]
      norm_num
    · by_cases h2 : i.val + 1 = k
      · have hi : i.val < k := by omega
        have hrot : finRotate (2 * k) i = ⟨i.val + 1, by omega⟩ := by
          simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) (by omega)
        have hnot : ¬ (i.val + 1 < k) := by omega
        rw [hrot, hr0_lt i hi, hr0_ge ⟨i.val + 1, by omega⟩ hnot,
          hr1_lt i hi, hr1_ge ⟨i.val + 1, by omega⟩ hnot]
        have hsub : 2 * k - 1 - (i.val + 1) = i.val := by omega
        dsimp only
        rw [hsub]
        norm_num
      · by_cases h3 : i.val + 1 < 2 * k
        · have hi : ¬ (i.val < k) := by omega
          have hrot : finRotate (2 * k) i = ⟨i.val + 1, h3⟩ := by
            simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) h3
          have hnot : ¬ (i.val + 1 < k) := by omega
          rw [hrot, hr0_ge i hi, hr0_ge ⟨i.val + 1, h3⟩ hnot,
            hr1_ge i hi, hr1_ge ⟨i.val + 1, h3⟩ hnot]
          dsimp only
          have hsub : ((2 * k - 1 - i.val : ℕ) : ℤ) - ((2 * k - 1 - (i.val + 1) : ℕ) : ℤ) = 1 := by
            have : 2 * k - 1 - i.val = (2 * k - 1 - (i.val + 1)) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hsub]
          norm_num
        · have hilt := i.isLt
          have hsub : 2 * k - 1 - i.val = 0 := by omega
          have hi : ¬ (i.val < k) := by omega
          have h0lt : 0 < k := by omega
          have hilast : i = ⟨2 * k - 1, by omega⟩ := by ext; dsimp only; omega
          have hrot : finRotate (2 * k) i = ⟨0, by omega⟩ := by
            rw [hilast]
            exact finRotate_val_last (by omega)
          rw [hrot, hr0_ge i hi, hr0_lt ⟨0, by omega⟩ h0lt,
            hr1_ge i hi, hr1_lt ⟨0, by omega⟩ h0lt, hsub]
          norm_num

private lemma curve_rect_eq {k : ℕ} (hk : 2 ≤ k) :
    curve (fun i : Fin (2 * k) =>
      if i.val < k then ![(i.val : ℤ), 0, 0]
      else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]) =
      {p : Fin 3 → ℝ | p 2 = 0 ∧
        ((0 ≤ p 0 ∧ p 0 ≤ ((k - 1 : ℕ) : ℝ) ∧ (p 1 = 0 ∨ p 1 = 1)) ∨
          ((p 0 = 0 ∨ p 0 = ((k - 1 : ℕ) : ℝ)) ∧ 0 ≤ p 1 ∧ p 1 ≤ 1))} := by
  set r : Fin (2 * k) → Fin 3 → ℤ := fun i =>
    if i.val < k then ![(i.val : ℤ), 0, 0]
    else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]
  have hr0_lt : ∀ i : Fin (2 * k), i.val < k → (r i 0 : ℝ) = (i.val : ℝ) := by
    intro i hi; simp [r, hi]
  have hr0_ge : ∀ i : Fin (2 * k), ¬ i.val < k → (r i 0 : ℝ) = ((2 * k - 1 - i.val : ℕ) : ℝ) := by
    intro i hi; simp [r, hi]
  have hr1_lt : ∀ i : Fin (2 * k), i.val < k → (r i 1 : ℝ) = 0 := by
    intro i hi; simp [r, hi]
  have hr1_ge : ∀ i : Fin (2 * k), ¬ i.val < k → (r i 1 : ℝ) = 1 := by
    intro i hi; simp [r, hi]
  have hr2 : ∀ i : Fin (2 * k), (r i 2 : ℝ) = 0 := by
    intro i; by_cases hi : i.val < k <;> simp [r, hi]
  ext p
  simp only [curve, Set.mem_iUnion, segment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, u, v, hu, hv, huv, hp⟩
    have hp0 : p 0 = u * (r i 0 : ℝ) + v * (r (finRotate (2 * k) i) 0 : ℝ) := by
      have := congrFun hp 0
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hp1 : p 1 = u * (r i 1 : ℝ) + v * (r (finRotate (2 * k) i) 1 : ℝ) := by
      have := congrFun hp 1
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hp2 : p 2 = u * (r i 2 : ℝ) + v * (r (finRotate (2 * k) i) 2 : ℝ) := by
      have := congrFun hp 2
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have h2eq : p 2 = 0 := by simp [hp2, hr2]
    refine ⟨h2eq, ?_⟩
    by_cases h1 : i.val + 1 < k
    · have hi : i.val < k := by omega
      have hrot : finRotate (2 * k) i = ⟨i.val + 1, by omega⟩ := by
        simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) (by omega)
      rw [hrot, hr0_lt i hi, hr0_lt ⟨i.val + 1, by omega⟩ h1] at hp0
      rw [hrot, hr1_lt i hi, hr1_lt ⟨i.val + 1, by omega⟩ h1] at hp1
      left
      refine ⟨by rw [hp0]; positivity, ?_, Or.inl (by linarith)⟩
      have hi1 : (i.val : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.val ≤ k - 1 by omega)
      have hi2 : ((i.val + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ k - 1 by omega)
      dsimp only at hp0
      nlinarith
    · by_cases h2 : i.val + 1 = k
      · have hi : i.val < k := by omega
        have hrot : finRotate (2 * k) i = ⟨i.val + 1, by omega⟩ := by
          simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) (by omega)
        have hnot : ¬ (i.val + 1 < k) := by omega
        rw [hrot, hr0_lt i hi, hr0_ge ⟨i.val + 1, by omega⟩ hnot] at hp0
        rw [hrot, hr1_lt i hi, hr1_ge ⟨i.val + 1, by omega⟩ hnot] at hp1
        dsimp only at hp0
        have hsub1 : i.val = k - 1 := by omega
        have hsub2 : 2 * k - 1 - (i.val + 1) = k - 1 := by omega
        rw [hsub2, hsub1] at hp0
        right
        exact ⟨Or.inr (by nlinarith), by linarith, by linarith⟩
      · by_cases h3 : i.val + 1 < 2 * k
        · have hi : ¬ (i.val < k) := by omega
          have hrot : finRotate (2 * k) i = ⟨i.val + 1, h3⟩ := by
            simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) h3
          have hnot : ¬ (i.val + 1 < k) := by omega
          rw [hrot, hr0_ge i hi, hr0_ge ⟨i.val + 1, h3⟩ hnot] at hp0
          rw [hrot, hr1_ge i hi, hr1_ge ⟨i.val + 1, h3⟩ hnot] at hp1
          dsimp only at hp0
          left
          refine ⟨by rw [hp0]; positivity, ?_, Or.inr (by linarith)⟩
          have hb1 : ((2 * k - 1 - i.val : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * k - 1 - i.val ≤ k - 1 by omega)
          have hb2 : ((2 * k - 1 - (i.val + 1) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * k - 1 - (i.val + 1) ≤ k - 1 by omega)
          nlinarith
        · have hilt := i.isLt
          have hsub : 2 * k - 1 - i.val = 0 := by omega
          have hi : ¬ (i.val < k) := by omega
          have h0lt : 0 < k := by omega
          have hilast : i = ⟨2 * k - 1, by omega⟩ := by ext; dsimp only; omega
          have hrot : finRotate (2 * k) i = ⟨0, by omega⟩ := by
            rw [hilast]
            exact finRotate_val_last (by omega)
          rw [hrot, hr0_ge i hi, hr0_lt ⟨0, by omega⟩ h0lt, hsub] at hp0
          rw [hrot, hr1_ge i hi, hr1_lt ⟨0, by omega⟩ h0lt] at hp1
          dsimp only at hp0
          right
          exact ⟨Or.inl (by simp [hp0]), by linarith, by linarith⟩
  · rintro ⟨hp2, ⟨hp0l, hp0u, hp1 | hp1⟩ | ⟨hp0 | hp0, hp1l, hp1u⟩⟩
    · by_cases htop : p 0 = ((k - 1 : ℕ) : ℝ)
      · refine ⟨⟨k - 1, by omega⟩, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
        ext c
        have hlt : k - 1 < k := by omega
        fin_cases c
        · change (1 : ℝ) * (r ⟨k - 1, by omega⟩ 0 : ℝ) + 0 * _ = p 0
          rw [hr0_lt ⟨k - 1, by omega⟩ hlt, htop]; simp
        · change (1 : ℝ) * (r ⟨k - 1, by omega⟩ 1 : ℝ) + 0 * _ = p 1
          rw [hr1_lt ⟨k - 1, by omega⟩ hlt, hp1]; simp
        · change (1 : ℝ) * (r ⟨k - 1, by omega⟩ 2 : ℝ) + 0 * _ = p 2
          rw [hr2, hp2]; simp
      · have hp0lt : p 0 < ((k - 1 : ℕ) : ℝ) := lt_of_le_of_ne hp0u htop
        set j : ℕ := Nat.floor (p 0)
        have hjle : (j : ℝ) ≤ p 0 := Nat.floor_le hp0l
        have hjlt : p 0 < (j : ℝ) + 1 := Nat.lt_floor_add_one (p 0)
        have hjk : j + 1 < k := by
          have : j < k - 1 := by exact_mod_cast (hjle.trans_lt hp0lt)
          omega
        refine ⟨⟨j, by omega⟩, (j : ℝ) + 1 - p 0, p 0 - (j : ℝ),
          by linarith, by linarith, by ring, ?_⟩
        have hrot : finRotate (2 * k) ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ :=
          finRotate_val_lt (n := 2 * k) (j := j) (by omega)
        rw [hrot]
        have hjlt' : j < k := by omega
        ext c
        fin_cases c
        · change ((j : ℝ) + 1 - p 0) * (r ⟨j, by omega⟩ 0 : ℝ) +
            (p 0 - (j : ℝ)) * (r ⟨j + 1, by omega⟩ 0 : ℝ) = p 0
          rw [hr0_lt ⟨j, by omega⟩ hjlt', hr0_lt ⟨j + 1, by omega⟩ hjk]
          dsimp only; push_cast; ring
        · change ((j : ℝ) + 1 - p 0) * (r ⟨j, by omega⟩ 1 : ℝ) +
            (p 0 - (j : ℝ)) * (r ⟨j + 1, by omega⟩ 1 : ℝ) = p 1
          rw [hr1_lt ⟨j, by omega⟩ hjlt', hr1_lt ⟨j + 1, by omega⟩ hjk, hp1]; ring
        · change ((j : ℝ) + 1 - p 0) * (r ⟨j, by omega⟩ 2 : ℝ) +
            (p 0 - (j : ℝ)) * (r ⟨j + 1, by omega⟩ 2 : ℝ) = p 2
          rw [hr2, hr2, hp2]; ring
    · by_cases htop : p 0 = ((k - 1 : ℕ) : ℝ)
      · refine ⟨⟨k, by omega⟩, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
        ext c
        have hnot : ¬ (k < k) := lt_irrefl k
        have hsub : 2 * k - 1 - k = k - 1 := by omega
        fin_cases c
        · change (1 : ℝ) * (r ⟨k, by omega⟩ 0 : ℝ) + 0 * _ = p 0
          rw [hr0_ge ⟨k, by omega⟩ hnot, htop]; dsimp only; rw [hsub]; ring
        · change (1 : ℝ) * (r ⟨k, by omega⟩ 1 : ℝ) + 0 * _ = p 1
          rw [hr1_ge ⟨k, by omega⟩ hnot, hp1]; ring
        · change (1 : ℝ) * (r ⟨k, by omega⟩ 2 : ℝ) + 0 * _ = p 2
          rw [hr2, hp2]; ring
      · have hp0lt : p 0 < ((k - 1 : ℕ) : ℝ) := lt_of_le_of_ne hp0u htop
        set j : ℕ := Nat.floor (p 0)
        have hjle : (j : ℝ) ≤ p 0 := Nat.floor_le hp0l
        have hjlt : p 0 < (j : ℝ) + 1 := Nat.lt_floor_add_one (p 0)
        have hjk : j + 1 < k := by
          have : j < k - 1 := by exact_mod_cast (hjle.trans_lt hp0lt)
          omega
        set idx : ℕ := 2 * k - 2 - j
        refine ⟨⟨idx, by omega⟩, p 0 - (j : ℝ), (j : ℝ) + 1 - p 0,
          by linarith, by linarith, by ring, ?_⟩
        have hrot : finRotate (2 * k) ⟨idx, by omega⟩ = ⟨idx + 1, by omega⟩ :=
          finRotate_val_lt (n := 2 * k) (j := idx) (by omega)
        rw [hrot]
        have hnot1 : ¬ (idx < k) := by omega
        have hnot2 : ¬ (idx + 1 < k) := by omega
        have hs1 : 2 * k - 1 - idx = j + 1 := by omega
        have hs2 : 2 * k - 1 - (idx + 1) = j := by omega
        ext c
        fin_cases c
        · change (p 0 - (j : ℝ)) * (r ⟨idx, by omega⟩ 0 : ℝ) +
            ((j : ℝ) + 1 - p 0) * (r ⟨idx + 1, by omega⟩ 0 : ℝ) = p 0
          rw [hr0_ge ⟨idx, by omega⟩ hnot1, hr0_ge ⟨idx + 1, by omega⟩ hnot2]
          dsimp only; rw [hs1, hs2]; push_cast; ring
        · change (p 0 - (j : ℝ)) * (r ⟨idx, by omega⟩ 1 : ℝ) +
            ((j : ℝ) + 1 - p 0) * (r ⟨idx + 1, by omega⟩ 1 : ℝ) = p 1
          rw [hr1_ge ⟨idx, by omega⟩ hnot1, hr1_ge ⟨idx + 1, by omega⟩ hnot2, hp1]; ring
        · change (p 0 - (j : ℝ)) * (r ⟨idx, by omega⟩ 2 : ℝ) +
            ((j : ℝ) + 1 - p 0) * (r ⟨idx + 1, by omega⟩ 2 : ℝ) = p 2
          rw [hr2, hr2, hp2]; ring
    · refine ⟨⟨2 * k - 1, by omega⟩, p 1, 1 - p 1, hp1l, by linarith, by ring, ?_⟩
      have hrot : finRotate (2 * k) ⟨2 * k - 1, by omega⟩ = ⟨0, by omega⟩ :=
        finRotate_val_last (by omega)
      rw [hrot]
      have hnot : ¬ (2 * k - 1 < k) := by omega
      have h0lt : 0 < k := by omega
      ext c
      fin_cases c
      · change p 1 * (r ⟨2 * k - 1, by omega⟩ 0 : ℝ) + (1 - p 1) * (r ⟨0, by omega⟩ 0 : ℝ) = p 0
        rw [hr0_ge ⟨2 * k - 1, by omega⟩ hnot, hr0_lt ⟨0, by omega⟩ h0lt, hp0]
        dsimp only; rw [Nat.sub_self]; norm_num
      · change p 1 * (r ⟨2 * k - 1, by omega⟩ 1 : ℝ) + (1 - p 1) * (r ⟨0, by omega⟩ 1 : ℝ) = p 1
        rw [hr1_ge ⟨2 * k - 1, by omega⟩ hnot, hr1_lt ⟨0, by omega⟩ h0lt]; ring
      · change p 1 * (r ⟨2 * k - 1, by omega⟩ 2 : ℝ) + (1 - p 1) * (r ⟨0, by omega⟩ 2 : ℝ) = p 2
        rw [hr2, hr2, hp2]; ring
    · refine ⟨⟨k - 1, by omega⟩, 1 - p 1, p 1, by linarith, hp1l, by ring, ?_⟩
      have hrot : finRotate (2 * k) ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
        simpa [show k - 1 + 1 = k by omega] using finRotate_val_lt (n := 2 * k) (j := k - 1) (by omega)
      rw [hrot]
      have hlt : k - 1 < k := by omega
      have hnot : ¬ (k < k) := lt_irrefl k
      have hsub : 2 * k - 1 - k = k - 1 := by omega
      ext c
      fin_cases c
      · change (1 - p 1) * (r ⟨k - 1, by omega⟩ 0 : ℝ) + p 1 * (r ⟨k, by omega⟩ 0 : ℝ) = p 0
        rw [hr0_lt ⟨k - 1, by omega⟩ hlt, hr0_ge ⟨k, by omega⟩ hnot, hp0]
        dsimp only; rw [hsub]; ring
      · change (1 - p 1) * (r ⟨k - 1, by omega⟩ 1 : ℝ) + p 1 * (r ⟨k, by omega⟩ 1 : ℝ) = p 1
        rw [hr1_lt ⟨k - 1, by omega⟩ hlt, hr1_ge ⟨k, by omega⟩ hnot]; ring
      · change (1 - p 1) * (r ⟨k - 1, by omega⟩ 2 : ℝ) + p 1 * (r ⟨k, by omega⟩ 2 : ℝ) = p 2
        rw [hr2, hr2, hp2]; ring

private lemma rect_two_eq_square :
    (fun i : Fin (2 * 2) =>
      if i.val < 2 then ![(i.val : ℤ), 0, 0]
      else ![((2 * 2 - 1 - i.val : ℕ) : ℤ), 1, 0]) = square := by
  ext i c
  fin_cases i <;> fin_cases c <;> rfl

private lemma ambientIsotopic_rect_square {k : ℕ} (hk : 2 ≤ k) :
    AmbientIsotopic
      (curve (fun i : Fin (2 * k) =>
        if i.val < k then ![(i.val : ℤ), 0, 0]
        else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]))
      (curve square) := by
  let a : ℝ := ((k - 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by
    change (0 : ℝ) < ((k - 1 : ℕ) : ℝ)
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  let s : unitInterval → ℝ := fun t => 1 - (t : ℝ) + (t : ℝ) / a
  have hs_pos : ∀ t : unitInterval, 0 < s t := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    by_cases h0 : (t : ℝ) = 0
    · simp [s, h0]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
      have hdivpos : 0 < (t : ℝ) / a := div_pos htpos ha_pos
      linarith
  let h : unitInterval → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := fun t =>
    { toFun := fun p => ![s t * p 0, p 1, p 2]
      invFun := fun p => ![(s t)⁻¹ * p 0, p 1, p 2]
      left_inv := fun p => by
        ext c
        fin_cases c
        · simp [inv_mul_cancel_left₀ (hs_pos t).ne']
        · simp
        · simp
      right_inv := fun p => by
        ext c
        fin_cases c
        · simp [mul_inv_cancel_left₀ (hs_pos t).ne']
        · simp
        · simp
      continuous_toFun := continuous_pi fun c => by fin_cases c <;> fun_prop
      continuous_invFun := continuous_pi fun c => by fin_cases c <;> fun_prop }
  refine ⟨h, ?_, ?_, ?_⟩
  · refine continuous_pi fun c => ?_
    fin_cases c
    · change Continuous fun q : unitInterval × (Fin 3 → ℝ) =>
        (1 - (q.1 : ℝ) + (q.1 : ℝ) / a) * q.2 0
      fun_prop
    · change Continuous fun q : unitInterval × (Fin 3 → ℝ) => q.2 1
      fun_prop
    · change Continuous fun q : unitInterval × (Fin 3 → ℝ) => q.2 2
      fun_prop
  · ext p c
    fin_cases c <;> simp [h, s]
  · rw [curve_rect_eq hk, ← rect_two_eq_square, curve_rect_eq (le_refl 2)]
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hs1 : s 1 = 1 / a := by simp [s]
    have h2sub : (((2 - 1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [h2sub]
    have hh1 : ∀ (p : Fin 3 → ℝ),
        h 1 p 0 = (1 / a) * p 0 ∧ h 1 p 1 = p 1 ∧ h 1 p 2 = p 2 := by
      intro p
      exact ⟨by change s 1 * p 0 = (1 / a) * p 0; rw [hs1], rfl, rfl⟩
    constructor
    · rintro ⟨p, ⟨hp2, hbody⟩, rfl⟩
      rw [(hh1 p).1, (hh1 p).2.1, (hh1 p).2.2]
      refine ⟨hp2, ?_⟩
      rcases hbody with ⟨hp0l, hp0u, hp1⟩ | ⟨hp0, hp1l, hp1u⟩
      · left
        refine ⟨mul_nonneg (one_div_nonneg.mpr ha_pos.le) hp0l, ?_, hp1⟩
        rw [one_div_mul_eq_div, div_le_one ha_pos]
        exact hp0u
      · right
        refine ⟨?_, hp1l, hp1u⟩
        rcases hp0 with hp0 | hp0
        · left; simp [hp0]
        · right
          rw [hp0]
          exact one_div_mul_cancel ha_pos.ne'
    · rintro ⟨hq2, hbody⟩
      refine ⟨![a * q 0, q 1, q 2], ⟨by simpa using hq2, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hbody with ⟨hq0l, hq0u, hq1⟩ | ⟨hq0, hq1l, hq1u⟩
        · left
          refine ⟨by positivity, ?_, hq1⟩
          change a * q 0 ≤ a
          nlinarith
        · right
          refine ⟨?_, hq1l, hq1u⟩
          rcases hq0 with hq0 | hq0
          · left; simp [hq0]
          · right; simp [hq0, a]
      · ext c
        fin_cases c
        · change h 1 ![a * q 0, q 1, q 2] 0 = q 0
          rw [(hh1 _).1]
          simp only [Matrix.cons_val_zero]
          field_simp [ha_pos.ne']
        · change h 1 ![a * q 0, q 1, q 2] 1 = q 1
          rw [(hh1 _).2.1]; rfl
        · change h 1 ![a * q 0, q 1, q 2] 2 = q 2
          rw [(hh1 _).2.2]; rfl

private lemma one_le_knotCount_square {k : ℕ} (hk : 2 ≤ k) :
    1 ≤ knotCount (2 * k) square := by
  unfold knotCount
  have hfin : {w ∈ polygons (2 * k) | AmbientIsotopic (curve w) (curve square)}.Finite :=
    (polygons_finite (2 * k)).subset (fun _ hw => hw.1)
  have hne : {w ∈ polygons (2 * k) | AmbientIsotopic (curve w) (curve square)}.Nonempty :=
    ⟨_, rect_mem_polygons hk, ambientIsotopic_rect_square hk⟩
  exact Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hne)

end

theorem main : H1 → H2 → type_of% @OMA.S_knotted_polygon_growth_rate_equals_unknot.main := by
  intro h1 h2 n₀ q hq μ₀ hμ
  have hμ_ge_one : 1 ≤ μ₀ := by
    have hev : ∀ᶠ k : ℕ in atTop,
        (1 : ℝ) ≤ (knotCount (2 * k) square : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) := by
      refine eventually_atTop.mpr ⟨2, fun k hk => ?_⟩
      have hge1 : (1 : ℝ) ≤ (knotCount (2 * k) square : ℝ) := by
        exact_mod_cast one_le_knotCount_square hk
      exact Real.one_le_rpow hge1 (by positivity)
    exact ge_of_tendsto hμ hev
  have hμ_pos : 0 < μ₀ := by linarith
  obtain ⟨m, C, hCpos, hbound⟩ := h1 n₀ q hq
  have hCreal : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hCpos
  have hsub_tend : Tendsto (fun k : ℕ => k - m) atTop atTop :=
    tendsto_sub_atTop_nat m
  have hbase_tend :
      Tendsto (fun k : ℕ =>
        (knotCount (2 * (k - m)) square : ℝ) ^ ((1 : ℝ) / (2 * ((k - m : ℕ) : ℝ))))
        atTop (𝓝 μ₀) :=
    hμ.comp hsub_tend
  have hexp_tend : Tendsto (fun k : ℕ => ((k - m : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) - (m : ℝ) / (k : ℝ)) atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    rw [sub_zero] at h1
    refine h1.congr' ?_
    refine eventually_atTop.mpr ⟨m + 1, fun k hk => ?_⟩
    have hkm : m ≤ k := by omega
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [Nat.cast_sub hkm]
    field_simp [hk0]
  have hnum_tend :
      Tendsto (fun k : ℕ =>
        ((knotCount (2 * (k - m)) square : ℝ) ^ ((1 : ℝ) / (2 * ((k - m : ℕ) : ℝ)))) ^
          (((k - m : ℕ) : ℝ) / (k : ℝ)))
        atTop (𝓝 (μ₀ ^ (1 : ℝ))) :=
    hbase_tend.rpow hexp_tend (Or.inl hμ_pos.ne')
  rw [Real.rpow_one] at hnum_tend
  have hinv_tend : Tendsto (fun k : ℕ => (1 : ℝ) / (2 * (k : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hden_tend : Tendsto (fun k : ℕ => (C : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (C : ℝ))).rpow hinv_tend (Or.inl hCreal.ne')
    rwa [Real.rpow_zero] at ht
  have hlow_tend :
      Tendsto (fun k : ℕ =>
        (((knotCount (2 * (k - m)) square : ℝ) ^ ((1 : ℝ) / (2 * ((k - m : ℕ) : ℝ)))) ^
          (((k - m : ℕ) : ℝ) / (k : ℝ))) / ((C : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))))
        atTop (𝓝 μ₀) := by
    have ht := hnum_tend.div hden_tend one_ne_zero
    rwa [div_one] at ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlow_ev : ∀ᶠ k : ℕ in atTop,
      μ₀ - ε <
        (((knotCount (2 * (k - m)) square : ℝ) ^ ((1 : ℝ) / (2 * ((k - m : ℕ) : ℝ)))) ^
          (((k - m : ℕ) : ℝ) / (k : ℝ))) / ((C : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) :=
    hlow_tend.eventually (Ioi_mem_nhds (by linarith))
  have hup_ev : ∀ᶠ k : ℕ in atTop,
      (knotCount (2 * k) q : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤ μ₀ + ε / 2 :=
    h2 n₀ q hq μ₀ hμ (ε / 2) (by linarith)
  have hbound_shift : ∀ᶠ k : ℕ in atTop,
      knotCount (2 * (k - m)) square ≤ C * knotCount (2 * k) q := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
    refine eventually_atTop.mpr ⟨N + m, fun k hk => ?_⟩
    have h1 := hN (k - m) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h1
  have hall : ∀ᶠ k : ℕ in atTop,
      m + 2 ≤ k ∧
      μ₀ - ε <
        (((knotCount (2 * (k - m)) square : ℝ) ^ ((1 : ℝ) / (2 * ((k - m : ℕ) : ℝ)))) ^
          (((k - m : ℕ) : ℝ) / (k : ℝ))) / ((C : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) ∧
      (knotCount (2 * k) q : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤ μ₀ + ε / 2 ∧
      knotCount (2 * (k - m)) square ≤ C * knotCount (2 * k) q :=
    (eventually_ge_atTop (m + 2)).and (hlow_ev.and (hup_ev.and hbound_shift))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨hkm2, hlowk, hupk, hbk⟩ := hN k hk
  have hkm_pos : (0 : ℝ) < ((k - m : ℕ) : ℝ) := by
    have : 0 < k - m := by omega
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  have hsq_nonneg : (0 : ℝ) ≤ (knotCount (2 * (k - m)) square : ℝ) := Nat.cast_nonneg _
  have hbk_real : (knotCount (2 * (k - m)) square : ℝ) / (C : ℝ) ≤ (knotCount (2 * k) q : ℝ) := by
    rw [div_le_iff₀ hCreal]
    have hcast : (knotCount (2 * (k - m)) square : ℝ) ≤ (C : ℝ) * (knotCount (2 * k) q : ℝ) := by
      exact_mod_cast hbk
    linarith
  have hpow_le :
      ((knotCount (2 * (k - m)) square : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / (2 * (k : ℝ))) ≤
        (knotCount (2 * k) q : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ))) :=
    Real.rpow_le_rpow (div_nonneg hsq_nonneg hCreal.le) hbk_real (by positivity)
  have hrew :
      ((knotCount (2 * (k - m)) square : ℝ) / (C : ℝ)) ^ ((1 : ℝ) / (2 * (k : ℝ))) =
        (((knotCount (2 * (k - m)) square : ℝ) ^ ((1 : ℝ) / (2 * ((k - m : ℕ) : ℝ)))) ^
          (((k - m : ℕ) : ℝ) / (k : ℝ))) / ((C : ℝ) ^ ((1 : ℝ) / (2 * (k : ℝ)))) := by
    rw [Real.div_rpow hsq_nonneg hCreal.le, ← Real.rpow_mul hsq_nonneg]
    congr 2
    field_simp [hkm_pos.ne', hk_pos.ne']
  rw [hrew] at hpow_le
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end OMA.R_knotted_polygon_growth_rate_equals_unknot_R1
