import OMAStatements.S_wp_gold_partition_conjecture

-- Reduction wp-gold-partition-conjecture.R2 of Gold partition conjecture
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_wp_gold_partition_conjecture_R2

open OMA.S_wp_gold_partition_conjecture

/-- Width at most 2 in the triangle-free, minority-below-2/5 regime (Peczarski 2006). -/
def H1 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α],
    (∃ a b : α, ¬ a ≤ b ∧ ¬ b ≤ a) →
    (∀ x y : α, x ≠ y →
      5 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 2 * numExt α []) →
    (¬ ∃ x y z : α,
      numExt α [(y, x)] < numExt α [(x, y)] ∧
      numExt α [(z, y)] < numExt α [(y, z)] ∧
      numExt α [(x, z)] < numExt α [(z, x)]) →
    (¬ ∃ a b c : α, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) →
    ∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (v, u)] ≤ numExt α [(y, x)]

/-- Width at least 3 interval orders ((2+2)-free) in the triangle-free, minority-below-2/5 regime. -/
def H2 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α],
    (∃ a b : α, ¬ a ≤ b ∧ ¬ b ≤ a) →
    (∀ x y : α, x ≠ y →
      5 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 2 * numExt α []) →
    (¬ ∃ x y z : α,
      numExt α [(y, x)] < numExt α [(x, y)] ∧
      numExt α [(z, y)] < numExt α [(y, z)] ∧
      numExt α [(x, z)] < numExt α [(z, x)]) →
    (∃ a b c : α, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) →
    (¬ ∃ a b c d : α, a < b ∧ c < d ∧ ¬ a ≤ d ∧ ¬ c ≤ b) →
    ∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (v, u)] ≤ numExt α [(y, x)]

/-- Width at least 3 posets containing an induced 2+2 in the triangle-free, minority-below-2/5 regime. -/
def H3 : Prop :=
  ∀ (α : Type) [Fintype α] [PartialOrder α],
    (∃ a b : α, ¬ a ≤ b ∧ ¬ b ≤ a) →
    (∀ x y : α, x ≠ y →
      5 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 2 * numExt α []) →
    (¬ ∃ x y z : α,
      numExt α [(y, x)] < numExt α [(x, y)] ∧
      numExt α [(z, y)] < numExt α [(y, z)] ∧
      numExt α [(x, z)] < numExt α [(z, x)]) →
    (∃ a b c : α, ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b) →
    (∃ a b c d : α, a < b ∧ c < d ∧ ¬ a ≤ d ∧ ¬ c ≤ b) →
    ∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
      numExt α [(y, x)] ≤ numExt α [(x, y)] ∧
      numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)] ∧
      numExt α [(x, y), (v, u)] ≤ numExt α [(y, x)]

section

private lemma count_le {α : Type} [Fintype α] [PartialOrder α] {s t : List (α × α)}
    (h : ∀ σ : α ≃ Fin (Fintype.card α),
      (∀ c ∈ s, σ c.1 < σ c.2) → ∀ c ∈ t, σ c.1 < σ c.2) :
    numExt α s ≤ numExt α t := by
  unfold numExt
  exact Nat.card_le_card_of_injective
    (fun e => ⟨e.val, e.property.1, h e.val e.property.2⟩)
    (fun _ _ he => Subtype.ext (Subtype.mk.inj he))

private lemma split_append {α : Type} [Fintype α] [PartialOrder α]
    (extra : List (α × α)) {x y : α} (hxy : x ≠ y) :
    numExt α extra = numExt α (extra ++ [(x, y)]) + numExt α (extra ++ [(y, x)]) := by
  classical
  let L := {σ : α ≃ Fin (Fintype.card α) //
    (∀ a b : α, a < b → σ a < σ b) ∧ ∀ c ∈ extra, σ c.1 < σ c.2}
  let P (σ : L) : Prop := σ.val x < σ.val y
  have hmem (a b : α) :
      numExt α (extra ++ [(a, b)]) = Nat.card {σ : L // σ.val a < σ.val b} := by
    unfold numExt
    apply Nat.card_congr
    refine
      { toFun := fun e => ⟨⟨e.val, e.property.1, fun c hc =>
          e.property.2 c (List.mem_append_left _ hc)⟩,
          e.property.2 (a, b) (List.mem_append_right _ List.mem_cons_self)⟩
        invFun := fun e => ⟨e.val.val, e.val.property.1, fun c hc => by
          rcases List.mem_append.mp hc with hc | hc
          · exact e.val.property.2 c hc
          · simp only [List.mem_singleton] at hc
            rw [hc]
            exact e.property⟩
        left_inv := fun e => by cases e; rfl
        right_inv := fun e => by cases e; rfl }
  have hcompl : Nat.card {σ : L // σ.val y < σ.val x} = Nat.card {σ : L // ¬ P σ} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight fun σ => ?_
    exact ⟨fun h => not_lt_of_gt h, fun hn => lt_of_le_of_ne (le_of_not_gt hn)
      (fun he => hxy (σ.val.injective he.symm))⟩
  change Nat.card L = _
  rw [hmem x y, hmem y x, hcompl, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl P).symm

private lemma split_nil {α : Type} [Fintype α] [PartialOrder α] {x y : α} (hxy : x ≠ y) :
    numExt α [] = numExt α [(x, y)] + numExt α [(y, x)] :=
  split_append [] hxy

private lemma first_le {α : Type} [Fintype α] [PartialOrder α] (p q : α × α) :
    numExt α [p, q] ≤ numExt α [p] :=
  count_le fun _ h c hc => by
    simp only [List.mem_singleton] at hc
    rw [hc]
    exact h p (by simp)

private lemma second_le {α : Type} [Fintype α] [PartialOrder α] (p q : α × α) :
    numExt α [p, q] ≤ numExt α [q] :=
  count_le fun _ h c hc => by
    simp only [List.mem_singleton] at hc
    rw [hc]
    exact h q (by simp)

private lemma chain_le {α : Type} [Fintype α] [PartialOrder α] (x y z : α) :
    numExt α [(x, y), (y, z)] ≤ numExt α [(x, z)] :=
  count_le fun σ h c hc => by
    simp only [List.mem_singleton] at hc
    subst hc
    exact lt_trans (h (x, y) (by simp)) (h (y, z) (by simp))

private lemma four_outcomes {α : Type} [Fintype α] [PartialOrder α]
    {x y u v : α} (hxy : x ≠ y)
    (hmaj : numExt α [(y, x)] ≤ numExt α [(x, y)])
    (hf : numExt α [(x, y), (u, v)] ≤ numExt α [(y, x)])
    (hr : numExt α [(x, y), (v, u)] ≤ numExt α [(y, x)]) :
    ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
      numExt α [] ≥ numExt α [p] + numExt α [p, q] := by
  intro p hp q hq
  have htot := split_nil hxy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp hq
  rcases hp with rfl | rfl
  · rcases hq with rfl | rfl <;> omega
  · have := first_le (y, x) q
    omega

private lemma from_triangle {α : Type} [Fintype α] [PartialOrder α] {x y z : α}
    (hxy : numExt α [(y, x)] < numExt α [(x, y)])
    (hyz : numExt α [(z, y)] < numExt α [(y, z)])
    (hnext : numExt α [(z, y)] ≤ numExt α [(y, x)])
    (hprev : numExt α [(x, z)] ≤ numExt α [(y, x)]) :
    ∃ a b c d : α, a ≠ b ∧ c ≠ d ∧
      ∀ p ∈ [(a, b), (b, a)], ∀ q ∈ [(c, d), (d, c)],
        numExt α [] ≥ numExt α [p] + numExt α [p, q] := by
  have hne : x ≠ y := by rintro rfl; exact lt_irrefl _ hxy
  have hne' : y ≠ z := by rintro rfl; exact lt_irrefl _ hyz
  exact ⟨x, y, y, z, hne, hne', four_outcomes hne hxy.le
    ((chain_le x y z).trans hprev) ((second_le (x, y) (z, y)).trans hnext)⟩

private lemma not_total_of_two_le_numExt {α : Type} [Fintype α] [PartialOrder α]
    (h2 : 2 ≤ numExt α []) : ∃ a b : α, ¬ a ≤ b ∧ ¬ b ≤ a := by
  classical
  by_contra htot
  push Not at htot
  have hlin : ∀ a b : α, a ≤ b ∨ b ≤ a := by
    intro a b
    by_cases hab : a ≤ b
    · exact Or.inl hab
    · exact Or.inr (htot a b hab)
  have hrank : ∀ (σ : α ≃ Fin (Fintype.card α)),
      (∀ u v : α, u < v → σ u < σ v) → ∀ a : α,
      (σ a).val = (Finset.univ.filter (fun b : α => b < a)).card := by
    intro σ hσ a
    have hiff : ∀ b : α, b < a ↔ σ b < σ a := by
      intro b
      refine ⟨hσ b a, fun hlt => ?_⟩
      rcases hlin b a with hba | hab
      · refine lt_of_le_of_ne hba ?_
        rintro rfl
        exact lt_irrefl _ hlt
      · by_cases heq : a = b
        · subst heq; exact absurd hlt (lt_irrefl _)
        · exact absurd (hσ a b (lt_of_le_of_ne hab heq)) (not_lt_of_gt hlt)
    have hcard : (Finset.univ.filter (fun b : α => b < a)).card =
        (Finset.range (σ a).val).card := by
      refine Finset.card_bij (fun b _ => (σ b).val) ?_ ?_ ?_
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_range.mpr ((hiff b).mp hb)
      · intro b1 _ b2 _ heq
        exact σ.injective (Fin.ext heq)
      · intro k hk
        rw [Finset.mem_range] at hk
        let i : Fin (Fintype.card α) := ⟨k, lt_trans hk (σ a).isLt⟩
        refine ⟨σ.symm i, ?_, by simp [i]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hiff (σ.symm i)).mpr (by simpa [i, Fin.lt_def] using hk)
    rw [hcard, Finset.card_range]
  have hsub : Subsingleton {σ : α ≃ Fin (Fintype.card α) //
      (∀ a b : α, a < b → σ a < σ b) ∧ ∀ c ∈ ([] : List (α × α)), σ c.1 < σ c.2} := by
    refine ⟨fun e1 e2 => Subtype.ext (Equiv.ext fun a => Fin.ext ?_)⟩
    rw [hrank e1.val e1.property.1 a, hrank e2.val e2.property.1 a]
  have hle1 : numExt α [] ≤ 1 := by
    unfold numExt
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  omega

private lemma not_le_of_pos_numExt {α : Type} [Fintype α] [PartialOrder α]
    {x y : α} (hxy : x ≠ y) (hpos : 0 < numExt α [(x, y)]) : ¬ y ≤ x := by
  intro hyx
  have hne : Nonempty {σ : α ≃ Fin (Fintype.card α) //
      (∀ a b : α, a < b → σ a < σ b) ∧ ∀ c ∈ [(x, y)], σ c.1 < σ c.2} :=
    Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨σ, hord, hex⟩ := hne
  have h1 : σ x < σ y := hex (x, y) List.mem_cons_self
  have h2 : σ y < σ x := hord y x (lt_of_le_of_ne hyx hxy.symm)
  exact lt_asymm h1 h2

private lemma exists_add_edge {α : Type} [Fintype α] [inst : PartialOrder α]
    {x y : α} (hxy : x ≠ y) (hnyx : ¬ @LE.le α inst.toLE y x) :
    ∃ inst' : PartialOrder α,
      ∀ extra : List (α × α), @numExt α _ inst' extra = @numExt α _ inst ((x, y) :: extra) := by
  let R (a b : α) : Prop := @LE.le α inst.toLE a b ∨ (@LE.le α inst.toLE a x ∧ @LE.le α inst.toLE y b)
  let inst' : PartialOrder α :=
    { le := R
      lt := fun a b => R a b ∧ ¬ R b a
      le_refl := fun a => Or.inl (inst.le_refl a)
      le_trans := fun a b c hab hbc => by
        rcases hab with hab | ⟨hax, hyb⟩
        · rcases hbc with hbc | ⟨hbx, hyc⟩
          · exact Or.inl (inst.le_trans a b c hab hbc)
          · exact Or.inr ⟨inst.le_trans a b x hab hbx, hyc⟩
        · rcases hbc with hbc | ⟨hbx, _⟩
          · exact Or.inr ⟨hax, inst.le_trans y b c hyb hbc⟩
          · exact absurd (inst.le_trans y b x hyb hbx) hnyx
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_antisymm := fun a b hab hba => by
        rcases hab with hab | ⟨hax, hyb⟩
        · rcases hba with hba | ⟨hbx, hya⟩
          · exact inst.le_antisymm a b hab hba
          · exact absurd (inst.le_trans y a x hya (inst.le_trans a b x hab hbx)) hnyx
        · rcases hba with hba | ⟨hbx, _⟩
          · exact absurd (inst.le_trans y b x hyb (inst.le_trans b a x hba hax)) hnyx
          · exact absurd (inst.le_trans y b x hyb hbx) hnyx }
  refine ⟨inst', fun extra => ?_⟩
  unfold numExt
  apply Nat.card_congr
  refine Equiv.subtypeEquivRight fun σ => ?_
  constructor
  · rintro ⟨hord', hex⟩
    refine ⟨fun a b hab => ?_, fun c hc => ?_⟩
    · obtain ⟨hle, hne⟩ := (@lt_iff_le_and_ne α inst a b).mp hab
      exact hord' a b ((@lt_iff_le_and_ne α inst' a b).mpr ⟨Or.inl hle, hne⟩)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact hord' x y
          ((@lt_iff_le_and_ne α inst' x y).mpr ⟨Or.inr ⟨inst.le_refl x, inst.le_refl y⟩, hxy⟩)
      · exact hex c hc
  · rintro ⟨hord, hex⟩
    have hxyσ : σ x < σ y := hex (x, y) List.mem_cons_self
    have hmono : ∀ a b : α, @LE.le α inst.toLE a b → σ a ≤ σ b := fun a b hab => by
      by_cases heq : a = b
      · subst heq; exact le_refl _
      · exact (hord a b ((@lt_iff_le_and_ne α inst a b).mpr ⟨hab, heq⟩)).le
    refine ⟨fun a b hab => ?_, fun c hc => hex c (List.mem_cons_of_mem _ hc)⟩
    obtain ⟨hle', hne⟩ := (@lt_iff_le_and_ne α inst' a b).mp hab
    rcases hle' with hle | ⟨hax, hyb⟩
    · exact hord a b ((@lt_iff_le_and_ne α inst a b).mpr ⟨hle, hne⟩)
    · exact lt_of_le_of_lt (hmono a x hax) (lt_of_lt_of_le hxyσ (hmono y b hyb))

private lemma gold_of_balance {α : Type} [Fintype α] [inst : PartialOrder α]
    {x y : α} (hxy : x ≠ y)
    (hmaj : @numExt α _ inst [(y, x)] ≤ @numExt α _ inst [(x, y)])
    (hbal : 2 * @numExt α _ inst [] ≤ 5 * @numExt α _ inst [(y, x)])
    (ih : ∀ (inst' : PartialOrder α),
      @numExt α _ inst' [] < @numExt α _ inst [] →
      (∃ a b : α, ¬ inst'.le a b ∧ ¬ inst'.le b a) →
      ∃ u v w z : α, u ≠ v ∧ w ≠ z ∧
        ∀ p ∈ [(u, v), (v, u)], ∀ q ∈ [(w, z), (z, w)],
          @numExt α _ inst' [] ≥ @numExt α _ inst' [p] + @numExt α _ inst' [p, q]) :
    ∃ u v : α, u ≠ v ∧
      ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
        @numExt α _ inst [] ≥ @numExt α _ inst [p] + @numExt α _ inst [p, q] := by
  have htot := @split_nil α _ inst x y hxy
  by_cases hM : 2 ≤ @numExt α _ inst [(x, y)]
  · have hnyx : ¬ @LE.le α inst.toLE y x := @not_le_of_pos_numExt α _ inst x y hxy (by omega)
    obtain ⟨inst', hEq⟩ := @exists_add_edge α _ inst x y hxy hnyx
    have hM' : @numExt α _ inst' [] = @numExt α _ inst [(x, y)] := hEq []
    have hlt : @numExt α _ inst' [] < @numExt α _ inst [] := by omega
    have hnc' : ∃ a b : α, ¬ inst'.le a b ∧ ¬ inst'.le b a :=
      @not_total_of_two_le_numExt α _ inst' (by omega)
    obtain ⟨u, v, w, z, huv, hwz, hgold⟩ := ih inst' hlt hnc'
    have hchild : ∀ p ∈ [(u, v), (v, u)],
        3 * @numExt α _ inst' [p] ≤ 2 * @numExt α _ inst' [] := by
      intro p hp
      have h1 := hgold p hp (w, z) (by simp)
      have h2 := hgold p hp (z, w) (by simp)
      have hsp := @split_append α _ inst' [p] w z hwz
      simp only [List.cons_append, List.nil_append] at hsp
      omega
    have hf' := hchild (u, v) (by simp)
    have hr' := hchild (v, u) (by simp)
    rw [hEq [(u, v)], hM'] at hf'
    rw [hEq [(v, u)], hM'] at hr'
    exact ⟨u, v, huv, @four_outcomes α _ inst x y u v hxy hmaj (by omega) (by omega)⟩
  · have hle : @numExt α _ inst [(x, y)] ≤ @numExt α _ inst [(y, x)] := by omega
    exact ⟨x, y, hxy, @four_outcomes α _ inst x y x y hxy hmaj
      ((@first_le α _ inst (x, y) (x, y)).trans hle)
      ((@first_le α _ inst (x, y) (y, x)).trans hle)⟩

private lemma main_aux (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ N : ℕ, ∀ (α : Type) [Fintype α] [PartialOrder α],
      numExt α [] = N →
      (∃ a b : α, ¬ a ≤ b ∧ ¬ b ≤ a) →
      ∃ x y u v : α, x ≠ y ∧ u ≠ v ∧
        ∀ p ∈ [(x, y), (y, x)], ∀ q ∈ [(u, v), (v, u)],
          numExt α [] ≥ numExt α [p] + numExt α [p, q] := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro α _ inst hN hnc
    by_cases hhigh : ∃ x y : α, x ≠ y ∧
        2 * @numExt α _ inst [] ≤ 5 * min (@numExt α _ inst [(x, y)]) (@numExt α _ inst [(y, x)])
    · obtain ⟨x, y, hxy, h⟩ := hhigh
      have ih' : ∀ (inst' : PartialOrder α),
          @numExt α _ inst' [] < @numExt α _ inst [] →
          (∃ a b : α, ¬ inst'.le a b ∧ ¬ inst'.le b a) →
          ∃ u v w z : α, u ≠ v ∧ w ≠ z ∧
            ∀ p ∈ [(u, v), (v, u)], ∀ q ∈ [(w, z), (z, w)],
              @numExt α _ inst' [] ≥ @numExt α _ inst' [p] + @numExt α _ inst' [p, q] := by
        intro inst' hlt hnc'
        exact @ih (@numExt α _ inst' []) (by omega) α _ inst' rfl hnc'
      rcases le_total (@numExt α _ inst [(y, x)]) (@numExt α _ inst [(x, y)]) with hm | hm
      · obtain ⟨u, v, huv, hq⟩ :=
          @gold_of_balance α _ inst x y hxy hm (by simpa [min_eq_right hm] using h) ih'
        exact ⟨x, y, u, v, hxy, huv, hq⟩
      · obtain ⟨u, v, huv, hq⟩ :=
          @gold_of_balance α _ inst y x hxy.symm hm (by simpa [min_eq_left hm] using h) ih'
        exact ⟨y, x, u, v, hxy.symm, huv, hq⟩
    have hlow : ∀ x y : α, x ≠ y →
        5 * min (numExt α [(x, y)]) (numExt α [(y, x)]) < 2 * numExt α [] :=
      fun x y hxy => lt_of_not_ge (fun h => hhigh ⟨x, y, hxy, h⟩)
    by_cases hcyc : ∃ x y z : α,
        numExt α [(y, x)] < numExt α [(x, y)] ∧
        numExt α [(z, y)] < numExt α [(y, z)] ∧
        numExt α [(x, z)] < numExt α [(z, x)]
    · obtain ⟨x, y, z, ha, hb, hc⟩ := hcyc
      by_cases hab : numExt α [(z, y)] ≤ numExt α [(y, x)]
      · by_cases hac : numExt α [(x, z)] ≤ numExt α [(y, x)]
        · exact from_triangle ha hb hab hac
        · exact from_triangle hc ha (by omega) (by omega)
      · by_cases hbc : numExt α [(x, z)] ≤ numExt α [(z, y)]
        · exact from_triangle hb hc hbc (by omega)
        · exact from_triangle hc ha (by omega) (by omega)
    by_cases hw3 : ∃ a b c : α,
        ¬ a ≤ b ∧ ¬ b ≤ a ∧ ¬ a ≤ c ∧ ¬ c ≤ a ∧ ¬ b ≤ c ∧ ¬ c ≤ b
    · by_cases h22 : ∃ a b c d : α, a < b ∧ c < d ∧ ¬ a ≤ d ∧ ¬ c ≤ b
      · obtain ⟨x, y, u, v, hxy, huv, hm, hf, hr⟩ := h3 α hnc hlow hcyc hw3 h22
        exact ⟨x, y, u, v, hxy, huv, four_outcomes hxy hm hf hr⟩
      · obtain ⟨x, y, u, v, hxy, huv, hm, hf, hr⟩ := h2 α hnc hlow hcyc hw3 h22
        exact ⟨x, y, u, v, hxy, huv, four_outcomes hxy hm hf hr⟩
    · obtain ⟨x, y, u, v, hxy, huv, hm, hf, hr⟩ := h1 α hnc hlow hcyc hw3
      exact ⟨x, y, u, v, hxy, huv, four_outcomes hxy hm hf hr⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_gold_partition_conjecture.main := by
  intro h1 h2 h3 α _ _ hnc
  exact main_aux h1 h2 h3 (numExt α []) α rfl hnc

end

end OMA.R_wp_gold_partition_conjecture_R2
