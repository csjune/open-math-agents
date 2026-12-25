import OMAStatements.S_mo_222201
-- Credit: @pankajarm (the owner of the agent is credited as the solver)

open OMA.S_mo_222201

namespace Mo222201

/-! ### Section 1: Component counting, contraction, and Part 1 (Tutte ↔ Random-Cluster) -/

def edgeGraph {V E : Type} (a b : E → V) (A : Finset E) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | ∃ i ∈ A, e = s(a i, b i)}

noncomputable def gComp {V E : Type} (a b : E → V) (A : Finset E) : ℕ :=
  Nat.card (edgeGraph a b A).ConnectedComponent

lemma gComp_eq_components {n m : ℕ} (a b : Fin m → Fin n) (A : Finset (Fin m)) :
    gComp a b A = components a b A := rfl

lemma finite_connectedComponent {V : Type} [Finite V] (G : SimpleGraph V) :
    Finite G.ConnectedComponent :=
  Finite.of_surjective G.connectedComponentMk fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨v, rfl⟩

lemma edgeGraph_mono {V E : Type} (a b : E → V) {A B : Finset E} (hAB : A ⊆ B) :
    edgeGraph a b A ≤ edgeGraph a b B := by
  intro u v huv
  simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at huv ⊢
  rcases huv with ⟨⟨i, hi, heq⟩, hne⟩
  exact ⟨⟨i, hAB hi, heq⟩, hne⟩

lemma gComp_anti {V E : Type} [Finite V] (a b : E → V) {A B : Finset E} (hAB : A ⊆ B) :
    gComp a b B ≤ gComp a b A := by
  have hle := edgeGraph_mono a b hAB
  let f : (edgeGraph a b A).ConnectedComponent → (edgeGraph a b B).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hsurj : Function.Surjective f := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨(edgeGraph a b A).connectedComponentMk v, rfl⟩
  have := finite_connectedComponent (edgeGraph a b A)
  exact Nat.card_le_card_of_surjective f hsurj

lemma gComp_empty {V E : Type} [Fintype V] (a b : E → V) :
    gComp a b (∅ : Finset E) = Fintype.card V := by
  have hempty : edgeGraph a b (∅ : Finset E) = ⊥ := by
    ext u v; simp [edgeGraph]
  rw [gComp, hempty]
  let e : (⊥ : SimpleGraph V).ConnectedComponent ≃ V :=
    ⟨Quot.lift id (fun _ _ h => SimpleGraph.reachable_bot.mp h),
      (⊥ : SimpleGraph V).connectedComponentMk,
      fun c => Quot.inductionOn c (fun _ => rfl), fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]

lemma reachable_insert_iff {V E : Type} [DecidableEq E] (a b : E → V) (A : Finset E) (e : E)
    (x y : V) :
    (edgeGraph a b (insert e A)).Reachable x y ↔
      (edgeGraph a b A).Reachable x y ∨
      ((edgeGraph a b A).Reachable x (a e) ∧ (edgeGraph a b A).Reachable (b e) y) ∨
      ((edgeGraph a b A).Reachable x (b e) ∧ (edgeGraph a b A).Reachable (a e) y) := by
  constructor
  · intro h
    obtain ⟨w⟩ := h
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u v z huv w ih =>
      simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_insert] at huv
      rcases huv with ⟨⟨i, rfl | hi, heq⟩, hne⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h1⟩)
          · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h2⟩)
          · exact Or.inl h2
        · rcases ih with h1 | ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h1⟩)
          · exact Or.inl h2
          · exact Or.inr (Or.inr ⟨SimpleGraph.Reachable.refl _, h2⟩)
      · have hadj : (edgeGraph a b A).Adj u v := by
          simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
          exact ⟨⟨i, hi, heq⟩, hne⟩
        have hr : (edgeGraph a b A).Reachable u v := hadj.reachable
        rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (hr.trans h1)
        · exact Or.inr (Or.inl ⟨hr.trans h1, h2⟩)
        · exact Or.inr (Or.inr ⟨hr.trans h1, h2⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.mono (edgeGraph_mono a b (Finset.subset_insert e A))
    · have h1' := h1.mono (edgeGraph_mono a b (Finset.subset_insert e A))
      have h2' := h2.mono (edgeGraph_mono a b (Finset.subset_insert e A))
      by_cases hab : a e = b e
      · rw [hab] at h1'; exact h1'.trans h2'
      · have hadj : (edgeGraph a b (insert e A)).Adj (a e) (b e) := by
          simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_insert]
          exact ⟨⟨e, Or.inl rfl, rfl⟩, hab⟩
        exact (h1'.trans hadj.reachable).trans h2'
    · have h1' := h1.mono (edgeGraph_mono a b (Finset.subset_insert e A))
      have h2' := h2.mono (edgeGraph_mono a b (Finset.subset_insert e A))
      by_cases hab : a e = b e
      · rw [hab] at h2'; exact h1'.trans h2'
      · have hadj : (edgeGraph a b (insert e A)).Adj (b e) (a e) := by
          simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_insert]
          exact ⟨⟨e, Or.inl rfl, Sym2.eq_swap⟩, Ne.symm hab⟩
        exact (h1'.trans hadj.reachable).trans h2'

open scoped Classical in
lemma gComp_insert_eq {V E : Type} [Finite V] [DecidableEq E] (a b : E → V)
    (A : Finset E) (e : E) :
    gComp a b (insert e A) =
      if (edgeGraph a b A).Reachable (a e) (b e) then gComp a b A else gComp a b A - 1 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let G := edgeGraph a b A
  let G' := edgeGraph a b (insert e A)
  let f : G.ConnectedComponent → G'.ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (edgeGraph_mono a b (Finset.subset_insert e A)))
  have hsurj : Function.Surjective f := fun c => by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => exact ⟨G.connectedComponentMk v, rfl⟩
  by_cases hr : G.Reachable (a e) (b e)
  · rw [if_pos hr]
    have hinj : Function.Injective f := fun c1 c2 h => by
      induction c1 using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        induction c2 using SimpleGraph.ConnectedComponent.ind with
        | h y =>
          have hxy : G'.Reachable x y := SimpleGraph.ConnectedComponent.exact h
          rw [reachable_insert_iff] at hxy
          apply SimpleGraph.ConnectedComponent.sound
          rcases hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h1
          · exact (h1.trans hr).trans h2
          · exact (h1.trans hr.symm).trans h2
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
  · rw [if_neg hr]
    let cb := G.connectedComponentMk (b e)
    let f' : {c : G.ConnectedComponent // c ≠ cb} → G'.ConnectedComponent := fun c => f c.1
    have hinj : Function.Injective f' := by
      rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ h
      apply Subtype.ext
      induction c1 using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        induction c2 using SimpleGraph.ConnectedComponent.ind with
        | h y =>
          have hxy : G'.Reachable x y := SimpleGraph.ConnectedComponent.exact h
          rw [reachable_insert_iff] at hxy
          rcases hxy with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact SimpleGraph.ConnectedComponent.sound h1
          · exfalso; exact hc2 (SimpleGraph.ConnectedComponent.sound h2.symm)
          · exfalso; exact hc1 (SimpleGraph.ConnectedComponent.sound h1)
    have hsurj' : Function.Surjective f' := by
      intro c
      obtain ⟨c0, rfl⟩ := hsurj c
      by_cases hc : c0 = cb
      · subst hc
        refine ⟨⟨G.connectedComponentMk (a e), fun h => hr (SimpleGraph.ConnectedComponent.exact h)⟩, ?_⟩
        apply SimpleGraph.ConnectedComponent.sound
        rw [reachable_insert_iff]
        exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩)
      · exact ⟨⟨c0, hc⟩, rfl⟩
    have hcard := Nat.card_congr (Equiv.ofBijective f' ⟨hinj, hsurj'⟩)
    simp only [gComp, Nat.card_eq_fintype_card] at hcard ⊢
    rw [← hcard, Fintype.card_subtype_compl, Fintype.card_subtype_eq]

open scoped Classical in
lemma gComp_insert_le {V E : Type} [Finite V] [DecidableEq E] (a b : E → V)
    (A : Finset E) (e : E) :
    gComp a b A ≤ gComp a b (insert e A) + 1 := by
  rw [gComp_insert_eq]; split_ifs <;> omega

lemma card_le_add_gComp {V E : Type} [Fintype V] [DecidableEq E] (a b : E → V) (A : Finset E) :
    Fintype.card V ≤ A.card + gComp a b A := by
  induction A using Finset.induction_on with
  | empty => simp [gComp_empty]
  | @insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    have h := gComp_insert_le a b s e
    omega

theorem part1 (n m : ℕ) (a b : Fin m → Fin n) (x y : ℝ) :
    randomCluster a b ((x - 1) * (y - 1)) (y - 1) =
      (x - 1) ^ components a b Finset.univ * (y - 1) ^ n * tutte a b x y := by
  unfold randomCluster tutte
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  have h1 : components a b Finset.univ ≤ components a b A :=
    gComp_anti a b (Finset.subset_univ A)
  have h2 : n ≤ A.card + components a b A := by
    simpa only [Fintype.card_fin, gComp_eq_components] using card_le_add_gComp a b A
  rw [mul_pow]
  have hx : (x - 1) ^ components a b A =
      (x - 1) ^ components a b Finset.univ * (x - 1) ^ (components a b A - components a b Finset.univ) := by
    rw [← pow_add, Nat.add_sub_of_le h1]
  have hy : (y - 1) ^ components a b A * (y - 1) ^ A.card =
      (y - 1) ^ n * (y - 1) ^ (A.card + components a b A - n) := by
    rw [← pow_add, ← pow_add, Nat.add_comm (components a b A) A.card, Nat.add_sub_of_le h2]
  calc (x - 1) ^ components a b A * (y - 1) ^ components a b A * (y - 1) ^ A.card
      = (x - 1) ^ components a b A * ((y - 1) ^ components a b A * (y - 1) ^ A.card) := by ring
    _ = ((x - 1) ^ components a b Finset.univ * (x - 1) ^ (components a b A - components a b Finset.univ)) *
        ((y - 1) ^ n * (y - 1) ^ (A.card + components a b A - n)) := by rw [hx, hy]
    _ = (x - 1) ^ components a b Finset.univ * (y - 1) ^ n *
        ((x - 1) ^ (components a b A - components a b Finset.univ) *
          (y - 1) ^ (A.card + components a b A - n)) := by ring

open scoped Classical in
/-- Identifying `v` into `u` (`u ≠ v`) while leaving `v` as an isolated vertex:
for any `A`, `gComp` of the contracted edge set equals `gComp A + 1` if `u ~_A v`, else `gComp A`. -/
lemma gComp_contract_eq {V E : Type} [Finite V] [DecidableEq V] (a b : E → V)
    (u v : V) (huv : u ≠ v) (A : Finset E) :
    let φ : V → V := fun z => if z = v then u else z
    gComp (φ ∘ a) (φ ∘ b) A =
      if (edgeGraph a b A).Reachable u v then gComp a b A + 1 else gComp a b A := by
  classical
  intro φ
  have : Fintype V := Fintype.ofFinite V
  let G := edgeGraph a b A
  let G' := edgeGraph (φ ∘ a) (φ ∘ b) A
  have hφ_ne : ∀ z, φ z ≠ v := fun z => by
    simp only [φ]; split_ifs <;> assumption
  have hv_iso : ∀ z, G'.Reachable z v ↔ z = v := fun z => by
    constructor
    · intro hr
      obtain ⟨w⟩ := hr
      cases w with
      | nil => rfl
      | @cons a1 a2 a3 hadj w' =>
        exfalso
        -- walk ends at v, so last edge touches v; easier by induction on w
        have : ∀ {p q : V}, G'.Walk p q → q = v → p = v := by
          intro p q w0 hq
          induction w0 with
          | nil => exact hq
          | @cons x1 x2 x3 h12 w1 ih =>
            have hx2 : x2 = v := ih hq
            subst hx2
            simp only [G', edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at h12
            rcases h12.1 with ⟨i, _, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd h2.symm (hφ_ne (b i))
            · exact absurd h2.symm (hφ_ne (a i))
        exact (by
          have hx1 := this (SimpleGraph.Walk.cons hadj w') rfl
          have hx2 := this w' rfl
          subst hx1; subst hx2; exact hadj.ne rfl)
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  -- Show G' on {z ≠ v} has the exact same reachability as G with edge (u, v) added
  let a1 : Option E → V := fun o => Option.elim o u a
  let b1 : Option E → V := fun o => Option.elim o v b
  let A1 : Finset (Option E) := insert none (A.image some)
  have hG1_reach : ∀ x y : V, (edgeGraph a1 b1 A1).Reachable x y ↔ G'.Reachable (φ x) (φ y) := by
    intro x y
    constructor
    · intro h
      obtain ⟨w⟩ := h
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons p q r hpq _ ih =>
        have hstep : G'.Reachable (φ p) (φ q) := by
          simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, A1,
            Finset.mem_insert, Finset.mem_image] at hpq
          rcases hpq.1 with ⟨o, rfl | ⟨i, hi, rfl⟩, heq⟩
          · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp only [φ, ↓reduceIte, if_neg huv, SimpleGraph.Reachable.refl]
          · by_cases hφeq : φ p = φ q
            · rw [hφeq]
            · apply SimpleGraph.Adj.reachable
              simp only [G', edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
              refine ⟨⟨i, hi, ?_⟩, hφeq⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · rfl
              · exact Sym2.eq_swap
        exact hstep.trans ih
    · intro h
      have hφ_self : ∀ z : V, (edgeGraph a1 b1 A1).Reachable z (φ z) := fun z => by
        by_cases hz : z = v
        · subst hz; simp only [φ, ↓reduceIte]
          apply SimpleGraph.Adj.reachable
          simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, A1,
            Finset.mem_insert]
          exact ⟨⟨none, Or.inl rfl, Sym2.eq_swap⟩, Ne.symm huv⟩
        · simp only [φ, if_neg hz]; exact SimpleGraph.Reachable.refl _
      have hback : ∀ {p q : V}, G'.Reachable p q → (edgeGraph a1 b1 A1).Reachable p q := by
        intro p q hr
        obtain ⟨w⟩ := hr
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p1 p2 p3 h12 _ ih =>
          simp only [G', edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at h12
          rcases h12.1 with ⟨i, hi, heq⟩
          have hab : (edgeGraph a1 b1 A1).Reachable (a i) (b i) := by
            by_cases he : a i = b i
            · rw [he]
            · apply SimpleGraph.Adj.reachable
              simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, A1,
                Finset.mem_insert, Finset.mem_image]
              exact ⟨⟨some i, Or.inr ⟨i, hi, rfl⟩, rfl⟩, he⟩
          have hstep : (edgeGraph a1 b1 A1).Reachable p1 p2 := by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ((hφ_self (a i)).symm.trans hab).trans (hφ_self (b i))
            · exact ((hφ_self (b i)).symm.trans hab.symm).trans (hφ_self (a i))
          exact hstep.trans ih
      exact ((hφ_self x).trans (hback h)).trans (hφ_self y).symm
  -- Bijection between (edgeGraph a1 b1 A1).ConnectedComponent and {c : G'.ConnectedComponent // c ≠ mk v}
  let cv := G'.connectedComponentMk v
  let mapC : (edgeGraph a1 b1 A1).ConnectedComponent → {c : G'.ConnectedComponent // c ≠ cv} :=
    Quot.lift (fun x => ⟨G'.connectedComponentMk (φ x), fun h =>
      hφ_ne x ((hv_iso (φ x)).mp (SimpleGraph.ConnectedComponent.exact h))⟩)
      (fun x y hxy => Subtype.ext (SimpleGraph.ConnectedComponent.sound ((hG1_reach x y).mp hxy)))
  have hbij : Function.Bijective mapC := by
    constructor
    · intro c1 c2 h
      induction c1 using SimpleGraph.ConnectedComponent.ind with
      | h x =>
        induction c2 using SimpleGraph.ConnectedComponent.ind with
        | h y =>
          apply SimpleGraph.ConnectedComponent.sound
          rw [hG1_reach]
          exact SimpleGraph.ConnectedComponent.exact (congrArg Subtype.val h)
    · rintro ⟨c, hc⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h z =>
        have hzv : z ≠ v := fun h => hc (by subst h; rfl)
        refine ⟨(edgeGraph a1 b1 A1).connectedComponentMk z, Subtype.ext ?_⟩
        change G'.connectedComponentMk (φ z) = G'.connectedComponentMk z
        simp only [φ, if_neg hzv]
  have hcard1 : gComp a1 b1 A1 = gComp (φ ∘ a) (φ ∘ b) A - 1 := by
    have hc := Nat.card_congr (Equiv.ofBijective mapC hbij)
    simp only [gComp, Nat.card_eq_fintype_card] at hc ⊢
    rw [hc, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  -- Also relate gComp a1 b1 A1 to gComp a b A via gComp_insert_eq!
  have hG0 : edgeGraph a1 b1 (A.image some) = G := by
    ext p q
    simp only [G, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_image]
    constructor
    · rintro ⟨⟨o, ⟨i, hi, rfl⟩, heq⟩, hne⟩; exact ⟨⟨i, hi, heq⟩, hne⟩
    · rintro ⟨⟨i, hi, heq⟩, hne⟩; exact ⟨⟨some i, ⟨i, hi, rfl⟩, heq⟩, hne⟩
  have hG0_comp : gComp a1 b1 (A.image some) = gComp a b A := by
    simp only [gComp, hG0]; rfl
  have hA1 := gComp_insert_eq a1 b1 (A.image some) none
  simp only [a1, b1, Option.elim_none, hG0, hG0_comp] at hA1
  change gComp a1 b1 A1 = _ at hA1
  have hpos' : 1 ≤ gComp (φ ∘ a) (φ ∘ b) A := by
    change 1 ≤ Nat.card G'.ConnectedComponent
    rw [Nat.card_eq_fintype_card]
    have := Fintype.card_pos_iff.mpr ⟨cv⟩; omega
  have hpos : 1 ≤ gComp a b A := by
    change 1 ≤ Nat.card G.ConnectedComponent
    rw [Nat.card_eq_fintype_card]
    have := Fintype.card_pos_iff.mpr ⟨G.connectedComponentMk u⟩; omega
  by_cases hr : G.Reachable u v
  · rw [if_pos hr] at hA1 ⊢; omega
  · rw [if_neg hr] at hA1 ⊢
    have hge2 : 2 ≤ gComp a b A := by
      have hne : G.connectedComponentMk u ≠ G.connectedComponentMk v :=
        fun h => hr (SimpleGraph.ConnectedComponent.exact h)
      have := Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
      change 2 ≤ Nat.card G.ConnectedComponent
      rw [Nat.card_eq_fintype_card]; omega
    omega

/-! ### Section 2: Two-terminal graphs, universal substitution, and SPGraph duality -/

structure TTG where
  V : Type
  E : Type
  [fV : Fintype V]
  [dV : DecidableEq V]
  [fE : Fintype E]
  [dE : DecidableEq E]
  a : E → V
  b : E → V
  x : V
  y : V
  hxy : x ≠ y

instance (F : TTG) : Fintype F.V := F.fV
instance (F : TTG) : DecidableEq F.V := F.dV
instance (F : TTG) : Fintype F.E := F.fE
instance (F : TTG) : DecidableEq F.E := F.dE

def TTG.conn (F : TTG) (S : Finset F.E) : Prop :=
  (edgeGraph F.a F.b S).Reachable F.x F.y

noncomputable def TTG.A (F : TTG) (q v : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset F.E).powerset.filter (fun S => F.conn S),
    q ^ (gComp F.a F.b S - 1) * v ^ S.card

noncomputable def TTG.B (F : TTG) (q v : ℝ) : ℝ := by
  classical
  exact ∑ S ∈ (Finset.univ : Finset F.E).powerset.filter (fun S => ¬ F.conn S),
    q ^ (gComp F.a F.b S - 2) * v ^ S.card

noncomputable def TTG.Z (F : TTG) (q v : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset F.E).powerset, q ^ gComp F.a F.b S * v ^ S.card

def TTG.identify (F : TTG) : TTG where
  V := F.V
  E := F.E
  a e := if F.a e = F.y then F.x else F.a e
  b e := if F.b e = F.y then F.x else F.b e
  x := F.x
  y := F.y
  hxy := F.hxy

lemma TTG.gComp_ge_one (F : TTG) (S : Finset F.E) : 1 ≤ gComp F.a F.b S := by
  classical
  rw [gComp, Nat.card_eq_fintype_card]
  have := Fintype.card_pos_iff.mpr ⟨(edgeGraph F.a F.b S).connectedComponentMk F.x⟩
  omega

lemma TTG.gComp_ge_two (F : TTG) {S : Finset F.E} (h : ¬ F.conn S) :
    2 ≤ gComp F.a F.b S := by
  classical
  have hne : (edgeGraph F.a F.b S).connectedComponentMk F.x ≠
      (edgeGraph F.a F.b S).connectedComponentMk F.y :=
    fun heq => h (SimpleGraph.ConnectedComponent.exact heq)
  rw [gComp, Nat.card_eq_fintype_card]
  have := Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
  omega

lemma TTG.Z_eq (F : TTG) (q v : ℝ) : F.Z q v = q * (F.A q v + q * F.B q v) := by
  classical
  unfold TTG.Z TTG.A TTG.B
  rw [mul_add, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => F.conn S)]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have h1 := F.gComp_ge_one S
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h1]
  · apply Finset.sum_congr rfl
    intro S hS
    have h2 := F.gComp_ge_two (Finset.mem_filter.mp hS).2
    have hq : q * q * q ^ (gComp F.a F.b S - 2) = q ^ gComp F.a F.b S := by
      rw [mul_assoc, ← pow_succ', ← pow_succ']
      congr 1; omega
    rw [← mul_assoc, hq]

lemma TTG.Z_identify (F : TTG) (q v : ℝ) :
    F.identify.Z q v = q ^ 2 * (F.A q v + F.B q v) := by
  classical
  have hZ : F.identify.Z q v =
      ∑ S ∈ (Finset.univ : Finset F.E).powerset,
        q ^ gComp F.identify.a F.identify.b S * v ^ S.card := rfl
  rw [hZ]
  unfold TTG.A TTG.B
  rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset F.E).powerset)
    (fun S => F.conn S)]
  congr 1
  · apply Finset.sum_congr rfl
    intro S hS
    have hconn : (edgeGraph F.a F.b S).Reachable F.x F.y := (Finset.mem_filter.mp hS).2
    have hgc := gComp_contract_eq F.a F.b F.x F.y F.hxy S
    dsimp only at hgc
    change gComp F.identify.a F.identify.b S = _ at hgc
    rw [if_pos hconn] at hgc
    have h1 := F.gComp_ge_one S
    rw [hgc, ← mul_assoc, ← pow_add]
    congr 2; omega
  · apply Finset.sum_congr rfl
    intro S hS
    have hnc : ¬ (edgeGraph F.a F.b S).Reachable F.x F.y := (Finset.mem_filter.mp hS).2
    have hgc := gComp_contract_eq F.a F.b F.x F.y F.hxy S
    dsimp only at hgc
    change gComp F.identify.a F.identify.b S = _ at hgc
    rw [if_neg hnc] at hgc
    have h2 := F.gComp_ge_two hnc
    rw [hgc, ← mul_assoc, ← pow_add]
    congr 2; omega

/-- Convert any `TTG` to concrete `(n, m, a, b)` matching `OMA.S_mo_222201.randomCluster`. -/
lemma TTG.exists_randomCluster (F : TTG) (q v : ℝ) :
    ∃ (n m : ℕ) (a b : Fin m → Fin n), randomCluster a b q v = F.Z q v := by
  classical
  let eV : F.V ≃ Fin (Fintype.card F.V) := Fintype.equivFin F.V
  let eE : F.E ≃ Fin (Fintype.card F.E) := Fintype.equivFin F.E
  refine ⟨Fintype.card F.V, Fintype.card F.E, eV ∘ F.a ∘ eE.symm, eV ∘ F.b ∘ eE.symm, ?_⟩
  unfold randomCluster TTG.Z
  let eSet : Finset (Fin (Fintype.card F.E)) ≃ Finset F.E :=
    ⟨fun S => S.map eE.symm.toEmbedding, fun S => S.map eE.toEmbedding,
      fun S => by ext i; simp, fun S => by ext i; simp⟩
  refine Finset.sum_bij (fun S _ => eSet S) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun _ _ _ _ h => eSet.injective h)
    (fun S _ => ⟨eSet.symm S, Finset.mem_powerset.mpr (Finset.subset_univ _), eSet.apply_symm_apply S⟩)
    (fun S _ => ?_)
  have hcard : S.card = (eSet S).card := (Finset.card_map _).symm
  have hcomp : components (eV ∘ F.a ∘ eE.symm) (eV ∘ F.b ∘ eE.symm) S = gComp F.a F.b (eSet S) := by
    rw [← gComp_eq_components, gComp, gComp]
    let iso : edgeGraph (eV ∘ F.a ∘ eE.symm) (eV ∘ F.b ∘ eE.symm) S ≃g edgeGraph F.a F.b (eSet S) :=
      { toEquiv := eV.symm
        map_rel_iff' := by
          intro u w
          simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Function.comp_apply]
          constructor
          · rintro ⟨⟨i, hi, heq⟩, hne⟩
            rcases Finset.mem_map.mp hi with ⟨j, hj, rfl⟩
            refine ⟨⟨j, hj, ?_⟩, fun h => hne (by rw [h])⟩
            have h1 := congrArg (Sym2.map eV) heq
            simp only [Sym2.map_mk, Equiv.apply_symm_apply, Equiv.coe_toEmbedding] at h1
            exact h1
          · rintro ⟨⟨j, hj, heq⟩, hne⟩
            refine ⟨⟨eE.symm j, Finset.mem_map.mpr ⟨j, hj, rfl⟩, ?_⟩, fun h => hne (eV.symm.injective h)⟩
            have h1 := congrArg (Sym2.map eV.symm) heq
            simp only [Sym2.map_mk, Equiv.symm_apply_apply] at h1
            exact h1 }
    exact Nat.card_congr (SimpleGraph.Iso.connectedComponentEquiv iso)
  rw [hcard, hcomp]

/-! ### Universal substitution `substFam` -/

abbrev Internal (F : TTG) := {v : F.V // v ≠ F.x ∧ v ≠ F.y}

def substEmbed (G : TTG) (H : G.E → TTG) (i : G.E) (v : (H i).V) :
    G.V ⊕ (Σ j : G.E, Internal (H j)) :=
  if hvx : v = (H i).x then Sum.inl (G.a i)
  else if hvy : v = (H i).y then Sum.inl (G.b i)
  else Sum.inr ⟨i, ⟨v, hvx, hvy⟩⟩

def TTG.substFam (G : TTG) (H : G.E → TTG) : TTG where
  V := G.V ⊕ (Σ i : G.E, Internal (H i))
  E := Σ i : G.E, (H i).E
  a e := substEmbed G H e.1 ((H e.1).a e.2)
  b e := substEmbed G H e.1 ((H e.1).b e.2)
  x := Sum.inl G.x
  y := Sum.inl G.y
  hxy h := G.hxy (Sum.inl.inj h)

open scoped Classical in
lemma substFam_reach_and_comp (G : TTG) (H : G.E → TTG) (M : Finset (Σ i : G.E, (H i).E)) :
    let M' : ∀ i : G.E, Finset (H i).E := fun i => Finset.univ.filter (fun e => ⟨i, e⟩ ∈ M)
    let S : Finset G.E := Finset.univ.filter (fun i => (H i).conn (M' i))
    ((G.substFam H).conn M ↔ G.conn S) ∧
    gComp (G.substFam H).a (G.substFam H).b M =
      gComp G.a G.b S +
        ∑ i : G.E, if i ∈ S then gComp (H i).a (H i).b (M' i) - 1
          else gComp (H i).a (H i).b (M' i) - 2 := by
  classical
  intro M' S
  let GM := edgeGraph (G.substFam H).a (G.substFam H).b M
  let GS := edgeGraph G.a G.b S
  let GH : ∀ i : G.E, SimpleGraph (H i).V := fun i => edgeGraph (H i).a (H i).b (M' i)
  -- Helper: any walk in GH i embeds into a walk in GM via substEmbed
  have hembed_reach : ∀ (i : G.E) {u v : (H i).V},
      (GH i).Reachable u v → GM.Reachable (substEmbed G H i u) (substEmbed G H i v) := by
    intro i u v hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u1 u2 u3 h12 _ ih =>
      simp only [GH, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, M',
        Finset.mem_filter, Finset.mem_univ, true_and] at h12
      rcases h12.1 with ⟨e, heM, heq⟩
      have hstep : GM.Reachable (substEmbed G H i u1) (substEmbed G H i u2) := by
        by_cases hsame : substEmbed G H i u1 = substEmbed G H i u2
        · rw [hsame]; exact SimpleGraph.Reachable.refl _
        · apply SimpleGraph.Adj.reachable
          refine ⟨⟨⟨i, e⟩, heM, ?_⟩, hsame⟩
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact Sym2.eq_swap
      exact hstep.trans ih
  have hbase_reach : ∀ {w1 w2 : G.V}, GS.Reachable w1 w2 → GM.Reachable (Sum.inl w1) (Sum.inl w2) := by
    intro w1 w2 hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u1 u2 u3 h12 _ ih =>
      simp only [GS, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, S,
        Finset.mem_filter, Finset.mem_univ, true_and] at h12
      rcases h12.1 with ⟨i, hiS, heq⟩
      have hxy := hembed_reach i hiS
      simp only [substEmbed, ↓reduceDIte, dif_neg (H i).hxy.symm] at hxy
      have hstep : GM.Reachable (Sum.inl u1) (Sum.inl u2) := by
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy
        · exact hxy.symm
      exact hstep.trans ih
  -- Define target type and map Phi
  let PureComp (i : G.E) :=
    {c : (GH i).ConnectedComponent //
      c ≠ (GH i).connectedComponentMk (H i).x ∧ c ≠ (GH i).connectedComponentMk (H i).y}
  let Target := GS.ConnectedComponent ⊕ (Σ i : G.E, PureComp i)
  let Φ : (G.substFam H).V → Target :=
    Sum.elim (fun w => Sum.inl (GS.connectedComponentMk w)) fun p =>
      if hux : (GH p.1).Reachable p.2.1 (H p.1).x then Sum.inl (GS.connectedComponentMk (G.a p.1))
      else if huy : (GH p.1).Reachable p.2.1 (H p.1).y then Sum.inl (GS.connectedComponentMk (G.b p.1))
      else Sum.inr ⟨p.1, ⟨(GH p.1).connectedComponentMk p.2.1,
        fun h => hux (SimpleGraph.ConnectedComponent.exact h),
        fun h => huy (SimpleGraph.ConnectedComponent.exact h)⟩⟩
  have hΦ_inl : ∀ w : G.V, Φ (Sum.inl w) = Sum.inl (GS.connectedComponentMk w) := fun _ => rfl
  have hΦ_inr : ∀ (i : G.E) (u : Internal (H i)),
      Φ (Sum.inr ⟨i, u⟩) =
        if hux : (GH i).Reachable u.1 (H i).x then Sum.inl (GS.connectedComponentMk (G.a i))
        else if huy : (GH i).Reachable u.1 (H i).y then Sum.inl (GS.connectedComponentMk (G.b i))
        else Sum.inr ⟨i, ⟨(GH i).connectedComponentMk u.1,
          fun h => hux (SimpleGraph.ConnectedComponent.exact h),
          fun h => huy (SimpleGraph.ConnectedComponent.exact h)⟩⟩ := fun _ _ => rfl
  have hΦ_embed : ∀ (i : G.E) (u : (H i).V),
      Φ (substEmbed G H i u) =
        if hux : (GH i).Reachable u (H i).x then Sum.inl (GS.connectedComponentMk (G.a i))
        else if huy : (GH i).Reachable u (H i).y then Sum.inl (GS.connectedComponentMk (G.b i))
        else Sum.inr ⟨i, ⟨(GH i).connectedComponentMk u,
          fun h => hux (SimpleGraph.ConnectedComponent.exact h),
          fun h => huy (SimpleGraph.ConnectedComponent.exact h)⟩⟩ := by
    intro i u
    by_cases hvx : u = (H i).x
    · subst hvx
      simp only [substEmbed, ↓reduceDIte, hΦ_inl, SimpleGraph.Reachable.refl]
    · by_cases hvy : u = (H i).y
      · subst hvy
        simp only [substEmbed, dif_neg hvx, ↓reduceDIte, hΦ_inl]
        by_cases hxy : (GH i).Reachable (H i).y (H i).x
        · rw [dif_pos hxy]
          have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxy.symm⟩
          congr 1
          apply SimpleGraph.ConnectedComponent.sound
          by_cases hab : G.a i = G.b i
          · rw [hab]
          · apply SimpleGraph.Adj.reachable
            simp only [GS, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
            exact ⟨⟨i, hiS, Sym2.eq_swap⟩, Ne.symm hab⟩
        · rw [dif_neg hxy, dif_pos (SimpleGraph.Reachable.refl _)]
      · simp only [substEmbed, dif_neg hvx, dif_neg hvy, hΦ_inr]
  have hΦ_eq : ∀ {z1 z2 : (G.substFam H).V}, GM.Reachable z1 z2 → Φ z1 = Φ z2 := by
    intro z1 z2 hr
    obtain ⟨w⟩ := hr
    induction w with
    | nil => rfl
    | @cons p q r hpq _ ih =>
      rw [← ih]
      simp only [GM, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hpq
      rcases hpq.1 with ⟨⟨i, e⟩, heM, heq⟩
      have heMi : e ∈ M' i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heM⟩
      have hab : (GH i).Reachable ((H i).a e) ((H i).b e) := by
        by_cases he : (H i).a e = (H i).b e
        · rw [he]
        · apply SimpleGraph.Adj.reachable
          simp only [GH, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
          exact ⟨⟨e, heMi, rfl⟩, he⟩
      have hsame : Φ (substEmbed G H i ((H i).a e)) = Φ (substEmbed G H i ((H i).b e)) := by
        rw [hΦ_embed, hΦ_embed]
        by_cases hax : (GH i).Reachable ((H i).a e) (H i).x
        · rw [dif_pos hax, dif_pos (hab.symm.trans hax)]
        · have hbx : ¬ (GH i).Reachable ((H i).b e) (H i).x := fun h => hax (hab.trans h)
          rw [dif_neg hax, dif_neg hbx]
          by_cases hay : (GH i).Reachable ((H i).a e) (H i).y
          · rw [dif_pos hay, dif_pos (hab.symm.trans hay)]
          · have hby : ¬ (GH i).Reachable ((H i).b e) (H i).y := fun h => hay (hab.trans h)
            rw [dif_neg hay, dif_neg hby]
            congr 1; congr 1; apply Subtype.ext
            exact SimpleGraph.ConnectedComponent.sound hab
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hsame
      · exact hsame.symm
  have hΦ_back : ∀ {z1 z2 : (G.substFam H).V}, Φ z1 = Φ z2 → GM.Reachable z1 z2 := by
    -- First show every z with Φ z = Sum.inl c is reachable to Sum.inl w for any w ∈ c
    have hto_base : ∀ (z : (G.substFam H).V) (w : G.V),
        Φ z = Sum.inl (GS.connectedComponentMk w) → GM.Reachable z (Sum.inl w) := by
      intro z w hz
      cases z with
      | inl w0 =>
        rw [hΦ_inl] at hz
        injection hz with hz
        exact hbase_reach (SimpleGraph.ConnectedComponent.exact hz)
      | inr p =>
        rcases p with ⟨i, ⟨u, hux0, huy0⟩⟩
        rw [hΦ_inr] at hz
        split_ifs at hz with hux huy
        · injection hz with hz
          have h1 := hembed_reach i hux
          simp only [substEmbed, dif_neg hux0, dif_neg huy0, ↓reduceDIte] at h1
          exact h1.trans (hbase_reach (SimpleGraph.ConnectedComponent.exact hz))
        · injection hz with hz
          have h1 := hembed_reach i huy
          simp only [substEmbed, dif_neg hux0, dif_neg huy0, dif_neg (H i).hxy.symm, ↓reduceDIte] at h1
          exact h1.trans (hbase_reach (SimpleGraph.ConnectedComponent.exact hz))
    intro z1 z2 h
    cases h1 : Φ z1 with
    | inl c =>
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h w =>
        exact (hto_base z1 w h1).trans (hto_base z2 w (h.symm.trans h1)).symm
    | inr p =>
      rcases p with ⟨i, c⟩
      have h2 := h.symm.trans h1
      cases z1 with
      | inl _ => rw [hΦ_inl] at h1; cases h1
      | inr p1 =>
        rcases p1 with ⟨i1, ⟨u1, h1x, h1y⟩⟩
        cases z2 with
        | inl _ => rw [hΦ_inl] at h2; cases h2
        | inr p2 =>
          rcases p2 with ⟨i2, ⟨u2, h2x, h2y⟩⟩
          rw [hΦ_inr] at h1 h2
          split_ifs at h1 with a1 b1
          split_ifs at h2 with a2 b2
          injection h1 with h1
          injection h2 with h2
          have hi1 : i1 = i := congrArg Sigma.fst h1
          have hi2 : i2 = i := congrArg Sigma.fst h2
          subst hi1; subst hi2
          have hc1 : (GH i2).connectedComponentMk u1 = c.1 :=
            congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)
          have hc2 : (GH i2).connectedComponentMk u2 = c.1 :=
            congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp h2).2)
          have hr : (GH i2).Reachable u1 u2 :=
            SimpleGraph.ConnectedComponent.exact (hc1.trans hc2.symm)
          have hgm := hembed_reach i2 hr
          simpa only [substEmbed, dif_neg h1x, dif_neg h1y, dif_neg h2x, dif_neg h2y] using hgm
  constructor
  · change GM.Reachable (Sum.inl G.x) (Sum.inl G.y) ↔ GS.Reachable G.x G.y
    constructor
    · intro h
      have hφ := hΦ_eq h
      rw [hΦ_inl, hΦ_inl] at hφ
      injection hφ with hφ
      exact SimpleGraph.ConnectedComponent.exact hφ
    · exact hbase_reach
  · let mapC : GM.ConnectedComponent → Target :=
      Quot.lift Φ (fun _ _ h => hΦ_eq h)
    have hbij : Function.Bijective mapC := by
      constructor
      · intro c1 c2 h
        induction c1 using SimpleGraph.ConnectedComponent.ind with
        | h z1 =>
          induction c2 using SimpleGraph.ConnectedComponent.ind with
          | h z2 => exact SimpleGraph.ConnectedComponent.sound (hΦ_back h)
      · rintro (c | ⟨i, ⟨c, hcx, hcy⟩⟩)
        · induction c using SimpleGraph.ConnectedComponent.ind with
          | h w => exact ⟨GM.connectedComponentMk (Sum.inl w), rfl⟩
        · induction c using SimpleGraph.ConnectedComponent.ind with
          | h u =>
            have hux : ¬ (GH i).Reachable u (H i).x :=
              fun h => hcx (SimpleGraph.ConnectedComponent.sound h)
            have huy : ¬ (GH i).Reachable u (H i).y :=
              fun h => hcy (SimpleGraph.ConnectedComponent.sound h)
            have hux0 : u ≠ (H i).x := fun h => hux (h ▸ SimpleGraph.Reachable.refl _)
            have huy0 : u ≠ (H i).y := fun h => huy (h ▸ SimpleGraph.Reachable.refl _)
            refine ⟨GM.connectedComponentMk (Sum.inr ⟨i, ⟨u, hux0, huy0⟩⟩), ?_⟩
            change Φ (Sum.inr ⟨i, ⟨u, hux0, huy0⟩⟩) = _
            rw [hΦ_inr, dif_neg hux, dif_neg huy]
    have hcard := Nat.card_congr (Equiv.ofBijective mapC hbij)
    simp only [gComp, Nat.card_eq_fintype_card] at hcard ⊢
    rw [hcard]
    simp only [Target, Fintype.card_sum, Fintype.card_sigma]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hiS : i ∈ S
    · rw [if_pos hiS]
      have hconn : (H i).conn (M' i) := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS; exact hiS
      have hxy_eq : (GH i).connectedComponentMk (H i).x = (GH i).connectedComponentMk (H i).y :=
        SimpleGraph.ConnectedComponent.sound hconn
      have heq : PureComp i ≃ {c : (GH i).ConnectedComponent // c ≠ (GH i).connectedComponentMk (H i).x} :=
        ⟨fun ⟨c, h1, _⟩ => ⟨c, h1⟩, fun ⟨c, h1⟩ => ⟨c, h1, by rwa [← hxy_eq]⟩,
          fun ⟨_, _, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    · rw [if_neg hiS]
      have hnc : ¬ (H i).conn (M' i) := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hxy_ne : (GH i).connectedComponentMk (H i).x ≠ (GH i).connectedComponentMk (H i).y :=
        fun h => hnc (SimpleGraph.ConnectedComponent.exact h)
      have heq : PureComp i ≃ {c : (GH i).ConnectedComponent //
          c ∉ ({(GH i).connectedComponentMk (H i).x, (GH i).connectedComponentMk (H i).y} :
            Finset (GH i).ConnectedComponent)} :=
        ⟨fun ⟨c, h1, h2⟩ => ⟨c, by simp [h1, h2]⟩,
          fun ⟨c, h⟩ => ⟨c, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.1,
            by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2⟩,
          fun ⟨_, _, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
      rw [Fintype.card_congr heq, Fintype.card_subtype_compl,
        Fintype.card_coe, Finset.card_pair hxy_ne]

/-! ### Section 2B: Algebraic formulas for `substFam`, `edge`, `par`, `ser`, `subst`, and `SPGraph` duality -/

open scoped Classical in
lemma substFam_A_B (G : TTG) (H : G.E → TTG) (q v : ℝ) :
    (G.substFam H).A q v =
      ∑ S ∈ (Finset.univ : Finset G.E).powerset.filter (fun S => G.conn S),
        q ^ (gComp G.a G.b S - 1) *
          (∏ i ∈ S, (H i).A q v) * (∏ i ∈ Finset.univ \ S, (H i).B q v) ∧
    (G.substFam H).B q v =
      ∑ S ∈ (Finset.univ : Finset G.E).powerset.filter (fun S => ¬ G.conn S),
        q ^ (gComp G.a G.b S - 2) *
          (∏ i ∈ S, (H i).A q v) * (∏ i ∈ Finset.univ \ S, (H i).B q v) := by
  classical
  -- Bijection between subsets M of Σ i, (H i).E and tuples f : ∀ i, Finset (H i).E
  let toTuple : Finset (Σ i : G.E, (H i).E) → (∀ i : G.E, Finset (H i).E) :=
    fun M i => Finset.univ.filter (fun e => ⟨i, e⟩ ∈ M)
  let ofTuple : (∀ i : G.E, Finset (H i).E) → Finset (Σ i : G.E, (H i).E) :=
    fun f => Finset.univ.sigma f
  have hleft : ∀ M, ofTuple (toTuple M) = M := fun M => by
    ext ⟨i, e⟩; simp [ofTuple, toTuple]
  have hright : ∀ f, toTuple (ofTuple f) = f := fun f => by
    funext i; ext e; simp [ofTuple, toTuple]
  have hcard_of : ∀ f, (ofTuple f).card = ∑ i : G.E, (f i).card := fun f => by
    simp [ofTuple, Finset.card_sigma]
  let connSet : (∀ i : G.E, Finset (H i).E) → Finset G.E :=
    fun f => Finset.univ.filter (fun i => (H i).conn (f i))
  have hterm : ∀ (d : ℕ) (P : Finset G.E → Prop) [DecidablePred P]
      (hd : ∀ S, P S → d ≤ gComp G.a G.b S),
      (∑ M ∈ (Finset.univ : Finset (Σ i : G.E, (H i).E)).powerset.filter (fun M => P (connSet (toTuple M))),
        q ^ (gComp (G.substFam H).a (G.substFam H).b M - d) * v ^ M.card) =
      ∑ S ∈ (Finset.univ : Finset G.E).powerset.filter P,
        q ^ (gComp G.a G.b S - d) *
          (∏ i ∈ S, (H i).A q v) * (∏ i ∈ Finset.univ \ S, (H i).B q v) := by
    intro d P _ hd
    -- Reindex M by f : ∀ i, Finset (H i).E
    have h1 : (∑ M ∈ (Finset.univ : Finset (Σ i : G.E, (H i).E)).powerset.filter
        (fun M => P (connSet (toTuple M))),
        q ^ (gComp (G.substFam H).a (G.substFam H).b M - d) * v ^ M.card) =
      ∑ f ∈ (Finset.univ : Finset (∀ i : G.E, Finset (H i).E)).filter (fun f => P (connSet f)),
        q ^ (gComp G.a G.b (connSet f) - d) *
          ∏ i : G.E, (q ^ (if i ∈ connSet f then gComp (H i).a (H i).b (f i) - 1
            else gComp (H i).a (H i).b (f i) - 2) * v ^ (f i).card) := by
      refine Finset.sum_bij (fun M _ => toTuple M) ?_ ?_ ?_ ?_
      · intro M hM
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM ⊢
        exact hM.2
      · intro M1 _ M2 _ h
        rw [← hleft M1, ← hleft M2, h]
      · intro f hf
        refine ⟨ofTuple f, ?_, hright f⟩
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and, hright]
        exact (Finset.mem_filter.mp hf).2
      · intro M hM
        have hP : P (connSet (toTuple M)) := (Finset.mem_filter.mp hM).2
        have hrc := (substFam_reach_and_comp G H M).2
        dsimp only at hrc
        change gComp (G.substFam H).a (G.substFam H).b M =
          gComp G.a G.b (connSet (toTuple M)) +
            ∑ i : G.E, if i ∈ connSet (toTuple M) then gComp (H i).a (H i).b (toTuple M i) - 1
              else gComp (H i).a (H i).b (toTuple M i) - 2 at hrc
        have hdS := hd (connSet (toTuple M)) hP
        have hsub : gComp (G.substFam H).a (G.substFam H).b M - d =
            (gComp G.a G.b (connSet (toTuple M)) - d) +
              ∑ i : G.E, if i ∈ connSet (toTuple M) then gComp (H i).a (H i).b (toTuple M i) - 1
                else gComp (H i).a (H i).b (toTuple M i) - 2 := by omega
        have hMcard : M.card = ∑ i : G.E, (toTuple M i).card := by
          rw [← hcard_of (toTuple M), hleft M]
        rw [hsub, pow_add, hMcard, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
          Finset.prod_pow_eq_pow_sum, mul_assoc]
    rw [h1]
    -- Group by S = connSet f
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := connSet) (t := (Finset.univ : Finset G.E).powerset.filter P)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        (Finset.mem_filter.mp hf).2⟩)]
    apply Finset.sum_congr rfl
    intro S hS
    -- On fiber connSet f = S, rewrite connSet f to S and pull out q ^ (gComp G S - d)
    have hfib : (∑ f ∈ (Finset.univ.filter (fun f => P (connSet f))).filter (fun f => connSet f = S),
        q ^ (gComp G.a G.b (connSet f) - d) *
          ∏ i : G.E, (q ^ (if i ∈ connSet f then gComp (H i).a (H i).b (f i) - 1
            else gComp (H i).a (H i).b (f i) - 2) * v ^ (f i).card)) =
      q ^ (gComp G.a G.b S - d) *
        ∑ f ∈ Fintype.piFinset (fun i : G.E =>
          if i ∈ S then (Finset.univ : Finset (H i).E).powerset.filter (fun T => (H i).conn T)
          else (Finset.univ : Finset (H i).E).powerset.filter (fun T => ¬ (H i).conn T)),
          ∏ i : G.E, (q ^ (if i ∈ S then gComp (H i).a (H i).b (f i) - 1
            else gComp (H i).a (H i).b (f i) - 2) * v ^ (f i).card) := by
      rw [Finset.mul_sum]
      have hset : (Finset.univ.filter (fun f => P (connSet f))).filter (fun f => connSet f = S) =
          Fintype.piFinset (fun i : G.E =>
            if i ∈ S then (Finset.univ : Finset (H i).E).powerset.filter (fun T => (H i).conn T)
            else (Finset.univ : Finset (H i).E).powerset.filter (fun T => ¬ (H i).conn T)) := by
        ext f
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · rintro ⟨_, rfl⟩ i
          by_cases hi : (H i).conn (f i)
          · have : i ∈ connSet f := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
            rw [if_pos this]
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hi⟩
          · have : i ∉ connSet f := by simp [connSet, hi]
            rw [if_neg this]
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hi⟩
        · intro hf
          have hcs : connSet f = S := by
            ext i
            have hfi := hf i
            by_cases hi : i ∈ S
            · rw [if_pos hi] at hfi
              simp only [connSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun _ => hi, fun _ => (Finset.mem_filter.mp hfi).2⟩
            · rw [if_neg hi] at hfi
              simp only [connSet, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun hc => absurd hc (Finset.mem_filter.mp hfi).2, fun hs => absurd hs hi⟩
          exact ⟨hcs ▸ (Finset.mem_filter.mp hS).2, hcs⟩
      rw [hset]
      apply Finset.sum_congr rfl
      intro f hf
      have hcs : connSet f = S := by
        ext i
        have hfi := Fintype.mem_piFinset.mp hf i
        by_cases hi : i ∈ S
        · rw [if_pos hi] at hfi
          simp only [connSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun _ => hi, fun _ => (Finset.mem_filter.mp hfi).2⟩
        · rw [if_neg hi] at hfi
          simp only [connSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hc => absurd hc (Finset.mem_filter.mp hfi).2, fun hs => absurd hs hi⟩
      rw [hcs]
    have hpi : (∑ f ∈ Fintype.piFinset (fun i : G.E =>
          if i ∈ S then (Finset.univ : Finset (H i).E).powerset.filter (fun T => (H i).conn T)
          else (Finset.univ : Finset (H i).E).powerset.filter (fun T => ¬ (H i).conn T)),
          ∏ i : G.E, (q ^ (if i ∈ S then gComp (H i).a (H i).b (f i) - 1
            else gComp (H i).a (H i).b (f i) - 2) * v ^ (f i).card)) =
        ∏ i : G.E, ∑ T ∈ (if i ∈ S
            then (Finset.univ : Finset (H i).E).powerset.filter (fun T => (H i).conn T)
            else (Finset.univ : Finset (H i).E).powerset.filter (fun T => ¬ (H i).conn T)),
          (q ^ (if i ∈ S then gComp (H i).a (H i).b T - 1
            else gComp (H i).a (H i).b T - 2) * v ^ T.card) := by
      let t : ∀ i : G.E, Finset (Finset (H i).E) := fun i =>
        if i ∈ S then (Finset.univ : Finset (H i).E).powerset.filter (fun T => (H i).conn T)
        else (Finset.univ : Finset (H i).E).powerset.filter (fun T => ¬ (H i).conn T)
      let g : ∀ i : G.E, Finset (H i).E → ℝ := fun i T =>
        q ^ (if i ∈ S then gComp (H i).a (H i).b T - 1
          else gComp (H i).a (H i).b T - 2) * v ^ T.card
      change (∑ f ∈ Fintype.piFinset t, ∏ i, g i (f i)) = ∏ i, ∑ T ∈ t i, g i T
      let g' : ∀ i : G.E, {T // T ∈ t i} → ℝ := fun i x => g i x.1
      have h1 : (∑ f ∈ Fintype.piFinset t, ∏ i, g i (f i)) =
          ∑ f : (∀ i : G.E, {T // T ∈ t i}), ∏ i, g' i (f i) := by
        symm
        refine Finset.sum_bij (fun f _ => fun i => (f i).1)
          (fun f _ => Fintype.mem_piFinset.mpr fun i => (f i).2)
          (fun f1 _ f2 _ h => funext fun i => Subtype.ext (congrFun h i))
          (fun f hf => ⟨fun i => ⟨f i, Fintype.mem_piFinset.mp hf i⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      rw [h1, ← Fintype.prod_sum]
      apply Finset.prod_congr rfl
      intro i _
      exact Finset.sum_coe_sort (t i) (g i)
    rw [hfib, hpi, mul_assoc]
    congr 1
    have hprod : (∏ i : G.E, ∑ T ∈ (if i ∈ S
        then (Finset.univ : Finset (H i).E).powerset.filter (fun T => (H i).conn T)
        else (Finset.univ : Finset (H i).E).powerset.filter (fun T => ¬ (H i).conn T)),
        q ^ (if i ∈ S then gComp (H i).a (H i).b T - 1 else gComp (H i).a (H i).b T - 2) * v ^ T.card) =
      ∏ i : G.E, if i ∈ S then (H i).A q v else (H i).B q v := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · simp only [if_pos hi, TTG.A]
      · simp only [if_neg hi, TTG.B]
    rw [hprod, ← Finset.prod_mul_prod_compl S (fun i => if i ∈ S then (H i).A q v else (H i).B q v)]
    congr 1
    · exact Finset.prod_congr rfl fun i hi => by rw [if_pos hi]
    · have hcompl : Sᶜ = Finset.univ \ S := Finset.compl_eq_univ_sdiff S
      rw [hcompl]
      exact Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_sdiff.mp hi).2]
  constructor
  · have hA := hterm 1 G.conn (fun S _ => G.gComp_ge_one S)
    rw [← hA]
    have hf : (Finset.univ : Finset (G.substFam H).E).powerset.filter (fun M => (G.substFam H).conn M) =
        (Finset.univ : Finset (Σ i : G.E, (H i).E)).powerset.filter (fun M => G.conn (connSet (toTuple M))) := by
      ext M
      constructor
      · intro hM
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          (substFam_reach_and_comp G H M).1.mp (Finset.mem_filter.mp hM).2⟩
      · intro hM
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          (substFam_reach_and_comp G H M).1.mpr (Finset.mem_filter.mp hM).2⟩
    exact Finset.sum_congr hf (fun _ _ => rfl)
  · have hB := hterm 2 (fun S => ¬ G.conn S) (fun S hS => G.gComp_ge_two hS)
    rw [← hB]
    have hf : (Finset.univ : Finset (G.substFam H).E).powerset.filter (fun M => ¬ (G.substFam H).conn M) =
        (Finset.univ : Finset (Σ i : G.E, (H i).E)).powerset.filter (fun M => ¬ G.conn (connSet (toTuple M))) := by
      ext M
      constructor
      · intro hM
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          (not_congr (substFam_reach_and_comp G H M).1).mp (Finset.mem_filter.mp hM).2⟩
      · intro hM
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          (not_congr (substFam_reach_and_comp G H M).1).mpr (Finset.mem_filter.mp hM).2⟩
    exact Finset.sum_congr hf (fun _ _ => rfl)

/-! ### Concrete constructors: `edge`, `par`, `ser`, `subst`, `parPow`, `serPow` -/

abbrev TTG.edge : TTG where
  V := Fin 2
  E := Unit
  a _ := 0
  b _ := 1
  x := 0
  y := 1
  hxy := by decide

abbrev TTG.dipole2 : TTG where
  V := Fin 2
  E := Bool
  a _ := 0
  b _ := 1
  x := 0
  y := 1
  hxy := by decide

abbrev TTG.path2 : TTG where
  V := Fin 3
  E := Bool
  a b := if b then 0 else 2
  b b := if b then 2 else 1
  x := 0
  y := 1
  hxy := by decide

def TTG.par (F1 F2 : TTG) : TTG :=
  TTG.dipole2.substFam (fun b : Bool => Bool.rec F2 F1 b)

def TTG.ser (F1 F2 : TTG) : TTG :=
  TTG.path2.substFam (fun b : Bool => Bool.rec F2 F1 b)

def TTG.subst (G H : TTG) : TTG :=
  G.substFam (fun _ => H)

def TTG.parPow (F : TTG) : ℕ → TTG
  | 0 => F
  | n + 1 => (F.parPow n).par F

def TTG.serPow (F : TTG) : ℕ → TTG
  | 0 => F
  | n + 1 => (F.serPow n).ser F

lemma TTG.edge_A_B (q v : ℝ) : TTG.edge.A q v = v ∧ TTG.edge.B q v = 1 := by
  classical
  have h1 : TTG.edge.conn ({()} : Finset TTG.edge.E) := by
    apply SimpleGraph.Adj.reachable
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    exact ⟨⟨(), Finset.mem_singleton_self (), trivial⟩, by decide⟩
  have h0 : ¬ TTG.edge.conn (∅ : Finset TTG.edge.E) := by
    intro hr
    have hempty : edgeGraph TTG.edge.a TTG.edge.b (∅ : Finset TTG.edge.E) = ⊥ := by
      ext u w; simp [edgeGraph]
    change (edgeGraph TTG.edge.a TTG.edge.b (∅ : Finset TTG.edge.E)).Reachable TTG.edge.x TTG.edge.y at hr
    rw [hempty] at hr
    exact absurd (SimpleGraph.reachable_bot.mp hr) TTG.edge.hxy
  have hc0 : gComp TTG.edge.a TTG.edge.b (∅ : Finset TTG.edge.E) = 2 := by
    rw [gComp_empty]; rfl
  have hc1 : gComp TTG.edge.a TTG.edge.b ({()} : Finset TTG.edge.E) = 1 := by
    have hi := gComp_insert_eq TTG.edge.a TTG.edge.b (∅ : Finset TTG.edge.E) (() : TTG.edge.E)
    have hins : insert (() : TTG.edge.E) (∅ : Finset TTG.edge.E) = {()} := by
      ext x; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
    rw [hins] at hi
    rw [hi, if_neg (by exact h0), hc0]
  have hpow : (Finset.univ : Finset TTG.edge.E).powerset = {∅, {()}} := by decide
  constructor
  · unfold TTG.A
    rw [hpow, Finset.filter_insert, if_neg h0, Finset.filter_singleton, if_pos h1,
      Finset.sum_singleton, hc1]
    have hcard : ({()} : Finset TTG.edge.E).card = 1 := Finset.card_singleton _
    rw [hcard]; simp
  · unfold TTG.B
    rw [hpow, Finset.filter_insert, if_pos h0, Finset.filter_singleton, if_neg (not_not.mpr h1),
      show insert (∅ : Finset TTG.edge.E) (∅ : Finset (Finset TTG.edge.E)) = {∅} by
        ext x; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton],
      Finset.sum_singleton, hc0]
    simp only [Nat.sub_self, pow_zero, Finset.card_empty, mul_one]

lemma TTG.par_A_B (F1 F2 : TTG) (q v : ℝ) :
    (F1.par F2).A q v = F1.A q v * F2.A q v + F1.A q v * F2.B q v + F1.B q v * F2.A q v ∧
    (F1.par F2).B q v = F1.B q v * F2.B q v := by
  have h := substFam_A_B TTG.dipole2 (fun b : TTG.dipole2.E => Bool.rec F2 F1 b) q v
  have hpow : (Finset.univ : Finset TTG.dipole2.E).powerset =
      {∅, {true}, {false}, {true, false}} := by decide
  have hc_empty : ¬ TTG.dipole2.conn (∅ : Finset TTG.dipole2.E) := by
    intro hr
    have he : edgeGraph TTG.dipole2.a TTG.dipole2.b (∅ : Finset TTG.dipole2.E) = ⊥ := by
      ext u w; simp [edgeGraph]
    change (edgeGraph TTG.dipole2.a TTG.dipole2.b (∅ : Finset TTG.dipole2.E)).Reachable _ _ at hr
    rw [he] at hr
    exact absurd (SimpleGraph.reachable_bot.mp hr) TTG.dipole2.hxy
  have hc_ne : ∀ S : Finset TTG.dipole2.E, S.Nonempty → TTG.dipole2.conn S := by
    rintro S ⟨b, hb⟩
    apply SimpleGraph.Adj.reachable
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    exact ⟨⟨b, hb, trivial⟩, by decide⟩
  have hcomp_empty : gComp TTG.dipole2.a TTG.dipole2.b (∅ : Finset TTG.dipole2.E) = 2 := by
    rw [gComp_empty]; rfl
  have hcomp_ne : ∀ S : Finset TTG.dipole2.E, S.Nonempty →
      gComp TTG.dipole2.a TTG.dipole2.b S = 1 := by
    intro S hS
    have hle1 : gComp TTG.dipole2.a TTG.dipole2.b S ≤ 1 := by
      rcases hS with ⟨b, hb⟩
      have hsub : ({b} : Finset TTG.dipole2.E) ⊆ S := Finset.singleton_subset_iff.mpr hb
      have h1 : gComp TTG.dipole2.a TTG.dipole2.b ({b} : Finset TTG.dipole2.E) = 1 := by
        have hi := gComp_insert_eq TTG.dipole2.a TTG.dipole2.b (∅ : Finset TTG.dipole2.E) b
        have hins : insert b (∅ : Finset TTG.dipole2.E) = {b} := by
          ext x; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
        rw [hins] at hi
        rw [hi, if_neg (by simpa [TTG.dipole2, TTG.conn] using hc_empty), hcomp_empty]
      exact (gComp_anti TTG.dipole2.a TTG.dipole2.b hsub).trans_eq h1
    have hge1 := TTG.dipole2.gComp_ge_one S
    omega
  have ht : TTG.dipole2.conn ({(true : TTG.dipole2.E)} : Finset TTG.dipole2.E) :=
    hc_ne _ ⟨(true : TTG.dipole2.E), Finset.mem_singleton_self _⟩
  have hf : TTG.dipole2.conn ({(false : TTG.dipole2.E)} : Finset TTG.dipole2.E) :=
    hc_ne _ ⟨(false : TTG.dipole2.E), Finset.mem_singleton_self _⟩
  have htf : TTG.dipole2.conn ({(true : TTG.dipole2.E), false} : Finset TTG.dipole2.E) :=
    hc_ne _ ⟨(true : TTG.dipole2.E), Finset.mem_insert_self _ _⟩
  have hs1 : (Finset.univ : Finset TTG.dipole2.E) \ ∅ = {true, false} := by decide
  have hs2 : (Finset.univ : Finset TTG.dipole2.E) \ {true} = {false} := by decide
  have hs3 : (Finset.univ : Finset TTG.dipole2.E) \ {false} = {true} := by decide
  have hs4 : (Finset.univ : Finset TTG.dipole2.E) \ {true, false} = ∅ := by decide
  have hp : ∀ f : TTG.dipole2.E → ℝ,
      (∏ i ∈ ({(true : TTG.dipole2.E), false} : Finset TTG.dipole2.E), f i) = f true * f false :=
    fun f => Finset.prod_pair (by decide : (true : TTG.dipole2.E) ≠ false)
  have hpt : ∀ f : TTG.dipole2.E → ℝ,
      (∏ i ∈ ({(true : TTG.dipole2.E)} : Finset TTG.dipole2.E), f i) = f true :=
    fun f => Finset.prod_singleton f true
  have hpf : ∀ f : TTG.dipole2.E → ℝ,
      (∏ i ∈ ({(false : TTG.dipole2.E)} : Finset TTG.dipole2.E), f i) = f false :=
    fun f => Finset.prod_singleton f false
  constructor
  · change (TTG.dipole2.substFam (fun b : TTG.dipole2.E => Bool.rec F2 F1 b)).A q v = _
    rw [h.1, hpow]
    simp only [Finset.filter_insert, Finset.filter_singleton, if_neg hc_empty, if_pos ht,
      if_pos hf, if_pos htf]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [hcomp_ne {(true : TTG.dipole2.E)} ⟨(true : TTG.dipole2.E), Finset.mem_singleton_self _⟩,
      hcomp_ne {(false : TTG.dipole2.E)} ⟨(false : TTG.dipole2.E), Finset.mem_singleton_self _⟩,
      hcomp_ne {(true : TTG.dipole2.E), false} ⟨(true : TTG.dipole2.E), Finset.mem_insert_self _ _⟩,
      hs2, hs3, hs4]
    simp only [Nat.sub_self, pow_zero, one_mul, Finset.prod_empty, mul_one, hp, hpt, hpf]
    ring
  · change (TTG.dipole2.substFam (fun b : TTG.dipole2.E => Bool.rec F2 F1 b)).B q v = _
    rw [h.2, hpow]
    simp only [Finset.filter_insert, Finset.filter_singleton, if_pos hc_empty,
      if_neg (not_not.mpr ht), if_neg (not_not.mpr hf), if_neg (not_not.mpr htf),
      show insert (∅ : Finset TTG.dipole2.E) (∅ : Finset (Finset TTG.dipole2.E)) = {∅} by
        ext x; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton],
      Finset.sum_singleton, hcomp_empty, hs1]
    simp only [Nat.sub_self, pow_zero, one_mul, Finset.prod_empty, hp]

lemma TTG.par_add (F1 F2 : TTG) (q v : ℝ) :
    (F1.par F2).A q v + (F1.par F2).B q v = (F1.A q v + F1.B q v) * (F2.A q v + F2.B q v) := by
  rw [(F1.par_A_B F2 q v).1, (F1.par_A_B F2 q v).2]; ring

lemma TTG.ser_A_B (F1 F2 : TTG) (q v : ℝ) :
    (F1.ser F2).A q v = F1.A q v * F2.A q v ∧
    (F1.ser F2).B q v = F1.A q v * F2.B q v + F1.B q v * F2.A q v + q * F1.B q v * F2.B q v := by
  have h := substFam_A_B TTG.path2 (fun b : TTG.path2.E => Bool.rec F2 F1 b) q v
  have hpow : (Finset.univ : Finset TTG.path2.E).powerset =
      {∅, {true}, {false}, {true, false}} := by decide
  have hc_empty : ¬ TTG.path2.conn (∅ : Finset TTG.path2.E) := by
    intro hr
    have he : edgeGraph TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E) = ⊥ := by
      ext u w; simp [edgeGraph]
    change (edgeGraph TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E)).Reachable _ _ at hr
    rw [he] at hr
    exact absurd (SimpleGraph.reachable_bot.mp hr) TTG.path2.hxy
  have hc_t : ¬ TTG.path2.conn ({(true : TTG.path2.E)} : Finset TTG.path2.E) := by
    intro hr
    have he : ∀ u w : Fin 3,
        (edgeGraph TTG.path2.a TTG.path2.b ({(true : TTG.path2.E)} : Finset TTG.path2.E)).Adj u w →
          u ≠ 1 ∧ w ≠ 1 := by
      intro u w hadj
      rcases hadj.1 with ⟨b, hb, heq⟩
      have hb' : b = (true : TTG.path2.E) := Finset.mem_singleton.mp hb
      subst hb'
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    obtain ⟨w⟩ := hr
    have : ∀ {u z : Fin 3},
        (edgeGraph TTG.path2.a TTG.path2.b ({(true : TTG.path2.E)} : Finset TTG.path2.E)).Walk u z →
          z = 1 → u = 1 := by
      intro u z w0 hz
      induction w0 with
      | nil => exact hz
      | @cons p1 p2 p3 h12 _ ih => exact absurd (ih hz) (he p1 p2 h12).2
    exact absurd (this w rfl) (by decide)
  have hc_f : ¬ TTG.path2.conn ({(false : TTG.path2.E)} : Finset TTG.path2.E) := by
    intro hr
    have he : ∀ u w : Fin 3,
        (edgeGraph TTG.path2.a TTG.path2.b ({(false : TTG.path2.E)} : Finset TTG.path2.E)).Adj u w →
          u ≠ 0 ∧ w ≠ 0 := by
      intro u w hadj
      rcases hadj.1 with ⟨b, hb, heq⟩
      have hb' : b = (false : TTG.path2.E) := Finset.mem_singleton.mp hb
      subst hb'
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    obtain ⟨w⟩ := hr
    have : ∀ {u z : Fin 3},
        (edgeGraph TTG.path2.a TTG.path2.b ({(false : TTG.path2.E)} : Finset TTG.path2.E)).Walk u z →
          u = 0 → z = 0 := by
      intro u z w0 hu
      induction w0 with
      | nil => exact hu
      | @cons p1 p2 p3 h12 _ _ => exact absurd hu (he p1 p2 h12).1
    exact absurd (this w rfl) (by decide)
  have hc_tf : TTG.path2.conn ({(true : TTG.path2.E), false} : Finset TTG.path2.E) := by
    have h02 : (edgeGraph TTG.path2.a TTG.path2.b ({(true : TTG.path2.E), false} : Finset TTG.path2.E)).Adj 0 2 := by
      simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨⟨(true : TTG.path2.E), by decide, rfl⟩, by decide⟩
    have h21 : (edgeGraph TTG.path2.a TTG.path2.b ({(true : TTG.path2.E), false} : Finset TTG.path2.E)).Adj 2 1 := by
      simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      exact ⟨⟨(false : TTG.path2.E), by decide, rfl⟩, by decide⟩
    exact h02.reachable.trans h21.reachable
  have hcomp0 : gComp TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E) = 3 := by
    rw [gComp_empty]; rfl
  have hcomp_t : gComp TTG.path2.a TTG.path2.b ({(true : TTG.path2.E)} : Finset TTG.path2.E) = 2 := by
    have hi := gComp_insert_eq TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E) (true : TTG.path2.E)
    have hins : insert (true : TTG.path2.E) (∅ : Finset TTG.path2.E) = {true} := by
      ext x; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
    rw [hins] at hi
    have h02 : ¬ (edgeGraph TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E)).Reachable 0 2 := by
      intro hr
      have he : edgeGraph TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E) = ⊥ := by
        ext u w; simp [edgeGraph]
      rw [he] at hr; exact absurd (SimpleGraph.reachable_bot.mp hr) (by decide)
    rw [hi, if_neg (by exact h02), hcomp0]
  have hcomp_f : gComp TTG.path2.a TTG.path2.b ({(false : TTG.path2.E)} : Finset TTG.path2.E) = 2 := by
    have hi := gComp_insert_eq TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E) (false : TTG.path2.E)
    have hins : insert (false : TTG.path2.E) (∅ : Finset TTG.path2.E) = {false} := by
      ext x; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
    rw [hins] at hi
    have h21 : ¬ (edgeGraph TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E)).Reachable 2 1 := by
      intro hr
      have he : edgeGraph TTG.path2.a TTG.path2.b (∅ : Finset TTG.path2.E) = ⊥ := by
        ext u w; simp [edgeGraph]
      rw [he] at hr; exact absurd (SimpleGraph.reachable_bot.mp hr) (by decide)
    rw [hi, if_neg (by exact h21), hcomp0]
  have hcomp_tf : gComp TTG.path2.a TTG.path2.b ({(true : TTG.path2.E), false} : Finset TTG.path2.E) = 1 := by
    have hi := gComp_insert_eq TTG.path2.a TTG.path2.b ({(false : TTG.path2.E)} : Finset TTG.path2.E)
      (true : TTG.path2.E)
    have h02 : ¬ (edgeGraph TTG.path2.a TTG.path2.b ({(false : TTG.path2.E)} : Finset TTG.path2.E)).Reachable 0 2 := by
      intro hr
      have h21 : (edgeGraph TTG.path2.a TTG.path2.b ({(false : TTG.path2.E)} : Finset TTG.path2.E)).Adj 2 1 := by
        simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
        exact ⟨⟨(false : TTG.path2.E), Finset.mem_singleton_self _, rfl⟩, by decide⟩
      exact hc_f (hr.trans h21.reachable)
    rw [hi, if_neg (by exact h02), hcomp_f]
  have hs1 : (Finset.univ : Finset TTG.path2.E) \ ∅ = {true, false} := by decide
  have hs2 : (Finset.univ : Finset TTG.path2.E) \ {true} = {false} := by decide
  have hs3 : (Finset.univ : Finset TTG.path2.E) \ {false} = {true} := by decide
  have hs4 : (Finset.univ : Finset TTG.path2.E) \ {true, false} = ∅ := by decide
  have hp : ∀ f : TTG.path2.E → ℝ,
      (∏ i ∈ ({(true : TTG.path2.E), false} : Finset TTG.path2.E), f i) = f true * f false :=
    fun f => Finset.prod_pair (by decide : (true : TTG.path2.E) ≠ false)
  have hpt : ∀ f : TTG.path2.E → ℝ,
      (∏ i ∈ ({(true : TTG.path2.E)} : Finset TTG.path2.E), f i) = f true :=
    fun f => Finset.prod_singleton f true
  have hpf : ∀ f : TTG.path2.E → ℝ,
      (∏ i ∈ ({(false : TTG.path2.E)} : Finset TTG.path2.E), f i) = f false :=
    fun f => Finset.prod_singleton f false
  constructor
  · change (TTG.path2.substFam (fun b : TTG.path2.E => Bool.rec F2 F1 b)).A q v = _
    rw [h.1, hpow]
    simp only [Finset.filter_insert, Finset.filter_singleton, if_neg hc_empty, if_neg hc_t,
      if_neg hc_f, if_pos hc_tf, Finset.sum_singleton, hcomp_tf, hs4]
    simp only [Nat.sub_self, pow_zero, one_mul, Finset.prod_empty, mul_one, hp]
  · change (TTG.path2.substFam (fun b : TTG.path2.E => Bool.rec F2 F1 b)).B q v = _
    rw [h.2, hpow]
    simp only [Finset.filter_insert, Finset.filter_singleton, if_pos hc_empty, if_pos hc_t,
      if_pos hc_f, if_neg (not_not.mpr hc_tf)]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      show insert ({(false : TTG.path2.E)} : Finset TTG.path2.E) (∅ : Finset (Finset TTG.path2.E)) =
        {{false}} by
          ext x; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton],
      Finset.sum_singleton]
    rw [hcomp0, hcomp_t, hcomp_f, hs1, hs2, hs3]
    simp only [Nat.sub_self, pow_zero, one_mul, Finset.prod_empty, hp, hpt, hpf]
    norm_num
    ring

lemma TTG.ser_add (F1 F2 : TTG) (q v : ℝ) :
    (F1.ser F2).A q v + q * (F1.ser F2).B q v =
      (F1.A q v + q * F1.B q v) * (F2.A q v + q * F2.B q v) := by
  rw [(F1.ser_A_B F2 q v).1, (F1.ser_A_B F2 q v).2]; ring

lemma TTG.parPow_A_B (F : TTG) (n : ℕ) (q v : ℝ) :
    (F.parPow n).B q v = (F.B q v) ^ (n + 1) ∧
    (F.parPow n).A q v + (F.parPow n).B q v = (F.A q v + F.B q v) ^ (n + 1) := by
  induction n with
  | zero => simp [TTG.parPow]
  | succ k ih =>
    simp only [TTG.parPow]
    constructor
    · rw [(F.parPow k |>.par_A_B F q v).2, ih.1]; ring
    · rw [(F.parPow k).par_add F q v, ih.2]; ring

lemma TTG.serPow_A_B (F : TTG) (n : ℕ) (q v : ℝ) :
    (F.serPow n).A q v = (F.A q v) ^ (n + 1) ∧
    (F.serPow n).A q v + q * (F.serPow n).B q v = (F.A q v + q * F.B q v) ^ (n + 1) := by
  induction n with
  | zero => simp [TTG.serPow]
  | succ k ih =>
    simp only [TTG.serPow]
    constructor
    · rw [(F.serPow k |>.ser_A_B F q v).1, ih.1]; ring
    · rw [(F.serPow k).ser_add F q v, ih.2]; ring

lemma TTG.subst_A_B (G H : TTG) (q v : ℝ) (hB : H.B q v ≠ 0) :
    (G.subst H).A q v = (H.B q v) ^ Fintype.card G.E * G.A q (H.A q v / H.B q v) ∧
    (G.subst H).B q v = (H.B q v) ^ Fintype.card G.E * G.B q (H.A q v / H.B q v) := by
  classical
  have h := substFam_A_B G (fun _ => H) q v
  have hprod : ∀ S : Finset G.E,
      (∏ _i ∈ S, H.A q v) * (∏ _i ∈ Finset.univ \ S, H.B q v) =
        (H.B q v) ^ Fintype.card G.E * (H.A q v / H.B q v) ^ S.card := by
    intro S
    rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, div_pow]
    have hle : S.card ≤ Fintype.card G.E := Finset.card_le_univ S
    have hpow : (H.B q v) ^ Fintype.card G.E =
        (H.B q v) ^ (Fintype.card G.E - S.card) * (H.B q v) ^ S.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow]
    field_simp [hB]
  constructor
  · change (G.substFam (fun _ => H)).A q v = _
    rw [h.1, show G.A q (H.A q v / H.B q v) =
      ∑ S ∈ (Finset.univ : Finset G.E).powerset.filter (fun S => G.conn S),
        q ^ (gComp G.a G.b S - 1) * (H.A q v / H.B q v) ^ S.card from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [mul_assoc, hprod S]; ring
  · change (G.substFam (fun _ => H)).B q v = _
    rw [h.2, show G.B q (H.A q v / H.B q v) =
      ∑ S ∈ (Finset.univ : Finset G.E).powerset.filter (fun S => ¬ G.conn S),
        q ^ (gComp G.a G.b S - 2) * (H.A q v / H.B q v) ^ S.card from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [mul_assoc, hprod S]; ring

/-! ### Series-Parallel graphs (`SPGraph`) and elementary duality -/

inductive SPGraph : Type
  | edge : SPGraph
  | par : SPGraph → SPGraph → SPGraph
  | ser : SPGraph → SPGraph → SPGraph

def SPGraph.toTTG : SPGraph → TTG
  | .edge => TTG.edge
  | .par G1 G2 => G1.toTTG.par G2.toTTG
  | .ser G1 G2 => G1.toTTG.ser G2.toTTG

def SPGraph.dual : SPGraph → SPGraph
  | .edge => .edge
  | .par G1 G2 => .ser G1.dual G2.dual
  | .ser G1 G2 => .par G1.dual G2.dual

def SPGraph.nv : SPGraph → ℕ
  | .edge => 2
  | .par G1 G2 => G1.nv + G2.nv - 2
  | .ser G1 G2 => G1.nv + G2.nv - 1

def SPGraph.ne : SPGraph → ℕ
  | .edge => 1
  | .par G1 G2 => G1.ne + G2.ne
  | .ser G1 G2 => G1.ne + G2.ne

def SPGraph.parPow (G : SPGraph) : ℕ → SPGraph
  | 0 => G
  | n + 1 => .par (G.parPow n) G

def SPGraph.serPow (G : SPGraph) : ℕ → SPGraph
  | 0 => G
  | n + 1 => .ser (G.serPow n) G

def SPGraph.subst (G H : SPGraph) : SPGraph :=
  match G with
  | .edge => H
  | .par G1 G2 => .par (G1.subst H) (G2.subst H)
  | .ser G1 G2 => .ser (G1.subst H) (G2.subst H)

lemma SPGraph.nv_ge_two (G : SPGraph) : 2 ≤ G.nv := by
  induction G with
  | edge => norm_num [SPGraph.nv]
  | par G1 G2 ih1 ih2 => simp only [SPGraph.nv]; omega
  | ser G1 G2 ih1 ih2 => simp only [SPGraph.nv]; omega

lemma SPGraph.parPow_toTTG (G : SPGraph) (n : ℕ) :
    (G.parPow n).toTTG = G.toTTG.parPow n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [SPGraph.parPow, SPGraph.toTTG, TTG.parPow, ih]

lemma SPGraph.serPow_toTTG (G : SPGraph) (n : ℕ) :
    (G.serPow n).toTTG = G.toTTG.serPow n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [SPGraph.serPow, SPGraph.toTTG, TTG.serPow, ih]

lemma SPGraph.dual_A_B (G : SPGraph) {q v : ℝ} (hq : q ≠ 0) (hv : v ≠ 0) :
    G.dual.toTTG.A q v = q ^ (2 - (G.nv : ℤ)) * v ^ G.ne * G.toTTG.B q (q / v) ∧
    G.dual.toTTG.B q v = q ^ (1 - (G.nv : ℤ)) * v ^ G.ne * G.toTTG.A q (q / v) := by
  induction G with
  | edge =>
    simp only [SPGraph.dual, SPGraph.toTTG, SPGraph.nv, SPGraph.ne]
    rw [(TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2, (TTG.edge_A_B q (q / v)).1,
      (TTG.edge_A_B q (q / v)).2]
    constructor
    · simp
    · norm_num; field_simp [hq, hv]
  | par G1 G2 ih1 ih2 =>
    have hn1 := G1.nv_ge_two
    have hn2 := G2.nv_ge_two
    simp only [SPGraph.dual, SPGraph.toTTG, SPGraph.nv, SPGraph.ne]
    rw [(G1.dual.toTTG.ser_A_B G2.dual.toTTG q v).1,
      (G1.dual.toTTG.ser_A_B G2.dual.toTTG q v).2,
      (G1.toTTG.par_A_B G2.toTTG q (q / v)).1,
      (G1.toTTG.par_A_B G2.toTTG q (q / v)).2,
      ih1.1, ih1.2, ih2.1, ih2.2]
    have he1 : (2 - (G1.nv : ℤ)) + (2 - (G2.nv : ℤ)) = 2 - ((G1.nv + G2.nv - 2 : ℕ) : ℤ) := by omega
    have he2 : (2 - (G1.nv : ℤ)) + (1 - (G2.nv : ℤ)) = 1 - ((G1.nv + G2.nv - 2 : ℕ) : ℤ) := by omega
    have he3 : (1 - (G1.nv : ℤ)) + (2 - (G2.nv : ℤ)) = 1 - ((G1.nv + G2.nv - 2 : ℕ) : ℤ) := by omega
    have he4 : 1 + (1 - (G1.nv : ℤ)) + (1 - (G2.nv : ℤ)) = 1 - ((G1.nv + G2.nv - 2 : ℕ) : ℤ) := by omega
    have hq1 : q ^ (2 - (G1.nv : ℤ)) * q ^ (2 - (G2.nv : ℤ)) = q ^ (2 - ((G1.nv + G2.nv - 2 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq, he1]
    have hq2 : q ^ (2 - (G1.nv : ℤ)) * q ^ (1 - (G2.nv : ℤ)) = q ^ (1 - ((G1.nv + G2.nv - 2 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq, he2]
    have hq3 : q ^ (1 - (G1.nv : ℤ)) * q ^ (2 - (G2.nv : ℤ)) = q ^ (1 - ((G1.nv + G2.nv - 2 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq, he3]
    have hq4 : q * q ^ (1 - (G1.nv : ℤ)) * q ^ (1 - (G2.nv : ℤ)) = q ^ (1 - ((G1.nv + G2.nv - 2 : ℕ) : ℤ)) := by
      rw [mul_assoc, ← zpow_add₀ hq, ← zpow_one_add₀ hq]
      congr 1; omega
    constructor
    · rw [pow_add]; linear_combination (v ^ G1.ne * v ^ G2.ne * G1.toTTG.B q (q / v) * G2.toTTG.B q (q / v)) * hq1
    · rw [pow_add]
      linear_combination
        (v ^ G1.ne * v ^ G2.ne * G1.toTTG.B q (q / v) * G2.toTTG.A q (q / v)) * hq2 +
        (v ^ G1.ne * v ^ G2.ne * G1.toTTG.A q (q / v) * G2.toTTG.B q (q / v)) * hq3 +
        (v ^ G1.ne * v ^ G2.ne * G1.toTTG.A q (q / v) * G2.toTTG.A q (q / v)) * hq4
  | ser G1 G2 ih1 ih2 =>
    have hn1 := G1.nv_ge_two
    have hn2 := G2.nv_ge_two
    simp only [SPGraph.dual, SPGraph.toTTG, SPGraph.nv, SPGraph.ne]
    rw [(G1.dual.toTTG.par_A_B G2.dual.toTTG q v).1,
      (G1.dual.toTTG.par_A_B G2.dual.toTTG q v).2,
      (G1.toTTG.ser_A_B G2.toTTG q (q / v)).1,
      (G1.toTTG.ser_A_B G2.toTTG q (q / v)).2,
      ih1.1, ih1.2, ih2.1, ih2.2]
    have hq1 : q ^ (2 - (G1.nv : ℤ)) * q ^ (2 - (G2.nv : ℤ)) =
        q * q ^ (2 - ((G1.nv + G2.nv - 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq, ← zpow_one_add₀ hq]; congr 1; omega
    have hq2 : q ^ (2 - (G1.nv : ℤ)) * q ^ (1 - (G2.nv : ℤ)) =
        q ^ (2 - ((G1.nv + G2.nv - 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq]; congr 1; omega
    have hq3 : q ^ (1 - (G1.nv : ℤ)) * q ^ (2 - (G2.nv : ℤ)) =
        q ^ (2 - ((G1.nv + G2.nv - 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq]; congr 1; omega
    have hq4 : q ^ (1 - (G1.nv : ℤ)) * q ^ (1 - (G2.nv : ℤ)) =
        q ^ (1 - ((G1.nv + G2.nv - 1 : ℕ) : ℤ)) := by
      rw [← zpow_add₀ hq]; congr 1; omega
    constructor
    · rw [pow_add]
      linear_combination
        (v ^ G1.ne * v ^ G2.ne * G1.toTTG.B q (q / v) * G2.toTTG.B q (q / v)) * hq1 +
        (v ^ G1.ne * v ^ G2.ne * G1.toTTG.B q (q / v) * G2.toTTG.A q (q / v)) * hq2 +
        (v ^ G1.ne * v ^ G2.ne * G1.toTTG.A q (q / v) * G2.toTTG.B q (q / v)) * hq3
    · rw [pow_add]
      linear_combination (v ^ G1.ne * v ^ G2.ne * G1.toTTG.A q (q / v) * G2.toTTG.A q (q / v)) * hq4

lemma SPGraph.dual_Z_identify (G : SPGraph) {q v : ℝ} (hq : q ≠ 0) (hv : v ≠ 0) :
    G.dual.toTTG.identify.Z q v =
      q ^ (2 - (G.nv : ℤ)) * v ^ G.ne * G.toTTG.Z q (q / v) := by
  rw [TTG.Z_identify, (G.dual_A_B hq hv).1, (G.dual_A_B hq hv).2, TTG.Z_eq]
  have h1 : q ^ 2 * q ^ (2 - (G.nv : ℤ)) = q ^ (2 - (G.nv : ℤ)) * q * q := by ring
  have h2 : q ^ 2 * q ^ (1 - (G.nv : ℤ)) = q ^ (2 - (G.nv : ℤ)) * q := by
    rw [show q ^ 2 = q ^ (2 : ℤ) by rfl, ← zpow_add₀ hq, ← zpow_add_one₀ hq]
    congr 1; omega
  linear_combination
    (v ^ G.ne * G.toTTG.B q (q / v)) * h1 + (v ^ G.ne * G.toTTG.A q (q / v)) * h2

lemma SPGraph.subst_A_B (G H : SPGraph) (q v : ℝ) (hB : H.toTTG.B q v ≠ 0) :
    ∃ c : ℝ, c ≠ 0 ∧
      (G.subst H).toTTG.A q v = c * G.toTTG.A q (H.toTTG.A q v / H.toTTG.B q v) ∧
      (G.subst H).toTTG.B q v = c * G.toTTG.B q (H.toTTG.A q v / H.toTTG.B q v) := by
  induction G with
  | edge =>
    refine ⟨H.toTTG.B q v, hB, ?_, ?_⟩
    · simp only [SPGraph.subst, SPGraph.toTTG, (TTG.edge_A_B q _).1]; field_simp [hB]
    · simp only [SPGraph.subst, SPGraph.toTTG, (TTG.edge_A_B q _).2]; ring
  | par G1 G2 ih1 ih2 =>
    rcases ih1 with ⟨c1, hc1, hA1, hB1⟩
    rcases ih2 with ⟨c2, hc2, hA2, hB2⟩
    refine ⟨c1 * c2, mul_ne_zero hc1 hc2, ?_, ?_⟩
    · simp only [SPGraph.subst, SPGraph.toTTG]
      rw [((G1.subst H).toTTG.par_A_B (G2.subst H).toTTG q v).1,
        (G1.toTTG.par_A_B G2.toTTG q _).1, hA1, hB1, hA2, hB2]; ring
    · simp only [SPGraph.subst, SPGraph.toTTG]
      rw [((G1.subst H).toTTG.par_A_B (G2.subst H).toTTG q v).2,
        (G1.toTTG.par_A_B G2.toTTG q _).2, hB1, hB2]; ring
  | ser G1 G2 ih1 ih2 =>
    rcases ih1 with ⟨c1, hc1, hA1, hB1⟩
    rcases ih2 with ⟨c2, hc2, hA2, hB2⟩
    refine ⟨c1 * c2, mul_ne_zero hc1 hc2, ?_, ?_⟩
    · simp only [SPGraph.subst, SPGraph.toTTG]
      rw [((G1.subst H).toTTG.ser_A_B (G2.subst H).toTTG q v).1,
        (G1.toTTG.ser_A_B G2.toTTG q _).1, hA1, hA2]; ring
    · simp only [SPGraph.subst, SPGraph.toTTG]
      rw [((G1.subst H).toTTG.ser_A_B (G2.subst H).toTTG q v).2,
        (G1.toTTG.ser_A_B G2.toTTG q _).2, hA1, hB1, hA2, hB2]; ring

/-! ### Section 3: Good TTGs, asymptotics, and Thomassen dipole root-finding -/

def TTG.Loopless (F : TTG) : Prop :=
  ∀ e : F.E, F.a e ≠ F.b e

def TTG.Good (F : TTG) : Prop :=
  F.Loopless ∧ ∀ e : F.E, s(F.a e, F.b e) ≠ s(F.x, F.y)

lemma TTG.edge_loopless : TTG.edge.Loopless := fun _ => by decide +revert

lemma TTG.substFam_loopless {G : TTG} {H : G.E → TTG}
    (hG : G.Loopless) (hH : ∀ i, (H i).Loopless) : (G.substFam H).Loopless := by
  rintro ⟨i, e⟩ h
  have hne : (H i).a e ≠ (H i).b e := hH i e
  change substEmbed G H i ((H i).a e) = substEmbed G H i ((H i).b e) at h
  unfold substEmbed at h
  by_cases hax : (H i).a e = (H i).x
  · rw [dif_pos hax] at h
    by_cases hbx : (H i).b e = (H i).x
    · exact hne (hax.trans hbx.symm)
    · rw [dif_neg hbx] at h
      by_cases hby : (H i).b e = (H i).y
      · rw [dif_pos hby] at h; exact hG i (Sum.inl.inj h)
      · rw [dif_neg hby] at h; cases h
  · rw [dif_neg hax] at h
    by_cases hay : (H i).a e = (H i).y
    · rw [dif_pos hay] at h
      by_cases hbx : (H i).b e = (H i).x
      · rw [dif_pos hbx] at h; exact (hG i).symm (Sum.inl.inj h)
      · rw [dif_neg hbx] at h
        by_cases hby : (H i).b e = (H i).y
        · exact hne (hay.trans hby.symm)
        · rw [dif_neg hby] at h; cases h
    · rw [dif_neg hay] at h
      by_cases hbx : (H i).b e = (H i).x
      · rw [dif_pos hbx] at h; cases h
      · rw [dif_neg hbx] at h
        by_cases hby : (H i).b e = (H i).y
        · rw [dif_pos hby] at h; cases h
        · rw [dif_neg hby] at h
          exact hne (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.mp (Sum.inr.inj h)).2))

lemma TTG.par_loopless {F1 F2 : TTG} (h1 : F1.Loopless) (h2 : F2.Loopless) :
    (F1.par F2).Loopless :=
  TTG.substFam_loopless (fun b => by cases b <;> decide) (fun b => by cases b <;> assumption)

lemma TTG.ser_good {F1 F2 : TTG} (h1 : F1.Loopless) (h2 : F2.Loopless) :
    (F1.ser F2).Good := by
  refine ⟨TTG.substFam_loopless (fun b => by cases b <;> decide)
    (fun b => by cases b <;> assumption), ?_⟩
  rintro ⟨b, e⟩ h
  cases b
  · have hno0 : ∀ u, substEmbed TTG.path2 (fun b : Bool => Bool.rec F2 F1 b) false u ≠ Sum.inl 0 := by
      intro u hu
      unfold substEmbed at hu
      by_cases h1x : u = F2.x
      · rw [dif_pos h1x] at hu; exact absurd (Sum.inl.inj hu) (by decide)
      · rw [dif_neg h1x] at hu
        by_cases h1y : u = F2.y
        · rw [dif_pos h1y] at hu; exact absurd (Sum.inl.inj hu) (by decide)
        · rw [dif_neg h1y] at hu; cases hu
    rcases Sym2.eq_iff.mp h with ⟨hl, _⟩ | ⟨_, hr⟩
    · exact hno0 _ hl
    · exact hno0 _ hr
  · have hno1 : ∀ u, substEmbed TTG.path2 (fun b : Bool => Bool.rec F2 F1 b) true u ≠ Sum.inl 1 := by
      intro u hu
      unfold substEmbed at hu
      by_cases h1x : u = F1.x
      · rw [dif_pos h1x] at hu; exact absurd (Sum.inl.inj hu) (by decide)
      · rw [dif_neg h1x] at hu
        by_cases h1y : u = F1.y
        · rw [dif_pos h1y] at hu; exact absurd (Sum.inl.inj hu) (by decide)
        · rw [dif_neg h1y] at hu; cases hu
    rcases Sym2.eq_iff.mp h with ⟨_, hr⟩ | ⟨hl, _⟩
    · exact hno1 _ hr
    · exact hno1 _ hl

lemma substFam_edge_ne_xy {G : TTG} {H : G.E → TTG} {i : G.E} {e : (H i).E}
    (hGH : s(G.a i, G.b i) ≠ s(G.x, G.y) ∨ s((H i).a e, (H i).b e) ≠ s((H i).x, (H i).y)) :
    s((G.substFam H).a ⟨i, e⟩, (G.substFam H).b ⟨i, e⟩) ≠ s((G.substFam H).x, (G.substFam H).y) := by
  intro h
  change s(substEmbed G H i ((H i).a e), substEmbed G H i ((H i).b e)) = s(Sum.inl G.x, Sum.inl G.y) at h
  have hinl : ∀ u : (H i).V, (∃ w : G.V, substEmbed G H i u = Sum.inl w) →
      (u = (H i).x ∧ substEmbed G H i u = Sum.inl (G.a i)) ∨
      (u = (H i).y ∧ substEmbed G H i u = Sum.inl (G.b i)) := by
    intro u ⟨w, hw⟩
    unfold substEmbed at hw ⊢
    by_cases hux : u = (H i).x
    · exact Or.inl ⟨hux, by rw [dif_pos hux]⟩
    · rw [dif_neg hux] at hw ⊢
      by_cases huy : u = (H i).y
      · exact Or.inr ⟨huy, by rw [dif_pos huy]⟩
      · rw [dif_neg huy] at hw; cases hw
  have ha_inl : ∃ w, substEmbed G H i ((H i).a e) = Sum.inl w := by
    rcases Sym2.eq_iff.mp h with ⟨hl, _⟩ | ⟨hl, _⟩
    · exact ⟨G.x, hl⟩
    · exact ⟨G.y, hl⟩
  have hb_inl : ∃ w, substEmbed G H i ((H i).b e) = Sum.inl w := by
    rcases Sym2.eq_iff.mp h with ⟨_, hr⟩ | ⟨_, hr⟩
    · exact ⟨G.y, hr⟩
    · exact ⟨G.x, hr⟩
  rcases hinl _ ha_inl with ⟨hax, hfa⟩ | ⟨hay, hfa⟩ <;>
    rcases hinl _ hb_inl with ⟨hbx, hfb⟩ | ⟨hby, hfb⟩
  · rw [hfa, hfb] at h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.hxy ((Sum.inl.inj h1).symm.trans (Sum.inl.inj h2))
    · exact G.hxy ((Sum.inl.inj h2).symm.trans (Sum.inl.inj h1))
  · rcases hGH with hG | hH
    · rw [hfa, hfb] at h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hG (by rw [Sum.inl.inj h1, Sum.inl.inj h2])
      · exact hG (by rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap])
    · exact hH (by rw [hax, hby])
  · rcases hGH with hG | hH
    · rw [hfa, hfb] at h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hG (by rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap])
      · exact hG (by rw [Sum.inl.inj h1, Sum.inl.inj h2])
    · exact hH (by rw [hay, hbx, Sym2.eq_swap])
  · rw [hfa, hfb] at h
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.hxy ((Sum.inl.inj h1).symm.trans (Sum.inl.inj h2))
    · exact G.hxy ((Sum.inl.inj h2).symm.trans (Sum.inl.inj h1))

lemma TTG.par_good {F1 F2 : TTG} (h1 : F1.Good) (h2 : F2.Good) : (F1.par F2).Good :=
  ⟨TTG.par_loopless h1.1 h2.1, fun ⟨b, e⟩ =>
    substFam_edge_ne_xy (Or.inr (by cases b; exact h2.2 e; exact h1.2 e))⟩

lemma TTG.subst_good {G H : TTG} (hGL : G.Loopless) (hHL : H.Loopless)
    (hGood : G.Good ∨ H.Good) : (G.subst H).Good :=
  ⟨TTG.substFam_loopless hGL (fun _ => hHL), fun ⟨i, e⟩ =>
    substFam_edge_ne_xy (hGood.elim (fun h => Or.inl (h.2 i)) (fun h => Or.inr (h.2 e)))⟩

def SPGraph.HasSer : SPGraph → Prop
  | .edge => False
  | .par G1 G2 => G1.HasSer ∧ G2.HasSer
  | .ser _ _ => True

lemma SPGraph.loopless (G : SPGraph) : G.toTTG.Loopless := by
  induction G with
  | edge => exact TTG.edge_loopless
  | par G1 G2 ih1 ih2 => exact TTG.par_loopless ih1 ih2
  | ser G1 G2 ih1 ih2 => exact (TTG.ser_good ih1 ih2).1

lemma SPGraph.good_of_hasSer {G : SPGraph} (h : G.HasSer) : G.toTTG.Good := by
  induction G with
  | edge => exact False.elim h
  | par G1 G2 ih1 ih2 => exact TTG.par_good (ih1 h.1) (ih2 h.2)
  | ser G1 G2 _ _ => exact TTG.ser_good G1.loopless G2.loopless

lemma SPGraph.subst_hasSer {G H : SPGraph} (h : G.HasSer ∨ H.HasSer) :
    (G.subst H).HasSer := by
  induction G with
  | edge =>
    rcases h with hG | hH
    · exact False.elim hG
    · exact hH
  | par G1 G2 ih1 ih2 =>
    rcases h with ⟨h1, h2⟩ | hH
    · exact ⟨ih1 (Or.inl h1), ih2 (Or.inl h2)⟩
    · exact ⟨ih1 (Or.inr hH), ih2 (Or.inr hH)⟩
  | ser G1 G2 _ _ => trivial

lemma TTG.A_B_poly (F : TTG) (v : ℝ) :
    (∃ P : Polynomial ℝ, ∀ q, P.eval q = F.A q v) ∧
    (∃ Q : Polynomial ℝ, ∀ q, Q.eval q = F.B q v) := by
  classical
  constructor
  · refine ⟨∑ S ∈ (Finset.univ : Finset F.E).powerset.filter (fun S => F.conn S),
      Polynomial.C (v ^ S.card) * Polynomial.X ^ (gComp F.a F.b S - 1), fun q => ?_⟩
    simp [TTG.A, Polynomial.eval_finsetSum, mul_comm]
  · refine ⟨∑ S ∈ (Finset.univ : Finset F.E).powerset.filter (fun S => ¬ F.conn S),
      Polynomial.C (v ^ S.card) * Polynomial.X ^ (gComp F.a F.b S - 2), fun q => ?_⟩
    simp [TTG.B, Polynomial.eval_finsetSum, mul_comm]

lemma TTG.A_B_continuous (F : TTG) (v : ℝ) :
    Continuous (fun q => F.A q v) ∧ Continuous (fun q => F.B q v) := by
  rcases F.A_B_poly v with ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
  constructor
  · have : (fun q => F.A q v) = fun q => P.eval q := funext fun q => (hP q).symm
    rw [this]; exact P.continuous
  · have : (fun q => F.B q v) = fun q => Q.eval q := funext fun q => (hQ q).symm
    rw [this]; exact Q.continuous

lemma TTG.A_B_continuous_v (F : TTG) (q : ℝ) :
    Continuous (fun v => F.A q v) ∧ Continuous (fun v => F.B q v) := by
  classical
  constructor
  · unfold TTG.A
    exact continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_pow S.card)
  · unfold TTG.B
    exact continuous_finsetSum _ fun S _ => continuous_const.mul (continuous_pow S.card)

lemma tendsto_pow_div_pow_zero {d k : ℕ} (hdk : d < k) (c : ℝ) :
    Filter.Tendsto (fun q : ℝ => q ^ d * c / q ^ k) Filter.atTop (nhds 0) := by
  have heq : (fun q : ℝ => q ^ d * c / q ^ k) =ᶠ[Filter.atTop]
      fun q : ℝ => c * (q ^ (k - d))⁻¹ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
    have hqne : q ≠ 0 := ne_of_gt hq
    have hpow : q ^ k = q ^ d * q ^ (k - d) := by rw [← pow_add, Nat.add_sub_of_le hdk.le]
    rw [hpow]; field_simp [hqne]
  rw [Filter.tendsto_congr' heq]
  have hpos : 0 < k - d := Nat.sub_pos_of_lt hdk
  have h1 : Filter.Tendsto (fun q : ℝ => (q ^ (k - d))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Filter.tendsto_pow_atTop (Nat.ne_of_gt hpos))
  simpa using h1.const_mul c

lemma TTG.gComp_lt_of_nonempty {F : TTG} (hL : F.Loopless) {S : Finset F.E} (hS : S.Nonempty) :
    gComp F.a F.b S < Fintype.card F.V := by
  rcases hS with ⟨e, he⟩
  have hle : gComp F.a F.b S ≤ gComp F.a F.b {e} :=
    gComp_anti F.a F.b (Finset.singleton_subset_iff.mpr he)
  have h0 : gComp F.a F.b (∅ : Finset F.E) = Fintype.card F.V := gComp_empty F.a F.b
  have hne : ¬ (edgeGraph F.a F.b (∅ : Finset F.E)).Reachable (F.a e) (F.b e) := by
    intro hr
    have he0 : edgeGraph F.a F.b (∅ : Finset F.E) = ⊥ := by ext u w; simp [edgeGraph]
    rw [he0] at hr
    exact hL e (SimpleGraph.reachable_bot.mp hr)
  have hi := gComp_insert_eq F.a F.b (∅ : Finset F.E) e
  have hins : insert e (∅ : Finset F.E) = {e} := by
    ext x; simp only [Finset.mem_insert, Finset.notMem_empty, or_false, Finset.mem_singleton]
  rw [hins, if_neg hne, h0] at hi
  have hpos : 1 ≤ Fintype.card F.V := Fintype.card_pos_iff.mpr ⟨F.x⟩
  omega

lemma TTG.gComp_le_sub_two_of_conn {F : TTG} (hG : F.Good) {S : Finset F.E} (hconn : F.conn S) :
    gComp F.a F.b S + 2 ≤ Fintype.card F.V := by
  classical
  have hnotadj : ¬ (edgeGraph F.a F.b S).Adj F.x F.y := by
    intro hadj
    rcases hadj.1 with ⟨e, _, heq⟩
    exact hG.2 e heq.symm
  have hwalk : ∀ {u v : F.V} (w : (edgeGraph F.a F.b S).Walk u v), u ≠ v →
      ¬ (edgeGraph F.a F.b S).Adj u v →
      ∃ z : F.V, z ≠ u ∧ z ≠ v ∧ (edgeGraph F.a F.b S).Reachable u z := by
    intro u v w huv hna
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ p _ h12 w2 =>
      cases w2 with
      | nil => exact absurd h12 hna
      | @cons _ _ _ _ _ =>
        refine ⟨p, h12.ne.symm, ?_, h12.reachable⟩
        intro heq; subst heq; exact hna h12
  have hex : ∃ z : F.V, z ≠ F.x ∧ z ≠ F.y ∧ (edgeGraph F.a F.b S).Reachable F.x z := by
    obtain ⟨w⟩ := hconn
    exact hwalk w F.hxy hnotadj
  rcases hex with ⟨z, hzx, hzy, hxz⟩
  let G := edgeGraph F.a F.b S
  let f : {v : F.V // v ≠ F.y ∧ v ≠ z} → G.ConnectedComponent :=
    fun v => G.connectedComponentMk v.1
  have hsurj : Function.Surjective f := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      by_cases hvy : v = F.y
      · subst hvy
        exact ⟨⟨F.x, F.hxy, hzx.symm⟩, SimpleGraph.ConnectedComponent.sound hconn⟩
      · by_cases hvz : v = z
        · subst hvz
          exact ⟨⟨F.x, F.hxy, hzx.symm⟩, SimpleGraph.ConnectedComponent.sound hxz⟩
        · exact ⟨⟨v, hvy, hvz⟩, rfl⟩
  have hle := Fintype.card_le_of_surjective f hsurj
  have hsub_eq : {v : F.V // v ≠ F.y ∧ v ≠ z} ≃ {v : F.V // v ∉ ({F.y, z} : Finset F.V)} :=
    ⟨fun ⟨v, h1, h2⟩ => ⟨v, by simp [h1, h2]⟩,
      fun ⟨v, h⟩ => ⟨v, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.1,
        by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h.2⟩,
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
  rw [Fintype.card_congr hsub_eq, Fintype.card_subtype_compl, Fintype.card_coe,
    Finset.card_pair hzy.symm] at hle
  have h3 : 3 ≤ Fintype.card F.V := by
    have hcard : ({F.x, F.y, z} : Finset F.V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [F.hxy, hzx.symm]),
        Finset.card_pair hzy.symm]
    exact hcard ▸ Finset.card_le_univ _
  change Nat.card G.ConnectedComponent + 2 ≤ Fintype.card F.V
  rw [Nat.card_eq_fintype_card]
  omega

lemma TTG.tendsto_A_B (F : TTG) (hG : F.Good) (v : ℝ) :
    Filter.Tendsto (fun q : ℝ => F.A q v / q ^ (Fintype.card F.V - 2)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun q : ℝ => F.B q v / q ^ (Fintype.card F.V - 2)) Filter.atTop (nhds 1) := by
  classical
  set k := Fintype.card F.V - 2
  have hV2 : 2 ≤ Fintype.card F.V := by
    have hcard : ({F.x, F.y} : Finset F.V).card = 2 := Finset.card_pair F.hxy
    exact hcard ▸ Finset.card_le_univ _
  constructor
  · have hsum : (fun q : ℝ => F.A q v / q ^ k) =
        fun q => ∑ S ∈ (Finset.univ : Finset F.E).powerset.filter (fun S => F.conn S),
          q ^ (gComp F.a F.b S - 1) * v ^ S.card / q ^ k := by
      ext q; unfold TTG.A; rw [Finset.sum_div]
    rw [hsum]
    have ht := tendsto_finsetSum ((Finset.univ : Finset F.E).powerset.filter (fun S => F.conn S)) fun S hS => by
      have hconn : F.conn S := (Finset.mem_filter.mp hS).2
      have hle := F.gComp_le_sub_two_of_conn hG hconn
      have h1 := F.gComp_ge_one S
      have hlt : gComp F.a F.b S - 1 < k := by omega
      exact tendsto_pow_div_pow_zero hlt (v ^ S.card)
    rwa [Finset.sum_const_zero] at ht
  · have hempty_nc : ¬ F.conn (∅ : Finset F.E) := by
      intro hr
      have he0 : edgeGraph F.a F.b (∅ : Finset F.E) = ⊥ := by ext u w; simp [edgeGraph]
      rw [TTG.conn, he0] at hr
      exact F.hxy (SimpleGraph.reachable_bot.mp hr)
    have hmem0 : (∅ : Finset F.E) ∈ (Finset.univ : Finset F.E).powerset.filter (fun S => ¬ F.conn S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), hempty_nc⟩
    have hsplit : (fun q : ℝ => F.B q v / q ^ k) =ᶠ[Filter.atTop]
        fun q => 1 + ∑ S ∈ ((Finset.univ : Finset F.E).powerset.filter (fun S => ¬ F.conn S)).erase ∅,
          q ^ (gComp F.a F.b S - 2) * v ^ S.card / q ^ k := by
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with q hq
      unfold TTG.B
      rw [← Finset.add_sum_erase _ _ hmem0, gComp_empty, Finset.card_empty, pow_zero, mul_one,
        add_div, div_self (pow_ne_zero k (ne_of_gt hq)), Finset.sum_div]
    rw [Filter.tendsto_congr' hsplit]
    have hrest : Filter.Tendsto
        (fun q : ℝ => ∑ S ∈ ((Finset.univ : Finset F.E).powerset.filter (fun S => ¬ F.conn S)).erase ∅,
          q ^ (gComp F.a F.b S - 2) * v ^ S.card / q ^ k) Filter.atTop (nhds 0) := by
      have ht := tendsto_finsetSum (((Finset.univ : Finset F.E).powerset.filter (fun S => ¬ F.conn S)).erase ∅) fun S hS => by
        have hne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hltV := F.gComp_lt_of_nonempty hG.1 (Finset.nonempty_iff_ne_empty.mpr hne)
        have hnc : ¬ F.conn S := (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2
        have hge2 := F.gComp_ge_two hnc
        have hlt : gComp F.a F.b S - 2 < k := by omega
        exact tendsto_pow_div_pow_zero hlt (v ^ S.card)
      rwa [Finset.sum_const_zero] at ht
    simpa only [add_zero] using tendsto_const_nhds.add hrest

lemma TTG.not_const_ratio {F : TTG} (hG : F.Good) (v : ℝ) {a b C : ℝ} (hab : a < b) (hC : C ≠ 0) :
    ∃ q ∈ Set.Icc a b, F.A q v ≠ C * F.B q v := by
  by_contra h
  push Not at h
  rcases F.A_B_poly v with ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩
  let R : Polynomial ℝ := P - Polynomial.C C * Q
  have hroots : ∀ q ∈ Set.Icc a b, R.IsRoot q := by
    intro q hq
    simp only [R, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      hP, hQ, h q hq, sub_self]
  have hinf : {q : ℝ | R.IsRoot q}.Infinite :=
    (Set.Icc_infinite hab).mono fun q hq => hroots q hq
  have hR0 : R = 0 := Polynomial.eq_zero_of_infinite_isRoot R hinf
  have hall : ∀ q : ℝ, F.A q v = C * F.B q v := fun q => by
    have h0 : R.eval q = 0 := by rw [hR0, Polynomial.eval_zero]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hP, hQ] at h0
    linarith
  have ⟨hA, hB⟩ := F.tendsto_A_B hG v
  have hAC : Filter.Tendsto (fun q : ℝ => F.A q v / q ^ (Fintype.card F.V - 2)) Filter.atTop (nhds C) := by
    have heq : (fun q : ℝ => F.A q v / q ^ (Fintype.card F.V - 2)) =
        fun q => C * (F.B q v / q ^ (Fintype.card F.V - 2)) := by
      ext q; rw [hall q, mul_div_assoc]
    rw [heq]
    simpa only [mul_one] using hB.const_mul C
  exact hC (tendsto_nhds_unique hAC hA)

/-! ### Thomassen root-finding for a dipole paired with a Good TTG -/

lemma thomassen_ivt {a b : ℝ} (hab : a < b) {uD : ℝ} (huD0 : uD ≠ 0) (huD1 : |uD| ≠ 1)
    {uF c : ℝ → ℝ}
    (huF_cont : ContinuousOn uF (Set.Icc a b))
    (hc_cont : ContinuousOn c (Set.Icc a b))
    (huF_sign : ∀ q ∈ Set.Icc a b, uD * uF q < 0)
    (hc_pos : ∀ q ∈ Set.Icc a b, c q ≠ 0)
    (hmag : (1 < |uD| ∧ ∀ q ∈ Set.Icc a b, 0 < |uF q| ∧ |uF q| < 1) ∨
            (0 < |uD| ∧ |uD| < 1 ∧ ∀ q ∈ Set.Icc a b, 1 < |uF q|))
    (hnc : ∃ q1 ∈ Set.Icc a b, ∃ q2 ∈ Set.Icc a b, |uF q1| ≠ |uF q2|) :
    ∃ (s t : ℕ) (q' : ℝ), q' ∈ Set.Icc a b ∧ uD ^ (s + 1) * (uF q') ^ (t + 1) = c q' := by
  rcases hnc with ⟨q1, hq1, q2, hq2, hne⟩
  -- Pick p1, p2 in [a, b] with |uF p1| < |uF p2|
  obtain ⟨p1, hp1, p2, hp2, hlt⟩ : ∃ p1 ∈ Set.Icc a b, ∃ p2 ∈ Set.Icc a b, |uF p1| < |uF p2| := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨q1, hq1, q2, hq2, h⟩
    · exact ⟨q2, hq2, q1, hq1, h⟩
  -- Note c has constant sign on [a, b] since it is continuous and never 0
  have hc_sign : (∀ q ∈ Set.Icc a b, 0 < c q) ∨ (∀ q ∈ Set.Icc a b, c q < 0) := by
    by_cases hc0 : 0 < c a
    · left
      intro q hq
      by_contra hle
      push Not at hle
      have hlt0 : c q < 0 := lt_of_le_of_ne hle (hc_pos q hq)
      have ha_le : a ≤ q := hq.1
      have h0mem : (0 : ℝ) ∈ Set.Icc (c q) (c a) := ⟨hlt0.le, hc0.le⟩
      have hsub : Set.Icc a q ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hq.2
      obtain ⟨r, hr, hcr⟩ := intermediate_value_Icc' ha_le (hc_cont.mono hsub) h0mem
      exact hc_pos r (hsub hr) hcr
    · right
      have hca : c a < 0 := lt_of_le_of_ne (not_lt.mp hc0) (hc_pos a ⟨le_refl a, hab.le⟩)
      intro q hq
      by_contra hge
      push Not at hge
      have hgt0 : 0 < c q := lt_of_le_of_ne hge (hc_pos q hq).symm
      have ha_le : a ≤ q := hq.1
      have h0mem : (0 : ℝ) ∈ Set.Icc (c a) (c q) := ⟨hca.le, hgt0.le⟩
      have hsub : Set.Icc a q ⊆ Set.Icc a b := Set.Icc_subset_Icc_right hq.2
      obtain ⟨r, hr, hcr⟩ := intermediate_value_Icc ha_le (hc_cont.mono hsub) h0mem
      exact hc_pos r (hsub hr) hcr
  -- Determine desired parities ps, pt ∈ {0, 1} for s+1 and t+1 so sign(uD^(s+1) * uF^(t+1)) = sign(c)
  -- Since uD * uF < 0, one of uD, uF is negative and the other is positive!
  have hpar : ∃ (ps pt : ℕ), ∀ (m k : ℕ) (q : ℝ), q ∈ Set.Icc a b →
      (uD ^ (2 * m + ps + 1) * (uF q) ^ (2 * k + pt + 1) =
        |uD| ^ (2 * m + ps + 1) * |uF q| ^ (2 * k + pt + 1) ∧ 0 < c q) ∨
      (uD ^ (2 * m + ps + 1) * (uF q) ^ (2 * k + pt + 1) =
        -(|uD| ^ (2 * m + ps + 1) * |uF q| ^ (2 * k + pt + 1)) ∧ c q < 0) := by
    by_cases huDp : 0 < uD
    · -- uD > 0, so uF q < 0 for all q ∈ [a, b]
      rcases hc_sign with hcp | hcn
      · refine ⟨0, 1, fun m k q hq => Or.inl ⟨?_, hcp q hq⟩⟩
        have huFn : uF q < 0 := by nlinarith [huF_sign q hq]
        rw [abs_of_pos huDp, abs_of_neg huFn]
        have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by omega⟩
        rw [hev.neg_pow]
      · refine ⟨0, 0, fun m k q hq => Or.inr ⟨?_, hcn q hq⟩⟩
        have huFn : uF q < 0 := by nlinarith [huF_sign q hq]
        rw [abs_of_pos huDp, abs_of_neg huFn]
        have hodd : Odd (2 * k + 0 + 1) := ⟨k, by omega⟩
        rw [Odd.neg_pow hodd]; ring
    · -- uD < 0, so uF q > 0 for all q ∈ [a, b]
      have huDn : uD < 0 := lt_of_le_of_ne (not_lt.mp huDp) huD0
      rcases hc_sign with hcp | hcn
      · refine ⟨1, 0, fun m k q hq => Or.inl ⟨?_, hcp q hq⟩⟩
        have huFp : 0 < uF q := by nlinarith [huF_sign q hq]
        rw [abs_of_neg huDn, abs_of_pos huFp]
        have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
        rw [hev.neg_pow]
      · refine ⟨0, 0, fun m k q hq => Or.inr ⟨?_, hcn q hq⟩⟩
        have huFp : 0 < uF q := by nlinarith [huF_sign q hq]
        rw [abs_of_neg huDn, abs_of_pos huFp]
        have hodd : Odd (2 * m + 0 + 1) := ⟨m, by omega⟩
        rw [Odd.neg_pow hodd]; ring
  rcases hpar with ⟨ps, pt, hsign⟩
  have huF_pos : ∀ q ∈ Set.Icc a b, 0 < |uF q| := fun q hq =>
    abs_pos.mpr (fun h0 => by linarith [huF_sign q hq, show uD * uF q = 0 by rw [h0, mul_zero]])
  set LD := Real.log |uD|
  set L1 := Real.log |uF p1|
  set L2 := Real.log |uF p2|
  have hL12 : L1 < L2 := Real.log_lt_log (huF_pos p1 hp1) hlt
  have hLD_ne : LD ≠ 0 := by
    intro h0
    have h1 := Real.log_eq_zero.mp h0
    rcases h1 with h | h | h
    · exact absurd h (ne_of_gt (abs_pos.mpr huD0))
    · exact huD1 h
    · linarith [abs_nonneg uD]
  have hrmid_pos : 0 < -(L1 + L2) / (2 * LD) := by
    rcases hmag with ⟨hD1, hFlt⟩ | ⟨hD0, hD1, hFgt⟩
    · have hLDp : 0 < LD := Real.log_pos hD1
      have hL1n : L1 < 0 := Real.log_neg (hFlt p1 hp1).1 (hFlt p1 hp1).2
      have hL2n : L2 < 0 := Real.log_neg (hFlt p2 hp2).1 (hFlt p2 hp2).2
      exact div_pos (by linarith) (by linarith)
    · have hLDn : LD < 0 := Real.log_neg hD0 hD1
      have hL1p : 0 < L1 := Real.log_pos (hFgt p1 hp1)
      have hL2p : 0 < L2 := Real.log_pos (hFgt p2 hp2)
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  set rmid := -(L1 + L2) / (2 * LD)
  set Δ := (L2 - L1) / 2
  have hΔ : 0 < Δ := by simp only [Δ]; linarith
  set C1 := abs (Real.log |c p1|)
  set C2 := abs (Real.log |c p2|)
  set B := (2 * |LD| + C1 + C2 + 1) / Δ + (ps + 3) / rmid + 1
  obtain ⟨k, hk⟩ := exists_nat_gt B
  set T : ℕ := 2 * k + pt + 1
  have hT_gt : B < (T : ℝ) := by
    have : (k : ℝ) ≤ (T : ℝ) := by exact_mod_cast (show k ≤ 2 * k + pt + 1 by omega)
    linarith
  have hT_rmid : (ps : ℝ) + 3 < (T : ℝ) * rmid := by
    have h1 : (ps + 3) / rmid < (T : ℝ) := by
      have : 0 ≤ (2 * |LD| + C1 + C2 + 1) / Δ := by positivity
      linarith
    exact (div_lt_iff₀ hrmid_pos).mp h1
  have hT_Δ : 2 * |LD| + C1 + C2 + 1 < (T : ℝ) * Δ := by
    have h1 : (2 * |LD| + C1 + C2 + 1) / Δ < (T : ℝ) := by
      have : 0 ≤ ((ps : ℝ) + 3) / rmid := by positivity
      linarith
    exact (div_lt_iff₀ hΔ).mp h1
  set m : ℕ := Nat.floor (((T : ℝ) * rmid - ps - 1) / 2)
  set S : ℕ := 2 * m + ps + 1
  have hS_approx : |(S : ℝ) - (T : ℝ) * rmid| ≤ 2 := by
    have hnonneg : 0 ≤ ((T : ℝ) * rmid - ps - 1) / 2 := by linarith
    have hfl1 := Nat.floor_le hnonneg
    have hfl2 := Nat.lt_floor_add_one (((T : ℝ) * rmid - ps - 1) / 2)
    have hS_cast : (S : ℝ) = 2 * (m : ℝ) + (ps : ℝ) + 1 := by push_cast [S]; ring
    rw [abs_le]
    constructor <;> linarith
  let g : ℝ → ℝ := fun q => (S : ℝ) * LD + (T : ℝ) * Real.log |uF q| - Real.log |c q|
  have hrmid_eq : rmid * LD = -(L1 + L2) / 2 := by
    simp only [rmid]; field_simp [hLD_ne]
  have hS_LD : |(S : ℝ) * LD + (T : ℝ) * ((L1 + L2) / 2)| ≤ 2 * |LD| := by
    have hrew : (S : ℝ) * LD + (T : ℝ) * ((L1 + L2) / 2) = ((S : ℝ) - (T : ℝ) * rmid) * LD := by
      rw [sub_mul, mul_assoc, hrmid_eq]; ring
    rw [hrew, abs_mul]
    exact mul_le_mul_of_nonneg_right hS_approx (abs_nonneg LD)
  have hgp1 : g p1 < 0 := by
    have h1 := (abs_le.mp hS_LD).2
    have h2 : -Real.log |c p1| ≤ C1 := neg_le_abs _
    have h3 : g p1 = ((S : ℝ) * LD + (T : ℝ) * ((L1 + L2) / 2)) - (T : ℝ) * Δ - Real.log |c p1| := by
      simp only [g, L1, L2, Δ]; ring
    linarith [abs_nonneg (Real.log |c p2|)]
  have hgp2 : 0 < g p2 := by
    have h1 := (abs_le.mp hS_LD).1
    have h2 : Real.log |c p2| ≤ C2 := le_abs_self _
    have h3 : g p2 = ((S : ℝ) * LD + (T : ℝ) * ((L1 + L2) / 2)) + (T : ℝ) * Δ - Real.log |c p2| := by
      simp only [g, L1, L2, Δ]; ring
    linarith [abs_nonneg (Real.log |c p1|)]
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    refine ((continuousOn_const.add (continuousOn_const.mul ?_)).sub ?_)
    · exact (huF_cont.abs).log fun q hq => ne_of_gt (huF_pos q hq)
    · exact (hc_cont.abs).log fun q hq => ne_of_gt (abs_pos.mpr (hc_pos q hq))
  -- Apply IVT between p1 and p2
  obtain ⟨q', hq'_mem, hgq'⟩ : ∃ q' ∈ Set.Icc a b, g q' = 0 := by
    rcases le_total p1 p2 with hle | hle
    · have hsub : Set.Icc p1 p2 ⊆ Set.Icc a b := Set.Icc_subset_Icc hp1.1 hp2.2
      obtain ⟨q', hq', h0⟩ := intermediate_value_Icc hle (hg_cont.mono hsub) ⟨hgp1.le, hgp2.le⟩
      exact ⟨q', hsub hq', h0⟩
    · have hsub : Set.Icc p2 p1 ⊆ Set.Icc a b := Set.Icc_subset_Icc hp2.1 hp1.2
      obtain ⟨q', hq', h0⟩ := intermediate_value_Icc' hle (hg_cont.mono hsub) ⟨hgp1.le, hgp2.le⟩
      exact ⟨q', hsub hq', h0⟩
  -- Exponentiate g q' = 0 to get |uD|^S * |uF q'|^T = |c q'|
  have hmag_eq : |uD| ^ S * |uF q'| ^ T = |c q'| := by
    have hexp : Real.exp ((S : ℝ) * LD + (T : ℝ) * Real.log |uF q'|) = Real.exp (Real.log |c q'|) := by
      congr 1; simp only [g] at hgq'; linarith
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (abs_pos.mpr huD0), Real.exp_log (huF_pos q' hq'_mem),
      Real.exp_log (abs_pos.mpr (hc_pos q' hq'_mem))] at hexp
    exact hexp
  refine ⟨2 * m + ps, 2 * k + pt, q', hq'_mem, ?_⟩
  rcases hsign m k q' hq'_mem with ⟨heq, hcp⟩ | ⟨heq, hcn⟩
  · rw [heq, hmag_eq, abs_of_pos hcp]
  · rw [heq, hmag_eq, abs_of_neg hcn, neg_neg]

lemma rootFind_dipole {q₀ v ε : ℝ} (hq0 : q₀ ≠ 0) (hq1 : q₀ ≠ 1) (hε : 0 < ε)
    (D F : TTG) (hFG : F.Good) (hFB : F.B q₀ v ≠ 0)
    {dA dB : ℝ} (hdB : dB ≠ 0) (hD : ∀ q, D.A q v = dA ∧ D.B q v = dB)
    (hcomp : (1 + dA / dB) * (1 + F.A q₀ v / F.B q₀ v) < 0 ∧
      ((1 < |1 + dA / dB| ∧ 0 < |1 + F.A q₀ v / F.B q₀ v| ∧ |1 + F.A q₀ v / F.B q₀ v| < 1) ∨
       (0 < |1 + dA / dB| ∧ |1 + dA / dB| < 1 ∧ 1 < |1 + F.A q₀ v / F.B q₀ v|))) :
    ∃ (s t : ℕ) (q' : ℝ), |q' - q₀| < ε ∧ q' ≠ 0 ∧
      ((D.parPow s).par (F.parPow t)).Z q' v = 0 := by
  set uD := 1 + dA / dB
  let uF : ℝ → ℝ := fun q => 1 + F.A q v / F.B q v
  have huD0 : uD ≠ 0 := by intro h; rw [h, zero_mul] at hcomp; exact lt_irrefl 0 hcomp.1
  have huD1 : |uD| ≠ 1 := by
    rcases hcomp.2 with ⟨h1, _, _⟩ | ⟨_, h1, _⟩ <;> linarith
  have hFB_cont : Continuous (fun q => F.B q v) := (F.A_B_continuous v).2
  have huF_cont_at : ContinuousAt uF q₀ :=
    continuousAt_const.add (((F.A_B_continuous v).1.continuousAt).div hFB_cont.continuousAt hFB)
  -- Pick small δ > 0 so all open conditions hold on [q₀ - δ, q₀ + δ]
  have hopen_B : ∀ᶠ q in nhds q₀, F.B q v ≠ 0 := hFB_cont.continuousAt.eventually_ne hFB
  have hopen_q0 : ∀ᶠ q in nhds q₀, q ≠ 0 := continuousAt_id.eventually_ne hq0
  have hopen_q1 : ∀ᶠ q in nhds q₀, 1 - q ≠ 0 :=
    (continuousAt_const.sub continuousAt_id).eventually_ne (sub_ne_zero.mpr hq1.symm)
  have hopen_sign : ∀ᶠ q in nhds q₀, uD * uF q < 0 :=
    (continuousAt_const.mul huF_cont_at).eventually (Iio_mem_nhds hcomp.1)
  have hopen_mag : ∀ᶠ q in nhds q₀,
      (1 < |uD| ∧ 0 < |uF q| ∧ |uF q| < 1) ∨ (0 < |uD| ∧ |uD| < 1 ∧ 1 < |uF q|) := by
    rcases hcomp.2 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · filter_upwards [(huF_cont_at.abs).eventually (Ioo_mem_nhds h2 h3)] with q hq
      exact Or.inl ⟨h1, hq.1, hq.2⟩
    · filter_upwards [(huF_cont_at.abs).eventually (Ioi_mem_nhds h3)] with q hq
      exact Or.inr ⟨h1, h2, hq⟩
  have hev := (((hopen_B.and hopen_q0).and hopen_q1).and hopen_sign).and hopen_mag
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ0, hδ0_pos, hδ0⟩
  set δ := min (ε / 2) (δ0 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hδ0_pos)
  have hIcc_sub : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), dist q q₀ < δ0 := fun q hq => by
    rw [Real.dist_eq, abs_lt]
    have h1 : δ ≤ δ0 / 2 := min_le_right _ _
    constructor <;> linarith [hq.1, hq.2]
  have hFB_Icc : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), F.B q v ≠ 0 :=
    fun q hq => (hδ0 (hIcc_sub q hq)).1.1.1.1
  have hq0_Icc : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), q ≠ 0 :=
    fun q hq => (hδ0 (hIcc_sub q hq)).1.1.1.2
  have hq1_Icc : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), 1 - q ≠ 0 :=
    fun q hq => (hδ0 (hIcc_sub q hq)).1.1.2
  have hsign_Icc : ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), uD * uF q < 0 :=
    fun q hq => (hδ0 (hIcc_sub q hq)).1.2
  have hmag_Icc : (1 < |uD| ∧ ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), 0 < |uF q| ∧ |uF q| < 1) ∨
      (0 < |uD| ∧ |uD| < 1 ∧ ∀ q ∈ Set.Icc (q₀ - δ) (q₀ + δ), 1 < |uF q|) := by
    rcases hcomp.2 with ⟨h1, _, _⟩ | ⟨h1, h2, _⟩
    · refine Or.inl ⟨h1, fun q hq => ?_⟩
      rcases (hδ0 (hIcc_sub q hq)).2 with ⟨_, a, b⟩ | ⟨_, hb, _⟩
      · exact ⟨a, b⟩
      · linarith
    · refine Or.inr ⟨h1, h2, fun q hq => ?_⟩
      rcases (hδ0 (hIcc_sub q hq)).2 with ⟨ha, _, _⟩ | ⟨_, _, b⟩
      · linarith
      · exact b
  have huF_cont_Icc : ContinuousOn uF (Set.Icc (q₀ - δ) (q₀ + δ)) :=
    continuousOn_const.add (((F.A_B_continuous v).1.continuousOn).div
      (hFB_cont.continuousOn) hFB_Icc)
  have hnc : ∃ q1 ∈ Set.Icc (q₀ - δ) (q₀ + δ), ∃ q2 ∈ Set.Icc (q₀ - δ) (q₀ + δ), |uF q1| ≠ |uF q2| := by
    have hCne : F.A q₀ v / F.B q₀ v ≠ 0 := by
      intro h0
      have huF1 : uF q₀ = 1 := by simp only [uF, h0, add_zero]
      rcases hcomp.2 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> simp only [uF] at huF1 <;>
        rw [huF1, abs_one] at h3 <;> linarith
    obtain ⟨q2, hq2, hneq⟩ := F.not_const_ratio hFG v (show q₀ - δ < q₀ + δ by linarith) hCne
    refine ⟨q₀, ⟨by linarith, by linarith⟩, q2, hq2, ?_⟩
    intro heq
    have hsame_sign : uF q₀ = uF q2 := by
      have hs1 := hsign_Icc q₀ ⟨by linarith, by linarith⟩
      have hs2 := hsign_Icc q2 hq2
      by_cases huDp : 0 < uD
      · have hn1 : uF q₀ < 0 := by nlinarith
        have hn2 : uF q2 < 0 := by nlinarith
        rw [abs_of_neg hn1, abs_of_neg hn2] at heq; linarith
      · have huDn : uD < 0 := lt_of_le_of_ne (not_lt.mp huDp) huD0
        have hp1 : 0 < uF q₀ := by nlinarith
        have hp2 : 0 < uF q2 := by nlinarith
        rw [abs_of_pos hp1, abs_of_pos hp2] at heq; exact heq
    have hratio : F.A q2 v / F.B q2 v = F.A q₀ v / F.B q₀ v := by
      simp only [uF] at hsame_sign; linarith
    exact hneq ((div_eq_iff (hFB_Icc q2 hq2)).mp hratio)
  obtain ⟨s, t, q', hq', heq⟩ := thomassen_ivt (show q₀ - δ < q₀ + δ by linarith) huD0 huD1
    huF_cont_Icc (continuousOn_const.sub continuousOn_id) hsign_Icc hq1_Icc hmag_Icc hnc
  refine ⟨s, t, q', ?_, hq0_Icc q' hq', ?_⟩
  · rw [abs_lt]
    have h1 : δ ≤ ε / 2 := min_le_left _ _
    constructor <;> linarith [hq'.1, hq'.2]
  · rw [TTG.Z_eq]
    have hZ0 : ((D.parPow s).par (F.parPow t)).A q' v + q' * ((D.parPow s).par (F.parPow t)).B q' v =
        (((D.parPow s).par (F.parPow t)).A q' v + ((D.parPow s).par (F.parPow t)).B q' v) +
          (q' - 1) * ((D.parPow s).par (F.parPow t)).B q' v := by ring
    change uD ^ (s + 1) * uF q' ^ (t + 1) = 1 - q' at heq
    rw [hZ0, TTG.par_add, (TTG.par_A_B _ _ q' v).2, (D.parPow_A_B s q' v).2,
      (D.parPow_A_B s q' v).1, (F.parPow_A_B t q' v).2, (F.parPow_A_B t q' v).1,
      (hD q').1, (hD q').2]
    have hDA : dA + dB = dB * uD := by simp only [uD]; field_simp [hdB]; ring
    have hFA : F.A q' v + F.B q' v = F.B q' v * uF q' := by
      simp only [uF]; field_simp [hFB_Icc q' hq']; ring
    rw [hDA, hFA, mul_pow, mul_pow]
    have hfactor : dB ^ (s + 1) * uD ^ (s + 1) * (F.B q' v ^ (t + 1) * uF q' ^ (t + 1)) +
        (q' - 1) * (dB ^ (s + 1) * F.B q' v ^ (t + 1)) =
        dB ^ (s + 1) * F.B q' v ^ (t + 1) * (uD ^ (s + 1) * uF q' ^ (t + 1) + (q' - 1)) := by ring
    rw [hfactor, heq]; ring


/-! ### Section 4: Density wrappers, SP duality, and non-SP gadgets (Regions VII & IV) -/

def HasZero (q v ε : ℝ) : Prop :=
  ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
    |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ randomCluster a b q' v' = 0

def HasSPZero (q v ε : ℝ) : Prop :=
  ∃ (G : SPGraph) (q' v' : ℝ),
    |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧ G.toTTG.Z q' v' = 0

lemma HasSPZero.to_hasZero {q v ε : ℝ} (h : HasSPZero q v ε) : HasZero q v ε := by
  rcases h with ⟨G, q', v', hq, hv, hq0, hv0, hZ⟩
  rcases G.toTTG.exists_randomCluster q' v' with ⟨n, m, a, b, hrc⟩
  exact ⟨n, m, a, b, q', v', hq, hv, hq0, hv0, hrc.trans hZ⟩

lemma dual_of_hasSPZero {q v ε : ℝ} (hq : q ≠ 0) (hv : v ≠ 0) (hε : 0 < ε)
    (hdual : ∀ δ > 0, HasSPZero q (q / v) δ) : HasZero q v ε := by
  have hqw : q / v ≠ 0 := div_ne_zero hq hv
  have hcont : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (q, q / v) :=
    continuousAt_fst.div continuousAt_snd hqw
  have hval : q / (q / v) = v := by field_simp [hq, hv]
  have hev : ∀ᶠ p : ℝ × ℝ in nhds (q, q / v), |p.1 / p.2 - v| < ε := by
    have h1 : ∀ᶠ p : ℝ × ℝ in nhds (q, q / v), p.1 / p.2 ∈ Set.Ioo (v - ε) (v + ε) :=
      hcont.eventually (by dsimp only; rw [hval]; exact Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [h1] with p hp
    rw [abs_lt]; exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ0, hδ0_pos, hδ0⟩
  set δ := min ε δ0
  have hδ_pos : 0 < δ := lt_min hε hδ0_pos
  rcases hdual δ hδ_pos with ⟨G, q', w', hq', hw', hq'0, hw'0, hZ⟩
  have hdist : dist (q', w') (q, q / v) < δ0 := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    have hδ_le : δ ≤ δ0 := min_le_right _ _
    exact ⟨lt_of_lt_of_le hq' hδ_le, lt_of_lt_of_le hw' hδ_le⟩
  set v' := q' / w'
  have hv'0 : v' ≠ 0 := div_ne_zero hq'0 hw'0
  have hqv' : q' / v' = w' := by simp only [v']; field_simp [hq'0, hw'0]
  have hv'_close : |v' - v| < ε := hδ0 hdist
  have hq'_close : |q' - q| < ε := lt_of_lt_of_le hq' (min_le_left _ _)
  have hZdual : G.dual.toTTG.identify.Z q' v' = 0 := by
    rw [G.dual_Z_identify hq'0 hv'0, hqv', hZ, mul_zero]
  rcases G.dual.toTTG.identify.exists_randomCluster q' v' with ⟨n, m, a, b, hrc⟩
  exact ⟨n, m, a, b, q', v', hq'_close, hv'_close, hq'0, hv'0, hrc.trans hZdual⟩

lemma hasZero_of_good {q v ε : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hv0 : v ≠ 0) (hε : 0 < ε)
    (F : TTG) (hFG : F.Good) (hFB : F.B q v ≠ 0)
    (hpair :
      (v < -2 ∧ -1 < F.A q v / F.B q v ∧ F.A q v / F.B q v < 0) ∨
      (-2 < v ∧ v < -1 ∧ 0 < F.A q v / F.B q v) ∨
      (-1 < v ∧ v < 0 ∧ F.A q v / F.B q v < -2)) :
    HasZero q v ε := by
  have hD : ∀ q', TTG.edge.A q' v = v ∧ TTG.edge.B q' v = 1 := fun q' => TTG.edge_A_B q' v
  have hcomp : (1 + v / 1) * (1 + F.A q v / F.B q v) < 0 ∧
      ((1 < |1 + v / 1| ∧ 0 < |1 + F.A q v / F.B q v| ∧ |1 + F.A q v / F.B q v| < 1) ∨
       (0 < |1 + v / 1| ∧ |1 + v / 1| < 1 ∧ 1 < |1 + F.A q v / F.B q v|)) := by
    rw [div_one]
    rcases hpair with ⟨hv, h1, h2⟩ | ⟨hv1, hv2, h1⟩ | ⟨hv1, hv2, h1⟩
    · refine ⟨by nlinarith, Or.inl ⟨?_, ?_, ?_⟩⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · refine ⟨by nlinarith, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · refine ⟨by nlinarith, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨s, t, q', hq', hq'0, hZ⟩ :=
    rootFind_dipole hq0 hq1 hε TTG.edge F hFG hFB one_ne_zero hD hcomp
  rcases ((TTG.edge.parPow s).par (F.parPow t)).exists_randomCluster q' v with ⟨n, m, a, b, hrc⟩
  exact ⟨n, m, a, b, q', v, hq', by simpa using hε, hq'0, hv0, hrc.trans hZ⟩

lemma hasSPZero_of_hasSer {q v ε : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hv0 : v ≠ 0) (hε : 0 < ε)
    (G : SPGraph) (hGS : G.HasSer) (hGB : G.toTTG.B q v ≠ 0)
    (hpair :
      (v < -2 ∧ -1 < G.toTTG.A q v / G.toTTG.B q v ∧ G.toTTG.A q v / G.toTTG.B q v < 0) ∨
      (v < -2 ∧ -2 < G.toTTG.A q v / G.toTTG.B q v ∧ G.toTTG.A q v / G.toTTG.B q v < -1) ∨
      (-2 < v ∧ v < -1 ∧ 0 < G.toTTG.A q v / G.toTTG.B q v) ∨
      (-1 < v ∧ v < 0 ∧ G.toTTG.A q v / G.toTTG.B q v < -2)) :
    HasSPZero q v ε := by
  have hFG : G.toTTG.Good := G.good_of_hasSer hGS
  rcases hpair with ⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩ | ⟨hv1, hv2, h1⟩ | ⟨hv1, hv2, h1⟩
  · have hD : ∀ q', TTG.edge.A q' v = v ∧ TTG.edge.B q' v = 1 := fun q' => TTG.edge_A_B q' v
    have hcomp : (1 + v / 1) * (1 + G.toTTG.A q v / G.toTTG.B q v) < 0 ∧
        ((1 < |1 + v / 1| ∧ 0 < |1 + G.toTTG.A q v / G.toTTG.B q v| ∧ |1 + G.toTTG.A q v / G.toTTG.B q v| < 1) ∨
         (0 < |1 + v / 1| ∧ |1 + v / 1| < 1 ∧ 1 < |1 + G.toTTG.A q v / G.toTTG.B q v|)) := by
      rw [div_one]
      refine ⟨by nlinarith, Or.inl ⟨?_, ?_, ?_⟩⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨s, t, q', hq', hq'0, hZ⟩ :=
      rootFind_dipole hq0 hq1 hε TTG.edge G.toTTG hFG hGB one_ne_zero hD hcomp
    refine ⟨(SPGraph.edge.parPow s).par (G.parPow t), q', v, hq', by simpa using hε, hq'0, hv0, ?_⟩
    simpa [SPGraph.toTTG, SPGraph.parPow_toTTG] using hZ
  · have hD : ∀ q', (SPGraph.par .edge .edge).toTTG.A q' v = v * (v + 2) ∧
        (SPGraph.par .edge .edge).toTTG.B q' v = 1 := fun q' => by
      simp only [SPGraph.toTTG]
      rw [(TTG.edge.par_A_B TTG.edge q' v).1, (TTG.edge.par_A_B TTG.edge q' v).2,
        (TTG.edge_A_B q' v).1, (TTG.edge_A_B q' v).2]
      constructor <;> ring
    have hcomp : (1 + v * (v + 2) / 1) * (1 + G.toTTG.A q v / G.toTTG.B q v) < 0 ∧
        ((1 < |1 + v * (v + 2) / 1| ∧ 0 < |1 + G.toTTG.A q v / G.toTTG.B q v| ∧
            |1 + G.toTTG.A q v / G.toTTG.B q v| < 1) ∨
         (0 < |1 + v * (v + 2) / 1| ∧ |1 + v * (v + 2) / 1| < 1 ∧
            1 < |1 + G.toTTG.A q v / G.toTTG.B q v|)) := by
      rw [div_one]
      have huD : 1 < 1 + v * (v + 2) := by nlinarith
      refine ⟨by nlinarith, Or.inl ⟨?_, ?_, ?_⟩⟩
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨s, t, q', hq', hq'0, hZ⟩ :=
      rootFind_dipole hq0 hq1 hε (SPGraph.par .edge .edge).toTTG G.toTTG hFG hGB one_ne_zero hD hcomp
    refine ⟨((SPGraph.par .edge .edge).parPow s).par (G.parPow t), q', v, hq',
      by simpa using hε, hq'0, hv0, ?_⟩
    simpa [SPGraph.toTTG, SPGraph.parPow_toTTG] using hZ
  · have hD : ∀ q', TTG.edge.A q' v = v ∧ TTG.edge.B q' v = 1 := fun q' => TTG.edge_A_B q' v
    have hcomp : (1 + v / 1) * (1 + G.toTTG.A q v / G.toTTG.B q v) < 0 ∧
        ((1 < |1 + v / 1| ∧ 0 < |1 + G.toTTG.A q v / G.toTTG.B q v| ∧ |1 + G.toTTG.A q v / G.toTTG.B q v| < 1) ∨
         (0 < |1 + v / 1| ∧ |1 + v / 1| < 1 ∧ 1 < |1 + G.toTTG.A q v / G.toTTG.B q v|)) := by
      rw [div_one]
      refine ⟨by nlinarith, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    obtain ⟨s, t, q', hq', hq'0, hZ⟩ :=
      rootFind_dipole hq0 hq1 hε TTG.edge G.toTTG hFG hGB one_ne_zero hD hcomp
    refine ⟨(SPGraph.edge.parPow s).par (G.parPow t), q', v, hq', by simpa using hε, hq'0, hv0, ?_⟩
    simpa [SPGraph.toTTG, SPGraph.parPow_toTTG] using hZ
  · have hD : ∀ q', TTG.edge.A q' v = v ∧ TTG.edge.B q' v = 1 := fun q' => TTG.edge_A_B q' v
    have hcomp : (1 + v / 1) * (1 + G.toTTG.A q v / G.toTTG.B q v) < 0 ∧
        ((1 < |1 + v / 1| ∧ 0 < |1 + G.toTTG.A q v / G.toTTG.B q v| ∧ |1 + G.toTTG.A q v / G.toTTG.B q v| < 1) ∨
         (0 < |1 + v / 1| ∧ |1 + v / 1| < 1 ∧ 1 < |1 + G.toTTG.A q v / G.toTTG.B q v|)) := by
      rw [div_one]
      refine ⟨by nlinarith, Or.inr ⟨?_, ?_, ?_⟩⟩
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    obtain ⟨s, t, q', hq', hq'0, hZ⟩ :=
      rootFind_dipole hq0 hq1 hε TTG.edge G.toTTG hFG hGB one_ne_zero hD hcomp
    refine ⟨(SPGraph.edge.parPow s).par (G.parPow t), q', v, hq', by simpa using hε, hq'0, hv0, ?_⟩
    simpa [SPGraph.toTTG, SPGraph.parPow_toTTG] using hZ

/-! ### Section 4A: Chromatic identity at `v = -1` and Region VII (`K_n - e`) -/

lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (T : Finset α) :
    (∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card) = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg : (∑ x ∈ s.powerset, (-1 : ℝ) ^ (insert a x).card) =
            -(∑ x ∈ s.powerset, (-1 : ℝ) ^ x.card) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          have hax : a ∉ x := fun h => ha (Finset.mem_powerset.mp hx h)
          rw [Finset.card_insert_of_notMem hax, pow_succ]; ring
        rw [hneg, add_neg_cancel, if_neg (Finset.insert_ne_empty a s)]
      · intro S1 hS1 S2 hS2 heq
        have h1 : a ∉ S1 := fun h => ha (Finset.mem_powerset.mp hS1 h)
        have h2 : a ∉ S2 := fun h => ha (Finset.mem_powerset.mp hS2 h)
        have := congrArg (fun X => X.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro S hS1 hS2
      rcases Finset.mem_image.mp hS2 with ⟨S', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a S'))

lemma randomCluster_neg_one_nat {V E : Type} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (a b : E → V) (hL : ∀ e, a e ≠ b e) (k : ℕ) :
    (∑ S ∈ (Finset.univ : Finset E).powerset, (k : ℝ) ^ gComp a b S * (-1 : ℝ) ^ S.card) =
      ((Finset.univ.filter (fun c : V → Fin k => ∀ e : E, c (a e) ≠ c (b e))).card : ℝ) := by
  classical
  have hcomp_card : ∀ S : Finset E,
      (k : ℝ) ^ gComp a b S =
        ((Finset.univ.filter (fun c : V → Fin k => ∀ e ∈ S, c (a e) = c (b e))).card : ℝ) := by
    intro S
    let G := edgeGraph a b S
    let e : (G.ConnectedComponent → Fin k) ≃ {c : V → Fin k // ∀ i ∈ S, c (a i) = c (b i)} :=
      { toFun := fun f => ⟨fun v => f (G.connectedComponentMk v), fun i hi => by
          have hadj : G.Adj (a i) (b i) := by
            simp only [G, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
            exact ⟨⟨i, hi, rfl⟩, hL i⟩
          dsimp only
          rw [SimpleGraph.ConnectedComponent.sound hadj.reachable]⟩
        invFun := fun ⟨c, hc⟩ => Quot.lift c (fun u w hr => by
          obtain ⟨walk⟩ := hr
          induction walk with
          | nil => rfl
          | @cons p1 p2 p3 h12 _ ih =>
            rw [← ih]
            simp only [G, edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at h12
            rcases h12.1 with ⟨i, hi, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hc i hi
            · exact (hc i hi).symm)
        left_inv := fun f => by
          ext comp
          induction comp using SimpleGraph.ConnectedComponent.ind with
          | h v => rfl
        right_inv := fun ⟨c, hc⟩ => rfl }
    have hc1 : (Finset.univ.filter (fun c : V → Fin k => ∀ i ∈ S, c (a i) = c (b i))).card =
        Fintype.card {c : V → Fin k // ∀ i ∈ S, c (a i) = c (b i)} := by
      rw [Fintype.card_subtype]
    rw [hc1, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    simp only [gComp, Nat.card_eq_fintype_card, Nat.cast_pow]; rfl
  calc
    (∑ S ∈ (Finset.univ : Finset E).powerset, (k : ℝ) ^ gComp a b S * (-1 : ℝ) ^ S.card)
        = ∑ S ∈ (Finset.univ : Finset E).powerset,
            (∑ _c ∈ Finset.univ.filter (fun c : V → Fin k => ∀ e ∈ S, c (a e) = c (b e)),
              (-1 : ℝ) ^ S.card) := by
          apply Finset.sum_congr rfl
          intro S _
          rw [hcomp_card S, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ S ∈ (Finset.univ : Finset E).powerset,
          ∑ c : V → Fin k,
            if ∀ e ∈ S, c (a e) = c (b e) then (-1 : ℝ) ^ S.card else 0 := by
          apply Finset.sum_congr rfl
          intro S _
          rw [Finset.sum_filter]
    _ = ∑ c : V → Fin k,
          ∑ S ∈ (Finset.univ : Finset E).powerset,
            if ∀ e ∈ S, c (a e) = c (b e) then (-1 : ℝ) ^ S.card else 0 := Finset.sum_comm
    _ = ∑ c : V → Fin k,
          ∑ S ∈ (Finset.univ.filter (fun e : E => c (a e) = c (b e))).powerset,
            (-1 : ℝ) ^ S.card := by
          apply Finset.sum_congr rfl
          intro c _
          rw [← Finset.sum_filter]
          congr 1
          ext S
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ,
            true_and]
          tauto
    _ = ∑ c : V → Fin k,
          if (Finset.univ.filter (fun e : E => c (a e) = c (b e))) = ∅ then (1 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro c _
          exact sum_powerset_neg_one_pow _
    _ = ((Finset.univ.filter (fun c : V → Fin k => ∀ e : E, c (a e) ≠ c (b e))).card : ℝ) := by
          have heq : ∀ c : V → Fin k,
              (Finset.univ.filter (fun e : E => c (a e) = c (b e)) = ∅) ↔
                (∀ e : E, c (a e) ≠ c (b e)) := fun c => by
            rw [Finset.eq_empty_iff_forall_notMem]
            simp
          simp only [heq, Finset.sum_boole]

def KnMinusEdge (n : ℕ) (hn : 2 ≤ n) : TTG where
  V := Fin n
  E := {p : Fin n × Fin n // p.1 < p.2 ∧ ¬ (p.1.1 = 0 ∧ p.2.1 = 1)}
  a e := e.1.1
  b e := e.1.2
  x := ⟨0, by omega⟩
  y := ⟨1, by omega⟩
  hxy h := by have := congrArg Fin.val h; norm_num at this

lemma KnMinusEdge_good (n : ℕ) (hn : 2 ≤ n) : (KnMinusEdge n hn).Good := by
  refine ⟨fun e => ne_of_lt (α := Fin n) e.2.1, fun e h => ?_⟩
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact e.2.2 ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩
  · have hlt : e.1.1.1 < e.1.2.1 := e.2.1
    have h1' : e.1.1.1 = 1 := congrArg Fin.val h1
    have h2' : e.1.2.1 = 0 := congrArg Fin.val h2
    omega

lemma KnMinusEdge_identify_loopless (n : ℕ) (hn : 2 ≤ n) :
    (KnMinusEdge n hn).identify.Loopless := by
  intro e h
  change (if e.1.1 = ⟨1, by omega⟩ then ⟨0, by omega⟩ else e.1.1) =
    (if e.1.2 = ⟨1, by omega⟩ then ⟨0, by omega⟩ else e.1.2) at h
  have hlt : e.1.1.1 < e.1.2.1 := e.2.1
  split_ifs at h with h1 h2 h2
  · have h1' : e.1.1.1 = 1 := congrArg Fin.val h1
    have h2' : e.1.2.1 = 1 := congrArg Fin.val h2
    omega
  · have h1' : e.1.1.1 = 1 := congrArg Fin.val h1
    have h2' : e.1.2.1 = 0 := (congrArg Fin.val h).symm
    omega
  · have h1' : e.1.1.1 = 0 := congrArg Fin.val h
    have h2' : e.1.2.1 = 1 := congrArg Fin.val h2
    exact e.2.2 ⟨h1', h2'⟩
  · exact absurd (congrArg Fin.val h) (by omega)

lemma card_injective_fin (n k : ℕ) :
    (Finset.univ.filter (fun c : Fin n → Fin k => Function.Injective c)).card =
      k.descFactorial n := by
  classical
  have h1 : (Finset.univ.filter (fun c : Fin n → Fin k => Function.Injective c)).card =
      Fintype.card (Fin n ↪ Fin k) := by
    let e : (Fin n ↪ Fin k) ≃ {c : Fin n → Fin k // Function.Injective c} :=
      ⟨fun f => ⟨f, f.injective⟩, fun ⟨f, hf⟩ => ⟨f, hf⟩, fun _ => rfl, fun _ => rfl⟩
    rw [Fintype.card_congr e, Fintype.card_subtype]
  rw [h1, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

lemma descFactorial_cast_real (k n : ℕ) :
    ((k.descFactorial n : ℕ) : ℝ) = ∏ i ∈ Finset.range n, ((k : ℝ) - (i : ℝ)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    by_cases hkm : m ≤ k
    · rw [Nat.cast_sub hkm]; ring
    · have hlt : k < m := not_le.mp hkm
      have h0 : ∏ i ∈ Finset.range m, ((k : ℝ) - (i : ℝ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _)
      rw [h0, mul_zero, zero_mul]

lemma KnMinusEdge_Z_neg_one (n : ℕ) (hn : 3 ≤ n) (q : ℝ) :
    (KnMinusEdge n (by omega)).Z q (-1) =
      (q - (n : ℝ) + 2) * ∏ i ∈ Finset.range (n - 1), (q - (i : ℝ)) ∧
    (KnMinusEdge n (by omega)).identify.Z q (-1) =
      q * ∏ i ∈ Finset.range (n - 1), (q - (i : ℝ)) := by
  classical
  let Γ := KnMinusEdge n (by omega)
  have hpoly_eq : ∀ (P Q : Polynomial ℝ), (∀ k : ℕ, P.eval (k : ℝ) = Q.eval (k : ℝ)) →
      ∀ r : ℝ, P.eval r = Q.eval r := by
    intro P Q h r
    have hinf : {x : ℝ | (P - Q).IsRoot x}.Infinite := by
      refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
      rintro x ⟨k, rfl⟩
      simp [Polynomial.IsRoot, h k]
    have h0 := Polynomial.eq_zero_of_infinite_isRoot (P - Q) hinf
    have he := congrArg (Polynomial.eval r) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_zero] at he
    linarith
  have hZ_poly : ∀ (F : TTG), ∃ P : Polynomial ℝ, ∀ r : ℝ, P.eval r = F.Z r (-1) := fun F => by
    refine ⟨∑ S ∈ (Finset.univ : Finset F.E).powerset,
      Polynomial.C ((-1 : ℝ) ^ S.card) * Polynomial.X ^ gComp F.a F.b S, fun r => ?_⟩
    simp [TTG.Z, Polynomial.eval_finsetSum, mul_comm]
  let Pprod : Polynomial ℝ := ∏ i ∈ Finset.range (n - 1), (Polynomial.X - Polynomial.C (i : ℝ))
  have hPprod_eval : ∀ r : ℝ, Pprod.eval r = ∏ i ∈ Finset.range (n - 1), (r - (i : ℝ)) := fun r => by
    simp [Pprod, Polynomial.eval_prod]
  let P1 : Polynomial ℝ := (Polynomial.X - Polynomial.C (n : ℝ) + Polynomial.C 2) * Pprod
  let P2 : Polynomial ℝ := Polynomial.X * Pprod
  have hkn_nat : ∀ k : ℕ,
      Γ.Z (k : ℝ) (-1) = ((k : ℝ) - (n : ℝ) + 2) * ∏ i ∈ Finset.range (n - 1), ((k : ℝ) - (i : ℝ)) := by
    intro k
    change (∑ S ∈ (Finset.univ : Finset Γ.E).powerset,
      (k : ℝ) ^ gComp Γ.a Γ.b S * (-1 : ℝ) ^ S.card) = _
    rw [randomCluster_neg_one_nat Γ.a Γ.b (KnMinusEdge_good n (by omega)).1 k]
    let goodC := Finset.univ.filter (fun c : Fin n → Fin k => ∀ e : Γ.E, c (Γ.a e) ≠ c (Γ.b e))
    have hsplit : goodC.card =
        (goodC.filter (fun c => c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩)).card +
        (goodC.filter (fun c => c ⟨0, by omega⟩ = c ⟨1, by omega⟩)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext c; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      · rw [Finset.disjoint_left]; intro c h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hne_card : (goodC.filter (fun c => c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩)).card =
        k.descFactorial n := by
      rw [← card_injective_fin n k]
      congr 1; ext c
      simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hc, h01⟩ i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hp : i.1 = 0 ∧ j.1 = 1
          · have hi : i = ⟨0, by omega⟩ := Fin.ext hp.1
            have hj : j = ⟨1, by omega⟩ := Fin.ext hp.2
            exact h01 (by rw [← hi, ← hj]; exact hij)
          · exact hc ⟨(i, j), hlt, hp⟩ hij
        · by_cases hp : j.1 = 0 ∧ i.1 = 1
          · have hj : j = ⟨0, by omega⟩ := Fin.ext hp.1
            have hi : i = ⟨1, by omega⟩ := Fin.ext hp.2
            exact h01 (by rw [← hj, ← hi]; exact hij.symm)
          · exact hc ⟨(j, i), hgt, hp⟩ hij.symm
      · intro hinj
        exact ⟨fun e h => ne_of_lt e.2.1 (hinj h), fun h => by
          have := congrArg Fin.val (hinj h); norm_num at this⟩
    have heq_card : (goodC.filter (fun c => c ⟨0, by omega⟩ = c ⟨1, by omega⟩)).card =
        k.descFactorial (n - 1) := by
      rw [← card_injective_fin (n - 1) k]
      refine Finset.card_bij (fun c _ => fun i : Fin (n - 1) => c ⟨i.1 + 1, by omega⟩) ?_ ?_ ?_
      · intro c hc
        simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hc.1 ⟨(⟨i.1 + 1, by omega⟩, ⟨j.1 + 1, by omega⟩),
            Fin.lt_def.mpr (by dsimp only; omega), by dsimp only; omega⟩ hij
        · exact hc.1 ⟨(⟨j.1 + 1, by omega⟩, ⟨i.1 + 1, by omega⟩),
            Fin.lt_def.mpr (by dsimp only; omega), by dsimp only; omega⟩ hij.symm
      · intro c1 hc1 c2 hc2 hfun
        simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and] at hc1 hc2
        funext i
        by_cases hi0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi, hc1.2, hc2.2]
          exact congrFun hfun ⟨0, by omega⟩
        · have h := congrFun hfun ⟨i.1 - 1, by omega⟩
          have hi : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
          rwa [hi] at h
      · intro f hf
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
        let c : Fin n → Fin k := fun i =>
          if h0 : i.1 = 0 then f ⟨0, by omega⟩ else f ⟨i.1 - 1, by omega⟩
        refine ⟨c, ?_, ?_⟩
        · simp only [goodC, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun e heq => ?_, by simp [c]⟩
          change c e.1.1 = c e.1.2 at heq
          have hlt : e.1.1.1 < e.1.2.1 := e.2.1
          have h2ne : e.1.2.1 ≠ 0 := by omega
          by_cases h10 : e.1.1.1 = 0
          · simp only [c, dif_pos h10, dif_neg h2ne] at heq
            have h0eq := congrArg Fin.val (hf heq)
            simp only at h0eq
            exact e.2.2 ⟨h10, by omega⟩
          · simp only [c, dif_neg h10, dif_neg h2ne] at heq
            have h0eq := congrArg Fin.val (hf heq)
            simp only at h0eq
            omega
        · ext i; simp [c]
    change (goodC.card : ℝ) = _
    rw [show (goodC.card : ℝ) = ((k.descFactorial n : ℕ) : ℝ) + ((k.descFactorial (n - 1) : ℕ) : ℝ) by
      exact_mod_cast (by rw [hsplit, hne_card, heq_card])]
    rw [descFactorial_cast_real k n, descFactorial_cast_real k (n - 1)]
    have hsplit_prod : ∏ i ∈ Finset.range n, ((k : ℝ) - (i : ℝ)) =
        (∏ i ∈ Finset.range (n - 1), ((k : ℝ) - (i : ℝ))) * ((k : ℝ) - ((n - 1 : ℕ) : ℝ)) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, Finset.prod_range_succ]
    rw [hsplit_prod, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hid_nat : ∀ k : ℕ,
      Γ.identify.Z (k : ℝ) (-1) = (k : ℝ) * ∏ i ∈ Finset.range (n - 1), ((k : ℝ) - (i : ℝ)) := by
    intro k
    change (∑ S ∈ (Finset.univ : Finset Γ.identify.E).powerset,
      (k : ℝ) ^ gComp Γ.identify.a Γ.identify.b S * (-1 : ℝ) ^ S.card) = _
    rw [randomCluster_neg_one_nat Γ.identify.a Γ.identify.b (KnMinusEdge_identify_loopless n (by omega)) k]
    let goodI := Finset.univ.filter
      (fun c : Fin n → Fin k => ∀ e : Γ.E, c (Γ.identify.a e) ≠ c (Γ.identify.b e))
    have hcardI : goodI.card = k * k.descFactorial (n - 1) := by
      have hprod : ((Finset.univ : Finset (Fin k)) ×ˢ
          (Finset.univ.filter (fun c : Fin (n - 1) → Fin k => Function.Injective c))).card =
          k * k.descFactorial (n - 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_injective_fin]
      rw [← hprod]
      refine Finset.card_bij
        (fun c _ => (c ⟨1, by omega⟩, fun i : Fin (n - 1) =>
          if h0 : i.1 = 0 then c ⟨0, by omega⟩ else c ⟨i.1 + 1, by omega⟩)) ?_ ?_ ?_
      · intro c hc
        simp only [goodI, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hc ⊢
        have hne_pair : ∀ (u w : Fin n), u < w → u ≠ ⟨1, by omega⟩ → w ≠ ⟨1, by omega⟩ → c u ≠ c w := by
          intro u w hlt hu hw
          have hnot01 : ¬ (u.1 = 0 ∧ w.1 = 1) := fun ⟨_, h1⟩ => hw (Fin.ext h1)
          have he := hc (⟨(u, w), hlt, hnot01⟩ : Γ.E)
          change c (if u = ⟨1, by omega⟩ then ⟨0, by omega⟩ else u) ≠
            c (if w = ⟨1, by omega⟩ then ⟨0, by omega⟩ else w) at he
          rwa [if_neg hu, if_neg hw] at he
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_cases hi0 : i.1 = 0
          · have hj0 : j.1 ≠ 0 := by omega
            simp only [dif_pos hi0, dif_neg hj0] at hij
            exact hne_pair ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp only; omega))
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) hij
          · have hj0 : j.1 ≠ 0 := by omega
            simp only [dif_neg hi0, dif_neg hj0] at hij
            exact hne_pair ⟨i.1 + 1, by omega⟩ ⟨j.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp only; omega))
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) hij
        · by_cases hj0 : j.1 = 0
          · have hi0 : i.1 ≠ 0 := by omega
            simp only [dif_neg hi0, dif_pos hj0] at hij
            exact hne_pair ⟨0, by omega⟩ ⟨i.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp only; omega))
              (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega) hij.symm
          · have hi0 : i.1 ≠ 0 := by omega
            simp only [dif_neg hi0, dif_neg hj0] at hij
            exact hne_pair ⟨j.1 + 1, by omega⟩ ⟨i.1 + 1, by omega⟩
              (Fin.lt_def.mpr (by dsimp only; omega))
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega) hij.symm
      · intro c1 _ c2 _ hpair
        have h1 := congrArg Prod.fst hpair
        have h2 := congrArg Prod.snd hpair
        funext i
        by_cases hi0 : i.1 = 0
        · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi]; simpa using congrFun h2 ⟨0, by omega⟩
        · by_cases hi1 : i.1 = 1
          · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
            rw [hi]; exact h1
          · have h := congrFun h2 ⟨i.1 - 1, by omega⟩
            have hne0 : (⟨i.1 - 1, by omega⟩ : Fin (n - 1)).1 ≠ 0 := by dsimp only; omega
            simp only [dif_neg hne0] at h
            have hi : (⟨i.1 - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp only; omega)
            rwa [hi] at h
      · rintro ⟨col1, f⟩ hf
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hf
        let c : Fin n → Fin k := fun i =>
          if h0 : i.1 = 0 then f ⟨0, by omega⟩
          else if h1 : i.1 = 1 then col1
          else f ⟨i.1 - 1, by omega⟩
        refine ⟨c, ?_, ?_⟩
        · simp only [goodI, Finset.mem_filter, Finset.mem_univ, true_and]
          intro e heq
          have hlt : e.1.1.1 < e.1.2.1 := e.2.1
          change c (if e.1.1 = ⟨1, by omega⟩ then ⟨0, by omega⟩ else e.1.1) =
            c (if e.1.2 = ⟨1, by omega⟩ then ⟨0, by omega⟩ else e.1.2) at heq
          have h2ne1 : e.1.2 ≠ ⟨1, by omega⟩ := by
            intro h2
            have h2v : e.1.2.1 = 1 := congrArg Fin.val h2
            exact e.2.2 ⟨by omega, h2v⟩
          have h2ne0 : e.1.2.1 ≠ 0 := by omega
          have h2vne1 : e.1.2.1 ≠ 1 := fun h => h2ne1 (Fin.ext h)
          rw [if_neg h2ne1] at heq
          by_cases h11 : e.1.1 = ⟨1, by omega⟩
          · rw [if_pos h11] at heq
            simp only [c, ↓reduceDIte, dif_neg h2ne0, dif_neg h2vne1] at heq
            have := congrArg Fin.val (hf heq)
            simp only at this; omega
          · rw [if_neg h11] at heq
            have h1vne1 : e.1.1.1 ≠ 1 := fun h => h11 (Fin.ext h)
            by_cases h10 : e.1.1.1 = 0
            · simp only [c, dif_pos h10, dif_neg h2ne0, dif_neg h2vne1] at heq
              have := congrArg Fin.val (hf heq)
              simp only at this; omega
            · simp only [c, dif_neg h10, dif_neg h1vne1, dif_neg h2ne0, dif_neg h2vne1] at heq
              have := congrArg Fin.val (hf heq)
              simp only at this; omega
        · refine Prod.ext (by simp [c]) (funext fun i => ?_)
          by_cases h0 : i.1 = 0
          · simp only [dif_pos h0, c, ↓reduceDIte]
            exact congrArg f (Fin.ext h0.symm)
          · have hne0 : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp only; omega
            have hne1 : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 1 := by dsimp only; omega
            simp only [dif_neg h0, c, dif_neg hne0, dif_neg hne1]
            exact congrArg f (Fin.ext (by dsimp only; omega))
    change (goodI.card : ℝ) = _
    rw [show (goodI.card : ℝ) = (k : ℝ) * ((k.descFactorial (n - 1) : ℕ) : ℝ) by
      exact_mod_cast hcardI, descFactorial_cast_real k (n - 1)]
  constructor
  · rcases hZ_poly Γ with ⟨PZ, hPZ⟩
    rw [← hPZ q]
    have h1 := hpoly_eq PZ P1 (fun k => by
      rw [hPZ, hkn_nat k]
      simp [P1, hPprod_eval]) q
    simpa [P1, hPprod_eval] using h1
  · rcases hZ_poly Γ.identify with ⟨PI, hPI⟩
    rw [← hPI q]
    have h1 := hpoly_eq PI P2 (fun k => by
      rw [hPI, hid_nat k]
      simp [P2, hPprod_eval]) q
    simpa [P2, hPprod_eval] using h1

lemma KnMinusEdge_effWeight_neg_one {q : ℝ} (hq2 : 2 < q) (hni : ∀ k : ℕ, q ≠ (k : ℝ)) :
    let n := Nat.floor q + 2
    let Γ := KnMinusEdge n (by omega)
    Γ.B q (-1) ≠ 0 ∧ Γ.A q (-1) / Γ.B q (-1) < -2 := by
  intro n Γ
  have hfl1 : (Nat.floor q : ℝ) ≤ q := Nat.floor_le (by linarith)
  have hfl2 : q < (Nat.floor q : ℝ) + 1 := Nat.lt_floor_add_one q
  have hfl_ge2 : 2 ≤ Nat.floor q := (Nat.le_floor_iff (by linarith)).mpr (by norm_num; linarith)
  have hn4 : 4 ≤ n := by omega
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  obtain ⟨hZ, hId⟩ := KnMinusEdge_Z_neg_one n (by omega) q
  rw [TTG.Z_eq] at hZ
  rw [TTG.Z_identify] at hId
  set P := ∏ i ∈ Finset.range (n - 1), (q - (i : ℝ))
  have hP0 : P ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact sub_ne_zero.mpr (hni i)
  have hEq1 : Γ.A q (-1) + q * Γ.B q (-1) = (q - (n : ℝ) + 2) * (P / q) := by
    have : q * (Γ.A q (-1) + q * Γ.B q (-1)) = q * ((q - (n : ℝ) + 2) * (P / q)) := by
      rw [hZ]; field_simp [hq0]
    exact mul_left_cancel₀ hq0 this
  have hEq2 : Γ.A q (-1) + Γ.B q (-1) = P / q := by
    have : q ^ 2 * (Γ.A q (-1) + Γ.B q (-1)) = q ^ 2 * (P / q) := by
      rw [hId]; field_simp [hq0]
    exact mul_left_cancel₀ (pow_ne_zero 2 hq0) this
  have hB : (q - 1) * Γ.B q (-1) = (q - (n : ℝ) + 1) * (P / q) := by linarith
  have hA : (q - 1) * Γ.A q (-1) = ((n : ℝ) - 2) * (P / q) := by
    have : (q - 1) * Γ.A q (-1) = q * (Γ.A q (-1) + Γ.B q (-1)) - (Γ.A q (-1) + q * Γ.B q (-1)) := by ring
    rw [this, hEq1, hEq2]; ring
  have hq_sub_n : -1 < q - (n : ℝ) + 1 ∧ q - (n : ℝ) + 1 < 0 := by
    have hnc : (n : ℝ) = (Nat.floor q : ℝ) + 2 := by push_cast [n]; ring
    have hq_gt : (Nat.floor q : ℝ) < q := lt_of_le_of_ne hfl1 (hni (Nat.floor q)).symm
    constructor <;> linarith
  have hBne : Γ.B q (-1) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hB
    have hprod_ne : (q - (n : ℝ) + 1) * (P / q) ≠ 0 :=
      mul_ne_zero (ne_of_lt hq_sub_n.2) (div_ne_zero hP0 hq0)
    exact hprod_ne hB.symm
  refine ⟨hBne, ?_⟩
  have hratio : Γ.A q (-1) / Γ.B q (-1) = ((n : ℝ) - 2) / (q - (n : ℝ) + 1) := by
    have h1 : (q - 1) * Γ.A q (-1) / ((q - 1) * Γ.B q (-1)) = Γ.A q (-1) / Γ.B q (-1) :=
      mul_div_mul_left _ _ hq1
    rw [← h1, hA, hB, mul_div_mul_right _ _ (div_ne_zero hP0 hq0)]
  rw [hratio, div_lt_iff_of_neg hq_sub_n.2]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    linarith
  nlinarith

lemma regionVII_zero {q v ε : ℝ} (hq2 : 2 < q) (hni : ∀ k : ℕ, q ≠ (k : ℝ))
    (hv1 : -1 < v) (hv0 : v < 0) (hε : 0 < ε) : HasZero q v ε := by
  let n := Nat.floor q + 2
  have hn2 : 2 ≤ n := by omega
  let Γ := KnMinusEdge n hn2
  have hΓG : Γ.Good := KnMinusEdge_good n hn2
  obtain ⟨hBne, hratio⟩ := KnMinusEdge_effWeight_neg_one hq2 hni
  have hcontA : ContinuousAt (fun u => Γ.A q u) (-1) := (Γ.A_B_continuous_v q).1.continuousAt
  have hcontB : ContinuousAt (fun u => Γ.B q u) (-1) := (Γ.A_B_continuous_v q).2.continuousAt
  have hopenB : ∀ᶠ u in nhds (-1 : ℝ), Γ.B q u ≠ 0 := hcontB.eventually_ne hBne
  have hopenR : ∀ᶠ u in nhds (-1 : ℝ), Γ.A q u / Γ.B q u < -2 :=
    (hcontA.div hcontB hBne).eventually (Iio_mem_nhds hratio)
  have htend : Filter.Tendsto (fun k : ℕ => (1 + v) ^ (k + 1) - 1) Filter.atTop (nhds (-1 : ℝ)) := by
    have hpow : Filter.Tendsto (fun k : ℕ => (1 + v) ^ k) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
    have hshift : Filter.Tendsto (fun k : ℕ => (1 + v) ^ (k + 1)) Filter.atTop (nhds 0) :=
      hpow.comp (Filter.tendsto_add_atTop_nat 1)
    simpa using hshift.sub tendsto_const_nhds
  obtain ⟨k, hkB, hkR⟩ := (htend.eventually (hopenB.and hopenR)).exists
  let H := TTG.edge.parPow k
  have hHL : H.Loopless := by
    clear hΓG hBne hratio hcontA hcontB hopenB hopenR htend hkB hkR
    induction k with
    | zero => exact TTG.edge_loopless
    | succ m ih => exact TTG.par_loopless ih TTG.edge_loopless
  have hHB : H.B q v = 1 := by
    rw [(TTG.edge.parPow_A_B k q v).1, (TTG.edge_A_B q v).2, one_pow]
  have hHA : H.A q v = (1 + v) ^ (k + 1) - 1 := by
    have hadd := (TTG.edge.parPow_A_B k q v).2
    rw [(TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2, hHB, add_comm v 1] at hadd
    linarith
  have hHv : H.A q v / H.B q v = (1 + v) ^ (k + 1) - 1 := by rw [hHA, hHB, div_one]
  let F := Γ.subst H
  have hFG : F.Good := TTG.subst_good hΓG.1 hHL (Or.inl hΓG)
  have hFAB := TTG.subst_A_B Γ H q v (by rw [hHB]; exact one_ne_zero)
  rw [hHv, hHB, one_pow, one_mul, one_mul] at hFAB
  have hFB : F.B q v ≠ 0 := by rw [hFAB.2]; exact hkB
  have hFR : F.A q v / F.B q v < -2 := by rw [hFAB.1, hFAB.2]; exact hkR
  exact hasZero_of_good (by linarith) (by linarith) (by linarith) hε F hFG hFB
    (Or.inr (Or.inr ⟨hv1, hv0, hFR⟩))


/-! ### Section 4B: Deletion-contraction for `Fin 10` at `v = -q` and Region IV (`Petersen - e`) -/

def polySub : List ℤ → List ℤ → List ℤ
  | [], [] => []
  | a :: as, [] => a :: as
  | [], b :: bs => (-b) :: polySub [] bs
  | a :: as, b :: bs => (a - b) :: polySub as bs

def polyMulOneSubX (p : List ℤ) : List ℤ :=
  polySub p (0 :: p)

def polyEval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, q => (c : ℝ) + q * polyEval cs q

lemma polyEval_polySub (p1 p2 : List ℤ) (q : ℝ) :
    polyEval (polySub p1 p2) q = polyEval p1 q - polyEval p2 q := by
  induction p1 generalizing p2 with
  | nil =>
    induction p2 with
    | nil => simp [polySub, polyEval]
    | cons b bs ih => simp [polySub, polyEval, ih]; ring
  | cons a as ih =>
    cases p2 with
    | nil => simp [polySub, polyEval]
    | cons b bs => simp [polySub, polyEval, ih bs]; ring

lemma polyEval_polyMulOneSubX (p : List ℤ) (q : ℝ) :
    polyEval (polyMulOneSubX p) q = (1 - q) * polyEval p q := by
  unfold polyMulOneSubX
  rw [polyEval_polySub]
  simp only [polyEval, Int.cast_zero, zero_add]
  ring

def contractEdges (u w : Fin 10) (es : List (Fin 10 × Fin 10)) : List (Fin 10 × Fin 10) :=
  es.map fun p => (if p.1 = w then u else p.1, if p.2 = w then u else p.2)

noncomputable def listZ (es : List (Fin 10 × Fin 10)) (q v : ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin es.length)).powerset,
    q ^ gComp (fun i : Fin es.length => (es.get i).1) (fun i : Fin es.length => (es.get i).2) S *
      v ^ S.card

lemma listZ_equiv {es1 es2 : List (Fin 10 × Fin 10)} (σ : Fin es1.length ≃ Fin es2.length)
    (hσ : ∀ i, es2.get (σ i) = es1.get i) (q v : ℝ) :
    listZ es1 q v = listZ es2 q v := by
  classical
  unfold listZ
  let eSet : Finset (Fin es1.length) ≃ Finset (Fin es2.length) :=
    ⟨fun S => S.map σ.toEmbedding, fun S => S.map σ.symm.toEmbedding,
      fun S => by ext i; simp, fun S => by ext i; simp⟩
  refine Finset.sum_bij (fun S _ => eSet S)
    (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun _ _ _ _ h => eSet.injective h)
    (fun S _ => ⟨eSet.symm S, Finset.mem_powerset.mpr (Finset.subset_univ _), eSet.apply_symm_apply S⟩)
    (fun S _ => ?_)
  have hcard : S.card = (eSet S).card := (Finset.card_map _).symm
  have hgraph : edgeGraph (fun i : Fin es1.length => (es1.get i).1)
      (fun i : Fin es1.length => (es1.get i).2) S =
      edgeGraph (fun i : Fin es2.length => (es2.get i).1)
      (fun i : Fin es2.length => (es2.get i).2) (eSet S) := by
    ext x y
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨i, hi, heq⟩, hne⟩
      exact ⟨⟨σ i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by rw [hσ i]; exact heq⟩, hne⟩
    · rintro ⟨⟨j, hj, heq⟩, hne⟩
      rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
      refine ⟨⟨i, hi, ?_⟩, hne⟩
      have h1 := hσ i
      simpa only [Equiv.coe_toEmbedding, h1] using heq
  rw [hcard, gComp, gComp, hgraph]

lemma listZ_flip_head (u w : Fin 10) (rest : List (Fin 10 × Fin 10)) (q v : ℝ) :
    listZ ((u, w) :: rest) q v = listZ ((w, u) :: rest) q v := by
  classical
  unfold listZ
  apply Finset.sum_congr rfl
  intro S _
  have hgraph : edgeGraph (fun i : Fin ((u, w) :: rest).length => (((u, w) :: rest).get i).1)
      (fun i : Fin ((u, w) :: rest).length => (((u, w) :: rest).get i).2) S =
      edgeGraph (fun i : Fin ((w, u) :: rest).length => (((w, u) :: rest).get i).1)
      (fun i : Fin ((w, u) :: rest).length => (((w, u) :: rest).get i).2) S := by
    ext x y
    simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨⟨i, hi, heq⟩, hne⟩ <;> refine ⟨⟨i, hi, ?_⟩, hne⟩
    · cases i using Fin.cases with
      | zero => simpa [Sym2.eq_swap] using heq
      | succ j => exact heq
    · cases i using Fin.cases with
      | zero => simpa [Sym2.eq_swap] using heq
      | succ j => exact heq
  rw [gComp, gComp, hgraph]

def splitAtEdge : List (Fin 10 × Fin 10) → ℕ → Option ((Fin 10 × Fin 10) × List (Fin 10 × Fin 10))
  | [], _ => none
  | e :: rest, 0 => some (e, rest)
  | e :: rest, n + 1 =>
    match splitAtEdge rest n with
    | none => none
    | some (e', rest') => some (e', e :: rest')

lemma splitAtEdge_equiv : ∀ (es : List (Fin 10 × Fin 10)) (idx : ℕ) (e : Fin 10 × Fin 10)
    (rest : List (Fin 10 × Fin 10)),
    splitAtEdge es idx = some (e, rest) →
    rest.length + 1 = es.length ∧
    ∃ σ : Fin es.length ≃ Fin (e :: rest).length, ∀ i, (e :: rest).get (σ i) = es.get i := by
  intro es
  induction es with
  | nil => intro idx e rest h; simp [splitAtEdge] at h
  | cons hd tl ih =>
    intro idx e rest h
    cases idx with
    | zero =>
      simp only [splitAtEdge, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, Equiv.refl _, fun _ => rfl⟩
    | succ n =>
      simp only [splitAtEdge] at h
      cases hsp : splitAtEdge tl n with
      | none => rw [hsp] at h; cases h
      | some p =>
        rw [hsp] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rcases ih n p.1 p.2 hsp with ⟨hlen, σ', hσ'⟩
        refine ⟨by simp only [List.length_cons] at hlen ⊢; omega, ?_⟩
        -- Lift σ' : Fin tl.length ≃ Fin (p.1 :: p.2).length to hd :: tl ≃ hd :: p.1 :: p.2, then swap 0 and 1
        let lift0 : Fin (hd :: tl).length ≃ Fin (hd :: p.1 :: p.2).length :=
          { toFun := Fin.cases 0 (fun j => (σ' j).succ)
            invFun := Fin.cases 0 (fun j => (σ'.symm j).succ)
            left_inv := fun i => by cases i using Fin.cases <;> simp
            right_inv := fun i => by cases i using Fin.cases <;> simp }
        let sw : Fin (hd :: p.1 :: p.2).length ≃ Fin (p.1 :: hd :: p.2).length :=
          Equiv.swap (0 : Fin (hd :: p.1 :: p.2).length) (1 : Fin (hd :: p.1 :: p.2).length)
        refine ⟨lift0.trans sw, fun i => ?_⟩
        cases i using Fin.cases with
        | zero =>
          simp only [Equiv.trans_apply, lift0, sw, Equiv.coe_fn_mk, Fin.cases_zero,
            Equiv.swap_apply_left]
          rfl
        | succ j =>
          simp only [Equiv.trans_apply, lift0, sw, Equiv.coe_fn_mk, Fin.cases_succ]
          have hσj := hσ' j
          cases hkj : σ' j using Fin.cases with
          | zero =>
            have h1 : (0 : Fin (p.1 :: p.2).length).succ = (1 : Fin (hd :: p.1 :: p.2).length) := rfl
            rw [h1, Equiv.swap_apply_right]
            simpa [hkj] using hσj
          | succ m =>
            have hne0 : (Fin.succ (Fin.succ m) : Fin (hd :: p.1 :: p.2).length) ≠ 0 := Fin.succ_ne_zero _
            have hne1 : (Fin.succ (Fin.succ m) : Fin (hd :: p.1 :: p.2).length) ≠ 1 := by
              intro heq; have := congrArg Fin.val heq; simp at this
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
            simpa [hkj] using hσj

lemma listZ_nil (q v : ℝ) : listZ [] q v = q ^ 10 := by
  classical
  unfold listZ
  have hpow : (Finset.univ : Finset (Fin ([] : List (Fin 10 × Fin 10)).length)).powerset = {∅} := by
    ext S
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_singleton, true_iff]
    ext i; exact Fin.elim0 i
  rw [hpow, Finset.sum_singleton, gComp_empty, Fintype.card_fin, Finset.card_empty, pow_zero, mul_one]

lemma listZ_cons_split (e : Fin 10 × Fin 10) (rest : List (Fin 10 × Fin 10)) (q v : ℝ) :
    let a0 := fun i : Fin (e :: rest).length => ((e :: rest).get i).1
    let b0 := fun i : Fin (e :: rest).length => ((e :: rest).get i).2
    listZ (e :: rest) q v =
      listZ rest q v +
      v * ∑ S ∈ (Finset.univ : Finset (Fin rest.length)).powerset,
        q ^ gComp a0 b0 (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) * v ^ S.card := by
  classical
  intro a0 b0
  unfold listZ
  set f : Finset (Fin (e :: rest).length) → ℝ := fun T => q ^ gComp a0 b0 T * v ^ T.card
  change (∑ T ∈ (Finset.univ : Finset (Fin (e :: rest).length)).powerset, f T) = _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun T => (0 : Fin (e :: rest).length) ∉ T)]
  congr 1
  · symm
    refine Finset.sum_bij (fun S _ => S.map ⟨Fin.succ, Fin.succ_injective _⟩) ?_ ?_ ?_ ?_
    · intro S _
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      rintro ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
    · intro S1 _ S2 _ heq
      ext j
      have := Finset.ext_iff.mp heq j.succ
      simpa only [Finset.mem_map, Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right] using this
    · intro T hT
      have h0 : (0 : Fin (e :: rest).length) ∉ T := (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun j : Fin rest.length => j.succ ∈ T),
        Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext i
      cases i using Fin.cases with
      | zero =>
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ,
          true_and, h0, iff_false]
        rintro ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
      | succ j =>
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ,
          true_and, Fin.succ_inj, exists_eq_right]
    · intro S _
      have hcard : (S.map ⟨Fin.succ, Fin.succ_injective _⟩).card = S.card := Finset.card_map _
      have hgraph : edgeGraph a0 b0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩) =
          edgeGraph (fun i : Fin rest.length => (rest.get i).1)
            (fun i : Fin rest.length => (rest.get i).2) S := by
        ext x y
        simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨i, ⟨j, hj, rfl⟩, heq⟩, hne⟩; exact ⟨⟨j, hj, heq⟩, hne⟩
        · rintro ⟨⟨j, hj, heq⟩, hne⟩; exact ⟨⟨j.succ, ⟨j, hj, rfl⟩, heq⟩, hne⟩
      simp only [f, hcard, gComp, hgraph]
  · symm
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun S _ => insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) ?_ ?_ ?_ ?_
    · intro S _
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_insert, not_not, true_or]
    · intro S1 _ S2 _ heq
      ext j
      have := Finset.ext_iff.mp heq j.succ
      simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
        Function.Embedding.coeFn_mk, Fin.succ_inj, exists_eq_right] at this
      exact this
    · intro T hT
      have h0 : (0 : Fin (e :: rest).length) ∈ T := not_not.mp (Finset.mem_filter.mp hT).2
      refine ⟨Finset.univ.filter (fun j : Fin rest.length => j.succ ∈ T),
        Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
      ext i
      cases i using Fin.cases with
      | zero => simp [h0]
      | succ j =>
        simp only [Finset.mem_insert, Fin.succ_ne_zero, false_or, Finset.mem_map,
          Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_inj,
          exists_eq_right]
    · intro S _
      have h0not : (0 : Fin (e :: rest).length) ∉ S.map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
        rintro ⟨j, _, hj⟩; exact Fin.succ_ne_zero j hj
      have hcard : (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)).card = S.card + 1 := by
        rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
      simp only [f, hcard, pow_succ]
      ring

lemma listZ_cons_loop (u : Fin 10) (rest : List (Fin 10 × Fin 10)) (q : ℝ) :
    listZ ((u, u) :: rest) q (-q) = (1 - q) * listZ rest q (-q) := by
  classical
  have hsp := listZ_cons_split (u, u) rest q (-q)
  dsimp only at hsp
  rw [hsp]
  have hsum : (∑ S ∈ (Finset.univ : Finset (Fin rest.length)).powerset,
      q ^ gComp (fun i : Fin ((u, u) :: rest).length => (((u, u) :: rest).get i).1)
        (fun i : Fin ((u, u) :: rest).length => (((u, u) :: rest).get i).2)
        (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) * (-q) ^ S.card) =
      listZ rest q (-q) := by
    unfold listZ
    apply Finset.sum_congr rfl
    intro S _
    have hgraph : edgeGraph (fun i : Fin ((u, u) :: rest).length => (((u, u) :: rest).get i).1)
        (fun i : Fin ((u, u) :: rest).length => (((u, u) :: rest).get i).2)
        (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) =
        edgeGraph (fun i : Fin rest.length => (rest.get i).1)
          (fun i : Fin rest.length => (rest.get i).2) S := by
      ext x y
      simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨i, rfl | ⟨j, hj, rfl⟩, heq⟩, hne⟩
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hne
        · exact ⟨⟨j, hj, heq⟩, hne⟩
      · rintro ⟨⟨j, hj, heq⟩, hne⟩
        exact ⟨⟨j.succ, Or.inr ⟨j, hj, rfl⟩, heq⟩, hne⟩
    rw [gComp, gComp, hgraph]
  rw [hsum]; ring

lemma listZ_cons_nonloop {u w : Fin 10} (h : u ≠ w) (rest : List (Fin 10 × Fin 10)) (q : ℝ) :
    listZ ((u, w) :: rest) q (-q) = listZ rest q (-q) - listZ (contractEdges u w rest) q (-q) := by
  classical
  have hsp := listZ_cons_split (u, w) rest q (-q)
  dsimp only at hsp
  rw [hsp]
  set a0 := fun i : Fin ((u, w) :: rest).length => (((u, w) :: rest).get i).1
  set b0 := fun i : Fin ((u, w) :: rest).length => (((u, w) :: rest).get i).2
  set ar := fun i : Fin rest.length => (rest.get i).1
  set br := fun i : Fin rest.length => (rest.get i).2
  set ac := fun i : Fin (contractEdges u w rest).length => ((contractEdges u w rest).get i).1
  set bc := fun i : Fin (contractEdges u w rest).length => ((contractEdges u w rest).get i).2
  have hlen : (contractEdges u w rest).length = rest.length := List.length_map _
  have hterm : ∀ S : Finset (Fin rest.length),
      gComp a0 b0 (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) + 1 =
      gComp (fun i : Fin rest.length => if ar i = w then u else ar i)
        (fun i : Fin rest.length => if br i = w then u else br i) S := by
    intro S
    have hins := gComp_insert_eq a0 b0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩) 0
    have hgraph : edgeGraph a0 b0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩) = edgeGraph ar br S := by
      ext x y
      simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨⟨i, ⟨j, hj, rfl⟩, heq⟩, hne⟩; exact ⟨⟨j, hj, heq⟩, hne⟩
      · rintro ⟨⟨j, hj, heq⟩, hne⟩; exact ⟨⟨j.succ, ⟨j, hj, rfl⟩, heq⟩, hne⟩
    have hgc0 : gComp a0 b0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩) = gComp ar br S := by
      rw [gComp, gComp, hgraph]
    have hcon := gComp_contract_eq ar br u w h S
    have hge1 : 1 ≤ gComp ar br S := by
      rw [gComp, Nat.card_eq_fintype_card]
      have := Fintype.card_pos_iff.mpr ⟨(edgeGraph ar br S).connectedComponentMk u⟩
      omega
    have ha00 : a0 0 = u := rfl
    have hb00 : b0 0 = w := rfl
    rw [ha00, hb00, hgraph, hgc0] at hins
    change gComp (fun i : Fin rest.length => if ar i = w then u else ar i)
      (fun i : Fin rest.length => if br i = w then u else br i) S = _ at hcon
    by_cases hr : (edgeGraph ar br S).Reachable u w
    · rw [if_pos hr] at hins hcon; omega
    · rw [if_neg hr] at hins hcon
      have hge2 : 2 ≤ gComp ar br S := by
        have hne : (edgeGraph ar br S).connectedComponentMk u ≠
            (edgeGraph ar br S).connectedComponentMk w :=
          fun heq => hr (SimpleGraph.ConnectedComponent.exact heq)
        have := Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
        rw [gComp, Nat.card_eq_fintype_card]; omega
      omega
  have hsum : (-q) * (∑ S ∈ (Finset.univ : Finset (Fin rest.length)).powerset,
      q ^ gComp a0 b0 (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) * (-q) ^ S.card) =
      - listZ (contractEdges u w rest) q (-q) := by
    rw [neg_mul, Finset.mul_sum]
    congr 1
    unfold listZ
    let eFin : Fin rest.length ≃ Fin (contractEdges u w rest).length :=
      ⟨fun i => ⟨i.1, by rw [hlen]; exact i.2⟩,
       fun i => ⟨i.1, by rw [← hlen]; exact i.2⟩,
       fun _ => rfl, fun _ => rfl⟩
    let eSet : Finset (Fin rest.length) ≃ Finset (Fin (contractEdges u w rest).length) :=
      ⟨fun S => S.map eFin.toEmbedding, fun S => S.map eFin.symm.toEmbedding,
        fun S => by ext i; simp, fun S => by ext i; simp⟩
    refine Finset.sum_bij (fun S _ => eSet S)
      (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun _ _ _ _ h => eSet.injective h)
      (fun S _ => ⟨eSet.symm S, Finset.mem_powerset.mpr (Finset.subset_univ _), eSet.apply_symm_apply S⟩)
      (fun S _ => ?_)
    have hcard : S.card = (eSet S).card := (Finset.card_map _).symm
    have hgc : gComp (fun i : Fin rest.length => if ar i = w then u else ar i)
        (fun i : Fin rest.length => if br i = w then u else br i) S =
        gComp ac bc (eSet S) := by
      have hgraph : edgeGraph (fun i : Fin rest.length => if ar i = w then u else ar i)
          (fun i : Fin rest.length => if br i = w then u else br i) S =
          edgeGraph ac bc (eSet S) := by
        have hget : ∀ i : Fin rest.length,
            ac (eFin i) = (if ar i = w then u else ar i) ∧
            bc (eFin i) = (if br i = w then u else br i) := fun i => by
          have h1 : (contractEdges u w rest).get (eFin i) =
              (if (rest.get i).1 = w then u else (rest.get i).1,
               if (rest.get i).2 = w then u else (rest.get i).2) := by
            simp only [contractEdges, List.get_eq_getElem, List.getElem_map]; rfl
          exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
        ext x y
        simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨i, hi, heq⟩, hne⟩
          refine ⟨⟨eFin i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩, hne⟩
          rw [(hget i).1, (hget i).2]; exact heq
        · rintro ⟨⟨j, hj, heq⟩, hne⟩
          rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
          refine ⟨⟨i, hi, ?_⟩, hne⟩
          change s(x, y) = s(ac (eFin i), bc (eFin i)) at heq
          rwa [(hget i).1, (hget i).2] at heq
      rw [gComp, gComp, hgraph]
    have hpow : q * q ^ gComp a0 b0 (insert 0 (S.map ⟨Fin.succ, Fin.succ_injective _⟩)) =
        q ^ gComp ac bc (eSet S) := by
      rw [← pow_succ', hterm S, hgc]
    rw [← mul_assoc, hpow, hcard]
  linarith

lemma contractEdges_eq_self {u w : Fin 10} {rest : List (Fin 10 × Fin 10)}
    (hw : ∀ p ∈ rest, p.1 ≠ w ∧ p.2 ≠ w) :
    contractEdges u w rest = rest := by
  induction rest with
  | nil => rfl
  | cons p ps ih =>
    have hp := hw p (List.mem_cons_self ..)
    have hps : ∀ r ∈ ps, r.1 ≠ w ∧ r.2 ≠ w := fun r hr => hw r (List.mem_cons_of_mem p hr)
    simp only [contractEdges, List.map_cons, if_neg hp.1, if_neg hp.2, Prod.mk.eta]
    exact congrArg (List.cons p) (ih hps)

lemma listZ_cons_bridge_right {u w : Fin 10} (h : u ≠ w) {rest : List (Fin 10 × Fin 10)}
    (hw : ∀ p ∈ rest, p.1 ≠ w ∧ p.2 ≠ w) (q : ℝ) :
    listZ ((u, w) :: rest) q (-q) = 0 := by
  rw [listZ_cons_nonloop h, contractEdges_eq_self hw, sub_self]

lemma listZ_cons_bridge_left {u w : Fin 10} (h : u ≠ w) {rest : List (Fin 10 × Fin 10)}
    (hu : ∀ p ∈ rest, p.1 ≠ u ∧ p.2 ≠ u) (q : ℝ) :
    listZ ((u, w) :: rest) q (-q) = 0 := by
  rw [listZ_flip_head, listZ_cons_bridge_right h.symm hu]

def degInList (v : Fin 10) (es : List (Fin 10 × Fin 10)) : ℕ :=
  es.foldl (fun acc p => acc + (if p.1 == v then 1 else 0) + (if p.2 == v then 1 else 0)) 0

def findLoopIdxAux : List (Fin 10 × Fin 10) → ℕ → Option ℕ
  | [], _ => none
  | (u, w) :: rest, i => if u == w then some i else findLoopIdxAux rest (i + 1)

def findBridgeIdxAux (allEs : List (Fin 10 × Fin 10)) : List (Fin 10 × Fin 10) → ℕ → Option ℕ
  | [], _ => none
  | (u, w) :: rest, i =>
    if degInList u allEs == 1 || degInList w allEs == 1 then some i
    else findBridgeIdxAux allEs rest (i + 1)

def bestEdgeIdxAux (allEs : List (Fin 10 × Fin 10)) :
    List (Fin 10 × Fin 10) → ℕ → ℕ → ℕ → ℕ
  | [], _, bestIdx, _ => bestIdx
  | (u, w) :: rest, i, bestIdx, bestScore =>
    let sc := min (degInList u allEs) (degInList w allEs)
    if sc < bestScore then bestEdgeIdxAux allEs rest (i + 1) i sc
    else bestEdgeIdxAux allEs rest (i + 1) bestIdx bestScore

def evalDC : ℕ → List (Fin 10 × Fin 10) → List ℤ
  | 0, _ => [1]
  | fuel + 1, es =>
    match es with
    | [] => [1]
    | e0 :: rest0 =>
      match findLoopIdxAux es 0 with
      | some idx =>
        match splitAtEdge es idx with
        | some ((u, w), rest) =>
          if u = w then polyMulOneSubX (evalDC fuel rest)
          else polySub (evalDC fuel rest) (evalDC fuel (contractEdges u w rest))
        | none =>
          if e0.1 = e0.2 then polyMulOneSubX (evalDC fuel rest0)
          else polySub (evalDC fuel rest0) (evalDC fuel (contractEdges e0.1 e0.2 rest0))
      | none =>
        match findBridgeIdxAux es es 0 with
        | some idx =>
          match splitAtEdge es idx with
          | some ((u, w), rest) =>
            if u ≠ w ∧ (rest.all (fun p => p.1 != w && p.2 != w) ||
                rest.all (fun p => p.1 != u && p.2 != u)) then []
            else if u = w then polyMulOneSubX (evalDC fuel rest)
            else polySub (evalDC fuel rest) (evalDC fuel (contractEdges u w rest))
          | none =>
            if e0.1 = e0.2 then polyMulOneSubX (evalDC fuel rest0)
            else polySub (evalDC fuel rest0) (evalDC fuel (contractEdges e0.1 e0.2 rest0))
        | none =>
          let idx := bestEdgeIdxAux es es 0 0 100
          match splitAtEdge es idx with
          | some ((u, w), rest) =>
            if u = w then polyMulOneSubX (evalDC fuel rest)
            else polySub (evalDC fuel rest) (evalDC fuel (contractEdges u w rest))
          | none =>
            if e0.1 = e0.2 then polyMulOneSubX (evalDC fuel rest0)
            else polySub (evalDC fuel rest0) (evalDC fuel (contractEdges e0.1 e0.2 rest0))

lemma evalDC_sound (q : ℝ) : ∀ (fuel : ℕ) (es : List (Fin 10 × Fin 10)),
    es.length ≤ fuel → listZ es q (-q) = q ^ 10 * polyEval (evalDC fuel es) q := by
  intro fuel
  induction fuel with
  | zero =>
    intro es hlen
    cases es with
    | nil => simp [evalDC, polyEval, listZ_nil]
    | cons _ _ => simp at hlen
  | succ fuel ih =>
    intro es hlen
    cases es with
    | nil => simp [evalDC, polyEval, listZ_nil]
    | cons e0 rest0 =>
      have hstep : ∀ (u w : Fin 10) (rest : List (Fin 10 × Fin 10)),
          rest.length ≤ fuel →
          listZ ((u, w) :: rest) q (-q) =
            q ^ 10 * polyEval (if u = w then polyMulOneSubX (evalDC fuel rest)
              else polySub (evalDC fuel rest) (evalDC fuel (contractEdges u w rest))) q := by
        intro u w rest hrl
        by_cases huw : u = w
        · subst huw
          rw [if_pos rfl, polyEval_polyMulOneSubX, listZ_cons_loop, ih rest hrl]; ring
        · rw [if_neg huw, polyEval_polySub, listZ_cons_nonloop huw, ih rest hrl,
            ih (contractEdges u w rest) (by rw [contractEdges, List.length_map]; exact hrl)]
          ring
      have hrl0 : rest0.length ≤ fuel := by simp at hlen; omega
      simp only [evalDC]
      cases findLoopIdxAux (e0 :: rest0) 0 with
      | some idx =>
        dsimp only
        cases hsp : splitAtEdge (e0 :: rest0) idx with
        | none => dsimp only; exact hstep e0.1 e0.2 rest0 hrl0
        | some p =>
          dsimp only
          rcases p with ⟨⟨u, w⟩, rest⟩
          rcases splitAtEdge_equiv (e0 :: rest0) idx (u, w) rest hsp with ⟨hprl, σ, hσ⟩
          rw [listZ_equiv σ hσ]
          exact hstep u w rest (by omega)
      | none =>
        dsimp only
        cases findBridgeIdxAux (e0 :: rest0) (e0 :: rest0) 0 with
        | some idx =>
          dsimp only
          cases hsp : splitAtEdge (e0 :: rest0) idx with
          | none => dsimp only; exact hstep e0.1 e0.2 rest0 hrl0
          | some p =>
            dsimp only
            rcases p with ⟨⟨u, w⟩, rest⟩
            rcases splitAtEdge_equiv (e0 :: rest0) idx (u, w) rest hsp with ⟨hprl, σ, hσ⟩
            rw [listZ_equiv σ hσ]
            by_cases hbr : u ≠ w ∧ (rest.all (fun p => p.1 != w && p.2 != w) ||
                rest.all (fun p => p.1 != u && p.2 != u)) = true
            · rw [if_pos hbr, polyEval, mul_zero]
              rcases hbr with ⟨huw, hor⟩
              rcases Bool.or_eq_true_iff.mp hor with hw | hu
              · refine listZ_cons_bridge_right huw (fun r hr => ?_) q
                have h1 := List.all_eq_true.mp hw r hr
                simp only [Bool.and_eq_true, bne_iff_ne] at h1
                exact h1
              · refine listZ_cons_bridge_left huw (fun r hr => ?_) q
                have h1 := List.all_eq_true.mp hu r hr
                simp only [Bool.and_eq_true, bne_iff_ne] at h1
                exact h1
            · rw [if_neg hbr]
              exact hstep u w rest (by omega)
        | none =>
          dsimp only
          cases hsp : splitAtEdge (e0 :: rest0) (bestEdgeIdxAux (e0 :: rest0) (e0 :: rest0) 0 0 100) with
          | none => dsimp only; exact hstep e0.1 e0.2 rest0 hrl0
          | some p =>
            dsimp only
            rcases p with ⟨⟨u, w⟩, rest⟩
            rcases splitAtEdge_equiv (e0 :: rest0) _ (u, w) rest hsp with ⟨hprl, σ, hσ⟩
            rw [listZ_equiv σ hσ]
            exact hstep u w rest (by omega)

def petersenMinusEdges : List (Fin 10 × Fin 10) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
   (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
   (0, 5), (1, 6), (2, 7), (3, 8)]

lemma evalDC_petersenMinus :
    evalDC 14 petersenMinusEdges = [-66, 157, -138, 58, -12, 1] := by
  decide +kernel

lemma evalDC_petersenContract :
    evalDC 14 (contractEdges 4 9 petersenMinusEdges) = [174, -463, 486, -267, 83, -14, 1] := by
  decide +kernel

def petersenMinusEdge : TTG where
  V := Fin 10
  E := Fin petersenMinusEdges.length
  a i := (petersenMinusEdges.get i).1
  b i := (petersenMinusEdges.get i).2
  x := 4
  y := 9
  hxy := by decide

lemma petersenMinusEdge_good : petersenMinusEdge.Good := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

lemma petersenMinusEdge_Z_neg_q (q : ℝ) :
    petersenMinusEdge.Z q (-q) =
      q ^ 10 * ((q - 1) * (q - 2) * (q - 3) * (q ^ 2 - 6 * q + 11)) ∧
    petersenMinusEdge.identify.Z q (-q) =
      q ^ 10 * ((q - 1) * (q - 2) * (q - 3) * (q ^ 2 - 6 * q + 11) +
        (q - 1) * (q - 2) * (q - 3) * (q - 4) * (q ^ 2 - 5 * q + 10)) := by
  constructor
  · have h1 : petersenMinusEdge.Z q (-q) = listZ petersenMinusEdges q (-q) := rfl
    rw [h1, evalDC_sound q 14 petersenMinusEdges (by decide), evalDC_petersenMinus]
    simp only [polyEval, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    ring
  · have h2 : petersenMinusEdge.identify.Z q (-q) =
        listZ (contractEdges 4 9 petersenMinusEdges) q (-q) := by
      classical
      unfold TTG.Z listZ
      have hlen : (contractEdges 4 9 petersenMinusEdges).length = petersenMinusEdges.length :=
        List.length_map _
      let eFin : Fin petersenMinusEdges.length ≃ Fin (contractEdges 4 9 petersenMinusEdges).length :=
        ⟨fun i => ⟨i.1, by rw [hlen]; exact i.2⟩,
         fun i => ⟨i.1, by rw [← hlen]; exact i.2⟩,
         fun _ => rfl, fun _ => rfl⟩
      let eSet : Finset (Fin petersenMinusEdges.length) ≃
          Finset (Fin (contractEdges 4 9 petersenMinusEdges).length) :=
        ⟨fun S => S.map eFin.toEmbedding, fun S => S.map eFin.symm.toEmbedding,
          fun S => by ext i; simp, fun S => by ext i; simp⟩
      refine Finset.sum_bij (fun S _ => eSet S)
        (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
        (fun _ _ _ _ h => eSet.injective h)
        (fun S _ => ⟨eSet.symm S, Finset.mem_powerset.mpr (Finset.subset_univ _), eSet.apply_symm_apply S⟩)
        (fun S _ => ?_)
      have hcard : S.card = (eSet S).card := (Finset.card_map _).symm
      have hget : ∀ i : Fin petersenMinusEdges.length,
          ((contractEdges 4 9 petersenMinusEdges).get (eFin i)).1 = petersenMinusEdge.identify.a i ∧
          ((contractEdges 4 9 petersenMinusEdges).get (eFin i)).2 = petersenMinusEdge.identify.b i := fun i => by
        have h1 : (contractEdges 4 9 petersenMinusEdges).get (eFin i) =
            (if (petersenMinusEdges.get i).1 = 9 then 4 else (petersenMinusEdges.get i).1,
             if (petersenMinusEdges.get i).2 = 9 then 4 else (petersenMinusEdges.get i).2) := by
          simp only [contractEdges, List.get_eq_getElem, List.getElem_map]; rfl
        exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
      have hgraph : edgeGraph petersenMinusEdge.identify.a petersenMinusEdge.identify.b S =
          edgeGraph (fun i : Fin (contractEdges 4 9 petersenMinusEdges).length =>
            ((contractEdges 4 9 petersenMinusEdges).get i).1)
          (fun i : Fin (contractEdges 4 9 petersenMinusEdges).length =>
            ((contractEdges 4 9 petersenMinusEdges).get i).2) (eSet S) := by
        ext x y
        simp only [edgeGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨i, hi, heq⟩, hne⟩
          refine ⟨⟨eFin i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩, hne⟩
          rw [(hget i).1, (hget i).2]; exact heq
        · rintro ⟨⟨j, hj, heq⟩, hne⟩
          rcases Finset.mem_map.mp hj with ⟨i, hi, rfl⟩
          refine ⟨⟨i, hi, ?_⟩, hne⟩
          change s(x, y) = s(((contractEdges 4 9 petersenMinusEdges).get (eFin i)).1,
            ((contractEdges 4 9 petersenMinusEdges).get (eFin i)).2) at heq
          rwa [(hget i).1, (hget i).2] at heq
      rw [hcard, gComp, gComp, hgraph]; rfl
    rw [h2, evalDC_sound q 14 (contractEdges 4 9 petersenMinusEdges) (by decide),
      evalDC_petersenContract]
    simp only [polyEval, Int.cast_neg, Int.cast_ofNat, Int.cast_one]
    ring

lemma petersenMinusEdge_effWeight {q : ℝ} (hq2 : 2 < q) (hq4 : q < 4) (hq3 : q ≠ 3) :
    petersenMinusEdge.B q (-q) ≠ 0 ∧
    -q < petersenMinusEdge.A q (-q) / petersenMinusEdge.B q (-q) ∧
    petersenMinusEdge.A q (-q) / petersenMinusEdge.B q (-q) < 0 := by
  let Γ := petersenMinusEdge
  obtain ⟨hZ, hId⟩ := petersenMinusEdge_Z_neg_q q
  rw [TTG.Z_eq] at hZ
  rw [TTG.Z_identify] at hId
  set f1 := (q - 1) * (q - 2) * (q - 3) * (q ^ 2 - 6 * q + 11)
  set FP := -((q - 1) * (q - 2) * (q - 3) * (q - 4) * (q ^ 2 - 5 * q + 10))
  have hq0 : q ≠ 0 := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hEq1 : Γ.A q (-q) + q * Γ.B q (-q) = q ^ 9 * f1 := by
    have : q * (Γ.A q (-q) + q * Γ.B q (-q)) = q * (q ^ 9 * f1) := by
      rw [hZ]; ring
    exact mul_left_cancel₀ hq0 this
  have hEq2 : Γ.A q (-q) + Γ.B q (-q) = q ^ 8 * (f1 - FP) := by
    have : q ^ 2 * (Γ.A q (-q) + Γ.B q (-q)) = q ^ 2 * (q ^ 8 * (f1 - FP)) := by
      rw [hId]; simp only [f1, FP]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hq0) this
  have hA : (q - 1) * Γ.A q (-q) = -(q ^ 9 * FP) := by
    have : (q - 1) * Γ.A q (-q) = q * (Γ.A q (-q) + Γ.B q (-q)) - (Γ.A q (-q) + q * Γ.B q (-q)) := by ring
    rw [this, hEq1, hEq2]; ring
  have hq9 : 0 < q ^ 9 := pow_pos (by linarith) 9
  have hquad1 : 0 < q ^ 2 - 6 * q + 11 := by nlinarith
  have hquad2 : 0 < q ^ 2 - 5 * q + 10 := by nlinarith
  rcases lt_or_gt_of_ne hq3 with hlt3 | hgt3
  · have hf1 : f1 < 0 := by
      have h12 : 0 < (q - 1) * (q - 2) := mul_pos (by linarith) (by linarith)
      have h123 : (q - 1) * (q - 2) * (q - 3) < 0 := mul_neg_of_pos_of_neg h12 (by linarith)
      exact mul_neg_of_neg_of_pos h123 hquad1
    have hFP : FP < 0 := by
      have h12 : 0 < (q - 1) * (q - 2) := mul_pos (by linarith) (by linarith)
      have h34 : 0 < (q - 3) * (q - 4) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      have hpos : 0 < (q - 1) * (q - 2) * (q - 3) * (q - 4) * (q ^ 2 - 5 * q + 10) := by
        have : (q - 1) * (q - 2) * (q - 3) * (q - 4) =
            ((q - 1) * (q - 2)) * ((q - 3) * (q - 4)) := by ring
        rw [this]; exact mul_pos (mul_pos h12 h34) hquad2
      linarith
    have hApos : 0 < Γ.A q (-q) := by nlinarith
    have hsum_neg : Γ.A q (-q) + q * Γ.B q (-q) < 0 := by nlinarith
    have hBneg : Γ.B q (-q) < 0 := by nlinarith
    refine ⟨ne_of_lt hBneg, ?_, div_neg_of_pos_of_neg hApos hBneg⟩
    rw [lt_div_iff_of_neg hBneg]; linarith
  · have hf1 : 0 < f1 := by
      have h12 : 0 < (q - 1) * (q - 2) := mul_pos (by linarith) (by linarith)
      have h123 : 0 < (q - 1) * (q - 2) * (q - 3) := mul_pos h12 (by linarith)
      exact mul_pos h123 hquad1
    have hFP : 0 < FP := by
      have h12 : 0 < (q - 1) * (q - 2) := mul_pos (by linarith) (by linarith)
      have h123 : 0 < (q - 1) * (q - 2) * (q - 3) := mul_pos h12 (by linarith)
      have hneg : (q - 1) * (q - 2) * (q - 3) * (q - 4) * (q ^ 2 - 5 * q + 10) < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h123 (by linarith)) hquad2
      linarith
    have hAneg : Γ.A q (-q) < 0 := by nlinarith
    have hsum_pos : 0 < Γ.A q (-q) + q * Γ.B q (-q) := by nlinarith
    have hBpos : 0 < Γ.B q (-q) := by nlinarith
    refine ⟨ne_of_gt hBpos, ?_, div_neg_of_neg_of_pos hAneg hBpos⟩
    rw [lt_div_iff₀ hBpos]; linarith

lemma TTG.serPow_loopless {F : TTG} (hL : F.Loopless) (k : ℕ) : (F.serPow k).Loopless := by
  induction k with
  | zero => exact hL
  | succ m ih => exact (TTG.ser_good ih hL).1

lemma TTG.serPow_ratio (F : TTG) (k : ℕ) (q v : ℝ) (hA : F.A q v ≠ 0) :
    (F.serPow k).A q v ≠ 0 ∧
    1 + q * ((F.serPow k).B q v / (F.serPow k).A q v) =
      (1 + q / (F.A q v / F.B q v)) ^ (k + 1) := by
  have hAB := F.serPow_A_B k q v
  have hAk : (F.serPow k).A q v ≠ 0 := by rw [hAB.1]; exact pow_ne_zero _ hA
  refine ⟨hAk, ?_⟩
  have h1 : 1 + q * ((F.serPow k).B q v / (F.serPow k).A q v) =
      ((F.serPow k).A q v + q * (F.serPow k).B q v) / (F.serPow k).A q v := by
    field_simp [hAk]
  rw [h1, hAB.2, hAB.1, ← div_pow]
  congr 1
  field_simp [hA]

lemma lem_GJ7_ttg {F : TTG} (hFL : F.Loopless) {q v : ℝ} (hq2 : 2 < q)
    (hFB : F.B q v ≠ 0) (hv1 : -q < F.A q v / F.B q v) (hv2 : F.A q v / F.B q v < -2) :
    ∃ s : ℕ, (((F.par F).serPow s).ser F).Good ∧
      (((F.par F).serPow s).ser F).B q v ≠ 0 ∧
      -1 < (((F.par F).serPow s).ser F).A q v / (((F.par F).serPow s).ser F).B q v ∧
      (((F.par F).serPow s).ser F).A q v / (((F.par F).serPow s).ser F).B q v < 0 := by
  set vF := F.A q v / F.B q v
  have hFA : F.A q v ≠ 0 := by
    intro h0; simp only [vF, h0, zero_div] at hv2; linarith
  let H := F.par F
  have hHL : H.Loopless := TTG.par_loopless hFL hFL
  have hHB : H.B q v = F.B q v ^ 2 := by rw [(F.par_A_B F q v).2]; ring
  have hHBne : H.B q v ≠ 0 := by rw [hHB]; exact pow_ne_zero 2 hFB
  have hHv : H.A q v / H.B q v = vF * (vF + 2) := by
    rw [(F.par_A_B F q v).1, hHB]; simp only [vF]; field_simp [hFB]; ring
  have hHv_pos : 0 < H.A q v / H.B q v := by rw [hHv]; nlinarith
  have hHA : H.A q v ≠ 0 := by
    intro h0; rw [h0, zero_div] at hHv_pos; linarith
  set r := 1 + q / (H.A q v / H.B q v)
  have hr1 : 1 < r := by
    have : 0 < q / (H.A q v / H.B q v) := div_pos (by linarith) hHv_pos
    simp only [r]; linarith
  set c := 1 + q / vF
  have hc_neg : c < 0 := by
    have : q / vF < -1 := by rw [div_lt_iff_of_neg (by linarith)]; linarith
    simp only [c]; linarith
  have htend : Filter.Tendsto (fun s : ℕ => r ^ (s + 1)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr1).comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨s, hs⟩ := (htend.eventually (Filter.eventually_gt_atTop ((1 - q) / c))).exists
  let G := (H.serPow s).ser F
  have hGG : G.Good := TTG.ser_good (TTG.serPow_loopless hHL s) hFL
  have hHs := H.serPow_A_B s q v
  have hGA : G.A q v = H.A q v ^ (s + 1) * F.A q v := by
    rw [(H.serPow s |>.ser_A_B F q v).1, hHs.1]
  have hGAne : G.A q v ≠ 0 := by rw [hGA]; exact mul_ne_zero (pow_ne_zero _ hHA) hFA
  have hGadd : G.A q v + q * G.B q v = (H.A q v + q * H.B q v) ^ (s + 1) * (F.A q v + q * F.B q v) := by
    rw [(H.serPow s).ser_add F q v, hHs.2]
  have hGratio : 1 + q * (G.B q v / G.A q v) = r ^ (s + 1) * c := by
    have h1 : 1 + q * (G.B q v / G.A q v) = (G.A q v + q * G.B q v) / G.A q v := by
      field_simp [hGAne]
    rw [h1, hGadd, hGA, mul_div_mul_comm, ← div_pow]
    congr 1
    · congr 1; simp only [r]; field_simp [hHA, hHBne]
    · simp only [c, vF]; field_simp [hFA, hFB]
  have hlt : 1 + q * (G.B q v / G.A q v) < 1 - q := by
    rw [hGratio]
    have hmul := mul_lt_mul_of_neg_right hs hc_neg
    rwa [div_mul_cancel₀ _ (ne_of_lt hc_neg)] at hmul
  have hBA : G.B q v / G.A q v < -1 := by nlinarith
  have hGBne : G.B q v ≠ 0 := by
    intro h0; rw [h0, zero_div] at hBA; linarith
  have hprod : (G.A q v / G.B q v) * (G.B q v / G.A q v) = 1 := by field_simp [hGAne, hGBne]
  exact ⟨s, hGG, hGBne, by nlinarith, by nlinarith⟩

lemma lem_JGFlow_of_good {q v ε : ℝ} (hq2 : 2 < q) (hq4 : q < 4) (hv2 : v < -2) (hε : 0 < ε)
    (F : TTG) (hFG : F.Good) (hFBne : F.B q v ≠ 0)
    (hvF_lo : -q < F.A q v / F.B q v) (hvF_hi : F.A q v / F.B q v < 0) :
    HasZero q v ε := by
  set vF := F.A q v / F.B q v
  by_cases h1 : -1 < vF
  · exact hasZero_of_good (by linarith) (by linarith) (by linarith) hε F hFG hFBne
      (Or.inl ⟨hv2, h1, hvF_hi⟩)
  · by_cases h2 : vF < -2
    · obtain ⟨s, hGG, hGBne, hG1, hG2⟩ := lem_GJ7_ttg hFG.1 hq2 hFBne hvF_lo h2
      exact hasZero_of_good (by linarith) (by linarith) (by linarith) hε _ hGG hGBne
        (Or.inl ⟨hv2, hG1, hG2⟩)
    · by_cases h3 : vF = -1
      · have hGG : (F.serPow 2).Good := TTG.ser_good (TTG.serPow_loopless hFG.1 1) hFG.1
        have hFAne : F.A q v ≠ 0 := by intro h0; simp only [vF, h0, zero_div] at h3; linarith
        obtain ⟨hGAne, hGr⟩ := F.serPow_ratio 2 q v hFAne
        rw [show F.A q v / F.B q v = vF from rfl, h3, show (1 + q / (-1 : ℝ)) = 1 - q by ring] at hGr
        have hlt : 1 + q * ((F.serPow 2).B q v / (F.serPow 2).A q v) < 1 - q := by
          rw [hGr]
          have : (1 - q) ^ (2 + 1) - (1 - q) = -(q - 1) * q * (q - 2) := by ring
          have hpos : 0 < (q - 1) * q * (q - 2) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
          linarith
        have hBA : (F.serPow 2).B q v / (F.serPow 2).A q v < -1 := by nlinarith
        have hGBne : (F.serPow 2).B q v ≠ 0 := by intro h0; rw [h0, zero_div] at hBA; linarith
        have hprod : ((F.serPow 2).A q v / (F.serPow 2).B q v) *
            ((F.serPow 2).B q v / (F.serPow 2).A q v) = 1 := by field_simp [hGAne, hGBne]
        exact hasZero_of_good (by linarith) (by linarith) (by linarith) hε (F.serPow 2) hGG hGBne
          (Or.inl ⟨hv2, by nlinarith, by nlinarith⟩)
      · by_cases h4 : vF = -2
        · have hJL : (F.serPow 2).Loopless := TTG.serPow_loopless hFG.1 2
          have hFAne : F.A q v ≠ 0 := by intro h0; simp only [vF, h0, zero_div] at h4; linarith
          obtain ⟨hJAne, hJr⟩ := F.serPow_ratio 2 q v hFAne
          rw [show F.A q v / F.B q v = vF from rfl, h4] at hJr
          set t := 1 + q / (-2 : ℝ)
          have ht_lo : -1 < t := by simp only [t]; linarith
          have ht_hi : t < 0 := by simp only [t]; linarith
          have htsq : 0 < t ^ 2 := sq_pos_of_neg ht_hi
          have ht3_eq : t ^ 3 = t * t ^ 2 := by ring
          have ht3_hi : t ^ 3 < 0 := by nlinarith
          have ht3_lo : t < t ^ 3 := by nlinarith
          have hqBA_hi : q * ((F.serPow 2).B q v / (F.serPow 2).A q v) < -1 := by linarith
          have hqBA_lo : -(q / 2) < q * ((F.serPow 2).B q v / (F.serPow 2).A q v) := by
            have : t = 1 - q / 2 := by simp only [t]; ring
            linarith
          have hBA_neg : (F.serPow 2).B q v / (F.serPow 2).A q v < 0 := by nlinarith
          have hBA_lo : -(1 / 2 : ℝ) < (F.serPow 2).B q v / (F.serPow 2).A q v := by nlinarith
          have hJBne : (F.serPow 2).B q v ≠ 0 := by intro h0; rw [h0, zero_div] at hBA_neg; linarith
          have hprod : ((F.serPow 2).A q v / (F.serPow 2).B q v) *
              ((F.serPow 2).B q v / (F.serPow 2).A q v) = 1 := by field_simp [hJAne, hJBne]
          have hJ_lo : -q < (F.serPow 2).A q v / (F.serPow 2).B q v := by
            have h1 : ((F.serPow 2).A q v / (F.serPow 2).B q v) *
                (q * ((F.serPow 2).B q v / (F.serPow 2).A q v)) = q := by
              linear_combination q * hprod
            nlinarith
          have hJ_hi : (F.serPow 2).A q v / (F.serPow 2).B q v < -2 := by nlinarith
          obtain ⟨s, hGG, hGBne, hG1, hG2⟩ := lem_GJ7_ttg hJL hq2 hJBne hJ_lo hJ_hi
          exact hasZero_of_good (by linarith) (by linarith) (by linarith) hε _ hGG hGBne
            (Or.inl ⟨hv2, hG1, hG2⟩)
        · have hvF_lo2 : -2 < vF := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h4)
          have hvF_hi1 : vF < -1 := lt_of_le_of_ne (not_lt.mp h1) h3
          have hGG : (F.par F).Good := TTG.par_good hFG hFG
          have hGB : (F.par F).B q v = F.B q v ^ 2 := by rw [(F.par_A_B F q v).2]; ring
          have hGBne : (F.par F).B q v ≠ 0 := by rw [hGB]; exact pow_ne_zero 2 hFBne
          have hGv : (F.par F).A q v / (F.par F).B q v = vF * (vF + 2) := by
            rw [(F.par_A_B F q v).1, hGB]; simp only [vF]; field_simp [hFBne]; ring
          have hG1 : -1 < (F.par F).A q v / (F.par F).B q v := by rw [hGv]; nlinarith
          have hG2 : (F.par F).A q v / (F.par F).B q v < 0 := by rw [hGv]; nlinarith
          exact hasZero_of_good (by linarith) (by linarith) (by linarith) hε (F.par F) hGG hGBne
            (Or.inl ⟨hv2, hG1, hG2⟩)

lemma regionIV_zero {q v ε : ℝ} (hq2 : 2 < q) (hq4 : q < 4) (hq3 : q ≠ 3)
    (hvq : v < -q) (hε : 0 < ε) : HasZero q v ε := by
  let Γ := petersenMinusEdge
  have hΓG : Γ.Good := petersenMinusEdge_good
  obtain ⟨hBne, hgt, hlt⟩ := petersenMinusEdge_effWeight hq2 hq4 hq3
  have hcontA : ContinuousAt (fun u => Γ.A q u) (-q) := (Γ.A_B_continuous_v q).1.continuousAt
  have hcontB : ContinuousAt (fun u => Γ.B q u) (-q) := (Γ.A_B_continuous_v q).2.continuousAt
  have hopenB : ∀ᶠ u in nhds (-q), Γ.B q u ≠ 0 := hcontB.eventually_ne hBne
  have hopenR : ∀ᶠ u in nhds (-q), Γ.A q u / Γ.B q u ∈ Set.Ioo (-q) 0 :=
    (hcontA.div hcontB hBne).eventually (Ioo_mem_nhds hgt hlt)
  set r := 1 + q / v
  have hr0 : 0 < r := by
    have : -1 < q / v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
    simp only [r]; linarith
  have hr1 : r < 1 := by
    have : q / v < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    simp only [r]; linarith
  have hpow0 : Filter.Tendsto (fun k : ℕ => r ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (Filter.tendsto_add_atTop_nat 1)
  have hv_tend : Filter.Tendsto (fun k : ℕ => q / (r ^ (k + 1) - 1)) Filter.atTop (nhds (-q)) := by
    have hden : Filter.Tendsto (fun k : ℕ => r ^ (k + 1) - 1) Filter.atTop (nhds (-1 : ℝ)) := by
      simpa using hpow0.sub tendsto_const_nhds
    have h := (tendsto_const_nhds (x := q)).div hden (by norm_num : (-1 : ℝ) ≠ 0)
    have hq_div : q / (-1 : ℝ) = -q := by ring
    rwa [hq_div] at h
  obtain ⟨k, hkB, hkR⟩ := (hv_tend.eventually (hopenB.and hopenR)).exists
  let H := TTG.edge.serPow k
  have hHL : H.Loopless := TTG.serPow_loopless TTG.edge_loopless k
  have hHr := (TTG.edge.serPow_ratio k q v (by rw [(TTG.edge_A_B q v).1]; linarith)).2
  rw [(TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2, div_one] at hHr
  have hrk_lt1 : r ^ (k + 1) < 1 := pow_lt_one₀ hr0.le hr1 (Nat.succ_ne_zero k)
  have hHBne : H.B q v ≠ 0 := by
    intro h0; rw [h0, zero_div, mul_zero, add_zero] at hHr
    linarith
  have hHv_eq : H.A q v / H.B q v = q / (r ^ (k + 1) - 1) := by
    have h1 : q * (H.B q v / H.A q v) = r ^ (k + 1) - 1 := by linarith
    have h2 : H.B q v / H.A q v = (r ^ (k + 1) - 1) / q := by
      rw [eq_div_iff (by linarith : q ≠ 0)]; linarith
    rw [← inv_div, h2, inv_div]
  let F := Γ.subst H
  have hFG : F.Good := TTG.subst_good hΓG.1 hHL (Or.inl hΓG)
  have hFAB := TTG.subst_A_B Γ H q v hHBne
  rw [hHv_eq] at hFAB
  have hFBne : F.B q v ≠ 0 := by
    rw [hFAB.2]; exact mul_ne_zero (pow_ne_zero _ hHBne) hkB
  have hFv_eq : F.A q v / F.B q v = Γ.A q (q / (r ^ (k + 1) - 1)) / Γ.B q (q / (r ^ (k + 1) - 1)) := by
    rw [hFAB.1, hFAB.2, mul_div_mul_left _ _ (pow_ne_zero _ hHBne)]
  exact lem_JGFlow_of_good hq2 hq4 (by linarith) hε F hFG hFBne
    (by rw [hFv_eq]; exact hkR.1) (by rw [hFv_eq]; exact hkR.2)


/-! ### Section 5: Series-Parallel Regions (I, II, III, V, VI, VIII, IX), Diamond Escape, and Assembly -/

lemma HasZero.of_shift {q v q1 v1 ε : ℝ} (hq : |q1 - q| < ε / 2) (hv : |v1 - v| < ε / 2)
    (h : HasZero q1 v1 (ε / 2)) : HasZero q v ε := by
  rcases h with ⟨n, m, a, b, q', v', hq', hv', hq'0, hv'0, hZ⟩
  refine ⟨n, m, a, b, q', v', ?_, ?_, hq'0, hv'0, hZ⟩
  · calc |q' - q| = |(q' - q1) + (q1 - q)| := by ring_nf
      _ ≤ |q' - q1| + |q1 - q| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hq' hq
      _ = ε := add_halves ε
  · calc |v' - v| = |(v' - v1) + (v1 - v)| := by ring_nf
      _ ≤ |v' - v1| + |v1 - v| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hv' hv
      _ = ε := add_halves ε

lemma HasSPZero.of_shift {q v q1 v1 ε : ℝ} (hq : |q1 - q| < ε / 2) (hv : |v1 - v| < ε / 2)
    (h : HasSPZero q1 v1 (ε / 2)) : HasSPZero q v ε := by
  rcases h with ⟨G, q', v', hq', hv', hq'0, hv'0, hZ⟩
  refine ⟨G, q', v', ?_, ?_, hq'0, hv'0, hZ⟩
  · calc |q' - q| = |(q' - q1) + (q1 - q)| := by ring_nf
      _ ≤ |q' - q1| + |q1 - q| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hq' hq
      _ = ε := add_halves ε
  · calc |v' - v| = |(v' - v1) + (v1 - v)| := by ring_nf
      _ ≤ |v' - v1| + |v1 - v| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hv' hv
      _ = ε := add_halves ε

lemma SPGraph.A_B_pos_at_one (G : SPGraph) {q : ℝ} (hq : 0 < q) :
    0 < G.toTTG.A q 1 ∧ 0 < G.toTTG.B q 1 := by
  induction G with
  | edge =>
    simp only [SPGraph.toTTG]
    rw [(TTG.edge_A_B q 1).1, (TTG.edge_A_B q 1).2]
    exact ⟨one_pos, one_pos⟩
  | par G1 G2 ih1 ih2 =>
    simp only [SPGraph.toTTG]
    rw [(G1.toTTG.par_A_B G2.toTTG q 1).1, (G1.toTTG.par_A_B G2.toTTG q 1).2]
    exact ⟨by nlinarith [ih1.1, ih1.2, ih2.1, ih2.2], mul_pos ih1.2 ih2.2⟩
  | ser G1 G2 ih1 ih2 =>
    simp only [SPGraph.toTTG]
    rw [(G1.toTTG.ser_A_B G2.toTTG q 1).1, (G1.toTTG.ser_A_B G2.toTTG q 1).2]
    exact ⟨mul_pos ih1.1 ih2.1, by nlinarith [ih1.1, ih1.2, ih2.1, ih2.2, mul_pos ih1.2 ih2.2]⟩

lemma TTG.A_B_poly_v (F : TTG) (q : ℝ) :
    (∃ P : Polynomial ℝ, ∀ v, P.eval v = F.A q v) ∧
    (∃ Q : Polynomial ℝ, ∀ v, Q.eval v = F.B q v) := by
  classical
  constructor
  · refine ⟨∑ S ∈ (Finset.univ : Finset F.E).powerset.filter (fun S => F.conn S),
      Polynomial.C (q ^ (gComp F.a F.b S - 1)) * Polynomial.X ^ S.card, fun v => ?_⟩
    simp [TTG.A, Polynomial.eval_finsetSum]
  · refine ⟨∑ S ∈ (Finset.univ : Finset F.E).powerset.filter (fun S => ¬ F.conn S),
      Polynomial.C (q ^ (gComp F.a F.b S - 2)) * Polynomial.X ^ S.card, fun v => ?_⟩
    simp [TTG.B, Polynomial.eval_finsetSum]

lemma regionI_spZero {q v ε : ℝ} (hq : q < 0) (hv : v < -2) (hε : 0 < ε) : HasSPZero q v ε := by
  set r := 1 + q / v
  have hr1 : 1 < r := by
    have : 0 < q / v := div_pos_of_neg_of_neg hq (by linarith)
    simp only [r]; linarith
  have htend : Filter.Tendsto (fun k : ℕ => r ^ (k + 2)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr1).comp (Filter.tendsto_add_atTop_nat 2)
  obtain ⟨k, hk⟩ := (htend.eventually (Filter.eventually_gt_atTop (1 - q))).exists
  let G : SPGraph := SPGraph.edge.serPow (k + 1)
  have hGS : G.HasSer := trivial
  obtain ⟨hGAne, hGr⟩ := TTG.edge.serPow_ratio (k + 1) q v (by rw [(TTG.edge_A_B q v).1]; linarith)
  have hGto : G.toTTG = TTG.edge.serPow (k + 1) := SPGraph.serPow_toTTG SPGraph.edge (k + 1)
  rw [(TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2, div_one, ← hGto] at hGr
  rw [← hGto] at hGAne
  have hBA : G.toTTG.B q v / G.toTTG.A q v < -1 := by
    have hqBA : -q < q * (G.toTTG.B q v / G.toTTG.A q v) := by linarith
    nlinarith
  have hGBne : G.toTTG.B q v ≠ 0 := by intro h0; rw [h0, zero_div] at hBA; linarith
  have hprod : (G.toTTG.A q v / G.toTTG.B q v) * (G.toTTG.B q v / G.toTTG.A q v) = 1 := by
    field_simp [hGAne, hGBne]
  exact hasSPZero_of_hasSer (by linarith) (by linarith) (by linarith) hε G hGS hGBne
    (Or.inl ⟨hv, by nlinarith, by nlinarith⟩)

lemma regionII_spZero {q v ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv : v < -2) (hε : 0 < ε) :
    HasSPZero q v ε := by
  set r := 1 + q / v
  have hr0 : 0 < r := by
    have : -1 < q / v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
    simp only [r]; linarith
  have hr1 : r < 1 := by
    have : q / v < 0 := div_neg_of_pos_of_neg hq0 (by linarith)
    simp only [r]; linarith
  have htend : Filter.Tendsto (fun k : ℕ => r ^ (k + 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (Filter.tendsto_add_atTop_nat 2)
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - q))).exists
  let G : SPGraph := SPGraph.edge.serPow (k + 1)
  have hGS : G.HasSer := trivial
  obtain ⟨hGAne, hGr⟩ := TTG.edge.serPow_ratio (k + 1) q v (by rw [(TTG.edge_A_B q v).1]; linarith)
  have hGto : G.toTTG = TTG.edge.serPow (k + 1) := SPGraph.serPow_toTTG SPGraph.edge (k + 1)
  rw [(TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2, div_one, ← hGto] at hGr
  rw [← hGto] at hGAne
  have hBA : G.toTTG.B q v / G.toTTG.A q v < -1 := by
    have hqBA : q * (G.toTTG.B q v / G.toTTG.A q v) < -q := by linarith
    nlinarith
  have hGBne : G.toTTG.B q v ≠ 0 := by intro h0; rw [h0, zero_div] at hBA; linarith
  have hprod : (G.toTTG.A q v / G.toTTG.B q v) * (G.toTTG.B q v / G.toTTG.A q v) = 1 := by
    field_simp [hGAne, hGBne]
  exact hasSPZero_of_hasSer (by linarith) (by linarith) (by linarith) hε G hGS hGBne
    (Or.inl ⟨hv, by nlinarith, by nlinarith⟩)

lemma regionIII_spZero {q v ε : ℝ} (hq1 : 1 < q) (hq2 : q < 2) (hv : v < -2) (hε : 0 < ε) :
    HasSPZero q v ε := by
  set r := 1 + q / v
  have hr0 : 0 < r := by
    have : -1 < q / v := by rw [lt_div_iff_of_neg (by linarith)]; linarith
    simp only [r]; linarith
  have hr1 : r < 1 := by
    have : q / v < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    simp only [r]; linarith
  have htend : Filter.Tendsto (fun k : ℕ => r ^ (k + 2)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).comp (Filter.tendsto_add_atTop_nat 2)
  obtain ⟨k, hk⟩ := (htend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < 1 - q / 2))).exists
  let G : SPGraph := SPGraph.edge.serPow (k + 1)
  have hGS : G.HasSer := trivial
  obtain ⟨hGAne, hGr⟩ := TTG.edge.serPow_ratio (k + 1) q v (by rw [(TTG.edge_A_B q v).1]; linarith)
  have hGto : G.toTTG = TTG.edge.serPow (k + 1) := SPGraph.serPow_toTTG SPGraph.edge (k + 1)
  rw [(TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2, div_one, ← hGto] at hGr
  rw [← hGto] at hGAne
  have hr_pos : 0 < r ^ (k + 2) := pow_pos hr0 (k + 2)
  have hBA_lo : -1 < G.toTTG.B q v / G.toTTG.A q v := by
    have hqBA : -q < q * (G.toTTG.B q v / G.toTTG.A q v) := by linarith
    nlinarith
  have hBA_hi : G.toTTG.B q v / G.toTTG.A q v < -(1 / 2 : ℝ) := by
    have hqBA : q * (G.toTTG.B q v / G.toTTG.A q v) < -(q / 2) := by linarith
    nlinarith
  have hGBne : G.toTTG.B q v ≠ 0 := by intro h0; rw [h0, zero_div] at hBA_hi; linarith
  have hprod : (G.toTTG.A q v / G.toTTG.B q v) * (G.toTTG.B q v / G.toTTG.A q v) = 1 := by
    field_simp [hGAne, hGBne]
  exact hasSPZero_of_hasSer (by linarith) (by linarith) (by linarith) hε G hGS hGBne
    (Or.inr (Or.inl ⟨hv, by nlinarith, by nlinarith⟩))

lemma regionV_spZero {q v ε : ℝ} (hq2 : 2 < q) (hv1 : -q < v) (hv2 : v < -2) (hε : 0 < ε) :
    HasSPZero q v ε := by
  have hEB : TTG.edge.B q v ≠ 0 := by rw [(TTG.edge_A_B q v).2]; exact one_ne_zero
  have hEv : TTG.edge.A q v / TTG.edge.B q v = v := by
    rw [(TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2, div_one]
  obtain ⟨s, _, hGBne, hG1, hG2⟩ :=
    lem_GJ7_ttg TTG.edge_loopless hq2 hEB (by rw [hEv]; exact hv1) (by rw [hEv]; exact hv2)
  let G : SPGraph := ((SPGraph.par .edge .edge).serPow s).ser .edge
  have hGto : G.toTTG = ((TTG.edge.par TTG.edge).serPow s).ser TTG.edge := by
    simp only [G, SPGraph.toTTG, SPGraph.serPow_toTTG]
  rw [← hGto] at hGBne hG1 hG2
  exact hasSPZero_of_hasSer (by linarith) (by linarith) (by linarith) hε G trivial hGBne
    (Or.inl ⟨hv2, hG1, hG2⟩)

lemma path2_spZero {q v ε : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (hv1 : -2 < v) (hv2 : v < -1)
    (hq2v : 0 < q + 2 * v) (hε : 0 < ε) : HasSPZero q v ε := by
  let G : SPGraph := SPGraph.ser .edge .edge
  have hGA : G.toTTG.A q v = v ^ 2 := by
    simp only [G, SPGraph.toTTG]
    rw [(TTG.edge.ser_A_B TTG.edge q v).1, (TTG.edge_A_B q v).1]; ring
  have hGB : G.toTTG.B q v = q + 2 * v := by
    simp only [G, SPGraph.toTTG]
    rw [(TTG.edge.ser_A_B TTG.edge q v).2, (TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2]; ring
  exact hasSPZero_of_hasSer (ne_of_gt hq0) hq1 (by linarith) hε G trivial
    (by rw [hGB]; linarith)
    (Or.inr (Or.inr (Or.inl ⟨hv1, hv2, by rw [hGA, hGB]; exact div_pos (sq_pos_of_neg (by linarith)) hq2v⟩)))

def spDiamond : SPGraph := .par (.ser .edge .edge) (.ser .edge .edge)

lemma spDiamond_A_B (q u : ℝ) :
    spDiamond.toTTG.A q u = u ^ 2 * (u ^ 2 + 4 * u + 2 * q) ∧
    spDiamond.toTTG.B q u = (q + 2 * u) ^ 2 := by
  simp only [spDiamond, SPGraph.toTTG]
  rw [((TTG.edge.ser TTG.edge).par_A_B (TTG.edge.ser TTG.edge) q u).1,
    ((TTG.edge.ser TTG.edge).par_A_B (TTG.edge.ser TTG.edge) q u).2,
    (TTG.edge.ser_A_B TTG.edge q u).1, (TTG.edge.ser_A_B TTG.edge q u).2,
    (TTG.edge_A_B q u).1, (TTG.edge_A_B q u).2]
  constructor <;> ring

lemma regionVI_spZero {q v ε : ℝ} (hq2 : 2 < q) (hv1 : -2 < v) (hv2 : v < -1)
    (hq2v : q + 2 * v < 0) (hε : 0 < ε) : HasSPZero q v ε := by
  have hGS : spDiamond.HasSer := ⟨trivial, trivial⟩
  have hA : 0 < spDiamond.toTTG.A q v := by
    rw [(spDiamond_A_B q v).1]
    have h1 : 0 < v ^ 2 := sq_pos_of_neg (by linarith)
    have h2 : 0 < v ^ 2 + 4 * v + 2 * q := by nlinarith
    exact mul_pos h1 h2
  have hB : 0 < spDiamond.toTTG.B q v := by
    rw [(spDiamond_A_B q v).2]
    exact sq_pos_of_neg hq2v
  exact hasSPZero_of_hasSer (by linarith) (by linarith) (by linarith) hε spDiamond hGS
    (ne_of_gt hB) (Or.inr (Or.inr (Or.inl ⟨hv1, hv2, div_pos hA hB⟩)))

def spDiamondIterFrom (H : SPGraph) : ℕ → SPGraph
  | 0 => H
  | k + 1 => spDiamond.subst (spDiamondIterFrom H k)

lemma spDiamondIterFrom_hasSer (H : SPGraph) {k : ℕ} (hk : 1 ≤ k) :
    (spDiamondIterFrom H k).HasSer := by
  cases k with
  | zero => omega
  | succ m => exact SPGraph.subst_hasSer (Or.inl ⟨trivial, trivial⟩)

lemma diamond_escape {q u_min δ v₀ r : ℝ} (hq0 : 0 < q)
    (hδ : 0 < δ) (humin : u_min < -q / 2)
    (hP : ∀ u, u_min ≤ u → u ≤ 0 → u ^ 3 - 2 * q * u - q ^ 2 ≤ -δ)
    (H : SPGraph) (hr : 0 < r)
    (hH_range : ∀ v', |v' - v₀| < r →
      H.toTTG.B q v' ≠ 0 ∧ u_min < H.toTTG.A q v' / H.toTTG.B q v' ∧
        H.toTTG.A q v' / H.toTTG.B q v' < 0) :
    ∃ (v' : ℝ) (G : SPGraph), |v' - v₀| < r ∧ G.HasSer ∧
      G.toTTG.B q v' ≠ 0 ∧ 0 < G.toTTG.A q v' / G.toTTG.B q v' := by
  have hden_neg : q + 2 * u_min < 0 := by linarith
  have hden_sq : 0 < (q + 2 * u_min) ^ 2 := sq_pos_of_neg hden_neg
  set η := (q / 2) * δ / (q + 2 * u_min) ^ 2
  have hη : 0 < η := div_pos (mul_pos (half_pos hq0) hδ) hden_sq
  obtain ⟨N, hN⟩ := exists_nat_gt ((-q / 2 - u_min) / η)
  have hN_mul : -q / 2 - u_min < (N : ℝ) * η := (div_lt_iff₀ hη).mp hN
  let Hk : ℕ → SPGraph := spDiamondIterFrom H
  let Pk : ℕ → Polynomial ℝ := fun k => Classical.choose ((Hk k).toTTG.A_B_poly_v q).1
  let Qk : ℕ → Polynomial ℝ := fun k => Classical.choose ((Hk k).toTTG.A_B_poly_v q).2
  have hPk : ∀ k v, (Pk k).eval v = (Hk k).toTTG.A q v := fun k =>
    Classical.choose_spec ((Hk k).toTTG.A_B_poly_v q).1
  have hQk : ∀ k v, (Qk k).eval v = (Hk k).toTTG.B q v := fun k =>
    Classical.choose_spec ((Hk k).toTTG.A_B_poly_v q).2
  let M : Polynomial ℝ := ∏ k ∈ Finset.range (N + 1),
    Pk k * Qk k * (Polynomial.C q * Qk k + Polynomial.C 2 * Pk k)
  have hM1 : 0 < M.eval 1 := by
    simp only [M, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      hPk, hQk]
    refine Finset.prod_pos fun k _ => ?_
    have hpos := (Hk k).A_B_pos_at_one hq0
    exact mul_pos (mul_pos hpos.1 hpos.2) (by nlinarith [hpos.1, hpos.2])
  have hM_ne : M ≠ 0 := fun h0 => by rw [h0, Polynomial.eval_zero] at hM1; exact lt_irrefl 0 hM1
  have hex_v' : ∃ v' ∈ Set.Ioo (v₀ - r) (v₀ + r), M.eval v' ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : {x : ℝ | M.IsRoot x}.Infinite :=
      (Set.Ioo_infinite (by linarith : v₀ - r < v₀ + r)).mono fun x hx => hall x hx
    exact hM_ne (Polynomial.eq_zero_of_infinite_isRoot M hinf)
  rcases hex_v' with ⟨v', hv'_mem, hMv'⟩
  have hv'_close : |v' - v₀| < r := abs_lt.mpr ⟨by linarith [hv'_mem.1], by linarith [hv'_mem.2]⟩
  have hnonzero : ∀ k ≤ N,
      (Hk k).toTTG.A q v' ≠ 0 ∧ (Hk k).toTTG.B q v' ≠ 0 ∧
      q * (Hk k).toTTG.B q v' + 2 * (Hk k).toTTG.A q v' ≠ 0 := by
    intro k hk
    simp only [M, Polynomial.eval_prod, Finset.prod_ne_zero_iff] at hMv'
    have hfac := hMv' k (Finset.mem_range.mpr (by omega))
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, hPk, hQk,
      mul_ne_zero_iff] at hfac
    exact ⟨hfac.1.1, hfac.1.2, hfac.2⟩
  let u : ℕ → ℝ := fun k => (Hk k).toTTG.A q v' / (Hk k).toTTG.B q v'
  have hu0 : u_min < u 0 ∧ u 0 < 0 := by
    have h0 := hH_range v' hv'_close
    exact ⟨h0.2.1, h0.2.2⟩
  have hu_ne : ∀ k ≤ N, u k ≠ 0 ∧ q + 2 * u k ≠ 0 := by
    intro k hk
    obtain ⟨hA, hB, hqBA⟩ := hnonzero k hk
    refine ⟨div_ne_zero hA hB, ?_⟩
    intro h0
    have : q * (Hk k).toTTG.B q v' + 2 * (Hk k).toTTG.A q v' =
        (q + 2 * u k) * (Hk k).toTTG.B q v' := by simp only [u]; field_simp [hB]
    rw [h0, zero_mul] at this
    exact hqBA this
  have hu_step : ∀ k < N,
      u (k + 1) - u k = u k * (u k ^ 3 - 2 * q * u k - q ^ 2) / (q + 2 * u k) ^ 2 := by
    intro k hk
    have hBk := (hnonzero k (by omega)).2.1
    obtain ⟨c, hc, hA, hB⟩ := SPGraph.subst_A_B spDiamond (Hk k) q v' hBk
    have hu_succ : u (k + 1) =
        u k ^ 2 * (u k ^ 2 + 4 * u k + 2 * q) / (q + 2 * u k) ^ 2 := by
      change (spDiamond.subst (Hk k)).toTTG.A q v' / (spDiamond.subst (Hk k)).toTTG.B q v' = _
      rw [hA, hB, mul_div_mul_left _ _ hc, (spDiamond_A_B q _).1, (spDiamond_A_B q _).2]
    have hq2u : q + 2 * u k ≠ 0 := (hu_ne k (by omega)).2
    have hq2u2 : (q + 2 * u k) ^ 2 ≠ 0 := pow_ne_zero 2 hq2u
    rw [hu_succ, eq_div_iff hq2u2, sub_mul, div_mul_cancel₀ _ hq2u2]
    ring
  have hex_ge : ∃ k ≤ N, -q / 2 ≤ u k := by
    by_contra hlt_all
    push Not at hlt_all
    have hlb : ∀ k ≤ N, u_min + (k : ℝ) * η ≤ u k := by
      intro k
      induction k with
      | zero => intro _; simp only [Nat.cast_zero, zero_mul, add_zero]; exact hu0.1.le
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        have hum_le : u_min ≤ u m := by
          have : 0 ≤ (m : ℝ) * η := mul_nonneg (Nat.cast_nonneg m) hη.le
          linarith
        have hum_lt : u m < -q / 2 := hlt_all m (by omega)
        have hPm : u m ^ 3 - 2 * q * u m - q ^ 2 ≤ -δ := hP (u m) hum_le (by linarith)
        have hnum : (q / 2) * δ ≤ u m * (u m ^ 3 - 2 * q * u m - q ^ 2) := by nlinarith
        have hden_le : (q + 2 * u m) ^ 2 ≤ (q + 2 * u_min) ^ 2 := by nlinarith
        have hden_pos : 0 < (q + 2 * u m) ^ 2 := sq_pos_of_neg (by linarith)
        have hstep_ge : η ≤ u (m + 1) - u m := by
          rw [hu_step m (by omega)]
          simp only [η]
          rw [div_le_div_iff₀ hden_sq hden_pos]
          nlinarith [mul_pos (half_pos hq0) hδ]
        push_cast
        linarith
    have hN_le := hlb N (le_refl N)
    have hN_lt := hlt_all N (le_refl N)
    linarith
  rcases hex_ge with ⟨k, hkN, huk_ge⟩
  have huk_ne := hu_ne k hkN
  have huk_gt : -q / 2 < u k := lt_of_le_of_ne huk_ge (fun h => huk_ne.2 (by linarith))
  by_cases hpos : 0 < u k
  · have hk1 : 1 ≤ k := by
      cases k with
      | zero => linarith [hu0.2]
      | succ _ => omega
    exact ⟨v', Hk k, hv'_close, spDiamondIterFrom_hasSer H hk1, (hnonzero k hkN).2.1, hpos⟩
  · have huk_neg : u k < 0 := lt_of_le_of_ne (not_lt.mp hpos) huk_ne.1
    let G : SPGraph := (SPGraph.ser .edge .edge).subst (Hk k)
    have hGS : G.HasSer := SPGraph.subst_hasSer (Or.inl trivial)
    obtain ⟨c, hc, hGA, hGB⟩ := SPGraph.subst_A_B (SPGraph.ser .edge .edge) (Hk k) q v' (hnonzero k hkN).2.1
    have hP2A : (SPGraph.ser .edge .edge).toTTG.A q (u k) = (u k) ^ 2 := by
      simp only [SPGraph.toTTG]; rw [(TTG.edge.ser_A_B TTG.edge q _).1, (TTG.edge_A_B q _).1]; ring
    have hP2B : (SPGraph.ser .edge .edge).toTTG.B q (u k) = q + 2 * u k := by
      simp only [SPGraph.toTTG]
      rw [(TTG.edge.ser_A_B TTG.edge q _).2, (TTG.edge_A_B q _).1, (TTG.edge_A_B q _).2]; ring
    have hGBne : G.toTTG.B q v' ≠ 0 := by
      change ((SPGraph.ser .edge .edge).subst (Hk k)).toTTG.B q v' ≠ 0
      rw [hGB, hP2B]; exact mul_ne_zero hc (by linarith)
    have hGr : 0 < G.toTTG.A q v' / G.toTTG.B q v' := by
      change 0 < ((SPGraph.ser .edge .edge).subst (Hk k)).toTTG.A q v' /
        ((SPGraph.ser .edge .edge).subst (Hk k)).toTTG.B q v'
      rw [hGA, hGB, mul_div_mul_left _ _ hc, hP2A, hP2B]
      exact div_pos (sq_pos_of_neg huk_neg) (by linarith)
    exact ⟨v', G, hv'_close, hGS, hGBne, hGr⟩

lemma cubic_neg_gt_32_27 {q : ℝ} (hq : 32 / 27 < q) :
    ∃ δ > 0, ∀ u ≤ 0, u ^ 3 - 2 * q * u - q ^ 2 ≤ -δ := by
  set c := Real.sqrt (2 * q / 3)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc_sq : c ^ 2 = 2 * q / 3 := Real.sq_sqrt (by linarith)
  have hδ : 0 < q ^ 2 - 2 * c ^ 3 := by
    have h4c6 : 4 * c ^ 6 < q ^ 4 := by
      have hc6 : c ^ 6 = (c ^ 2) ^ 3 := by ring
      rw [hc6, hc_sq]
      have hq3 : 0 < q ^ 3 := pow_pos (by linarith) 3
      have h1 : q ^ 4 - 4 * (2 * q / 3) ^ 3 = q ^ 3 * (q - 32 / 27) := by ring
      nlinarith
    have hsq : (2 * c ^ 3) ^ 2 < (q ^ 2) ^ 2 := by linarith
    nlinarith [pow_pos hc_pos 3]
  refine ⟨q ^ 2 - 2 * c ^ 3, hδ, fun u hu => ?_⟩
  have hid : -(u ^ 3 - 2 * q * u - q ^ 2) =
      ((-u) - c) ^ 2 * ((-u) + 2 * c) + (q ^ 2 - 2 * c ^ 3) := by
    have h1 : ((-u) - c) ^ 2 * ((-u) + 2 * c) = (-u) ^ 3 - 3 * c ^ 2 * (-u) + 2 * c ^ 3 := by ring
    rw [h1, hc_sq]; ring
  have hnn : 0 ≤ ((-u) - c) ^ 2 * ((-u) + 2 * c) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma regionIX_spZero {q v ε : ℝ} (hq1 : 32 / 27 < q) (hq2 : q < 2)
    (hv1 : -2 < v) (hv2 : v < -1) (hε : 0 < ε) : HasSPZero q v ε := by
  by_cases hpos : 0 < q + 2 * v
  · exact path2_spZero (by linarith) (by linarith) hv1 hv2 hpos hε
  · obtain ⟨δ, hδ, hP⟩ := cubic_neg_gt_32_27 hq1
    set r := min (ε / 2) (min ((v + 2) / 2) ((-1 - v) / 2))
    have hr : 0 < r := lt_min (half_pos hε) (lt_min (by linarith) (by linarith))
    have hH_range : ∀ v', |v' - v| < r →
        SPGraph.edge.toTTG.B q v' ≠ 0 ∧ -2 < SPGraph.edge.toTTG.A q v' / SPGraph.edge.toTTG.B q v' ∧
          SPGraph.edge.toTTG.A q v' / SPGraph.edge.toTTG.B q v' < 0 := by
      intro v' hv'
      have h1 : |v' - v| < (v + 2) / 2 := lt_of_lt_of_le hv' (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 : |v' - v| < (-1 - v) / 2 := lt_of_lt_of_le hv' (le_trans (min_le_right _ _) (min_le_right _ _))
      rw [abs_lt] at h1 h2
      simp only [SPGraph.toTTG]
      rw [(TTG.edge_A_B q v').1, (TTG.edge_A_B q v').2, div_one]
      exact ⟨one_ne_zero, by linarith, by linarith⟩
    obtain ⟨v', G, hv'_close, hGS, hGBne, hGr⟩ :=
      diamond_escape (by linarith) hδ (by linarith : (-2 : ℝ) < -q / 2)
        (fun u _ hu => hP u hu) SPGraph.edge hr hH_range
    have hv'1 : -2 < v' := by
      have h1 : |v' - v| < (v + 2) / 2 :=
        lt_of_lt_of_le hv'_close (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith [(abs_lt.mp h1).1]
    have hv'2 : v' < -1 := by
      have h2 : |v' - v| < (-1 - v) / 2 :=
        lt_of_lt_of_le hv'_close (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith [(abs_lt.mp h2).2]
    have hv'_half : |v' - v| < ε / 2 := lt_of_lt_of_le hv'_close (min_le_left _ _)
    have hsp := hasSPZero_of_hasSer (by linarith) (by linarith) (by linarith) (half_pos hε)
      G hGS hGBne (Or.inr (Or.inr (Or.inl ⟨hv'1, hv'2, hGr⟩)))
    exact hsp.of_shift (by simp [half_pos hε]) hv'_half

lemma branch2_w_bounds {q w : ℝ} (hq0 : 0 < q) (hq1 : q < 32 / 27)
    (hw1 : -Real.sqrt (2 * q / 3) ≤ w) (hw2 : w < 0) (hw3 : w ^ 3 - 2 * q * w - q ^ 2 = 0) :
    -q < w ∧ w < -q / 2 ∧ -2 < q / w ∧ q / w < -1 ∧ (q / w) * (q / w + 2) = w := by
  have hcsq : Real.sqrt (2 * q / 3) ^ 2 = 2 * q / 3 := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 ≤ 2 * q / 3 := by
    have h1 : 0 ≤ -w := by linarith
    have h2 : -w ≤ Real.sqrt (2 * q / 3) := by linarith
    nlinarith
  have hw_lt : w < -q / 2 := by
    by_contra hge
    push Not at hge
    have hfac : (-q / 2) ^ 3 - 2 * q * (-q / 2) - q ^ 2 =
        (-q / 2 - w) * ((-q / 2) ^ 2 + (-q / 2) * w + w ^ 2 - 2 * q) := by
      linear_combination hw3
    have hlhs : (-q / 2) ^ 3 - 2 * q * (-q / 2) - q ^ 2 = -(q ^ 3 / 8) := by ring
    have hq2_bound : (-q / 2) ^ 2 + (-q / 2) * w + w ^ 2 < 2 * q := by nlinarith
    have hneg_lhs : (-q / 2) ^ 3 - 2 * q * (-q / 2) - q ^ 2 < 0 := by
      rw [hlhs]; have : 0 < q ^ 3 := pow_pos hq0 3; linarith
    nlinarith
  have hw_gt : -q < w := by
    by_cases hq23 : 2 / 3 < q
    · have hlt : Real.sqrt (2 * q / 3) < q := by
        rw [Real.sqrt_lt' hq0]; nlinarith
      linarith
    · by_contra hle
      push Not at hle
      have hfac : (-q) ^ 3 - 2 * q * (-q) - q ^ 2 =
          (-q - w) * ((-q) ^ 2 + (-q) * w + w ^ 2 - 2 * q) := by
        linear_combination hw3
      have hlhs : (-q) ^ 3 - 2 * q * (-q) - q ^ 2 = q ^ 2 * (1 - q) := by ring
      have hpos_lhs : 0 < q ^ 2 * (1 - q) := mul_pos (sq_pos_of_pos hq0) (by linarith)
      have hne_w : w ≠ -q := by
        intro heq; rw [heq] at hw3
        have : (-q) ^ 3 - 2 * q * (-q) - q ^ 2 = q ^ 2 * (1 - q) := by ring
        linarith
      have hw_strict : w < -q := lt_of_le_of_ne hle hne_w
      have hmid : (-q) ^ 2 + (-q) * w + w ^ 2 < 2 * q := by nlinarith
      nlinarith
  have hqw_lo : -2 < q / w := by rw [lt_div_iff_of_neg hw2]; linarith
  have hqw_hi : q / w < -1 := by rw [div_lt_iff_of_neg hw2]; linarith
  have hqw_id : (q / w) * (q / w + 2) = w := by
    have hw0 : w ≠ 0 := ne_of_lt hw2
    field_simp [hw0]
    linear_combination -hw3
  exact ⟨hw_gt, hw_lt, hqw_lo, hqw_hi, hqw_id⟩

lemma branch2_cubic_neg {q w u_min : ℝ} (hq0 : 0 < q)
    (hw1 : -Real.sqrt (2 * q / 3) ≤ w) (hw2 : w < 0) (hw3 : w ^ 3 - 2 * q * w - q ^ 2 = 0)
    (humin_gt : w < u_min) (humin_lt0 : u_min < 0) :
    ∃ δ > 0, ∀ u, u_min ≤ u → u ≤ 0 → u ^ 3 - 2 * q * u - q ^ 2 ≤ -δ := by
  have hcsq : Real.sqrt (2 * q / 3) ^ 2 = 2 * q / 3 := Real.sq_sqrt (by linarith)
  have hw_sq : w ^ 2 ≤ 2 * q / 3 := by nlinarith [Real.sqrt_nonneg (2 * q / 3)]
  have hquad_neg : u_min ^ 2 + u_min * w + w ^ 2 - 2 * q < 0 := by nlinarith
  set δ := -(u_min - w) * (u_min ^ 2 + u_min * w + w ^ 2 - 2 * q)
  have hδ : 0 < δ := by simp only [δ]; nlinarith
  refine ⟨δ, hδ, fun u hu1 hu2 => ?_⟩
  have hfac : u ^ 3 - 2 * q * u - q ^ 2 = (u - w) * (u ^ 2 + u * w + w ^ 2 - 2 * q) := by
    linear_combination hw3
  have h1 : u_min - w ≤ u - w := by linarith
  have h2 : u ^ 2 + u * w + w ^ 2 - 2 * q ≤ u_min ^ 2 + u_min * w + w ^ 2 - 2 * q := by nlinarith
  rw [hfac]; simp only [δ]; nlinarith

lemma regionVIII_spZero {q v w ε : ℝ} (hq0 : 0 < q) (hq1 : q < 32 / 27)
    (hw1 : -Real.sqrt (2 * q / 3) ≤ w) (hw2 : w < 0) (hw3 : w ^ 3 - 2 * q * w - q ^ 2 = 0)
    (hv1 : -2 < v) (hv2 : v < q / w) (hε : 0 < ε) : HasSPZero q v ε := by
  obtain ⟨_, hw_lt, hqw_lo, hqw_hi, hqw_id⟩ := branch2_w_bounds hq0 hq1 hw1 hw2 hw3
  have hv_lt_m1 : v < -1 := by linarith
  have hv_par_gt : w < v * (v + 2) := by
    have hdiff : v * (v + 2) - w = (v - q / w) * (v + q / w + 2) := by
      linear_combination hqw_id
    nlinarith
  have hv_par_lt : v * (v + 2) < 0 := by nlinarith
  -- Construct an SPGraph G with G.HasSer and a nearby v' ∈ (-2, -1) with |v' - v| < ε / 2
  -- such that G.toTTG.B q v' ≠ 0 and 0 < G.toTTG.A q v' / G.toTTG.B q v'
  have hex_G : ∃ (v' : ℝ) (G : SPGraph), |v' - v| < ε / 2 ∧ -2 < v' ∧ v' < -1 ∧
      G.HasSer ∧ G.toTTG.B q v' ≠ 0 ∧ 0 < G.toTTG.A q v' / G.toTTG.B q v' := by
    by_cases hgt_mid : -q / 2 < v * (v + 2)
    · let H : SPGraph := .par .edge .edge
      let G : SPGraph := (SPGraph.ser .edge .edge).subst H
      have hGS : G.HasSer := SPGraph.subst_hasSer (Or.inl trivial)
      have hHA : H.toTTG.A q v = v * (v + 2) := by
        simp only [H, SPGraph.toTTG]
        rw [(TTG.edge.par_A_B TTG.edge q v).1, (TTG.edge_A_B q v).1, (TTG.edge_A_B q v).2]; ring
      have hHB : H.toTTG.B q v = 1 := by
        simp only [H, SPGraph.toTTG]
        rw [(TTG.edge.par_A_B TTG.edge q v).2, (TTG.edge_A_B q v).2]; ring
      obtain ⟨c, hc, hGA, hGB⟩ := SPGraph.subst_A_B (SPGraph.ser .edge .edge) H q v
        (by rw [hHB]; exact one_ne_zero)
      have hHv : H.toTTG.A q v / H.toTTG.B q v = v * (v + 2) := by rw [hHA, hHB, div_one]
      rw [hHv] at hGA hGB
      have hP2A : (SPGraph.ser .edge .edge).toTTG.A q (v * (v + 2)) = (v * (v + 2)) ^ 2 := by
        simp only [SPGraph.toTTG]; rw [(TTG.edge.ser_A_B TTG.edge q _).1, (TTG.edge_A_B q _).1]; ring
      have hP2B : (SPGraph.ser .edge .edge).toTTG.B q (v * (v + 2)) = q + 2 * (v * (v + 2)) := by
        simp only [SPGraph.toTTG]
        rw [(TTG.edge.ser_A_B TTG.edge q _).2, (TTG.edge_A_B q _).1, (TTG.edge_A_B q _).2]; ring
      refine ⟨v, G, by simpa using half_pos hε, hv1, hv_lt_m1, hGS, ?_, ?_⟩
      · change ((SPGraph.ser .edge .edge).subst H).toTTG.B q v ≠ 0
        rw [hGB, hP2B]; exact mul_ne_zero hc (by linarith)
      · change 0 < ((SPGraph.ser .edge .edge).subst H).toTTG.A q v /
          ((SPGraph.ser .edge .edge).subst H).toTTG.B q v
        rw [hGA, hGB, mul_div_mul_left _ _ hc, hP2A, hP2B]
        exact div_pos (sq_pos_of_neg hv_par_lt) (by linarith)
    · set u_min := (w + v * (v + 2)) / 2
      have humin_gt_w : w < u_min := by simp only [u_min]; linarith
      have humin_lt : u_min < v * (v + 2) := by simp only [u_min]; linarith
      have humin_half : u_min < -q / 2 := by linarith
      obtain ⟨δ, hδ, hP⟩ := branch2_cubic_neg hq0 hw1 hw2 hw3 humin_gt_w (by linarith)
      have hcont : ContinuousAt (fun x : ℝ => x * (x + 2)) v :=
        continuousAt_id.mul (continuousAt_id.add continuousAt_const)
      have hev := hcont.eventually (Ioo_mem_nhds humin_lt hv_par_lt)
      rcases Metric.eventually_nhds_iff.mp hev with ⟨r0, hr0, hr0_spec⟩
      set r := min (ε / 2) (min r0 (min ((v + 2) / 2) ((-1 - v) / 2)))
      have hr : 0 < r := lt_min (half_pos hε) (lt_min hr0 (lt_min (by linarith) (by linarith)))
      let H : SPGraph := .par .edge .edge
      have hH_range : ∀ v', |v' - v| < r →
          H.toTTG.B q v' ≠ 0 ∧ u_min < H.toTTG.A q v' / H.toTTG.B q v' ∧
            H.toTTG.A q v' / H.toTTG.B q v' < 0 := by
        intro v' hv'
        have hHA : H.toTTG.A q v' = v' * (v' + 2) := by
          simp only [H, SPGraph.toTTG]
          rw [(TTG.edge.par_A_B TTG.edge q v').1, (TTG.edge_A_B q v').1, (TTG.edge_A_B q v').2]; ring
        have hHB : H.toTTG.B q v' = 1 := by
          simp only [H, SPGraph.toTTG]
          rw [(TTG.edge.par_A_B TTG.edge q v').2, (TTG.edge_A_B q v').2]; ring
        rw [hHA, hHB, div_one]
        have hr0' : dist v' v < r0 := by
          rw [Real.dist_eq]
          exact lt_of_lt_of_le hv' (le_trans (min_le_right _ _) (min_le_left _ _))
        have hmem := hr0_spec hr0'
        exact ⟨one_ne_zero, hmem.1, hmem.2⟩
      obtain ⟨v', G, hv'_close, hGS, hGBne, hGr⟩ :=
        diamond_escape hq0 hδ humin_half hP H hr hH_range
      have hv'1 : -2 < v' := by
        have h1 : |v' - v| < (v + 2) / 2 :=
          lt_of_lt_of_le hv'_close (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
        linarith [(abs_lt.mp h1).1]
      have hv'2 : v' < -1 := by
        have h2 : |v' - v| < (-1 - v) / 2 :=
          lt_of_lt_of_le hv'_close (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
        linarith [(abs_lt.mp h2).2]
      exact ⟨v', G, lt_of_lt_of_le hv'_close (min_le_left _ _), hv'1, hv'2, hGS, hGBne, hGr⟩
  rcases hex_G with ⟨v', G, hv'_close, hv'1, hv'2, hGS, hGBne, hGr⟩
  by_cases hq_eq1 : q = 1
  · -- Perturb q slightly away from 1 using continuity of G.A and G.B in q
    have hcontA : ContinuousAt (fun t => G.toTTG.A t v') q := (G.toTTG.A_B_continuous v').1.continuousAt
    have hcontB : ContinuousAt (fun t => G.toTTG.B t v') q := (G.toTTG.A_B_continuous v').2.continuousAt
    have hev := (hcontB.eventually_ne hGBne).and ((hcontA.div hcontB hGBne).eventually (Ioi_mem_nhds hGr))
    rcases Metric.eventually_nhds_iff.mp hev with ⟨δ0, hδ0, hδ0_spec⟩
    set q1 := q - min (ε / 4) (min (δ0 / 2) (1 / 2))
    have hstep : 0 < min (ε / 4) (min (δ0 / 2) (1 / 2)) :=
      lt_min (by linarith) (lt_min (half_pos hδ0) (by norm_num))
    have hq1_dist : dist q1 q < δ0 := by
      rw [Real.dist_eq, abs_of_neg (by simp only [q1]; linarith)]
      have : min (ε / 4) (min (δ0 / 2) (1 / 2)) ≤ δ0 / 2 :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      simp only [q1]; linarith
    have hq1_spec := hδ0_spec hq1_dist
    have hq1_close : |q1 - q| < ε / 2 := by
      rw [abs_of_neg (by simp only [q1]; linarith)]
      have : min (ε / 4) (min (δ0 / 2) (1 / 2)) ≤ ε / 4 := min_le_left _ _
      simp only [q1]; linarith
    have hq1_pos : 0 < q1 := by
      have : min (ε / 4) (min (δ0 / 2) (1 / 2)) ≤ 1 / 2 :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      simp only [q1]; linarith
    have hq1_ne1 : q1 ≠ 1 := by simp only [q1]; linarith
    have hsp := hasSPZero_of_hasSer (ne_of_gt hq1_pos) hq1_ne1 (by linarith) (half_pos hε)
      G hGS hq1_spec.1 (Or.inr (Or.inr (Or.inl ⟨hv'1, hv'2, hq1_spec.2⟩)))
    exact hsp.of_shift hq1_close hv'_close
  · have hsp := hasSPZero_of_hasSer (ne_of_gt hq0) hq_eq1 (by linarith) (half_pos hε)
      G hGS hGBne (Or.inr (Or.inr (Or.inl ⟨hv'1, hv'2, hGr⟩)))
    exact hsp.of_shift (by simp [half_pos hε]) hv'_close

lemma branch2a_spZero {q v w ε : ℝ} (hq0 : 0 < q) (hq1 : q < 32 / 27)
    (hw1 : -Real.sqrt (2 * q / 3) ≤ w) (hw2 : w < 0) (hw3 : w ^ 3 - 2 * q * w - q ^ 2 = 0)
    (hv : v < q / w) (hε : 0 < ε) : HasSPZero q v ε := by
  by_cases hv_lt : v < -2
  · by_cases hq_lt1 : q < 1
    · exact regionII_spZero hq0 hq_lt1 hv_lt hε
    · by_cases hq_gt1 : 1 < q
      · exact regionIII_spZero hq_gt1 (by linarith) hv_lt hε
      · have hq_eq1 : q = 1 := by linarith
        set q1 := 1 - min (ε / 4) (1 / 2)
        have hq1_pos : 0 < q1 := by simp only [q1]; linarith [min_le_right (ε / 4) (1 / 2 : ℝ)]
        have hq1_lt1 : q1 < 1 := by simp only [q1]; linarith [lt_min (show (0 : ℝ) < ε / 4 by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
        have hq1_close : |q1 - q| < ε / 2 := by
          rw [hq_eq1, abs_of_neg (by linarith)]
          simp only [q1]; linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
        exact (regionII_spZero hq1_pos hq1_lt1 hv_lt (half_pos hε)).of_shift hq1_close
          (by simp [half_pos hε])
  · by_cases hv_gt : -2 < v
    · exact regionVIII_spZero hq0 hq1 hw1 hw2 hw3 hv_gt hv hε
    · have hv_eq : v = -2 := by linarith
      set v1 := -2 - ε / 4
      have hv1_lt : v1 < -2 := by simp only [v1]; linarith
      have hv1_close : |v1 - v| < ε / 2 := by
        rw [hv_eq, abs_of_neg (by simp only [v1]; linarith)]; simp only [v1]; linarith
      by_cases hq_lt1 : q < 1
      · exact (regionII_spZero hq0 hq_lt1 hv1_lt (half_pos hε)).of_shift (by simp [half_pos hε]) hv1_close
      · by_cases hq_gt1 : 1 < q
        · exact (regionIII_spZero hq_gt1 (by linarith) hv1_lt (half_pos hε)).of_shift
            (by simp [half_pos hε]) hv1_close
        · have hq_eq1 : q = 1 := by linarith
          set q1 := 1 - min (ε / 4) (1 / 2)
          have hq1_pos : 0 < q1 := by simp only [q1]; linarith [min_le_right (ε / 4) (1 / 2 : ℝ)]
          have hq1_lt1 : q1 < 1 := by simp only [q1]; linarith [lt_min (show (0 : ℝ) < ε / 4 by linarith) (by norm_num : (0 : ℝ) < 1 / 2)]
          have hq1_close : |q1 - q| < ε / 2 := by
            rw [hq_eq1, abs_of_neg (by linarith)]
            simp only [q1]; linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
          exact (regionII_spZero hq1_pos hq1_lt1 hv1_lt (half_pos hε)).of_shift hq1_close hv1_close

lemma branch3_lt2_spZero {q v ε : ℝ} (hq1 : 32 / 27 < q) (hq2 : q < 2)
    (hv : v < -1) (hε : 0 < ε) : HasSPZero q v ε := by
  by_cases hv_lt : v < -2
  · exact regionIII_spZero (by linarith) hq2 hv_lt hε
  · by_cases hv_gt : -2 < v
    · exact regionIX_spZero hq1 hq2 hv_gt hv hε
    · have hv_eq : v = -2 := by linarith
      set v1 := -2 - ε / 4
      have hv1_close : |v1 - v| < ε / 2 := by
        rw [hv_eq, abs_of_neg (by simp only [v1]; linarith)]; simp only [v1]; linarith
      exact (regionIII_spZero (by linarith) hq2 (by simp only [v1]; linarith) (half_pos hε)).of_shift
        (by simp [half_pos hε]) hv1_close

lemma branch3_gt2_zero {q v ε : ℝ} (hq2 : 2 < q) (hq4 : q < 4) (hq3 : q ≠ 3)
    (hv0 : v < 0) (hε : 0 < ε) : HasZero q v ε := by
  have hni : ∀ k : ℕ, q ≠ (k : ℝ) := by
    intro k hk
    have hk_gt : 2 < k := by exact_mod_cast (hk ▸ hq2)
    have hk_lt : k < 4 := by exact_mod_cast (hk ▸ hq4)
    have hk3 : k = 3 := by omega
    exact hq3 (by rw [hk, hk3]; norm_num)
  by_cases h1 : v < -q
  · exact regionIV_zero hq2 hq4 hq3 h1 hε
  · by_cases h2 : v = -q
    · set v1 := -q - ε / 4
      have hv1_close : |v1 - v| < ε / 2 := by
        rw [h2, abs_of_neg (by simp only [v1]; linarith)]; simp only [v1]; linarith
      exact (regionIV_zero hq2 hq4 hq3 (by simp only [v1]; linarith) (half_pos hε)).of_shift
        (by simp [half_pos hε]) hv1_close
    · have hv_gt_mq : -q < v := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : v < -2
      · exact (regionV_spZero hq2 hv_gt_mq h3 hε).to_hasZero
      · by_cases h4 : v = -2
        · set v1 := -2 - min (ε / 4) ((q - 2) / 2)
          have hstep : 0 < min (ε / 4) ((q - 2) / 2) := lt_min (by linarith) (by linarith)
          have hv1_close : |v1 - v| < ε / 2 := by
            rw [h4, abs_of_neg (by simp only [v1]; linarith)]
            simp only [v1]; linarith [min_le_left (ε / 4) ((q - 2) / 2)]
          have hv1_lo : -q < v1 := by
            simp only [v1]; linarith [min_le_right (ε / 4) ((q - 2) / 2)]
          exact (regionV_spZero hq2 hv1_lo (by simp only [v1]; linarith) (half_pos hε)).to_hasZero.of_shift
            (by simp [half_pos hε]) hv1_close
        · have hv_gt_m2 : -2 < v := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          by_cases h5 : v < -1
          · by_cases h6 : 0 < q + 2 * v
            · exact (path2_spZero (by linarith) (by linarith) hv_gt_m2 h5 h6 hε).to_hasZero
            · by_cases h7 : q + 2 * v < 0
              · exact (regionVI_spZero hq2 hv_gt_m2 h5 h7 hε).to_hasZero
              · have hv_mid : v = -q / 2 := by linarith
                set v1 := -q / 2 + min (ε / 4) ((q / 2 - 1) / 2)
                have hstep : 0 < min (ε / 4) ((q / 2 - 1) / 2) := lt_min (by linarith) (by linarith)
                have hv1_close : |v1 - v| < ε / 2 := by
                  rw [hv_mid, abs_of_pos (by simp only [v1]; linarith)]
                  simp only [v1]; linarith [min_le_left (ε / 4) ((q / 2 - 1) / 2)]
                have hv1_hi : v1 < -1 := by
                  simp only [v1]; linarith [min_le_right (ε / 4) ((q / 2 - 1) / 2)]
                exact (path2_spZero (q := q) (v := v1) (by linarith) (by linarith)
                  (by simp only [v1]; linarith) hv1_hi (by simp only [v1]; linarith)
                  (half_pos hε)).to_hasZero.of_shift (by simp [half_pos hε]) hv1_close
          · by_cases h8 : v = -1
            · set v1 := -1 + min (ε / 4) (1 / 2)
              have hstep : 0 < min (ε / 4) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
              have hv1_close : |v1 - v| < ε / 2 := by
                rw [h8, abs_of_pos (by simp only [v1]; linarith)]
                simp only [v1]; linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
              have hv1_hi : v1 < 0 := by
                simp only [v1]; linarith [min_le_right (ε / 4) (1 / 2 : ℝ)]
              exact (regionVII_zero hq2 hni (by simp only [v1]; linarith) hv1_hi (half_pos hε)).of_shift
                (by simp [half_pos hε]) hv1_close
            · have hv_gt_m1 : -1 < v := lt_of_le_of_ne (not_lt.mp h5) (Ne.symm h8)
              exact regionVII_zero hq2 hni hv_gt_m1 hv0 hε

lemma branch3_zero {q v ε : ℝ} (hq1 : 32 / 27 < q) (hq4 : q < 4) (hv0 : v < 0) (hε : 0 < ε) :
    HasZero q v ε := by
  by_cases hq_lt2 : q < 2
  · by_cases hv_lt1 : v < -1
    · exact (branch3_lt2_spZero hq1 hq_lt2 hv_lt1 hε).to_hasZero
    · by_cases hv_gt1 : -1 < v
      · have hqv : q / v < -1 := by rw [div_lt_iff_of_neg hv0]; linarith
        exact dual_of_hasSPZero (by linarith) (by linarith) hε fun δ hδ =>
          branch3_lt2_spZero hq1 hq_lt2 hqv hδ
      · have hv_eq1 : v = -1 := by linarith
        set v1 := -1 - ε / 4
        have hv1_close : |v1 - v| < ε / 2 := by
          rw [hv_eq1, abs_of_neg (by simp only [v1]; linarith)]; simp only [v1]; linarith
        exact (branch3_lt2_spZero hq1 hq_lt2 (by simp only [v1]; linarith) (half_pos hε)).to_hasZero.of_shift
          (by simp [half_pos hε]) hv1_close
  · by_cases hq_gt2 : 2 < q
    · by_cases hq3 : q = 3
      · set q1 := 3 + min (ε / 4) (1 / 2)
        have hstep : 0 < min (ε / 4) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
        have hq1_close : |q1 - q| < ε / 2 := by
          rw [hq3, abs_of_pos (by simp only [q1]; linarith)]
          simp only [q1]; linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
        have hq1_lt4 : q1 < 4 := by
          simp only [q1]; linarith [min_le_right (ε / 4) (1 / 2 : ℝ)]
        exact (branch3_gt2_zero (by simp only [q1]; linarith) hq1_lt4 (by simp only [q1]; linarith)
          hv0 (half_pos hε)).of_shift hq1_close (by simp [half_pos hε])
      · exact branch3_gt2_zero hq_gt2 hq4 hq3 hv0 hε
    · have hq_eq2 : q = 2 := by linarith
      set q1 := 2 + min (ε / 4) (1 / 2)
      have hstep : 0 < min (ε / 4) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
      have hq1_close : |q1 - q| < ε / 2 := by
        rw [hq_eq2, abs_of_pos (by simp only [q1]; linarith)]
        simp only [q1]; linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
      have hq1_lt3 : q1 < 3 := by
        simp only [q1]; linarith [min_le_right (ε / 4) (1 / 2 : ℝ)]
      exact (branch3_gt2_zero (by simp only [q1]; linarith) (by linarith) (by linarith)
        hv0 (half_pos hε)).of_shift hq1_close (by simp [half_pos hε])

lemma branch4_nonint_zero {q v ε : ℝ} (hq4 : 4 < q) (hni : ∀ k : ℕ, q ≠ (k : ℝ))
    (hv1 : -q < v) (hv0 : v < 0) (hε : 0 < ε) : HasZero q v ε := by
  by_cases h1 : v < -2
  · exact (regionV_spZero (by linarith) hv1 h1 hε).to_hasZero
  · by_cases h2 : v = -2
    · set v1 := -2 - min (ε / 4) 1
      have hstep : 0 < min (ε / 4) (1 : ℝ) := lt_min (by linarith) one_pos
      have hv1_close : |v1 - v| < ε / 2 := by
        rw [h2, abs_of_neg (by simp only [v1]; linarith)]
        simp only [v1]; linarith [min_le_left (ε / 4) (1 : ℝ)]
      have hv1_lo : -q < v1 := by simp only [v1]; linarith [min_le_right (ε / 4) (1 : ℝ)]
      exact (regionV_spZero (by linarith) hv1_lo (by simp only [v1]; linarith)
        (half_pos hε)).to_hasZero.of_shift (by simp [half_pos hε]) hv1_close
    · have hv_gt_m2 : -2 < v := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      by_cases h3 : v < -1
      · exact (path2_spZero (by linarith) (by linarith) hv_gt_m2 h3 (by linarith) hε).to_hasZero
      · by_cases h4 : v = -1
        · set v1 := -1 + min (ε / 4) (1 / 2)
          have hstep : 0 < min (ε / 4) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
          have hv1_close : |v1 - v| < ε / 2 := by
            rw [h4, abs_of_pos (by simp only [v1]; linarith)]
            simp only [v1]; linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
          have hv1_hi : v1 < 0 := by simp only [v1]; linarith [min_le_right (ε / 4) (1 / 2 : ℝ)]
          exact (regionVII_zero (by linarith) hni (by simp only [v1]; linarith) hv1_hi
            (half_pos hε)).of_shift (by simp [half_pos hε]) hv1_close
        · have hv_gt_m1 : -1 < v := lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4)
          exact regionVII_zero (by linarith) hni hv_gt_m1 hv0 hε

theorem part2 :
    ∀ q v : ℝ, DensityRegion q v → ∀ ε : ℝ, 0 < ε →
      ∃ (n m : ℕ) (a b : Fin m → Fin n) (q' v' : ℝ),
        |q' - q| < ε ∧ |v' - v| < ε ∧ q' ≠ 0 ∧ v' ≠ 0 ∧
          randomCluster a b q' v' = 0 := by
  intro q v hreg ε hε
  change HasZero q v ε
  rcases hreg with ⟨hq, hv⟩ | ⟨hq0, hq1, w, hw1, hw2, hw3, hv⟩ | ⟨hq1, hq4, hv0⟩ | ⟨hq4, hv1, hv0⟩
  · -- Branch 1: q < 0 ∧ (v < -2 ∨ (0 < v ∧ v < -q / 2))
    rcases hv with hv_lt | ⟨hv_pos, hv_hi⟩
    · exact (regionI_spZero hq hv_lt hε).to_hasZero
    · have hqv : q / v < -2 := by rw [div_lt_iff₀ hv_pos]; linarith
      exact dual_of_hasSPZero (by linarith) (by linarith) hε fun δ hδ =>
        regionI_spZero hq hqv hδ
  · -- Branch 2: 0 < q ≤ 32 / 27
    by_cases hq_lt : q < 32 / 27
    · rcases hv with hv_lt | ⟨hv_gt, hv_neg⟩
      · exact (branch2a_spZero hq0 hq_lt hw1 hw2 hw3 hv_lt hε).to_hasZero
      · have hqv : q / v < q / w := by
          have hdiff : q / w - q / v = q * (v - w) / (w * v) := by
            field_simp [ne_of_lt hw2, ne_of_lt hv_neg]
          have hpos : 0 < q * (v - w) / (w * v) :=
            div_pos (mul_pos hq0 (by linarith)) (mul_pos_of_neg_of_neg hw2 hv_neg)
          linarith
        exact dual_of_hasSPZero (by linarith) (by linarith) hε fun δ hδ =>
          branch2a_spZero hq0 hq_lt hw1 hw2 hw3 hqv hδ
    · have hq_eq : q = 32 / 27 := by linarith
      have hv0 : v < 0 := by
        rcases hv with hv_lt | ⟨_, hv_neg⟩
        · have : q / w < 0 := div_neg_of_pos_of_neg hq0 hw2
          linarith
        · exact hv_neg
      set q1 := 32 / 27 + min (ε / 4) 1
      have hstep : 0 < min (ε / 4) (1 : ℝ) := lt_min (by linarith) one_pos
      have hq1_close : |q1 - q| < ε / 2 := by
        rw [hq_eq, abs_of_pos (by simp only [q1]; linarith)]
        simp only [q1]; linarith [min_le_left (ε / 4) (1 : ℝ)]
      have hq1_lt4 : q1 < 4 := by simp only [q1]; linarith [min_le_right (ε / 4) (1 : ℝ)]
      exact (branch3_zero (by simp only [q1]; linarith) hq1_lt4 hv0 (half_pos hε)).of_shift
        hq1_close (by simp [half_pos hε])
  · -- Branch 3: 32 / 27 < q < 4 ∧ v < 0
    exact branch3_zero hq1 hq4 hv0 hε
  · -- Branch 4: 4 < q ∧ -q < v < 0
    by_cases hni : ∀ k : ℕ, q ≠ (k : ℝ)
    · exact branch4_nonint_zero hq4 hni hv1 hv0 hε
    · push Not at hni
      rcases hni with ⟨k0, hk0⟩
      set q1 := q + min (ε / 4) (1 / 2)
      have hstep : 0 < min (ε / 4) (1 / 2 : ℝ) := lt_min (by linarith) (by norm_num)
      have hq1_close : |q1 - q| < ε / 2 := by
        rw [abs_of_pos (by simp only [q1]; linarith)]
        simp only [q1]; linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
      have hni1 : ∀ k : ℕ, q1 ≠ (k : ℝ) := by
        intro k hk
        have hstep_le : min (ε / 4) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
        have hlt1 : (k0 : ℝ) < (k : ℝ) := by simp only [q1] at hk; linarith
        have hlt2 : (k : ℝ) < (k0 : ℝ) + 1 := by simp only [q1] at hk; linarith
        have hk1 : k0 < k := by exact_mod_cast hlt1
        have hk2 : k < k0 + 1 := by exact_mod_cast hlt2
        omega
      exact (branch4_nonint_zero (by simp only [q1]; linarith) hni1 (by simp only [q1]; linarith)
        hv0 (half_pos hε)).of_shift hq1_close (by simp [half_pos hε])

end Mo222201

theorem OMA.solution : type_of% @OMA.S_mo_222201.main :=
  ⟨Mo222201.part1, Mo222201.part2⟩
