import OMAStatements.S_oeis_a337015

-- Problem: A337015: Number of distinct transitive subgroups of S_n, counting conjugates as distinct.
-- Upstream: formal-conjectures statements/oeis-a337015.lean:0 (declaration OMA.S_oeis_a337015.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)

namespace OMA.A337015Disproof

open Equiv Equiv.Perm Finset MulAction
open scoped Pointwise

section Defs

private def L (m : ℕ) : ℕ := Nat.log 2 m + 1
private def R2 (m : ℕ) : ℕ := Nat.sqrt m
private def R4 (m : ℕ) : ℕ := Nat.sqrt (Nat.sqrt m)

private def subsetWeight {α : Type*} (m a : ℕ) (B : Finset α) : ℕ :=
  a ^ B.card * (m - a) ^ (m - B.card)

private def flipBit (p k : ℕ) (hk : 4 * k ≤ 2 * p) (w : Fin (2 * k) → ZMod 2)
    (x : Fin (2 * p)) : Fin (2 * p) :=
  if hx : x.val < 4 * k then
    if w ⟨x.val / 2, by omega⟩ = 1 then
      if hm : x.val % 2 = 0 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩
    else x
  else x

private lemma flipBit_involutive (p k : ℕ) (hk : 4 * k ≤ 2 * p) (w : Fin (2 * k) → ZMod 2)
    (x : Fin (2 * p)) : flipBit p k hk w (flipBit p k hk w x) = x := by
  dsimp [flipBit]
  by_cases hx : x.val < 4 * k
  · simp only [hx, dite_true]
    by_cases hw : w ⟨x.val / 2, by omega⟩ = 1
    · simp only [hw, ite_true]
      by_cases hm : x.val % 2 = 0
      · have hx1 : x.val + 1 < 4 * k := by omega
        have hdiv : (⟨(x.val + 1) / 2, by omega⟩ : Fin (2 * k)) = ⟨x.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hm1 : ¬ (x.val + 1) % 2 = 0 := by omega
        simp only [hm, dite_true, hx1, hdiv, hw, ite_true, hm1, dite_false]
        exact Fin.ext (by dsimp)
      · have hx1 : x.val - 1 < 4 * k := by omega
        have hdiv : (⟨(x.val - 1) / 2, by omega⟩ : Fin (2 * k)) = ⟨x.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hm1 : (x.val - 1) % 2 = 0 := by omega
        simp only [hm, dite_false, hx1, hdiv, hw, ite_true, hm1, dite_true]
        exact Fin.ext (by dsimp; omega)
    · simp only [hw, ite_false, hx, dite_true]
  · simp only [hx, dite_false]

private lemma flipBit_add (p k : ℕ) (hk : 4 * k ≤ 2 * p)
    (w₁ w₂ : Fin (2 * k) → ZMod 2) (x : Fin (2 * p)) :
    flipBit p k hk (w₁ + w₂) x = flipBit p k hk w₁ (flipBit p k hk w₂ x) := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  dsimp [flipBit]
  by_cases hx : x.val < 4 * k
  · simp only [hx, dite_true]
    rcases hz2 (w₁ ⟨x.val / 2, by omega⟩) with h1 | h1 <;>
      rcases hz2 (w₂ ⟨x.val / 2, by omega⟩) with h2 | h2
    · simp only [h1, h2, add_zero, show (0 : ZMod 2) ≠ 1 by decide, ite_false, hx, dite_true]
    · by_cases hm : x.val % 2 = 0
      · have hx1 : x.val + 1 < 4 * k := by omega
        have hdiv : (⟨(x.val + 1) / 2, by omega⟩ : Fin (2 * k)) = ⟨x.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [h1, h2, zero_add, ite_true, hm, dite_true, hx1, hdiv,
          show (0 : ZMod 2) ≠ 1 by decide, ite_false]
      · have hx1 : x.val - 1 < 4 * k := by omega
        have hdiv : (⟨(x.val - 1) / 2, by omega⟩ : Fin (2 * k)) = ⟨x.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [h1, h2, zero_add, ite_true, hm, dite_false, hx1, dite_true, hdiv,
          show (0 : ZMod 2) ≠ 1 by decide, ite_false]
    · simp only [h1, h2, add_zero, show (0 : ZMod 2) ≠ 1 by decide, ite_false, hx, dite_true,
        ite_true]
    · by_cases hm : x.val % 2 = 0
      · have hx1 : x.val + 1 < 4 * k := by omega
        have hdiv : (⟨(x.val + 1) / 2, by omega⟩ : Fin (2 * k)) = ⟨x.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hm1 : ¬ (x.val + 1) % 2 = 0 := by omega
        simp only [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide, show (0 : ZMod 2) ≠ 1 by decide,
          ite_false, ite_true, hm, dite_true, hx1, hdiv, hm1, dite_false]
        exact Fin.ext (by dsimp)
      · have hx1 : x.val - 1 < 4 * k := by omega
        have hdiv : (⟨(x.val - 1) / 2, by omega⟩ : Fin (2 * k)) = ⟨x.val / 2, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hm1 : (x.val - 1) % 2 = 0 := by omega
        simp only [h1, h2, show (1 : ZMod 2) + 1 = 0 by decide, show (0 : ZMod 2) ≠ 1 by decide,
          ite_false, ite_true, hm, dite_false, hx1, hdiv, hm1, dite_true]
        exact Fin.ext (by dsimp; omega)
  · simp only [hx, dite_false]

private def permOfVec (p k : ℕ) (hk : 4 * k ≤ 2 * p) (w : Fin (2 * k) → ZMod 2) :
    Perm (Fin (2 * p)) where
  toFun := flipBit p k hk w
  invFun := flipBit p k hk w
  left_inv := flipBit_involutive p k hk w
  right_inv := flipBit_involutive p k hk w

private def vecOfMat {k : ℕ} (M : Fin k → Fin k → ZMod 2) (u : Fin k → ZMod 2) :
    Fin (2 * k) → ZMod 2 :=
  fun i => if hi : i.val < k then u ⟨i.val, hi⟩
           else ∑ j : Fin k, M ⟨i.val - k, by omega⟩ j * u j

private def graphHom (p k : ℕ) (hk : 4 * k ≤ 2 * p) (M : Fin k → Fin k → ZMod 2) :
    Multiplicative (Fin k → ZMod 2) →* Perm (Fin (2 * p)) where
  toFun u := permOfVec p k hk (vecOfMat M (Multiplicative.toAdd u))
  map_one' := by
    apply Equiv.Perm.ext
    intro x
    change flipBit p k hk (vecOfMat M 0) x = x
    have h0 : vecOfMat M 0 = 0 := by
      funext i
      dsimp [vecOfMat]
      split_ifs <;> simp
    rw [h0]
    simp [flipBit]
  map_mul' u v := by
    apply Equiv.Perm.ext
    intro x
    change flipBit p k hk (vecOfMat M (Multiplicative.toAdd u + Multiplicative.toAdd v)) x =
      flipBit p k hk (vecOfMat M (Multiplicative.toAdd u))
        (flipBit p k hk (vecOfMat M (Multiplicative.toAdd v)) x)
    have hadd : vecOfMat M (Multiplicative.toAdd u + Multiplicative.toAdd v) =
        vecOfMat M (Multiplicative.toAdd u) + vecOfMat M (Multiplicative.toAdd v) := by
      funext i
      dsimp [vecOfMat]
      split_ifs with hi
      · rfl
      · simp [mul_add, Finset.sum_add_distrib]
    rw [hadd]
    exact flipBit_add p k hk _ _ x

private def orbEq {α : Type*} (G : Subgroup (Perm α)) (w u v : α) : Prop :=
  ∃ g : G, (g : Perm α) w = w ∧ (g : Perm α) u = v

private noncomputable def sepSet {α : Type*} [Fintype α]
    (G : Subgroup (Perm α)) (u v : α) : Finset α :=
  letI := Classical.decEq α
  letI := Classical.decPred (fun w => ¬ orbEq G w u v)
  Finset.univ.filter (fun w => ¬ orbEq G w u v)

private noncomputable def graphBall {α : Type*} [Fintype α]
    (E : α → α → Prop) : ℕ → α → Finset α
  | 0, x => {x}
  | k + 1, x =>
      letI := Classical.decEq α
      let prev := graphBall E k x
      letI := Classical.decPred (fun y => ∃ z ∈ prev, E z y)
      prev ∪ Finset.univ.filter (fun y => ∃ z ∈ prev, E z y)

private def dirOrb {α : Type*} (G : Subgroup (Perm α)) (x₀ y₀ x y : α) : Prop :=
  ∃ g : G, (g : Perm α) x₀ = x ∧ (g : Perm α) y₀ = y

private def symOrb {α : Type*} (G : Subgroup (Perm α)) (x₀ y₀ x y : α) : Prop :=
  dirOrb G x₀ y₀ x y ∨ dirOrb G x₀ y₀ y x

private def blkRel {α : Type*} (G : Subgroup (Perm α)) (x₀ : α)
    (B₀ : Set (SubMulAction.ofStabilizer G x₀)) (x u v : α) : Prop :=
  ∃ g : G, (g : Perm α) x₀ = x ∧
    ∃ a ∈ B₀, ∃ b ∈ B₀, (g : Perm α) a.1 = u ∧ (g : Perm α) b.1 = v

private def setStab {α : Type*} [Fintype α] [DecidableEq α]
    (G : Subgroup (Perm α)) (B : Finset α) : Subgroup G where
  carrier := {g : G | ∀ x ∈ B, (g : Perm α) x ∈ B}
  one_mem' := fun _ hx => hx
  mul_mem' := fun ha hb x hx => ha _ (hb x hx)
  inv_mem' := by
    intro g hg y hy
    have hsub : B.image (g : Perm α) ⊆ B := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact hg x hx
    have heq : B.image (g : Perm α) = B :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_image_of_injective _ (g : Perm α).injective])
    have hy' : y ∈ B.image (g : Perm α) := heq.symm ▸ hy
    obtain ⟨x, hx, hgx⟩ := Finset.mem_image.mp hy'
    change (g : Perm α)⁻¹ y ∈ B
    rw [← hgx]
    simpa using hx

private def restrictPerm {α : Type*} [Fintype α] [DecidableEq α]
    (G : Subgroup (Perm α)) (B : Finset α) : setStab G B →* Perm B where
  toFun g :=
    { toFun := fun x => ⟨(g.1 : Perm α) x.1, g.2 x.1 x.2⟩
      invFun := fun x => ⟨(g.1 : Perm α)⁻¹ x.1, (setStab G B).inv_mem g.2 x.1 x.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  map_one' := by
    apply Equiv.Perm.ext; intro x; exact Subtype.ext rfl
  map_mul' g₁ g₂ := by
    apply Equiv.Perm.ext; intro x; exact Subtype.ext rfl

private noncomputable def vecFun {β : Type*} {r q : ℕ}
    (e : Fin r × ZMod q ↪ β) (v : Fin r → ZMod q) (b : β) : β :=
  open scoped Classical in
  if h : ∃ p, e p = b then e (h.choose.1, h.choose.2 + v h.choose.1) else b

private lemma vecFun_zero {β : Type*} {r q : ℕ}
    (e : Fin r × ZMod q ↪ β) (b : β) : vecFun e 0 b = b := by
  classical
  dsimp [vecFun]
  split_ifs with h
  · simp [h.choose_spec]
  · rfl

private lemma vecFun_add {β : Type*} {r q : ℕ}
    (e : Fin r × ZMod q ↪ β) (u v : Fin r → ZMod q) (b : β) :
    vecFun e (u + v) b = vecFun e u (vecFun e v b) := by
  classical
  dsimp [vecFun]
  by_cases h : ∃ p, e p = b
  · rw [dif_pos h, dif_pos h]
    have h2 : ∃ p, e p = e (h.choose.1, h.choose.2 + v h.choose.1) :=
      ⟨(h.choose.1, h.choose.2 + v h.choose.1), rfl⟩
    rw [dif_pos h2]
    have hch : h2.choose = (h.choose.1, h.choose.2 + v h.choose.1) :=
      e.injective h2.choose_spec
    rw [hch]
    dsimp only [Pi.add_apply]
    congr 1; exact Prod.ext rfl (by ring)
  · rw [dif_neg h, dif_neg h, dif_neg h]

private noncomputable def vecHom {β : Type*} {r q : ℕ}
    (e : Fin r × ZMod q ↪ β) : Multiplicative (Fin r → ZMod q) →* Perm β where
  toFun v :=
    { toFun := vecFun e (Multiplicative.toAdd v)
      invFun := vecFun e (-Multiplicative.toAdd v)
      left_inv := fun b => by rw [← vecFun_add, neg_add_cancel, vecFun_zero]
      right_inv := fun b => by rw [← vecFun_add, add_neg_cancel, vecFun_zero] }
  map_one' := by
    apply Equiv.Perm.ext; intro b; exact vecFun_zero e b
  map_mul' u v := by
    apply Equiv.Perm.ext; intro b
    exact vecFun_add e (Multiplicative.toAdd u) (Multiplicative.toAdd v) b

private def permCongrMul {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := Equiv.permCongr e
  map_mul' σ τ := by
    apply Equiv.Perm.ext; intro x
    simp [Equiv.permCongr_apply]

private def shiftVec (p : ℕ) (v : Fin p → ZMod 2) : Fin p → ZMod 2 :=
  fun i => v (finRotate p i)

private lemma wreath2_fst_inj {p : ℕ} {σ : Perm (Fin p × ZMod 2)}
    (hσ : ∀ i b, (σ (i, b)).1 = (σ (i, 0)).1) :
    Function.Injective (fun i : Fin p => (σ (i, 0)).1) := by
  intro i₁ i₂ heq
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hne : (σ (i₁, 0)).2 ≠ (σ (i₁, 1)).2 := by
    intro h2
    have hpair : σ (i₁, 0) = σ (i₁, 1) := Prod.ext (hσ i₁ 1).symm h2
    have := congrArg Prod.snd (σ.injective hpair)
    exact zero_ne_one this
  have hcases : (σ (i₂, 0)).2 = (σ (i₁, 0)).2 ∨ (σ (i₂, 0)).2 = (σ (i₁, 1)).2 := by
    rcases hz2 (σ (i₁, 0)).2 with h1 | h1 <;>
      rcases hz2 (σ (i₁, 1)).2 with h2 | h2 <;>
      rcases hz2 (σ (i₂, 0)).2 with h3 | h3
    all_goals simp_all
  rcases hcases with h0 | h1
  · exact (congrArg Prod.fst (σ.injective (Prod.ext heq.symm h0))).symm
  · exfalso
    have hpair : σ (i₂, 0) = σ (i₁, 1) := Prod.ext (heq.symm.trans (hσ i₁ 1).symm) h1
    exact zero_ne_one (congrArg Prod.snd (σ.injective hpair))

private def wreath2 (p : ℕ) : Subgroup (Perm (Fin p × ZMod 2)) where
  carrier := {σ | ∀ i b, (σ (i, b)).1 = (σ (i, 0)).1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ i b
    change (σ (τ (i, b))).1 = (σ (τ (i, 0))).1
    have h1 : (τ (i, b)).1 = (τ (i, 0)).1 := hτ i b
    calc
      (σ (τ (i, b))).1 = (σ ((τ (i, b)).1, (τ (i, b)).2)).1 := rfl
      _ = (σ ((τ (i, b)).1, 0)).1 := hσ _ _
      _ = (σ ((τ (i, 0)).1, 0)).1 := by rw [h1]
      _ = (σ ((τ (i, 0)).1, (τ (i, 0)).2)).1 := (hσ _ _).symm
      _ = (σ (τ (i, 0))).1 := rfl
  inv_mem' := by
    intro σ hσ i b
    have hinj := wreath2_fst_inj hσ
    apply hinj
    have h1 : (σ ((σ⁻¹ (i, b)).1, 0)).1 = i := by
      rw [← hσ (σ⁻¹ (i, b)).1 (σ⁻¹ (i, b)).2, Prod.mk.eta]; simp
    have h2 : (σ ((σ⁻¹ (i, 0)).1, 0)).1 = i := by
      rw [← hσ (σ⁻¹ (i, 0)).1 (σ⁻¹ (i, 0)).2, Prod.mk.eta]; simp
    exact h1.trans h2.symm

private def wreath2Proj (p : ℕ) : wreath2 p →* Perm (Fin p) where
  toFun σ :=
    { toFun := fun i => (σ.1 (i, 0)).1
      invFun := fun i => (σ.1⁻¹ (i, 0)).1
      left_inv := fun i => by
        dsimp only
        have hinv := (wreath2 p).inv_mem σ.2
        have h := hinv (σ.1 (i, 0)).1 (σ.1 (i, 0)).2
        rw [← h, Prod.mk.eta]; simp
      right_inv := fun i => by
        dsimp only
        have h := σ.2 (σ.1⁻¹ (i, 0)).1 (σ.1⁻¹ (i, 0)).2
        rw [← h, Prod.mk.eta]; simp }
  map_one' := by apply Equiv.Perm.ext; intro i; rfl
  map_mul' σ τ := by
    apply Equiv.Perm.ext; intro i
    change (σ.1 (τ.1 (i, 0))).1 = (σ.1 ((τ.1 (i, 0)).1, 0)).1
    exact σ.2 (τ.1 (i, 0)).1 (τ.1 (i, 0)).2

private def wreath2KerVec (p : ℕ) (σ : (wreath2Proj p).ker) : Fin p → ZMod 2 :=
  fun i => (σ.1.1 (i, 0)).2

private lemma wreathP_fst_inj {p : ℕ} (hp : 0 < p) {σ : Perm (Fin 2 × Fin p)}
    (hσ : ∀ i j, (σ (i, j)).1 = (σ (i, ⟨0, hp⟩)).1) :
    Function.Injective (fun i : Fin 2 => (σ (i, ⟨0, hp⟩)).1) := by
  intro i₁ i₂ heq
  by_contra hne
  let k := (σ (i₁, ⟨0, hp⟩)).1
  have hall : ∀ x : Fin 2 × Fin p, (σ x).1 = k := by
    rintro ⟨i, j⟩
    have hne' : i₁.1 ≠ i₂.1 := fun e => hne (Fin.ext e)
    have h1 : i.1 < 2 := i.isLt
    have h2 : i₁.1 < 2 := i₁.isLt
    have h3 : i₂.1 < 2 := i₂.isLt
    rcases (by omega : i.1 = i₁.1 ∨ i.1 = i₂.1) with h | h
    · have hi : i = i₁ := Fin.ext h
      rw [hi]; exact hσ i₁ j
    · have hi : i = i₂ := Fin.ext h
      rw [hi]; exact (hσ i₂ j).trans heq.symm
  have hinj2 : Function.Injective (fun x : Fin 2 × Fin p => (σ x).2) := by
    intro x y h2
    exact σ.injective (Prod.ext ((hall x).trans (hall y).symm) h2)
  have hle := Fintype.card_le_of_injective _ hinj2
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  omega

private def wreathP (p : ℕ) (hp : 0 < p) : Subgroup (Perm (Fin 2 × Fin p)) where
  carrier := {σ | ∀ i j, (σ (i, j)).1 = (σ (i, ⟨0, hp⟩)).1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ i j
    change (σ (τ (i, j))).1 = (σ (τ (i, ⟨0, hp⟩))).1
    have h1 : (τ (i, j)).1 = (τ (i, ⟨0, hp⟩)).1 := hτ i j
    calc
      (σ (τ (i, j))).1 = (σ ((τ (i, j)).1, (τ (i, j)).2)).1 := rfl
      _ = (σ ((τ (i, j)).1, ⟨0, hp⟩)).1 := hσ _ _
      _ = (σ ((τ (i, ⟨0, hp⟩)).1, ⟨0, hp⟩)).1 := by rw [h1]
      _ = (σ ((τ (i, ⟨0, hp⟩)).1, (τ (i, ⟨0, hp⟩)).2)).1 := (hσ _ _).symm
      _ = (σ (τ (i, ⟨0, hp⟩))).1 := rfl
  inv_mem' := by
    intro σ hσ i j
    have hinj := wreathP_fst_inj hp hσ
    apply hinj
    have h1 : (σ ((σ⁻¹ (i, j)).1, ⟨0, hp⟩)).1 = i := by
      rw [← hσ (σ⁻¹ (i, j)).1 (σ⁻¹ (i, j)).2, Prod.mk.eta]; simp
    have h2 : (σ ((σ⁻¹ (i, ⟨0, hp⟩)).1, ⟨0, hp⟩)).1 = i := by
      rw [← hσ (σ⁻¹ (i, ⟨0, hp⟩)).1 (σ⁻¹ (i, ⟨0, hp⟩)).2, Prod.mk.eta]; simp
    exact h1.trans h2.symm

private def wreathPFix (p : ℕ) (hp : 0 < p) : Subgroup (wreathP p hp) where
  carrier := {σ | ∀ i j, (σ.1 (i, j)).1 = i}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ i j
    change (σ.1 (τ.1 (i, j))).1 = i
    have h := hσ (τ.1 (i, j)).1 (τ.1 (i, j)).2
    rw [Prod.mk.eta] at h
    rw [h, hτ i j]
  inv_mem' := by
    intro σ hσ i j
    change (σ.1⁻¹ (i, j)).1 = i
    have h := hσ (σ.1⁻¹ (i, j)).1 (σ.1⁻¹ (i, j)).2
    rw [Prod.mk.eta] at h
    have happ : σ.1 (σ.1⁻¹ (i, j)) = (i, j) := by simp
    rw [happ] at h
    exact h.symm

private def wreathPProj (p : ℕ) (hp : 0 < p) (b : Fin 2) : wreathPFix p hp →* Perm (Fin p) where
  toFun σ :=
    { toFun := fun j => (σ.1.1 (b, j)).2
      invFun := fun j => (σ.1.1⁻¹ (b, j)).2
      left_inv := fun j => by
        dsimp only
        have hpair : (b, (σ.1.1 (b, j)).2) = σ.1.1 (b, j) := Prod.ext (σ.2 b j).symm rfl
        rw [hpair]; simp
      right_inv := fun j => by
        dsimp only
        have hpair : (b, (σ.1.1⁻¹ (b, j)).2) = σ.1.1⁻¹ (b, j) :=
          Prod.ext ((wreathPFix p hp).inv_mem σ.2 b j).symm rfl
        rw [hpair]; simp }
  map_one' := by apply Equiv.Perm.ext; intro j; rfl
  map_mul' σ τ := by
    apply Equiv.Perm.ext; intro j
    change (σ.1.1 (τ.1.1 (b, j))).2 = (σ.1.1 (b, (τ.1.1 (b, j)).2)).2
    have hpair : (b, (τ.1.1 (b, j)).2) = τ.1.1 (b, j) := Prod.ext (τ.2 b j).symm rfl
    rw [hpair]

end Defs

section Section1And2

private lemma lt_two_pow_L (m : ℕ) : m < 2 ^ L m := by
  unfold L
  exact Nat.lt_pow_succ_log_self (by decide) m

private lemma two_pow_sub_one_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ (L m - 1) ≤ m := by
  unfold L
  simpa using Nat.pow_log_le_self 2 (by omega : m ≠ 0)

private lemma card_of_base {α : Type*} [Fintype α] [DecidableEq α]
    (G : Subgroup (Perm α)) (B : Finset α)
    (hB : ∀ g ∈ G, (∀ x ∈ B, g x = x) → g = 1) :
    Nat.card G ≤ (Fintype.card α) ^ B.card := by
  classical
  have hinj : Function.Injective (fun g : G => fun x : B => (g : Perm α) x.1) := by
    intro g₁ g₂ h
    have hfix : ∀ x ∈ B, ((g₁⁻¹ * g₂ : G) : Perm α) x = x := by
      intro x hx
      have hx' : (g₁ : Perm α) x = (g₂ : Perm α) x := congrFun h ⟨x, hx⟩
      change (g₁ : Perm α)⁻¹ ((g₂ : Perm α) x) = x
      rw [← hx']
      exact (g₁ : Perm α).symm_apply_apply x
    have h1 : ((g₁⁻¹ * g₂ : G) : Perm α) = 1 := hB _ (g₁⁻¹ * g₂).2 hfix
    have h2 : g₁⁻¹ * g₂ = 1 := Subtype.ext h1
    exact (inv_mul_eq_one.mp h2)
  have hc := Fintype.card_le_of_injective _ hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe] using hc

private lemma exists_generating_finset_card_le {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) :
    ∃ S : Finset G, S.card ≤ Nat.log 2 (Nat.card H) ∧ Subgroup.closure (S : Set G) = H := by
  classical
  suffices ∀ (K : Subgroup G), K ≤ H →
      ∃ S : Finset G, S.card ≤ Nat.log 2 (Nat.card H) - Nat.log 2 (Nat.card K) ∧
        K ⊔ Subgroup.closure (S : Set G) = H by
    obtain ⟨S, hS, hcl⟩ := this ⊥ bot_le
    refine ⟨S, ?_, by simpa using hcl⟩
    have hbot : Nat.card (⊥ : Subgroup G) = 1 := Subgroup.card_bot
    rw [hbot, Nat.log_one_right, Nat.sub_zero] at hS
    exact hS
  intro K
  induction hn : Nat.card H - Nat.card K using Nat.strong_induction_on generalizing K with
  | h d ih =>
    intro hKH
    by_cases heq : K = H
    · exact ⟨∅, Nat.zero_le _, by simp [heq]⟩
    · have hne : ∃ g ∈ H, g ∉ K := by
        by_contra h
        push Not at h
        exact heq (le_antisymm hKH h)
      obtain ⟨g, hgH, hgK⟩ := hne
      let K' : Subgroup G := K ⊔ Subgroup.closure {g}
      have hK_lt : K < K' := lt_of_le_of_ne le_sup_left (fun h => by
        apply hgK
        rw [h]
        exact (le_sup_right : Subgroup.closure {g} ≤ K') (Subgroup.subset_closure rfl))
      have hK'H : K' ≤ H := sup_le hKH ((Subgroup.closure_le H).2 (by simpa using hgH))
      have hcard_K_pos : 0 < Nat.card K := Nat.card_pos
      have hcard_K'_pos : 0 < Nat.card K' := Nat.card_pos
      have hdvd : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le hK_lt.le
      have hlt_card : Nat.card K < Nat.card K' := by
        rcases eq_or_lt_of_le (Nat.le_of_dvd hcard_K'_pos hdvd) with hcard_eq | hlt
        · exfalso
          have hsub : K.subgroupOf K' = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hK_lt.le).toEquiv).trans hcard_eq
          have hgK' : (⟨g, (le_sup_right : Subgroup.closure {g} ≤ K') (Subgroup.subset_closure rfl)⟩ : K') ∈ K.subgroupOf K' := by
            rw [hsub]; trivial
          exact hgK hgK'
        · exact hlt
      have h2mul : 2 * Nat.card K ≤ Nat.card K' := by
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          rcases q with _ | _ | q
          · simp at hq
          · rw [Nat.mul_one] at hq; omega
          · omega
        nlinarith
      have hcard_K'H : Nat.card K' ≤ Nat.card H :=
        Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hK'H)
      have hlog_step : Nat.log 2 (Nat.card K) + 1 ≤ Nat.log 2 (Nat.card K') := by
        have h1 : 2 ^ (Nat.log 2 (Nat.card K) + 1) ≤ Nat.card K' := by
          rw [pow_succ']
          exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))) h2mul
        exact Nat.le_log_of_pow_le (by decide) h1
      have hlog_le : Nat.log 2 (Nat.card K') ≤ Nat.log 2 (Nat.card H) :=
        Nat.log_mono_right hcard_K'H
      obtain ⟨S, hScard, hScl⟩ := ih (Nat.card H - Nat.card K') (by omega) K' rfl hK'H
      refine ⟨insert g S, ?_, ?_⟩
      · calc
          (insert g S).card ≤ S.card + 1 := Finset.card_insert_le g S
          _ ≤ (Nat.log 2 (Nat.card H) - Nat.log 2 (Nat.card K')) + 1 := by omega
          _ ≤ Nat.log 2 (Nat.card H) - Nat.log 2 (Nat.card K) := by omega
      · rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← sup_assoc,
            show K ⊔ Subgroup.closure {g} = K' from rfl, hScl]

private lemma card_subgroups_le_of_card_le {G : Type*} [Group G] [Fintype G]
    (P : Subgroup G → Prop) (K : ℕ) (hK : ∀ H, P H → Nat.card H ≤ K) :
    Nat.card {H : Subgroup G // P H} ≤ (Fintype.card G) ^ (Nat.log 2 K) := by
  classical
  let d := Nat.log 2 K
  let gen : (Fin d → G) → Subgroup G := fun f => Subgroup.closure (Set.range f)
  have hsurj : ∀ H : {H : Subgroup G // P H}, ∃ f : Fin d → G, gen f = H.1 := by
    rintro ⟨H, hPH⟩
    obtain ⟨S, hScard, hScl⟩ := exists_generating_finset_card_le H
    have hle : S.card ≤ d := hScard.trans (Nat.log_mono_right (hK H hPH))
    let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let f : Fin d → G := fun i => if hi : i.val < S.card then (e ⟨i.val, hi⟩).1 else 1
    refine ⟨f, ?_⟩
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      dsimp [f]
      split_ifs with hi
      · rw [← hScl]
        exact Subgroup.subset_closure (e ⟨i.val, hi⟩).2
      · exact H.one_mem
    · change H ≤ gen f
      rw [← hScl, Subgroup.closure_le]
      intro x hx
      let j := e.symm ⟨x, hx⟩
      have hj : j.val < d := lt_of_lt_of_le j.isLt hle
      have hfj : f ⟨j.val, hj⟩ = x := by
        dsimp [f]
        rw [if_pos j.isLt]
        exact congrArg Subtype.val (Equiv.apply_symm_apply e ⟨x, hx⟩)
      exact Subgroup.subset_closure ⟨⟨j.val, hj⟩, hfj⟩
  choose f hf using hsurj
  have hinj : Function.Injective f := by
    intro H₁ H₂ h
    apply Subtype.ext
    rw [← hf H₁, ← hf H₂, h]
  have hc := Fintype.card_le_of_injective f hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hc

private lemma sum_subsetWeight_eq {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℕ) (ha : a ≤ Fintype.card α) :
    ∑ B : Finset α, subsetWeight (Fintype.card α) a B = (Fintype.card α) ^ (Fintype.card α) := by
  classical
  have hgen : ∀ (U : Finset α),
      ∑ B ∈ U.powerset, a ^ B.card * (Fintype.card α - a) ^ (U.card - B.card) =
        (Fintype.card α) ^ U.card := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x U hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro B₁ hB₁ B₂ hB₂ h
          have h1 : x ∉ B₁ := fun h' => hx (Finset.mem_powerset.mp hB₁ h')
          have h2 : x ∉ B₂ := fun h' => hx (Finset.mem_powerset.mp hB₂ h')
          have h' := congrArg (fun S => S.erase x) h
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h')]
        have h1 : ∑ B ∈ U.powerset, a ^ B.card * (Fintype.card α - a) ^ ((insert x U).card - B.card) =
            (Fintype.card α - a) * ∑ B ∈ U.powerset, a ^ B.card * (Fintype.card α - a) ^ (U.card - B.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hle : B.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
          rw [Finset.card_insert_of_notMem hx, show U.card + 1 - B.card = (U.card - B.card) + 1 by omega,
              pow_succ']
          ring
        have h2 : ∑ B ∈ U.powerset, a ^ (insert x B).card * (Fintype.card α - a) ^ ((insert x U).card - (insert x B).card) =
            a * ∑ B ∈ U.powerset, a ^ B.card * (Fintype.card α - a) ^ (U.card - B.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hnot : x ∉ B := fun h' => hx (Finset.mem_powerset.mp hB h')
          rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hnot,
              Nat.add_sub_add_right, pow_succ']
          ring
        rw [h1, h2, ih, ← add_mul, show Fintype.card α - a + a = Fintype.card α by omega,
            Finset.card_insert_of_notMem hx, pow_succ']
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hS2
        exact hx (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self x B))
  have h := hgen Finset.univ
  simp only [Finset.powerset_univ, Finset.card_univ] at h
  exact h

private lemma sum_subsetWeight_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℕ) (ha : a ≤ Fintype.card α) (S : Finset α) :
    ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => Disjoint B S),
        subsetWeight (Fintype.card α) a B =
      (Fintype.card α - a) ^ S.card * (Fintype.card α) ^ (Fintype.card α - S.card) := by
  classical
  let m := Fintype.card α
  have hfilt : (Finset.univ : Finset (Finset α)).filter (fun B => Disjoint B S) =
      (Finset.univ \ S).powerset := by
    ext B
    simp [Finset.subset_sdiff, Finset.disjoint_left]
  rw [hfilt]
  have hUcard : (Finset.univ \ S).card = m - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hsub : ∀ B ∈ (Finset.univ \ S).powerset,
      subsetWeight m a B =
        (m - a) ^ S.card * (a ^ B.card * (m - a) ^ ((Finset.univ \ S).card - B.card)) := by
    intro B hB
    have hle : B.card ≤ (Finset.univ \ S).card := Finset.card_le_card (Finset.mem_powerset.mp hB)
    have hSm : S.card ≤ m := Finset.card_le_univ S
    unfold subsetWeight
    rw [hUcard]
    have hexp : m - B.card = S.card + (m - S.card - B.card) := by omega
    rw [hexp, pow_add]
    ring
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
  have hgen : ∀ (U : Finset α),
      ∑ B ∈ U.powerset, a ^ B.card * (m - a) ^ (U.card - B.card) = m ^ U.card := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x U hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro B₁ hB₁ B₂ hB₂ h
          have h1 : x ∉ B₁ := fun h' => hx (Finset.mem_powerset.mp hB₁ h')
          have h2 : x ∉ B₂ := fun h' => hx (Finset.mem_powerset.mp hB₂ h')
          have h' := congrArg (fun T => T.erase x) h
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h')]
        have h1 : ∑ B ∈ U.powerset, a ^ B.card * (m - a) ^ ((insert x U).card - B.card) =
            (m - a) * ∑ B ∈ U.powerset, a ^ B.card * (m - a) ^ (U.card - B.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hle : B.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
          rw [Finset.card_insert_of_notMem hx, show U.card + 1 - B.card = (U.card - B.card) + 1 by omega,
              pow_succ']
          ring
        have h2 : ∑ B ∈ U.powerset, a ^ (insert x B).card * (m - a) ^ ((insert x U).card - (insert x B).card) =
            a * ∑ B ∈ U.powerset, a ^ B.card * (m - a) ^ (U.card - B.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hnot : x ∉ B := fun h' => hx (Finset.mem_powerset.mp hB h')
          rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hnot,
              Nat.add_sub_add_right, pow_succ']
          ring
        rw [h1, h2, ih, ← add_mul,
            show m - a + a = m by omega, Finset.card_insert_of_notMem hx, pow_succ']
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hT2
        exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x B))
  rw [hgen (Finset.univ \ S), hUcard]

private lemma sum_card_mul_subsetWeight {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℕ) (ha : a ≤ Fintype.card α) :
    ∑ B : Finset α, B.card * subsetWeight (Fintype.card α) a B =
      a * (Fintype.card α) ^ (Fintype.card α) := by
  classical
  let m := Fintype.card α
  by_cases hm0 : m = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hm0
    have hha : a = 0 := by omega
    have huniv : ∀ B : Finset α, B = ∅ := fun B => Finset.eq_empty_of_isEmpty B
    simp [hha, huniv]
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
  calc
    ∑ B : Finset α, B.card * subsetWeight m a B
        = ∑ B : Finset α, ∑ x ∈ B, subsetWeight m a B := by
          refine Finset.sum_congr rfl fun B _ => by simp
    _ = ∑ x : α, ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => x ∈ B),
          subsetWeight m a B := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ x : α, a * m ^ (m - 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hbij : ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => x ∈ B),
              subsetWeight m a B =
            a * ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => Disjoint B {x}),
              (a ^ B.card * (m - a) ^ (m - 1 - B.card)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun B _ => B.erase x) ?_ ?_ ?_ ?_
            · intro B hB
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hB ⊢
              exact Finset.notMem_erase x B
            · intro B₁ hB₁ B₂ hB₂ heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB₁ hB₂
              rw [← Finset.insert_erase hB₁, ← Finset.insert_erase hB₂, heq]
            · intro B hB
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hB
              exact ⟨insert x B, by simp, Finset.erase_insert hB⟩
            · intro B hB
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
              have hcard : B.card = (B.erase x).card + 1 := (Finset.card_erase_add_one hB).symm
              unfold subsetWeight
              rw [hcard, pow_succ', show m - ((B.erase x).card + 1) = m - 1 - (B.erase x).card by omega]
              ring
          rw [hbij]
          have hd := sum_subsetWeight_disjoint a ha ({x} : Finset α)
          simp only [Finset.card_singleton, pow_one] at hd
          have hstep : (m - a) * ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => Disjoint B {x}),
              (a ^ B.card * (m - a) ^ (m - 1 - B.card)) = (m - a) * m ^ (m - 1) := by
            rw [← hd, Finset.mul_sum]
            refine Finset.sum_congr rfl fun B hB => ?_
            have hnot : x ∉ B := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hB
              exact hB
            have hBle : B.card ≤ m - 1 := by
              have hlt : B.card < m := by
                have hss : B ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hnot (h ▸ Finset.mem_univ x))
                simpa [m] using Finset.card_lt_card hss
              omega
            unfold subsetWeight
            rw [show m - B.card = (m - 1 - B.card) + 1 by omega, pow_succ']
            ring
          by_cases ham : a = m
          · subst ham
            have hsum1 : ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => Disjoint B {x}),
                (m ^ B.card * (m - m) ^ (m - 1 - B.card)) = m ^ (m - 1) := by
              rw [Finset.sum_eq_single (Finset.univ.erase x)]
              · have hc : (Finset.univ.erase x).card = m - 1 := by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
                rw [hc, Nat.sub_self, Nat.sub_self, pow_zero, mul_one]
              · intro B hB hne
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.disjoint_singleton_right] at hB
                have hlt : B.card < m - 1 := by
                  have hsub : B ⊆ Finset.univ.erase x := Finset.subset_erase.mpr ⟨Finset.subset_univ _, hB⟩
                  have hss : B ⊂ Finset.univ.erase x := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
                  have := Finset.card_lt_card hss
                  rwa [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at this
                rw [Nat.sub_self, zero_pow (by omega), mul_zero]
              · intro h
                exfalso; apply h
                simp
            rw [hsum1]
          · have hpos : 0 < m - a := by omega
            have hcancel := Nat.eq_of_mul_eq_mul_left hpos hstep
            rw [hcancel]
    _ = m * (a * m ^ (m - 1)) := by simp [m]
    _ = a * m ^ m := by
          rw [mul_left_comm, ← pow_succ', show m - 1 + 1 = m by omega]

private lemma sum_subsetWeight_card_gt_le {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℕ) (ha : a ≤ Fintype.card α) :
    2 * ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => 2 * a < B.card),
        subsetWeight (Fintype.card α) a B < (Fintype.card α) ^ (Fintype.card α) ∨ a = 0 := by
  classical
  let m := Fintype.card α
  by_cases ha0 : a = 0
  · exact Or.inr ha0
  left
  have h1 : (2 * a + 1) * ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => 2 * a < B.card),
      subsetWeight m a B ≤ ∑ B : Finset α, B.card * subsetWeight m a B := by
    rw [Finset.mul_sum]
    calc
      ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => 2 * a < B.card),
          (2 * a + 1) * subsetWeight m a B
          ≤ ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => 2 * a < B.card),
              B.card * subsetWeight m a B := by
            refine Finset.sum_le_sum fun B hB => ?_
            have hlt : 2 * a < B.card := (Finset.mem_filter.mp hB).2
            exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ ∑ B : Finset α, B.card * subsetWeight m a B :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [sum_card_mul_subsetWeight a ha] at h1
  have hm0 : 0 < m := by omega
  have hpow_pos : 0 < m ^ m := pow_pos hm0 m
  have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
  set S := ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => 2 * a < B.card), subsetWeight m a B
  by_cases hS0 : S = 0
  · rw [hS0, mul_zero]; exact hpow_pos
  · have hSpos : 0 < S := Nat.pos_of_ne_zero hS0
    have : (2 * a) * S < (2 * a + 1) * S := by nlinarith
    have : 2 * a * S < a * m ^ m := lt_of_lt_of_le this h1
    nlinarith

private lemma sum_subsetWeight_misses_matching {α : Type*} [Fintype α] [DecidableEq α]
    (a : ℕ) (ha : a ≤ Fintype.card α)
    (P : Finset (α × α))
    (hne : ∀ p ∈ P, p.1 ≠ p.2)
    (hdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α)) :
    ∑ B ∈ (Finset.univ : Finset (Finset α)).filter (fun B => ∀ p ∈ P, ¬ (p.1 ∈ B ∧ p.2 ∈ B)),
        subsetWeight (Fintype.card α) a B =
      ((Fintype.card α) ^ 2 - a ^ 2) ^ P.card *
        (Fintype.card α) ^ (Fintype.card α - 2 * P.card) := by
  classical
  let m := Fintype.card α
  suffices ∀ (Q : Finset (α × α)),
      (∀ p ∈ Q, p.1 ≠ p.2) →
      (∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α)) →
      ∀ (U : Finset α),
        (∀ p ∈ Q, p.1 ∈ U ∧ p.2 ∈ U) →
        ∑ B ∈ U.powerset.filter (fun B => ∀ p ∈ Q, ¬ (p.1 ∈ B ∧ p.2 ∈ B)),
            a ^ B.card * (m - a) ^ (U.card - B.card) =
          (m ^ 2 - a ^ 2) ^ Q.card * m ^ (U.card - 2 * Q.card) by
    have h := this P hne hdisj Finset.univ (fun _ _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    simpa [Finset.powerset_univ, Finset.card_univ, subsetWeight, m] using h
  intro Q
  induction Q using Finset.induction_on with
  | empty =>
    intro h1 h2 U h3
    clear h1 h2 h3
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.filter_true,
      Finset.card_empty, pow_zero, one_mul, mul_zero, Nat.sub_zero]
    induction U using Finset.induction_on with
    | empty => simp
    | @insert x U hx ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro B₁ hB₁ B₂ hB₂ h
          have h1 : x ∉ B₁ := fun h' => hx (Finset.mem_powerset.mp hB₁ h')
          have h2 : x ∉ B₂ := fun h' => hx (Finset.mem_powerset.mp hB₂ h')
          have h' := congrArg (fun T => T.erase x) h
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using h')]
        have h1 : ∑ B ∈ U.powerset, a ^ B.card * (m - a) ^ ((insert x U).card - B.card) =
            (m - a) * ∑ B ∈ U.powerset, a ^ B.card * (m - a) ^ (U.card - B.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hle : B.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hB)
          rw [Finset.card_insert_of_notMem hx, show U.card + 1 - B.card = (U.card - B.card) + 1 by omega,
              pow_succ']
          ring
        have h2 : ∑ B ∈ U.powerset, a ^ (insert x B).card * (m - a) ^ ((insert x U).card - (insert x B).card) =
            a * ∑ B ∈ U.powerset, a ^ B.card * (m - a) ^ (U.card - B.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hnot : x ∉ B := fun h' => hx (Finset.mem_powerset.mp hB h')
          rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hnot,
              Nat.add_sub_add_right, pow_succ']
          ring
        rw [h1, h2, ih, ← add_mul,
            show m - a + a = m by omega, Finset.card_insert_of_notMem hx, pow_succ']
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp hT2
        exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x B))
  | @insert p Q hpQ ih =>
    intro hneQ hdisjQ U hQU
    have hp_ne : p.1 ≠ p.2 := hneQ p (Finset.mem_insert_self p Q)
    have hp1U : p.1 ∈ U := (hQU p (Finset.mem_insert_self p Q)).1
    have hp2U : p.2 ∈ U := (hQU p (Finset.mem_insert_self p Q)).2
    let U' : Finset α := (U.erase p.1).erase p.2
    have hU'card : U.card = U'.card + 2 := by
      have hp2U1 : p.2 ∈ U.erase p.1 := Finset.mem_erase.mpr ⟨hp_ne.symm, hp2U⟩
      have h1 := Finset.card_erase_add_one hp2U1
      have h2 := Finset.card_erase_add_one hp1U
      dsimp [U']; omega
    have hQU' : ∀ q ∈ Q, q.1 ∈ U' ∧ q.2 ∈ U' := by
      intro q hq
      have hqU := hQU q (Finset.mem_insert_of_mem hq)
      have hdj := hdisjQ p (Finset.mem_insert_self p Q) q (Finset.mem_insert_of_mem hq)
        (fun h => hpQ (h ▸ hq))
      rw [Finset.disjoint_left] at hdj
      have h1 : q.1 ≠ p.1 := fun h => hdj (Finset.mem_insert_self _ _) (h ▸ Finset.mem_insert_self _ _)
      have h2 : q.1 ≠ p.2 := fun h => hdj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h ▸ Finset.mem_insert_self _ _)
      have h3 : q.2 ≠ p.1 := fun h => hdj (Finset.mem_insert_self _ _)
        (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h4 : q.2 ≠ p.2 := fun h => hdj (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact ⟨Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hqU.1⟩⟩,
             Finset.mem_erase.mpr ⟨h4, Finset.mem_erase.mpr ⟨h3, hqU.2⟩⟩⟩
    let S' := U'.powerset.filter (fun B => ∀ q ∈ Q, ¬ (q.1 ∈ B ∧ q.2 ∈ B))
    let S := U.powerset.filter (fun B => ∀ q ∈ insert p Q, ¬ (q.1 ∈ B ∧ q.2 ∈ B))
    let f0 : Finset α → Finset α := fun B => B
    let f1 : Finset α → Finset α := fun B => insert p.1 B
    let f2 : Finset α → Finset α := fun B => insert p.2 B
    have hp1U' : p.1 ∉ U' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hp2U' : p.2 ∉ U' := fun h => (Finset.mem_erase.mp h).1 rfl
    have hS_eq : S = S'.image f0 ∪ (S'.image f1 ∪ S'.image f2) := by
      ext B
      simp only [S, S', f0, f1, f2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_powerset]
      constructor
      · rintro ⟨hBU, hBmiss⟩
        have hp_miss : ¬ (p.1 ∈ B ∧ p.2 ∈ B) := hBmiss p (Finset.mem_insert_self p Q)
        let B' := (B.erase p.1).erase p.2
        have hB'U' : B' ⊆ U' := by
          intro x hx
          have hx1 := Finset.mem_erase.mp hx
          have hx2 := Finset.mem_erase.mp hx1.2
          exact Finset.mem_erase.mpr ⟨hx1.1, Finset.mem_erase.mpr ⟨hx2.1, hBU hx2.2⟩⟩
        have hB'miss : ∀ q ∈ Q, ¬ (q.1 ∈ B' ∧ q.2 ∈ B') := by
          intro q hq ⟨h1, h2⟩
          exact hBmiss q (Finset.mem_insert_of_mem hq)
            ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1),
             Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)⟩
        by_cases h1 : p.1 ∈ B
        · have h2 : p.2 ∉ B := fun h2 => hp_miss ⟨h1, h2⟩
          right; left
          refine ⟨B', ⟨hB'U', hB'miss⟩, ?_⟩
          dsimp [B']
          rw [Finset.erase_eq_of_notMem (fun h => h2 (Finset.mem_of_mem_erase h)),
              Finset.insert_erase h1]
        · by_cases h2 : p.2 ∈ B
          · right; right
            refine ⟨B', ⟨hB'U', hB'miss⟩, ?_⟩
            dsimp [B']
            rw [Finset.erase_eq_of_notMem h1, Finset.insert_erase h2]
          · left
            refine ⟨B', ⟨hB'U', hB'miss⟩, ?_⟩
            dsimp [B']
            rw [Finset.erase_eq_of_notMem h1, Finset.erase_eq_of_notMem h2]
      · rintro (⟨B', ⟨hB'U', hB'miss⟩, rfl⟩ | ⟨B', ⟨hB'U', hB'miss⟩, rfl⟩ | ⟨B', ⟨hB'U', hB'miss⟩, rfl⟩)
        · have hp1B' : p.1 ∉ B' := fun h => hp1U' (hB'U' h)
          refine ⟨fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB'U' hx)), ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqQ
          · exact fun h => hp1B' h.1
          · exact hB'miss q hqQ
        · have hp2B' : p.2 ∉ B' := fun h => hp2U' (hB'U' h)
          refine ⟨Finset.insert_subset_iff.mpr ⟨hp1U, fun x hx =>
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB'U' hx))⟩, ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqQ
          · exact fun h => hp2B' (by rcases Finset.mem_insert.mp h.2 with heq | h'; exact (hp_ne heq.symm).elim; exact h')
          · have hqU' := hQU' q hqQ
            have hq1 : q.1 ≠ p.1 := fun h => hp1U' (h ▸ hqU'.1)
            have hq2 : q.2 ≠ p.1 := fun h => hp1U' (h ▸ hqU'.2)
            intro ⟨h1, h2⟩
            exact hB'miss q hqQ ⟨(Finset.mem_insert.mp h1).resolve_left hq1,
                                 (Finset.mem_insert.mp h2).resolve_left hq2⟩
        · have hp1B' : p.1 ∉ B' := fun h => hp1U' (hB'U' h)
          refine ⟨Finset.insert_subset_iff.mpr ⟨hp2U, fun x hx =>
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hB'U' hx))⟩, ?_⟩
          intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqQ
          · exact fun h => hp1B' (by rcases Finset.mem_insert.mp h.1 with heq | h'; exact (hp_ne heq).elim; exact h')
          · have hqU' := hQU' q hqQ
            have hq1 : q.1 ≠ p.2 := fun h => hp2U' (h ▸ hqU'.1)
            have hq2 : q.2 ≠ p.2 := fun h => hp2U' (h ▸ hqU'.2)
            intro ⟨h1, h2⟩
            exact hB'miss q hqQ ⟨(Finset.mem_insert.mp h1).resolve_left hq1,
                                 (Finset.mem_insert.mp h2).resolve_left hq2⟩
    have hd1 : Disjoint (S'.image f0) (S'.image f1 ∪ S'.image f2) := by
      rw [Finset.disjoint_left]
      intro B hB0 hB12
      obtain ⟨B0, hB0', rfl⟩ := Finset.mem_image.mp hB0
      have hB0U' : B0 ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hB0').1
      rcases Finset.mem_union.mp hB12 with hB1 | hB2
      · obtain ⟨B1, _, hEq⟩ := Finset.mem_image.mp hB1
        dsimp [f0, f1] at hEq
        exact hp1U' (hB0U' (hEq ▸ Finset.mem_insert_self p.1 B1))
      · obtain ⟨B2, _, hEq⟩ := Finset.mem_image.mp hB2
        dsimp [f0, f2] at hEq
        exact hp2U' (hB0U' (hEq ▸ Finset.mem_insert_self p.2 B2))
    have hd2 : Disjoint (S'.image f1) (S'.image f2) := by
      rw [Finset.disjoint_left]
      intro B hB1 hB2
      obtain ⟨B1, hB1', rfl⟩ := Finset.mem_image.mp hB1
      obtain ⟨B2, _, hEq⟩ := Finset.mem_image.mp hB2
      dsimp [f1, f2] at hEq
      have hB1U' : B1 ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hB1').1
      have hmem : p.2 ∈ insert p.1 B1 := hEq ▸ Finset.mem_insert_self p.2 B2
      rcases Finset.mem_insert.mp hmem with heq | hmem'
      · exact hp_ne heq.symm
      · exact hp2U' (hB1U' hmem')
    change ∑ B ∈ S, a ^ B.card * (m - a) ^ (U.card - B.card) = _
    rw [hS_eq, Finset.sum_union hd1, Finset.sum_union hd2]
    have hsum0 : ∑ B ∈ S'.image f0, a ^ B.card * (m - a) ^ (U.card - B.card) =
        (m - a) ^ 2 * ∑ B ∈ S', a ^ B.card * (m - a) ^ (U'.card - B.card) := by
      rw [Finset.sum_image (fun _ _ _ _ h => h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hle : B.card ≤ U'.card := Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)
      change a ^ B.card * (m - a) ^ (U.card - B.card) = (m - a) ^ 2 * (a ^ B.card * (m - a) ^ (U'.card - B.card))
      rw [hU'card, show U'.card + 2 - B.card = (U'.card - B.card) + 2 by omega, pow_add]
      ring
    have hsum1 : ∑ B ∈ S'.image f1, a ^ B.card * (m - a) ^ (U.card - B.card) =
        a * (m - a) * ∑ B ∈ S', a ^ B.card * (m - a) ^ (U'.card - B.card) := by
      rw [Finset.sum_image (by
        intro B₁ hB₁ B₂ hB₂ h
        have h1 : p.1 ∉ B₁ := fun h' => hp1U' (Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁).1 h')
        have h2 : p.1 ∉ B₂ := fun h' => hp1U' (Finset.mem_powerset.mp (Finset.mem_filter.mp hB₂).1 h')
        have h' := congrArg (fun T => T.erase p.1) h
        simpa [f1, Finset.erase_insert h1, Finset.erase_insert h2] using h'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hsub : B ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      have hle : B.card ≤ U'.card := Finset.card_le_card hsub
      have hnot : p.1 ∉ B := fun h => hp1U' (hsub h)
      dsimp [f1]
      rw [Finset.card_insert_of_notMem hnot, hU'card,
          show U'.card + 2 - (B.card + 1) = (U'.card - B.card) + 1 by omega, pow_succ', pow_succ']
      ring
    have hsum2 : ∑ B ∈ S'.image f2, a ^ B.card * (m - a) ^ (U.card - B.card) =
        a * (m - a) * ∑ B ∈ S', a ^ B.card * (m - a) ^ (U'.card - B.card) := by
      rw [Finset.sum_image (by
        intro B₁ hB₁ B₂ hB₂ h
        have h1 : p.2 ∉ B₁ := fun h' => hp2U' (Finset.mem_powerset.mp (Finset.mem_filter.mp hB₁).1 h')
        have h2 : p.2 ∉ B₂ := fun h' => hp2U' (Finset.mem_powerset.mp (Finset.mem_filter.mp hB₂).1 h')
        have h' := congrArg (fun T => T.erase p.2) h
        simpa [f2, Finset.erase_insert h1, Finset.erase_insert h2] using h'), Finset.mul_sum]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hsub : B ⊆ U' := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
      have hle : B.card ≤ U'.card := Finset.card_le_card hsub
      have hnot : p.2 ∉ B := fun h => hp2U' (hsub h)
      dsimp [f2]
      rw [Finset.card_insert_of_notMem hnot, hU'card,
          show U'.card + 2 - (B.card + 1) = (U'.card - B.card) + 1 by omega, pow_succ', pow_succ']
      ring
    have hcoeff : (m - a) ^ 2 + (a * (m - a) + a * (m - a)) = m ^ 2 - a ^ 2 := by
      have ha' : a ≤ m := ha
      have hle2 : a ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left ha' 2
      zify [ha', hle2]
      ring
    have hih := ih (fun q hq => hneQ q (Finset.mem_insert_of_mem hq))
      (fun q₁ hq₁ q₂ hq₂ hne => hdisjQ q₁ (Finset.mem_insert_of_mem hq₁)
        q₂ (Finset.mem_insert_of_mem hq₂) hne) U' hQU'
    rw [hsum0, hsum1, hsum2, ← add_mul, ← add_mul, hcoeff, hih,
        Finset.card_insert_of_notMem hpQ, hU'card,
        show U'.card + 2 - 2 * (Q.card + 1) = U'.card - 2 * Q.card by omega, pow_succ']
    ring

private lemma nat_sum_union_le {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private lemma nat_sum_biUnion_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    exact (nat_sum_union_le _ _ _).trans (Nat.add_le_add_left ih _)

private lemma real_one_sub_pow_le_inv_pow4 {m : ℕ} (hm : 2 ≤ m) {x : ℝ}
    (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) {k : ℕ} (hk : (4 * L m : ℝ) ≤ (k : ℝ) * x) :
    (1 - x) ^ k ≤ 1 / (m : ℝ) ^ 4 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) ^ k ≤ Real.exp (-(k : ℝ) * x) := by
    calc
      (1 - x) ^ k ≤ (Real.exp (-x)) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp ((k : ℝ) * (-x)) := (Real.exp_nat_mul (-x) k).symm
      _ = Real.exp (-(k : ℝ) * x) := by ring_nf
  have h3 : Real.exp (-(k : ℝ) * x) ≤ Real.exp (-(4 * L m : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2pow : (2 : ℝ) ^ (4 * L m) ≤ Real.exp (4 * L m : ℝ) := by
    calc
      (2 : ℝ) ^ (4 * L m) ≤ (Real.exp 1) ^ (4 * L m) := pow_le_pow_left₀ (by norm_num) he2 _
      _ = Real.exp ((4 * L m : ℕ) * (1 : ℝ)) := (Real.exp_nat_mul 1 (4 * L m)).symm
      _ = Real.exp (4 * L m : ℝ) := by push_cast; ring_nf
  have hm_lt : (m : ℝ) < (2 : ℝ) ^ L m := by exact_mod_cast lt_two_pow_L m
  have hm4 : (m : ℝ) ^ 4 ≤ (2 : ℝ) ^ (4 * L m) := by
    have h4 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ m) hm_lt.le 4
    calc
      (m : ℝ) ^ 4 ≤ ((2 : ℝ) ^ L m) ^ 4 := h4
      _ = (2 : ℝ) ^ (4 * L m) := by rw [← pow_mul, mul_comm]
  have hm4_pos : (0 : ℝ) < (m : ℝ) ^ 4 := by positivity
  calc
    (1 - x) ^ k ≤ Real.exp (-(4 * L m : ℝ)) := h2.trans h3
    _ = 1 / Real.exp (4 * L m : ℝ) := by rw [Real.exp_neg, one_div]
    _ ≤ 1 / (m : ℝ) ^ 4 := one_div_le_one_div_of_le hm4_pos (hm4.trans h2pow)

private lemma weighted_hitting_set_single {α : Type*} [Fintype α] [DecidableEq α]
    (hm : 2 ≤ Fintype.card α) (a r : ℕ) (ha0 : 0 < a) (ham : a ≤ Fintype.card α)
    (hcond : 4 * Fintype.card α * L (Fintype.card α) ≤ r * a)
    (D : Finset (Finset α)) (hDcard : D.card ≤ (Fintype.card α) ^ 2)
    (hDr : ∀ S ∈ D, r ≤ S.card) :
    ∃ B : Finset α, B.card ≤ 2 * a ∧ ∀ S ∈ D, (B ∩ S).Nonempty := by
  classical
  let m := Fintype.card α
  by_contra hnone
  push Not at hnone
  let badCard := (Finset.univ : Finset (Finset α)).filter (fun B => 2 * a < B.card)
  let badMiss (S : Finset α) := (Finset.univ : Finset (Finset α)).filter (fun B => Disjoint B S)
  have hcover : (Finset.univ : Finset (Finset α)) ⊆ badCard ∪ D.biUnion badMiss := by
    intro B _
    by_cases hle : B.card ≤ 2 * a
    · obtain ⟨S, hSD, hEmpty⟩ := hnone B hle
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S, hSD, ?_⟩)
      simp only [badMiss, Finset.mem_filter, Finset.mem_univ, true_and]
      exact Finset.disjoint_iff_inter_eq_empty.mpr hEmpty
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hsum_le : ∑ B : Finset α, subsetWeight m a B ≤
      ∑ B ∈ badCard, subsetWeight m a B + ∑ S ∈ D, ∑ B ∈ badMiss S, subsetWeight m a B := by
    calc
      ∑ B : Finset α, subsetWeight m a B
          ≤ ∑ B ∈ badCard ∪ D.biUnion badMiss, subsetWeight m a B :=
            Finset.sum_le_sum_of_subset hcover
      _ ≤ ∑ B ∈ badCard, subsetWeight m a B + ∑ B ∈ D.biUnion badMiss, subsetWeight m a B :=
            nat_sum_union_le _ _ _
      _ ≤ ∑ B ∈ badCard, subsetWeight m a B + ∑ S ∈ D, ∑ B ∈ badMiss S, subsetWeight m a B :=
            Nat.add_le_add_left (nat_sum_biUnion_le _ _ _) _
  have htotal : ∑ B : Finset α, subsetWeight m a B = m ^ m := sum_subsetWeight_eq a ham
  have hbad1 : 2 * ∑ B ∈ badCard, subsetWeight m a B < m ^ m :=
    (sum_subsetWeight_card_gt_le a ham).resolve_right (by omega)
  have hbad2 : 2 * ∑ S ∈ D, ∑ B ∈ badMiss S, subsetWeight m a B ≤ m ^ m := by
    have hreal : (2 : ℝ) * (∑ S ∈ D, ∑ B ∈ badMiss S, subsetWeight m a B : ℕ) ≤ (m : ℝ) ^ m := by
      have hterm : ∀ S ∈ D, ((∑ B ∈ badMiss S, subsetWeight m a B : ℕ) : ℝ) ≤
          (1 / (m : ℝ) ^ 4) * (m : ℝ) ^ m := by
        intro S hSD
        rw [show ∑ B ∈ badMiss S, subsetWeight m a B = (m - a) ^ S.card * m ^ (m - S.card) from
          sum_subsetWeight_disjoint a ham S]
        have hSm : S.card ≤ m := Finset.card_le_univ S
        have hSr : r ≤ S.card := hDr S hSD
        have hm_pos : (0 : ℝ) < m := by positivity
        have hcast : (((m - a) ^ S.card * m ^ (m - S.card) : ℕ) : ℝ) =
            (1 - (a : ℝ) / m) ^ S.card * (m : ℝ) ^ m := by
          have ham' : a ≤ m := ham
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub ham']
          have h1 : (m : ℝ) - a = (1 - (a : ℝ) / m) * m := by field_simp
          rw [h1, mul_pow, mul_assoc, ← pow_add, show S.card + (m - S.card) = m by omega]
        rw [hcast]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hkx : (4 * L m : ℝ) ≤ (S.card : ℝ) * ((a : ℝ) / m) := by
          rw [← mul_div_assoc, le_div_iff₀ hm_pos]
          have h1 : 4 * L m * m ≤ r * a := by linarith
          have h2 : r * a ≤ S.card * a := Nat.mul_le_mul_right a hSr
          exact_mod_cast h1.trans h2
        exact real_one_sub_pow_le_inv_pow4 hm (by positivity)
          ((div_le_one hm_pos).mpr (by exact_mod_cast ham)) hkx
      calc
        (2 : ℝ) * (∑ S ∈ D, ∑ B ∈ badMiss S, subsetWeight m a B : ℕ)
            = 2 * ∑ S ∈ D, ((∑ B ∈ badMiss S, subsetWeight m a B : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ 2 * ∑ S ∈ D, ((1 / (m : ℝ) ^ 4) * (m : ℝ) ^ m) := by
              gcongr with S hSD; exact hterm S hSD
        _ = 2 * (D.card : ℝ) * (1 / (m : ℝ) ^ 4) * (m : ℝ) ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * ((m : ℝ) ^ 2) * (1 / (m : ℝ) ^ 4) * (m : ℝ) ^ m := by
              have hDc : (D.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hDcard
              gcongr
        _ ≤ 1 * (m : ℝ) ^ m := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
              have h4 : (2 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by
                have hm2sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
                nlinarith
              rw [mul_one_div, div_le_one (by positivity)]
              exact h4
        _ = (m : ℝ) ^ m := one_mul _
    exact_mod_cast hreal
  omega

private lemma weighted_hitting_set_pairs {α : Type*} [Fintype α] [DecidableEq α]
    (hm : 2 ≤ Fintype.card α) (a M : ℕ) (ha0 : 0 < a) (ham : a ≤ Fintype.card α)
    (hcond : 4 * (Fintype.card α) ^ 2 * L (Fintype.card α) ≤ M * a ^ 2)
    (I : Finset (α × α)) (hIcard : I.card ≤ (Fintype.card α) ^ 2)
    (P : α × α → Finset (α × α))
    (hPcard : ∀ u ∈ I, M ≤ (P u).card)
    (hPne : ∀ u ∈ I, ∀ p ∈ P u, p.1 ≠ p.2)
    (hPdisj : ∀ u ∈ I, ∀ p ∈ P u, ∀ q ∈ P u, p ≠ q →
      Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α)) :
    ∃ B : Finset α, B.card ≤ 2 * a ∧ ∀ u ∈ I, ∃ p ∈ P u, p.1 ∈ B ∧ p.2 ∈ B := by
  classical
  let m := Fintype.card α
  by_contra hnone
  push Not at hnone
  let badCard := (Finset.univ : Finset (Finset α)).filter (fun B => 2 * a < B.card)
  let badMiss (u : α × α) :=
    (Finset.univ : Finset (Finset α)).filter (fun B => ∀ p ∈ P u, ¬ (p.1 ∈ B ∧ p.2 ∈ B))
  have hcover : (Finset.univ : Finset (Finset α)) ⊆ badCard ∪ I.biUnion badMiss := by
    intro B _
    by_cases hle : B.card ≤ 2 * a
    · obtain ⟨u, huI, hmiss⟩ := hnone B hle
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, huI, ?_⟩)
      simp only [badMiss, Finset.mem_filter, Finset.mem_univ, true_and]
      intro p hp ⟨h1, h2⟩
      exact hmiss p hp h1 h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hsum_le : ∑ B : Finset α, subsetWeight m a B ≤
      ∑ B ∈ badCard, subsetWeight m a B + ∑ u ∈ I, ∑ B ∈ badMiss u, subsetWeight m a B := by
    calc
      ∑ B : Finset α, subsetWeight m a B
          ≤ ∑ B ∈ badCard ∪ I.biUnion badMiss, subsetWeight m a B :=
            Finset.sum_le_sum_of_subset hcover
      _ ≤ ∑ B ∈ badCard, subsetWeight m a B + ∑ B ∈ I.biUnion badMiss, subsetWeight m a B :=
            nat_sum_union_le _ _ _
      _ ≤ ∑ B ∈ badCard, subsetWeight m a B + ∑ u ∈ I, ∑ B ∈ badMiss u, subsetWeight m a B :=
            Nat.add_le_add_left (nat_sum_biUnion_le _ _ _) _
  have htotal : ∑ B : Finset α, subsetWeight m a B = m ^ m := sum_subsetWeight_eq a ham
  have hbad1 : 2 * ∑ B ∈ badCard, subsetWeight m a B < m ^ m :=
    (sum_subsetWeight_card_gt_le a ham).resolve_right (by omega)
  have hbad2 : 2 * ∑ u ∈ I, ∑ B ∈ badMiss u, subsetWeight m a B ≤ m ^ m := by
    have hreal : (2 : ℝ) * (∑ u ∈ I, ∑ B ∈ badMiss u, subsetWeight m a B : ℕ) ≤ (m : ℝ) ^ m := by
      have hterm : ∀ u ∈ I, ((∑ B ∈ badMiss u, subsetWeight m a B : ℕ) : ℝ) ≤
          (1 / (m : ℝ) ^ 4) * (m : ℝ) ^ m := by
        intro u huI
        rw [show ∑ B ∈ badMiss u, subsetWeight m a B =
            (m ^ 2 - a ^ 2) ^ (P u).card * m ^ (m - 2 * (P u).card) from
          sum_subsetWeight_misses_matching a ham (P u) (hPne u huI) (hPdisj u huI)]
        have h2P : 2 * (P u).card ≤ m := by
          have hcard_bi : ((P u).biUnion (fun p => ({p.1, p.2} : Finset α))).card = 2 * (P u).card := by
            rw [Finset.card_biUnion]
            · trans ∑ p ∈ P u, 2
              · refine Finset.sum_congr rfl fun p hp => Finset.card_pair (hPne u huI p hp)
              · simp [mul_comm]
            · intro p hp q hq hne; exact hPdisj u huI p hp q hq hne
          calc 2 * (P u).card = ((P u).biUnion (fun p => ({p.1, p.2} : Finset α))).card := hcard_bi.symm
            _ ≤ m := Finset.card_le_univ _
        have hPM : M ≤ (P u).card := hPcard u huI
        have hm2_pos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
        have hcast : ((((m ^ 2 - a ^ 2) ^ (P u).card * m ^ (m - 2 * (P u).card) : ℕ) : ℝ)) =
            (1 - (a : ℝ) ^ 2 / (m : ℝ) ^ 2) ^ (P u).card * (m : ℝ) ^ m := by
          have ha2 : a ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left ham 2
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub ha2, Nat.cast_pow, Nat.cast_pow]
          have h1 : (m : ℝ) ^ 2 - (a : ℝ) ^ 2 = (1 - (a : ℝ) ^ 2 / (m : ℝ) ^ 2) * (m : ℝ) ^ 2 := by
            have hm_ne : (m : ℝ) ≠ 0 := by positivity
            field_simp [hm_ne]
          rw [h1, mul_pow, ← pow_mul, mul_assoc, ← pow_add,
              show 2 * (P u).card + (m - 2 * (P u).card) = m by omega]
        rw [hcast]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hkx : (4 * L m : ℝ) ≤ ((P u).card : ℝ) * ((a : ℝ) ^ 2 / (m : ℝ) ^ 2) := by
          rw [← mul_div_assoc, le_div_iff₀ hm2_pos]
          have h1 : 4 * L m * m ^ 2 ≤ M * a ^ 2 := by linarith
          have h2 : M * a ^ 2 ≤ (P u).card * a ^ 2 := Nat.mul_le_mul_right _ hPM
          exact_mod_cast h1.trans h2
        exact real_one_sub_pow_le_inv_pow4 hm (by positivity)
          ((div_le_one hm2_pos).mpr (by exact_mod_cast Nat.pow_le_pow_left ham 2)) hkx
      calc
        (2 : ℝ) * (∑ u ∈ I, ∑ B ∈ badMiss u, subsetWeight m a B : ℕ)
            = 2 * ∑ u ∈ I, ((∑ B ∈ badMiss u, subsetWeight m a B : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ 2 * ∑ u ∈ I, ((1 / (m : ℝ) ^ 4) * (m : ℝ) ^ m) := by
              gcongr with u huI; exact hterm u huI
        _ = 2 * (I.card : ℝ) * (1 / (m : ℝ) ^ 4) * (m : ℝ) ^ m := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * ((m : ℝ) ^ 2) * (1 / (m : ℝ) ^ 4) * (m : ℝ) ^ m := by
              have hIc : (I.card : ℝ) ≤ (m : ℝ) ^ 2 := by exact_mod_cast hIcard
              gcongr
        _ ≤ 1 * (m : ℝ) ^ m := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
              have h4 : (2 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 4 := by
                have hm2sq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
                nlinarith
              rw [mul_one_div, div_le_one (by positivity)]
              exact h4
        _ = (m : ℝ) ^ m := one_mul _
    exact_mod_cast hreal
  omega

private lemma permOfVec_injective (p k : ℕ) (hk : 4 * k ≤ 2 * p) :
    Function.Injective (permOfVec p k hk) := by
  intro w₁ w₂ h
  funext i
  have hx : permOfVec p k hk w₁ ⟨2 * i.val, by omega⟩ =
      permOfVec p k hk w₂ ⟨2 * i.val, by omega⟩ := by rw [h]
  have hv := congrArg Fin.val hx
  dsimp [permOfVec, flipBit] at hv
  have hlt : 2 * i.val < 4 * k := by omega
  have hmod : (2 * i.val) % 2 = 0 := by omega
  have hdiv : (⟨2 * i.val / 2, by omega⟩ : Fin (2 * k)) = i := Fin.ext (by dsimp; omega)
  simp only [hlt, dite_true, hdiv, hmod] at hv
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 (w₁ i) with h1 | h1 <;> rcases hz2 (w₂ i) with h2 | h2
  · rw [h1, h2]
  · simp [h1, h2] at hv
  · simp [h1, h2] at hv
  · rw [h1, h2]

private lemma A005432_lower_bound (p : ℕ) (hp : 5 ≤ p) :
    2 ^ (((p - 1) / 2) * ((p - 1) / 2)) ≤ OMA.S_oeis_a337015.A005432 (2 * p) := by
  classical
  let k := (p - 1) / 2
  have hk : 4 * k ≤ 2 * p := by omega
  let F : (Fin k → Fin k → ZMod 2) → Subgroup (Perm (Fin (2 * p))) :=
    fun M => (graphHom p k hk M).range
  have hinj : Function.Injective F := by
    intro M₁ M₂ hEq
    funext r c
    let e_c : Fin k → ZMod 2 := fun j => if j = c then 1 else 0
    have hmem : graphHom p k hk M₁ (Multiplicative.ofAdd e_c) ∈ F M₂ := by
      rw [← hEq]
      exact ⟨Multiplicative.ofAdd e_c, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    have hvec : vecOfMat M₂ (Multiplicative.toAdd u) = vecOfMat M₁ e_c :=
      permOfVec_injective p k hk hu
    have hu_eq : Multiplicative.toAdd u = e_c := by
      funext j
      have hj := congrFun hvec ⟨j.val, by omega⟩
      simpa [vecOfMat, j.isLt] using hj
    have hr := congrFun hvec ⟨k + r.val, by omega⟩
    have hnot : ¬ (k + r.val < k) := by omega
    simp only [vecOfMat, hnot, dite_false, hu_eq] at hr
    have hfin : (⟨k + r.val - k, by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
    rw [hfin] at hr
    simpa [e_c] using hr.symm
  have hc := Fintype.card_le_of_injective F hinj
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul] at hc
  simpa [OMA.S_oeis_a337015.A005432, Nat.card_eq_fintype_card] using hc

end Section1And2

section Section3

private lemma card_le_pow_two_mul_of_gt {α : Type*} [Fintype α]
    (hm : 1 ≤ Fintype.card α) (G : Subgroup (Perm α)) {a : ℕ} (ha : Fintype.card α < a) :
    Nat.card G ≤ (Fintype.card α) ^ (2 * a) := by
  let m := Fintype.card α
  have hG : Nat.card G ≤ m.factorial := by
    have h1 := Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card G)
    rw [Nat.card_perm] at h1
    simpa [m, Nat.card_eq_fintype_card] using h1
  have hfac : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
  have hpow : m ^ m ≤ m ^ (2 * a) := Nat.pow_le_pow_right hm (by omega)
  exact hG.trans (hfac.trans hpow)

private lemma mem_graphBall_zero {α : Type*} [Fintype α] (E : α → α → Prop) (x y : α) :
    y ∈ graphBall E 0 x ↔ y = x := by
  simp [graphBall]

private lemma mem_graphBall_succ {α : Type*} [Fintype α] (E : α → α → Prop) (k : ℕ) (x y : α) :
    y ∈ graphBall E (k + 1) x ↔ y ∈ graphBall E k x ∨ ∃ z ∈ graphBall E k x, E z y := by
  classical
  simp [graphBall]

private lemma graphBall_subset_succ {α : Type*} [Fintype α] (E : α → α → Prop) (k : ℕ) (x : α) :
    graphBall E k x ⊆ graphBall E (k + 1) x := by
  intro y hy
  exact (mem_graphBall_succ E k x y).mpr (Or.inl hy)

private lemma graphBall_mono {α : Type*} [Fintype α] (E : α → α → Prop) {k l : ℕ}
    (hkl : k ≤ l) (x : α) : graphBall E k x ⊆ graphBall E l x := by
  induction hkl with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (graphBall_subset_succ E _ x)

private lemma self_mem_graphBall {α : Type*} [Fintype α] (E : α → α → Prop) (k : ℕ) (x : α) :
    x ∈ graphBall E k x :=
  graphBall_mono E (Nat.zero_le k) x ((mem_graphBall_zero E x x).mpr rfl)

private lemma mem_graphBall_add {α : Type*} [Fintype α] (E : α → α → Prop) (a b : ℕ) (x y : α) :
    y ∈ graphBall E (a + b) x ↔ ∃ z ∈ graphBall E a x, y ∈ graphBall E b z := by
  induction b generalizing y with
  | zero =>
    simp [mem_graphBall_zero]
  | succ b ih =>
    rw [← Nat.add_assoc, mem_graphBall_succ]
    constructor
    · rintro (hy | ⟨w, hw, hwy⟩)
      · obtain ⟨z, hz, hyz⟩ := (ih y).mp hy
        exact ⟨z, hz, (mem_graphBall_succ E b z y).mpr (Or.inl hyz)⟩
      · obtain ⟨z, hz, hwz⟩ := (ih w).mp hw
        exact ⟨z, hz, (mem_graphBall_succ E b z y).mpr (Or.inr ⟨w, hwz, hwy⟩)⟩
    · rintro ⟨z, hz, hyz⟩
      rcases (mem_graphBall_succ E b z y).mp hyz with hyb | ⟨w, hwb, hwy⟩
      · exact Or.inl ((ih y).mpr ⟨z, hz, hyb⟩)
      · exact Or.inr ⟨w, (ih w).mpr ⟨z, hz, hwb⟩, hwy⟩

private lemma mem_graphBall_symm {α : Type*} [Fintype α] {E : α → α → Prop}
    (hsym : ∀ a b, E a b → E b a) (k : ℕ) (x y : α) :
    y ∈ graphBall E k x ↔ x ∈ graphBall E k y := by
  suffices h : ∀ k x y, y ∈ graphBall E k x → x ∈ graphBall E k y from
    ⟨h k x y, h k y x⟩
  intro k
  induction k with
  | zero =>
    intro x y h
    rw [mem_graphBall_zero] at h ⊢
    exact h.symm
  | succ k ih =>
    intro x y h
    rw [mem_graphBall_succ] at h
    rcases h with hk | ⟨z, hzk, hzy⟩
    · exact graphBall_subset_succ E k y (ih x y hk)
    · have hzx : x ∈ graphBall E k z := ih x z hzk
      have h1 : z ∈ graphBall E 1 y := (mem_graphBall_succ E 0 y z).mpr
        (Or.inr ⟨y, (mem_graphBall_zero E y y).mpr rfl, hsym z y hzy⟩)
      have hadd := (mem_graphBall_add E 1 k y x).mpr ⟨z, h1, hzx⟩
      rwa [Nat.add_comm] at hadd

private lemma mem_graphBall_equivariant {α : Type*} [Fintype α]
    (G : Subgroup (Perm α)) {E : α → α → Prop}
    (hE : ∀ g : G, ∀ a b, E ((g : Perm α) a) ((g : Perm α) b) ↔ E a b)
    (k : ℕ) (g : G) (x y : α) :
    (g : Perm α) y ∈ graphBall E k ((g : Perm α) x) ↔ y ∈ graphBall E k x := by
  induction k generalizing y with
  | zero =>
    simp [mem_graphBall_zero]
  | succ k ih =>
    rw [mem_graphBall_succ, mem_graphBall_succ, ih y]
    constructor
    · rintro (h | ⟨z, hz, hzy⟩)
      · exact Or.inl h
      · refine Or.inr ⟨(g : Perm α)⁻¹ z, ?_, ?_⟩
        · have hz' : (g : Perm α) ((g : Perm α)⁻¹ z) ∈ graphBall E k ((g : Perm α) x) := by
            simpa using hz
          exact (ih _).mp hz'
        · exact (hE g _ _).mp (by simpa using hzy)
    · rintro (h | ⟨z, hz, hzy⟩)
      · exact Or.inl h
      · exact Or.inr ⟨(g : Perm α) z, (ih z).mpr hz, (hE g z y).mpr hzy⟩

private lemma graphBall_stabilizes {α : Type*} [Fintype α] (E : α → α → Prop)
    (x : α) {k : ℕ} (hstab : graphBall E (k + 1) x = graphBall E k x) :
    ∀ l, k ≤ l → graphBall E l x = graphBall E k x := by
  intro l hkl
  induction hkl with
  | refl => rfl
  | @step m _ ih =>
    ext y
    rw [mem_graphBall_succ, ih, ← mem_graphBall_succ, hstab]

private lemma graphBall_card_eq_univ_of_primitive {α : Type*} [Fintype α]
    (G : Subgroup (Perm α)) (hprim : IsPreprimitive G α)
    {E : α → α → Prop}
    (hsym : ∀ a b, E a b → E b a)
    (hinv : ∀ g : G, ∀ a b, E ((g : Perm α) a) ((g : Perm α) b) ↔ E a b)
    (hne : ∃ a b, a ≠ b ∧ E a b) (x : α) :
    graphBall E (Fintype.card α) x = Finset.univ := by
  classical
  let m := Fintype.card α
  have hstab_exists : ∃ k < m, graphBall E (k + 1) x = graphBall E k x := by
    by_contra hno
    push Not at hno
    have hcard : ∀ k ≤ m, k + 1 ≤ (graphBall E k x).card := by
      intro k
      induction k with
      | zero => intro _; simp [graphBall]
      | succ k ih =>
        intro hk
        have hlt : (graphBall E k x).card < (graphBall E (k + 1) x).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨graphBall_subset_succ E k x, (hno k (by omega)).symm⟩)
        have := ih (by omega)
        omega
    have hm1 := hcard m le_rfl
    have hle := Finset.card_le_univ (graphBall E m x)
    omega
  obtain ⟨k, hkm, hstab⟩ := hstab_exists
  have hCstab : ∀ l ≥ m, graphBall E l x = graphBall E m x := by
    intro l hl
    rw [graphBall_stabilizes E x hstab l (by omega), graphBall_stabilizes E x hstab m (by omega)]
  let C : Set α := (graphBall E m x : Set α)
  have htransC : ∀ y ∈ graphBall E m x, ∀ z ∈ graphBall E m y, z ∈ graphBall E m x := by
    intro y hy z hz
    have hadd : z ∈ graphBall E (m + m) x := (mem_graphBall_add E m m x z).mpr ⟨y, hy, hz⟩
    rwa [hCstab (m + m) (by omega)] at hadd
  have hblock : IsBlock G C := by
    intro g₁ g₂ hne_smul
    rw [Set.disjoint_left]
    intro w hw1 hw2
    apply hne_smul
    obtain ⟨u₁, hu₁, rfl⟩ := hw1
    obtain ⟨u₂, hu₂, hEq⟩ := hw2
    change u₁ ∈ graphBall E m x at hu₁
    change u₂ ∈ graphBall E m x at hu₂
    have h1 : (g₁ : Perm α) u₁ ∈ graphBall E m ((g₁ : Perm α) x) :=
      (mem_graphBall_equivariant G hinv m g₁ x u₁).mpr hu₁
    have h2 : (g₁ : Perm α) u₁ ∈ graphBall E m ((g₂ : Perm α) x) := by
      have := (mem_graphBall_equivariant G hinv m g₂ x u₂).mpr hu₂
      change (g₂ : Perm α) u₂ = (g₁ : Perm α) u₁ at hEq
      rwa [hEq] at this
    have hsym1 : (g₁ : Perm α) x ∈ graphBall E m ((g₁ : Perm α) u₁) :=
      (mem_graphBall_symm hsym m _ _).mp h1
    have hsym2 : (g₂ : Perm α) x ∈ graphBall E m ((g₁ : Perm α) u₁) :=
      (mem_graphBall_symm hsym m _ _).mp h2
    have htrans_g : ∀ (g : G) y z, y ∈ graphBall E m ((g : Perm α) x) →
        z ∈ graphBall E m y → z ∈ graphBall E m ((g : Perm α) x) := by
      intro g y z hy hz
      have hy' : (g : Perm α)⁻¹ y ∈ graphBall E m x := by
        have := (mem_graphBall_equivariant G hinv m g x ((g : Perm α)⁻¹ y)).mp (by simpa using hy)
        exact this
      have hz' : (g : Perm α)⁻¹ z ∈ graphBall E m ((g : Perm α)⁻¹ y) :=
        (mem_graphBall_equivariant G hinv m g ((g : Perm α)⁻¹ y) ((g : Perm α)⁻¹ z)).mp (by simpa using hz)
      have hres := htransC _ hy' _ hz'
      have := (mem_graphBall_equivariant G hinv m g x ((g : Perm α)⁻¹ z)).mpr hres
      simpa using this
    have hg1_in_g2 : (g₁ : Perm α) x ∈ graphBall E m ((g₂ : Perm α) x) :=
      htrans_g g₂ _ _ h2 hsym1
    have hg2_in_g1 : (g₂ : Perm α) x ∈ graphBall E m ((g₁ : Perm α) x) :=
      htrans_g g₁ _ _ h1 hsym2
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hya : (g₁ : Perm α) a ∈ graphBall E m ((g₁ : Perm α) x) :=
        (mem_graphBall_equivariant G hinv m g₁ x a).mpr ha
      have hy2 : (g₁ : Perm α) a ∈ graphBall E m ((g₂ : Perm α) x) :=
        htrans_g g₂ _ _ hg1_in_g2 hya
      refine ⟨(g₂ : Perm α)⁻¹ ((g₁ : Perm α) a), ?_, by simp [Subgroup.smul_def, Equiv.Perm.smul_def]⟩
      exact (mem_graphBall_equivariant G hinv m g₂ x _).mp (by simpa using hy2)
    · rintro ⟨a, ha, rfl⟩
      have hya : (g₂ : Perm α) a ∈ graphBall E m ((g₂ : Perm α) x) :=
        (mem_graphBall_equivariant G hinv m g₂ x a).mpr ha
      have hy1 : (g₂ : Perm α) a ∈ graphBall E m ((g₁ : Perm α) x) :=
        htrans_g g₁ _ _ hg2_in_g1 hya
      refine ⟨(g₁ : Perm α)⁻¹ ((g₂ : Perm α) a), ?_, by simp [Subgroup.smul_def, Equiv.Perm.smul_def]⟩
      exact (mem_graphBall_equivariant G hinv m g₁ x _).mp (by simpa using hy1)
  rcases hprim.isTrivialBlock_of_isBlock hblock with hsub | huniv
  · exfalso
    obtain ⟨a, b, hab, hEab⟩ := hne
    obtain ⟨g, hg⟩ := hprim.exists_smul_eq a x
    have hgx : (g : Perm α) a = x := hg
    have hgb_ne : (g : Perm α) b ≠ x := by
      intro h; apply hab; exact (g : Perm α).injective (hgx.trans h.symm)
    have hE_xb : E x ((g : Perm α) b) := by
      rw [← hgx]; exact (hinv g a b).mpr hEab
    have hxC : x ∈ C := self_mem_graphBall E m x
    have hbC : (g : Perm α) b ∈ C := by
      have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨x⟩
      have h1 : (g : Perm α) b ∈ graphBall E 1 x :=
        (mem_graphBall_succ E 0 x _).mpr (Or.inr ⟨x, (mem_graphBall_zero E x x).mpr rfl, hE_xb⟩)
      exact graphBall_mono E hm1 x h1
    exact hgb_ne (hsub hbC hxC)
  · ext y
    have hy : y ∈ C := by rw [huniv]; trivial
    simpa [C] using hy

private lemma graphBall_card_succ_le {α : Type*} [Fintype α] [DecidableEq α]
    (E : α → α → Prop) [DecidableRel E] (D : ℕ)
    (hdeg : ∀ z : α, (Finset.univ.filter (E z)).card ≤ D) (k : ℕ) (x : α) :
    (graphBall E (k + 1) x).card ≤ (graphBall E k x).card * (D + 1) := by
  classical
  have hsub : graphBall E (k + 1) x ⊆
      (graphBall E k x).biUnion (fun z => insert z (Finset.univ.filter (E z))) := by
    intro y hy
    rcases (mem_graphBall_succ E k x y).mp hy with hyk | ⟨z, hzk, hzy⟩
    · exact Finset.mem_biUnion.mpr ⟨y, hyk, Finset.mem_insert_self y _⟩
    · exact Finset.mem_biUnion.mpr ⟨z, hzk, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzy⟩)⟩
  calc
    (graphBall E (k + 1) x).card
        ≤ ((graphBall E k x).biUnion (fun z => insert z (Finset.univ.filter (E z)))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ z ∈ graphBall E k x, (insert z (Finset.univ.filter (E z))).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ graphBall E k x, (D + 1) := by
          refine Finset.sum_le_sum fun z _ => ?_
          exact (Finset.card_insert_le z _).trans (Nat.add_le_add_right (hdeg z) 1)
    _ = (graphBall E k x).card * (D + 1) := by simp

private lemma mem_sepSet {α : Type*} [Fintype α] (G : Subgroup (Perm α)) (u v w : α) :
    w ∈ sepSet G u v ↔ ¬ orbEq G w u v := by
  classical
  simp [sepSet]

private lemma sepSet_self {α : Type*} [Fintype α] (G : Subgroup (Perm α)) (u : α) :
    sepSet G u u = ∅ := by
  ext w
  simp only [mem_sepSet, Finset.notMem_empty, iff_false, not_not]
  exact ⟨1, rfl, rfl⟩

private lemma sepSet_comm {α : Type*} [Fintype α] (G : Subgroup (Perm α)) (u v : α) :
    sepSet G u v = sepSet G v u := by
  ext w
  simp only [mem_sepSet]
  apply not_congr
  constructor
  · rintro ⟨g, hgw, hgu⟩
    refine ⟨g⁻¹, ?_, ?_⟩
    · change (g : Perm α)⁻¹ w = w; exact (g : Perm α).inv_eq_iff_eq.mpr hgw.symm
    · change (g : Perm α)⁻¹ v = u; exact (g : Perm α).inv_eq_iff_eq.mpr hgu.symm
  · rintro ⟨g, hgw, hgv⟩
    refine ⟨g⁻¹, ?_, ?_⟩
    · change (g : Perm α)⁻¹ w = w; exact (g : Perm α).inv_eq_iff_eq.mpr hgw.symm
    · change (g : Perm α)⁻¹ u = v; exact (g : Perm α).inv_eq_iff_eq.mpr hgv.symm

private lemma sepSet_triangle {α : Type*} [Fintype α] [DecidableEq α]
    (G : Subgroup (Perm α)) (u v z : α) :
    sepSet G u z ⊆ sepSet G u v ∪ sepSet G v z := by
  intro w hw
  simp only [mem_sepSet, Finset.mem_union] at hw ⊢
  by_contra h
  push Not at h
  obtain ⟨⟨g₁, h1w, h1u⟩, ⟨g₂, h2w, h2v⟩⟩ := h
  apply hw
  refine ⟨g₂ * g₁, ?_, ?_⟩
  · change (g₂ : Perm α) ((g₁ : Perm α) w) = w; rw [h1w, h2w]
  · change (g₂ : Perm α) ((g₁ : Perm α) u) = z; rw [h1u, h2v]

private lemma sepSet_card_map {α : Type*} [Fintype α]
    (G : Subgroup (Perm α)) (g : G) (u v : α) :
    (sepSet G ((g : Perm α) u) ((g : Perm α) v)).card = (sepSet G u v).card := by
  refine Finset.card_bij (fun w _ => (g : Perm α)⁻¹ w) ?_ ?_ ?_
  · intro w hw
    simp only [mem_sepSet] at hw ⊢
    rintro ⟨h, hhw, hhu⟩
    apply hw
    refine ⟨g * h * g⁻¹, ?_, ?_⟩
    · change (g : Perm α) ((h : Perm α) ((g : Perm α)⁻¹ w)) = w
      rw [hhw]; simp
    · change (g : Perm α) ((h : Perm α) ((g : Perm α)⁻¹ ((g : Perm α) u))) = (g : Perm α) v
      simp [hhu]
  · intro w₁ _ w₂ _ h; exact (g : Perm α)⁻¹.injective h
  · intro w hw
    refine ⟨(g : Perm α) w, ?_, by simp⟩
    simp only [mem_sepSet] at hw ⊢
    rintro ⟨h, hhw, hhu⟩
    apply hw
    refine ⟨g⁻¹ * h * g, ?_, ?_⟩
    · change (g : Perm α)⁻¹ ((h : Perm α) ((g : Perm α) w)) = w
      rw [hhw]; simp
    · change (g : Perm α)⁻¹ ((h : Perm α) ((g : Perm α) u)) = v
      rw [hhu]; simp

private lemma exists_geodesic_path {α : Type*} [Fintype α]
    (E : α → α → Prop) (k : ℕ) (x z : α)
    (hz : z ∈ graphBall E k x) (hmin : ∀ j < k, z ∉ graphBall E j x) :
    ∃ v : Fin (k + 1) → α,
      v 0 = x ∧ v ⟨k, Nat.lt_succ_self k⟩ = z ∧
      (∀ i : Fin k, E (v ⟨i.1, by omega⟩) (v ⟨i.1 + 1, by omega⟩)) ∧
      (∀ i : Fin (k + 1), v i ∈ graphBall E i.1 x) ∧
      (∀ i : Fin (k + 1), ∀ j < i.1, v i ∉ graphBall E j x) := by
  induction k generalizing z with
  | zero =>
    have hzx : z = x := (mem_graphBall_zero E x z).mp hz
    refine ⟨fun _ => x, rfl, hzx.symm, fun i => (Nat.not_lt_zero _ i.isLt).elim, ?_, ?_⟩
    · intro i; rw [Fin.eq_zero i]; exact self_mem_graphBall E 0 x
    · intro i j hj; omega
  | succ k ih =>
    have hnotk : z ∉ graphBall E k x := hmin k (Nat.lt_succ_self k)
    rcases (mem_graphBall_succ E k x z).mp hz with hzk | ⟨w, hwk, hwz⟩
    · exact (hnotk hzk).elim
    have hwmin : ∀ j < k, w ∉ graphBall E j x := by
      intro j hjk hwj
      have hzj1 : z ∈ graphBall E (j + 1) x :=
        (mem_graphBall_succ E j x z).mpr (Or.inr ⟨w, hwj, hwz⟩)
      exact hmin (j + 1) (by omega) hzj1
    obtain ⟨v', hv0, hvk, hvedge, hvball, hvnball⟩ := ih w hwk hwmin
    let v : Fin (k + 2) → α := fun i => if hi : i.1 < k + 1 then v' ⟨i.1, hi⟩ else z
    refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [v]; simp [hv0]
    · dsimp [v]; simp
    · intro i
      by_cases hik : i.1 < k
      · have h1 : i.1 < k + 1 := by omega
        have h2 : i.1 + 1 < k + 1 := by omega
        dsimp [v]
        simp only [h1, h2, dite_true]
        exact hvedge ⟨i.1, hik⟩
      · have hi_eq : i.1 = k := by omega
        have h1 : i.1 < k + 1 := by omega
        have h2 : ¬ i.1 + 1 < k + 1 := by omega
        dsimp [v]
        simp only [h1, h2, dite_false, if_true]
        have hfin : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hi_eq
        rw [hfin, hvk]
        exact hwz
    · intro i
      by_cases hi : i.1 < k + 1
      · dsimp [v]; rw [dif_pos hi]; exact hvball ⟨i.1, hi⟩
      · have hi_eq : i.1 = k + 1 := by omega
        dsimp [v]; rw [dif_neg hi, hi_eq]; exact hz
    · intro i j hj
      by_cases hi : i.1 < k + 1
      · dsimp [v]; rw [dif_pos hi]; exact hvnball ⟨i.1, hi⟩ j hj
      · have hi_eq : i.1 = k + 1 := by omega
        dsimp [v]; rw [dif_neg hi]; exact hmin j (by omega)

private lemma uniprimitive_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (hm : 100 ≤ Fintype.card α) (G : Subgroup (Perm α))
    (hprim : IsPreprimitive G α) (hn2t : ¬ IsMultiplyPretransitive G α 2) :
    Nat.card G ≤
      (Fintype.card α) ^ (16 * (Fintype.card α / R4 (Fintype.card α) + 1) * L (Fintype.card α)) := by
  classical
  let m := Fintype.card α
  have hnonempty : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hnonempty
  -- Step 1: Pick a minimum-size nontrivial suborbit of stabilizer G x₀
  have hex_two_orbs : ∃ y₁ ∈ Finset.univ.erase x₀, ∃ y₂ ∈ Finset.univ.erase x₀,
      ¬ orbEq G x₀ y₁ y₂ := by
    by_contra h
    push Not at h
    apply hn2t
    rw [is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨g₁, hg₁⟩ := hprim.exists_smul_eq a x₀
    obtain ⟨g₂, hg₂⟩ := hprim.exists_smul_eq c x₀
    have ha1 : (g₁ : Perm α) a = x₀ := hg₁
    have hc2 : (g₂ : Perm α) c = x₀ := hg₂
    have hb' : (g₁ : Perm α) b ≠ x₀ := by
      intro heq; apply hab; exact (g₁ : Perm α).injective (ha1.trans heq.symm)
    have hd' : (g₂ : Perm α) d ≠ x₀ := by
      intro heq; apply hcd; exact (g₂ : Perm α).injective (hc2.trans heq.symm)
    obtain ⟨k, hkx, hkb⟩ := h ((g₁ : Perm α) b) (Finset.mem_erase.mpr ⟨hb', Finset.mem_univ _⟩)
      ((g₂ : Perm α) d) (Finset.mem_erase.mpr ⟨hd', Finset.mem_univ _⟩)
    refine ⟨g₂⁻¹ * k * g₁, ?_, ?_⟩
    · change (g₂ : Perm α)⁻¹ ((k : Perm α) ((g₁ : Perm α) a)) = c
      rw [ha1, hkx, ← hc2]; simp
    · change (g₂ : Perm α)⁻¹ ((k : Perm α) ((g₁ : Perm α) b)) = d
      rw [hkb]; simp
  let stabOrb (y : α) : Finset α := Finset.univ.filter (fun z => orbEq G x₀ y z)
  have hU_ne : (Finset.univ.erase x₀).Nonempty := by
    obtain ⟨y₁, hy₁, _⟩ := hex_two_orbs; exact ⟨y₁, hy₁⟩
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ := Finset.exists_min_image (Finset.univ.erase x₀)
    (fun y => (stabOrb y).card) hU_ne
  have hy₀_ne : y₀ ≠ x₀ := (Finset.mem_erase.mp hy₀_mem).1
  let d := (stabOrb y₀).card
  have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, rfl, rfl⟩⟩
  have h2d_le : 2 * d ≤ m - 1 := by
    obtain ⟨y₁, hy₁, y₂, hy₂, hnot⟩ := hex_two_orbs
    have hdisj : Disjoint (stabOrb y₁) (stabOrb y₂) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      obtain ⟨g₁, h1x, h1y⟩ := (Finset.mem_filter.mp hz1).2
      obtain ⟨g₂, h2x, h2y⟩ := (Finset.mem_filter.mp hz2).2
      apply hnot
      refine ⟨g₂⁻¹ * g₁, ?_, ?_⟩
      · change (g₂ : Perm α)⁻¹ ((g₁ : Perm α) x₀) = x₀
        rw [h1x]; exact (g₂ : Perm α).inv_eq_iff_eq.mpr h2x.symm
      · change (g₂ : Perm α)⁻¹ ((g₁ : Perm α) y₁) = y₂
        rw [h1y]; exact (g₂ : Perm α).inv_eq_iff_eq.mpr h2y.symm
    have hsub1 : stabOrb y₁ ⊆ Finset.univ.erase x₀ := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hzx
      obtain ⟨g, hgx, hgy⟩ := (Finset.mem_filter.mp hz).2
      exact (Finset.mem_erase.mp hy₁).1 ((g : Perm α).injective (hgy.trans (hzx.trans hgx.symm)))
    have hsub2 : stabOrb y₂ ⊆ Finset.univ.erase x₀ := by
      intro z hz
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro hzx
      obtain ⟨g, hgx, hgy⟩ := (Finset.mem_filter.mp hz).2
      exact (Finset.mem_erase.mp hy₂).1 ((g : Perm α).injective (hgy.trans (hzx.trans hgx.symm)))
    have hcard_u : (stabOrb y₁ ∪ stabOrb y₂).card ≤ (Finset.univ.erase x₀).card :=
      Finset.card_le_card (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ x₀),
        Finset.card_univ] at hcard_u
    have h1 := hy₀_min y₁ hy₁
    have h2 := hy₀_min y₂ hy₂
    dsimp [d, m] at h1 h2 hcard_u ⊢
    omega
  -- Step 2: Properties of dirOrb and symOrb
  have hdir_inv : ∀ g : G, ∀ a b, dirOrb G x₀ y₀ ((g : Perm α) a) ((g : Perm α) b) ↔
      dirOrb G x₀ y₀ a b := by
    intro g a b
    constructor
    · rintro ⟨h, hhx, hhy⟩
      exact ⟨g⁻¹ * h, by change (g : Perm α)⁻¹ ((h : Perm α) x₀) = a; rw [hhx]; exact (g : Perm α).symm_apply_apply a,
                      by change (g : Perm α)⁻¹ ((h : Perm α) y₀) = b; rw [hhy]; exact (g : Perm α).symm_apply_apply b⟩
    · rintro ⟨h, hhx, hhy⟩
      exact ⟨g * h, by change (g : Perm α) ((h : Perm α) x₀) = (g : Perm α) a; rw [hhx],
                    by change (g : Perm α) ((h : Perm α) y₀) = (g : Perm α) b; rw [hhy]⟩
  have hsym_inv : ∀ g : G, ∀ a b, symOrb G x₀ y₀ ((g : Perm α) a) ((g : Perm α) b) ↔
      symOrb G x₀ y₀ a b := fun g a b => or_congr (hdir_inv g a b) (hdir_inv g b a)
  have hsym_sym : ∀ a b, symOrb G x₀ y₀ a b → symOrb G x₀ y₀ b a := fun _ _ h => h.symm
  have hout_deg : ∀ x : α, (Finset.univ.filter (dirOrb G x₀ y₀ x)).card = d := by
    intro x
    obtain ⟨g, hg⟩ := hprim.exists_smul_eq x₀ x
    have hgx : (g : Perm α) x₀ = x := hg
    trans (stabOrb y₀).card
    · refine Finset.card_bij (fun y _ => (g : Perm α)⁻¹ y) ?_ ?_ ?_
      · intro y hy
        obtain ⟨h, hhx, hhy⟩ := (Finset.mem_filter.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, g⁻¹ * h, ?_, ?_⟩
        · change (g : Perm α)⁻¹ ((h : Perm α) x₀) = x₀
          rw [hhx, ← hgx]; simp
        · change (g : Perm α)⁻¹ ((h : Perm α) y₀) = (g : Perm α)⁻¹ y
          rw [hhy]
      · intro y₁ _ y₂ _ h; exact (g : Perm α)⁻¹.injective h
      · intro z hz
        obtain ⟨h, hhx, hhy⟩ := (Finset.mem_filter.mp hz).2
        refine ⟨(g : Perm α) z, ?_, (g : Perm α).symm_apply_apply z⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, g * h, ?_, ?_⟩
        · change (g : Perm α) ((h : Perm α) x₀) = x; rw [hhx, hgx]
        · change (g : Perm α) ((h : Perm α) y₀) = (g : Perm α) z; rw [hhy]
    · rfl
  have hin_deg : ∀ y : α, (Finset.univ.filter (fun x => dirOrb G x₀ y₀ x y)).card = d := by
    have hconst : ∀ y : α, (Finset.univ.filter (fun x => dirOrb G x₀ y₀ x y)).card =
        (Finset.univ.filter (fun x => dirOrb G x₀ y₀ x x₀)).card := by
      intro y
      obtain ⟨g, hg⟩ := hprim.exists_smul_eq x₀ y
      have hgy : (g : Perm α) x₀ = y := hg
      refine Finset.card_bij (fun x _ => (g : Perm α)⁻¹ x) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (hdir_inv g _ _).mp (by simpa [hgy] using (Finset.mem_filter.mp hx).2)
      · intro x₁ _ x₂ _ h; exact (g : Perm α)⁻¹.injective h
      · intro x hx
        refine ⟨(g : Perm α) x, ?_, (g : Perm α).symm_apply_apply x⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hgy]; exact (hdir_inv g x x₀).mpr (Finset.mem_filter.mp hx).2
    have hdc : ∑ y : α, (Finset.univ.filter (fun x => dirOrb G x₀ y₀ x y)).card =
        ∑ x : α, (Finset.univ.filter (fun y => dirOrb G x₀ y₀ x y)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hlhs : ∑ y : α, (Finset.univ.filter (fun x => dirOrb G x₀ y₀ x y)).card =
        m * (Finset.univ.filter (fun x => dirOrb G x₀ y₀ x x₀)).card := by
      simp_rw [hconst]; simp [m]
    have hrhs : ∑ x : α, (Finset.univ.filter (fun y => dirOrb G x₀ y₀ x y)).card = m * d := by
      simp_rw [hout_deg]; simp [m]
    have heq : (Finset.univ.filter (fun x => dirOrb G x₀ y₀ x x₀)).card = d :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (hlhs.symm.trans (hdc.trans hrhs))
    intro y; rw [hconst y, heq]
  have hsym_deg : ∀ x : α, (Finset.univ.filter (symOrb G x₀ y₀ x)).card ≤ 2 * d := by
    intro x
    have hsub : Finset.univ.filter (symOrb G x₀ y₀ x) ⊆
        Finset.univ.filter (dirOrb G x₀ y₀ x) ∪ Finset.univ.filter (fun y => dirOrb G x₀ y₀ y x) := by
      intro y hy
      simp only [symOrb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hy ⊢
      exact hy
    calc
      (Finset.univ.filter (symOrb G x₀ y₀ x)).card
          ≤ (Finset.univ.filter (dirOrb G x₀ y₀ x) ∪ Finset.univ.filter (fun y => dirOrb G x₀ y₀ y x)).card :=
            Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter (dirOrb G x₀ y₀ x)).card +
          (Finset.univ.filter (fun y => dirOrb G x₀ y₀ y x)).card := Finset.card_union_le _ _
      _ = 2 * d := by rw [hout_deg x, hin_deg x]; omega
  -- Step 3: Build G-equivariant family A : α → Finset α with R2 m / 3 ≤ s ≤ m / 2
  have hex_A : ∃ A : α → Finset α,
      (∀ g : G, ∀ x y, (g : Perm α) y ∈ A ((g : Perm α) x) ↔ y ∈ A x) ∧
      R2 m / 3 ≤ (A x₀).card ∧ 2 * (A x₀).card ≤ m := by
    by_cases hd_big : R2 m / 3 ≤ d
    · refine ⟨fun x => Finset.univ.filter (dirOrb G x₀ y₀ x), ?_, ?_, ?_⟩
      · intro g x y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hdir_inv g x y
      · rw [hout_deg x₀]; exact hd_big
      · rw [hout_deg x₀]; omega
    · have huniv : graphBall (symOrb G x₀ y₀) m x₀ = Finset.univ :=
        graphBall_card_eq_univ_of_primitive G hprim hsym_sym hsym_inv
          ⟨x₀, y₀, hy₀_ne.symm, Or.inl ⟨1, rfl, rfl⟩⟩ x₀
      have hex_gt : ∃ t, m / 2 < (graphBall (symOrb G x₀ y₀) t x₀).card :=
        ⟨m, by rw [huniv, Finset.card_univ]; dsimp [m]; omega⟩
      let t := Nat.find hex_gt
      have ht_gt : m / 2 < (graphBall (symOrb G x₀ y₀) t x₀).card := Nat.find_spec hex_gt
      have ht_pos : 1 ≤ t := by
        by_contra h0
        have ht0 : t = 0 := by omega
        rw [ht0] at ht_gt
        simp [graphBall] at ht_gt
        omega
      let k := t - 1
      have hk_le : (graphBall (symOrb G x₀ y₀) k x₀).card ≤ m / 2 := by
        have := Nat.find_min hex_gt (show k < t by omega)
        omega
      have hk1_gt : m / 2 < (graphBall (symOrb G x₀ y₀) (k + 1) x₀).card := by
        rwa [show k + 1 = t by omega]
      have hstep := graphBall_card_succ_le (symOrb G x₀ y₀) (2 * d) hsym_deg k x₀
      refine ⟨fun x => graphBall (symOrb G x₀ y₀) k x, ?_, ?_, ?_⟩
      · intro g x y; exact mem_graphBall_equivariant G hsym_inv k g x y
      · have hR2_ge10 : 10 ≤ R2 m := by
          unfold R2; exact Nat.le_sqrt.mpr (by dsimp [m]; omega)
        have hR2_sq : R2 m * R2 m ≤ m := Nat.sqrt_le m
        have h2d1 : 2 * d + 1 ≤ R2 m := by omega
        set s := (graphBall (symOrb G x₀ y₀) k x₀).card
        have hsR2 : m / 2 < s * R2 m :=
          lt_of_lt_of_le hk1_gt (hstep.trans (Nat.mul_le_mul_left s h2d1))
        by_contra hlt
        have hs3 : 3 * s ≤ R2 m := by omega
        have h3sR2 : 3 * (s * R2 m) ≤ m := by
          have : 3 * (s * R2 m) = (3 * s) * R2 m := by ring
          rw [this]
          exact (Nat.mul_le_mul_right (R2 m) hs3).trans hR2_sq
        omega
      · dsimp only; omega
  obtain ⟨A, hA_eqv, hAs_lo, hAs_hi⟩ := hex_A
  set s := (A x₀).card
  have hA_card : ∀ x : α, (A x).card = s := by
    intro x
    obtain ⟨g, hg⟩ := hprim.exists_smul_eq x₀ x
    have hgx : (g : Perm α) x₀ = x := hg
    refine Finset.card_bij (fun y _ => (g : Perm α)⁻¹ y) ?_ ?_ ?_
    · intro y hy
      exact (hA_eqv g x₀ ((g : Perm α)⁻¹ y)).mp (by simpa [hgx] using hy)
    · intro y₁ _ y₂ _ h; exact (g : Perm α)⁻¹.injective h
    · intro y hy
      refine ⟨(g : Perm α) y, ?_, (g : Perm α).symm_apply_apply y⟩
      rw [← hgx]; exact (hA_eqv g x₀ y).mpr hy
  have hA_incard : ∀ w : α, (Finset.univ.filter (fun u => w ∈ A u)).card = s := by
    have hconst : ∀ w : α, (Finset.univ.filter (fun u => w ∈ A u)).card =
        (Finset.univ.filter (fun u => x₀ ∈ A u)).card := by
      intro w
      obtain ⟨g, hg⟩ := hprim.exists_smul_eq x₀ w
      have hgw : (g : Perm α) x₀ = w := hg
      refine Finset.card_bij (fun u _ => (g : Perm α)⁻¹ u) ?_ ?_ ?_
      · intro u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (hA_eqv g ((g : Perm α)⁻¹ u) x₀).mp (by simpa [hgw] using (Finset.mem_filter.mp hu).2)
      · intro u₁ _ u₂ _ h; exact (g : Perm α)⁻¹.injective h
      · intro u hu
        refine ⟨(g : Perm α) u, ?_, (g : Perm α).symm_apply_apply u⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hgw]; exact (hA_eqv g u x₀).mpr (Finset.mem_filter.mp hu).2
    have hdc : ∑ w : α, (Finset.univ.filter (fun u => w ∈ A u)).card =
        ∑ u : α, (A u).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by simp
    have hlhs : ∑ w : α, (Finset.univ.filter (fun u => w ∈ A u)).card =
        m * (Finset.univ.filter (fun u => x₀ ∈ A u)).card := by
      simp_rw [hconst]; simp [m]
    have hrhs : ∑ u : α, (A u).card = m * s := by
      simp_rw [hA_card]; simp [m]
    have heq : (Finset.univ.filter (fun u => x₀ ∈ A u)).card = s :=
      Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (hlhs.symm.trans (hdc.trans hrhs))
    intro w; rw [hconst w, heq]
  have hA_diff_sub : ∀ u v : α, (A u \ A v) ∪ (A v \ A u) ⊆ sepSet G u v := by
    intro u v w hw
    simp only [sepSet, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨g, hgw, hgu⟩
    have hiff : w ∈ A u ↔ w ∈ A v := by
      have := hA_eqv g u w
      rw [hgw, hgu] at this
      exact this.symm
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact (Finset.mem_sdiff.mp h1).2 (hiff.mp (Finset.mem_sdiff.mp h1).1)
    · exact (Finset.mem_sdiff.mp h2).2 (hiff.mpr (Finset.mem_sdiff.mp h2).1)
  -- Step 4: Minimum separator size r and minimum-separator graph H
  let pairs : Finset (α × α) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hpairs_ne : pairs.Nonempty := ⟨(x₀, y₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy₀_ne.symm⟩⟩
  obtain ⟨p₀, hp₀_mem, hp₀_min⟩ := Finset.exists_min_image pairs
    (fun p => (sepSet G p.1 p.2).card) hpairs_ne
  let r := (sepSet G p₀.1 p₀.2).card
  have hp₀_ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀_mem).2
  have hr_pos : 1 ≤ r := by
    refine Finset.card_pos.mpr ⟨p₀.1, (mem_sepSet G p₀.1 p₀.2 p₀.1).mpr ?_⟩
    rintro ⟨g, h1, h2⟩
    exact hp₀_ne (h1.symm.trans h2)
  let minSep : α → α → Prop := fun u v => u ≠ v ∧ (sepSet G u v).card = r
  have hms_sym : ∀ a b, minSep a b → minSep b a := by
    rintro a b ⟨hne, hc⟩; exact ⟨hne.symm, by rw [sepSet_comm]; exact hc⟩
  have hms_inv : ∀ g : G, ∀ a b, minSep ((g : Perm α) a) ((g : Perm α) b) ↔ minSep a b := by
    intro g a b
    exact and_congr (g : Perm α).injective.ne_iff (by rw [sepSet_card_map])
  have hms_univ : graphBall minSep m x₀ = Finset.univ :=
    graphBall_card_eq_univ_of_primitive G hprim hms_sym hms_inv ⟨p₀.1, p₀.2, hp₀_ne, hp₀_ne, rfl⟩ x₀
  have hex_LH : ∃ k, graphBall minSep k x₀ = Finset.univ := ⟨m, hms_univ⟩
  let LH := Nat.find hex_LH
  have hLH_univ : graphBall minSep LH x₀ = Finset.univ := Nat.find_spec hex_LH
  have hLH_pos : 1 ≤ LH := by
    by_contra h0
    have hLH0 : LH = 0 := by omega
    rw [hLH0] at hLH_univ
    have hc := congrArg Finset.card hLH_univ
    simp [graphBall] at hc
    omega
  have hLH_lt_r : LH + 1 ≤ r := by
    have hnot_prev : graphBall minSep (LH - 1) x₀ ≠ Finset.univ :=
      Nat.find_min hex_LH (by omega)
    have hex_z : ∃ z : α, z ∉ graphBall minSep (LH - 1) x₀ := by
      by_contra h; push Not at h
      exact hnot_prev (Finset.eq_univ_iff_forall.mpr h)
    obtain ⟨z₀, hz₀_not⟩ := hex_z
    have hz₀_in : z₀ ∈ graphBall minSep LH x₀ := by rw [hLH_univ]; exact Finset.mem_univ _
    have hz₀_min : ∀ j < LH, z₀ ∉ graphBall minSep j x₀ := fun j hj hzj =>
      hz₀_not (graphBall_mono minSep (by omega : j ≤ LH - 1) x₀ hzj)
    obtain ⟨v, hv0, _, hvedge, hvball, hvnball⟩ := exists_geodesic_path minSep LH x₀ z₀ hz₀_in hz₀_min
    have hv_inj : Function.Injective v := by
      intro i j hij
      rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
      · exfalso; exact hvnball j i.1 hlt (hij ▸ hvball i)
      · exact Fin.ext heq
      · exfalso; exact hvnball i j.1 hgt (hij.symm ▸ hvball j)
    have hv_mem : ∀ i : Fin (LH + 1), v i ∈ sepSet G (v 0) (v ⟨1, by omega⟩) := by
      intro i
      have h01_edge : minSep (v 0) (v ⟨1, by omega⟩) := hvedge ⟨0, by omega⟩
      by_cases hi0 : i.1 = 0
      · have hi' : i = 0 := Fin.ext hi0
        rw [hi']
        refine (mem_sepSet G _ _ _).mpr ?_
        rintro ⟨g, h1, h2⟩; exact h01_edge.1 (h1.symm.trans h2)
      · by_cases hi1 : i.1 = 1
        · have hi' : i = ⟨1, by omega⟩ := Fin.ext hi1
          rw [hi']
          refine (mem_sepSet G _ _ _).mpr ?_
          rintro ⟨g, h1, h2⟩; exact h01_edge.1 ((g : Perm α).injective (h2.trans h1.symm))
        · have hi2 : 2 ≤ i.1 := by omega
          have hpath1 : ∀ t : ℕ, (ht : t + 1 ≤ LH) →
              v ⟨t + 1, by omega⟩ ∈ graphBall minSep t (v ⟨1, by omega⟩) := by
            intro t
            induction t with
            | zero => intro _; exact self_mem_graphBall minSep 0 _
            | succ t iht =>
              intro ht
              have hprev := iht (by omega)
              have hedge := hvedge ⟨t + 1, by omega⟩
              exact (mem_graphBall_succ minSep t _ _).mpr (Or.inr ⟨v ⟨t + 1, by omega⟩, hprev, hedge⟩)
          have hvi_from_v1 : v i ∈ graphBall minSep (i.1 - 1) (v ⟨1, by omega⟩) := by
            have h := hpath1 (i.1 - 1) (by omega)
            have hfin : (⟨i.1 - 1 + 1, by omega⟩ : Fin (LH + 1)) = i := Fin.ext (by dsimp; omega)
            rwa [hfin] at h
          have hv1_in : v ⟨1, by omega⟩ ∈ graphBall minSep (i.1 - 1) (v i) :=
            (mem_graphBall_symm hms_sym (i.1 - 1) _ _).mp hvi_from_v1
          have hv0_not : v 0 ∉ graphBall minSep (i.1 - 1) (v i) := by
            intro h
            have h' := (mem_graphBall_symm hms_sym (i.1 - 1) _ _).mpr h
            rw [hv0] at h'
            exact hvnball i (i.1 - 1) (by omega) h'
          refine (mem_sepSet G _ _ _).mpr ?_
          rintro ⟨g, hgi, hg01⟩
          apply hv0_not
          have := (mem_graphBall_equivariant G hms_inv (i.1 - 1) g (v i) (v 0)).mp
            (by rw [hgi, hg01]; exact hv1_in)
          exact this
    have hcard_img : (Finset.univ.image v).card ≤ (sepSet G (v 0) (v ⟨1, by omega⟩)).card :=
      Finset.card_le_card (Finset.image_subset_iff.mpr fun i _ => hv_mem i)
    rw [Finset.card_image_of_injective _ hv_inj, Finset.card_univ, Fintype.card_fin] at hcard_img
    have h01_card : (sepSet G (v 0) (v ⟨1, by omega⟩)).card = r := (hvedge ⟨0, by omega⟩).2
    omega
  -- Step 5: Upper bound on every sepSet card, double-counting, and r ≥ R4 m / 2
  have hsep_ball : ∀ k u v, v ∈ graphBall minSep k u → (sepSet G u v).card ≤ k * r := by
    intro k
    induction k with
    | zero =>
      intro u v hv
      rw [mem_graphBall_zero] at hv
      rw [hv, sepSet_self]
      simp
    | succ k ih =>
      intro u v hv
      rcases (mem_graphBall_succ minSep k u v).mp hv with hvk | ⟨z, hzk, hzv⟩
      · exact (ih u v hvk).trans (Nat.mul_le_mul_right r (Nat.le_succ k))
      · calc
          (sepSet G u v).card ≤ (sepSet G u z ∪ sepSet G z v).card :=
            Finset.card_le_card (sepSet_triangle G u z v)
          _ ≤ (sepSet G u z).card + (sepSet G z v).card := Finset.card_union_le _ _
          _ ≤ k * r + r := Nat.add_le_add (ih u z hzk) (le_of_eq hzv.2)
          _ = (k + 1) * r := by ring
  have hsep_le : ∀ u v : α, (sepSet G u v).card ≤ LH * r := by
    intro u v
    obtain ⟨g, hg⟩ := hprim.exists_smul_eq x₀ u
    have hgu : (g : Perm α) x₀ = u := hg
    have hv_in : v ∈ graphBall minSep LH u := by
      have h1 : (g : Perm α)⁻¹ v ∈ graphBall minSep LH x₀ := by rw [hLH_univ]; exact Finset.mem_univ _
      have h2 := (mem_graphBall_equivariant G hms_inv LH g x₀ ((g : Perm α)⁻¹ v)).mpr h1
      simpa [hgu] using h2
    exact hsep_ball LH u v hv_in
  have hsum_diff : ∑ u : α, ∑ v : α, (A u \ A v).card = m * (s * (m - s)) := by
    calc
      ∑ u : α, ∑ v : α, (A u \ A v).card
          = ∑ u : α, ∑ v : α, ∑ w : α, (if w ∈ A u ∧ w ∉ A v then 1 else 0) := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext w; simp
      _ = ∑ w : α, ∑ u : α, ∑ v : α, (if w ∈ A u ∧ w ∉ A v then 1 else 0) := by
            calc
              ∑ u : α, ∑ v : α, ∑ w : α, (if w ∈ A u ∧ w ∉ A v then 1 else 0)
                  = ∑ u : α, ∑ w : α, ∑ v : α, (if w ∈ A u ∧ w ∉ A v then 1 else 0) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ w : α, ∑ u : α, ∑ v : α, (if w ∈ A u ∧ w ∉ A v then 1 else 0) := Finset.sum_comm
      _ = ∑ w : α, s * (m - s) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            have hinner : ∀ u : α, ∑ v : α, (if w ∈ A u ∧ w ∉ A v then 1 else 0) =
                (if w ∈ A u then 1 else 0) * (m - s) := by
              intro u
              by_cases hu : w ∈ A u
              · simp only [hu, true_and, ite_true, one_mul]
                rw [← Finset.card_filter]
                have hunion : Finset.univ.filter (fun v => w ∉ A v) ∪
                    Finset.univ.filter (fun v => w ∈ A v) = Finset.univ := by
                  ext v; simp [em']
                have hdisj : Disjoint (Finset.univ.filter (fun v => w ∉ A v))
                    (Finset.univ.filter (fun v => w ∈ A v)) := by
                  rw [Finset.disjoint_left]; intro v h1 h2
                  exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
                have hcompl : (Finset.univ.filter (fun v => w ∉ A v)).card +
                    (Finset.univ.filter (fun v => w ∈ A v)).card = m := by
                  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
                rw [hA_incard w] at hcompl
                omega
              · simp [hu]
            simp_rw [hinner, ← Finset.sum_mul, ← Finset.card_filter, hA_incard w]
      _ = m * (s * (m - s)) := by simp [m]
  have hsum_symm_le : 2 * (m * (s * (m - s))) ≤ m * (m * (LH * r)) := by
    have hpair_le : ∀ u v : α, (A u \ A v).card + (A v \ A u).card ≤ LH * r := by
      intro u v
      have hdisj : Disjoint (A u \ A v) (A v \ A u) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      calc
        (A u \ A v).card + (A v \ A u).card = ((A u \ A v) ∪ (A v \ A u)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (sepSet G u v).card := Finset.card_le_card (hA_diff_sub u v)
        _ ≤ LH * r := hsep_le u v
    calc
      2 * (m * (s * (m - s)))
          = (∑ u : α, ∑ v : α, (A u \ A v).card) + (∑ u : α, ∑ v : α, (A v \ A u).card) := by
            rw [hsum_diff, Finset.sum_comm, hsum_diff]; ring
      _ = ∑ u : α, ∑ v : α, ((A u \ A v).card + (A v \ A u).card) := by
            simp_rw [← Finset.sum_add_distrib]
      _ ≤ ∑ _u : α, ∑ _v : α, (LH * r) := by
            refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hpair_le u v
      _ = m * (m * (LH * r)) := by simp [m]
  have hs_le_LHr : s ≤ LH * r := by
    have hms : m ≤ 2 * (m - s) := by omega
    have h1 : m * (m * s) ≤ 2 * (m * (s * (m - s))) := by
      calc m * (m * s) = m * s * m := by ring
        _ ≤ m * s * (2 * (m - s)) := Nat.mul_le_mul_left _ hms
        _ = 2 * (m * (s * (m - s))) := by ring
    have h2 : m * (m * s) ≤ m * (m * (LH * r)) := h1.trans hsum_symm_le
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_left h2 (by omega : 0 < m)) (by omega : 0 < m)
  have hR4_le_2r : R4 m ≤ 2 * r := by
    by_contra hlt
    have h1 : (2 * r + 1) ^ 2 ≤ R2 m := by
      have h2r : 2 * r + 1 ≤ R4 m := by omega
      have hsq : R4 m * R4 m ≤ R2 m := by unfold R4 R2; exact Nat.sqrt_le (Nat.sqrt m)
      exact (Nat.pow_le_pow_left h2r 2).trans (by simpa [sq] using hsq)
    have h2 : R2 m / 3 + r ≤ r * r := by nlinarith
    have h3 : R2 m + 3 * r ≤ 3 * (r * r) + 2 := by omega
    nlinarith
  -- Step 6: Weighted hitting set -> base -> order bound
  let a := 8 * (m / R4 m + 1) * L m
  by_cases ham : a ≤ m
  · have hR4_pos : 0 < R4 m := by
      unfold R4
      have h1 : 10 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by dsimp [m]; omega)
      have h2 : 3 ≤ Nat.sqrt (Nat.sqrt m) := Nat.le_sqrt.mpr (by omega)
      omega
    have ha0 : 0 < a := by
      have hL_pos : 0 < L m := by unfold L; omega
      dsimp [a]; positivity
    have hcond : 4 * m * L m ≤ r * a := by
      have hm_lt : m < (m / R4 m + 1) * R4 m := by
        have := Nat.div_add_mod m (R4 m)
        have := Nat.mod_lt m hR4_pos
        nlinarith
      have h1 : m ≤ (m / R4 m + 1) * (2 * r) :=
        hm_lt.le.trans (Nat.mul_le_mul_left _ hR4_le_2r)
      dsimp [a]; nlinarith
    let D : Finset (Finset α) := pairs.image (fun p => sepSet G p.1 p.2)
    have hDcard : D.card ≤ m ^ 2 := by
      calc
        D.card ≤ pairs.card := Finset.card_image_le
        _ ≤ Fintype.card (α × α) := Finset.card_le_univ _
        _ = m ^ 2 := by rw [Fintype.card_prod, sq]
    have hDr : ∀ S ∈ D, r ≤ S.card := by
      intro S hS
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hS
      exact hp₀_min p hp
    obtain ⟨B, hBcard, hBhit⟩ := weighted_hitting_set_single (by omega) a r ha0 ham hcond D hDcard hDr
    have hbase : ∀ g ∈ G, (∀ x ∈ B, (g : Perm α) x = x) → g = 1 := by
      intro g hgG hfix
      by_contra hne1
      have hex : ∃ u : α, g u ≠ u := by
        by_contra h; push Not at h; exact hne1 (Equiv.Perm.ext h)
      obtain ⟨u, hu⟩ := hex
      have hmemD : sepSet G u (g u) ∈ D :=
        Finset.mem_image.mpr ⟨(u, g u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm⟩, rfl⟩
      obtain ⟨w, hw⟩ := hBhit (sepSet G u (g u)) hmemD
      have hwB : w ∈ B := (Finset.mem_inter.mp hw).1
      have hwS : w ∈ sepSet G u (g u) := (Finset.mem_inter.mp hw).2
      exact (mem_sepSet G u (g u) w).mp hwS ⟨⟨g, hgG⟩, hfix w hwB, rfl⟩
    calc
      Nat.card G ≤ m ^ B.card := card_of_base G B hbase
      _ ≤ m ^ (2 * a) := Nat.pow_le_pow_right (by omega) hBcard
      _ = m ^ (16 * (m / R4 m + 1) * L m) := by dsimp [a]; ring_nf
  · have hgt : m < a := by omega
    calc
      Nat.card G ≤ m ^ (2 * a) := card_le_pow_two_mul_of_gt (by omega) G hgt
      _ = m ^ (16 * (m / R4 m + 1) * L m) := by dsimp [a]; ring_nf

end Section3

section Section4

private lemma exists_large_matching {α : Type*} [DecidableEq α]
    (P : Finset (α × α)) (Δ : ℕ)
    (_hne : ∀ p ∈ P, p.1 ≠ p.2)
    (hdeg : ∀ q ∈ P,
      (P.filter (fun p => ¬ Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α))).card ≤ Δ) :
    ∃ M : Finset (α × α), M ⊆ P ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α)) ∧
      P.card ≤ M.card * Δ := by
  classical
  let isMatch (M : Finset (α × α)) : Prop :=
    ∀ p ∈ M, ∀ q ∈ M, p ≠ q → Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α)
  let cands := P.powerset.filter isMatch
  have hcands_ne : cands.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset P, by simp [isMatch]⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cands Finset.card hcands_ne
  have hMP : M ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
  have hMmatch : isMatch M := (Finset.mem_filter.mp hM_mem).2
  refine ⟨M, hMP, hMmatch, ?_⟩
  have hcover : P ⊆ M.biUnion (fun q =>
      P.filter (fun p => ¬ Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α))) := by
    intro p hpP
    by_contra hnot
    have hdisj_all : ∀ q ∈ M, Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α) := by
      intro q hqM
      by_contra hnd
      exact hnot (Finset.mem_biUnion.mpr ⟨q, hqM, Finset.mem_filter.mpr ⟨hpP, hnd⟩⟩)
    have hp_notM : p ∉ M := by
      intro hpM
      have hdj := hdisj_all p hpM
      exact Finset.disjoint_left.mp hdj (Finset.mem_insert_self p.1 _) (Finset.mem_insert_self p.1 _)
    have hM'_mem : insert p M ∈ cands := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hpP, hMP⟩), ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haM <;>
        rcases Finset.mem_insert.mp hb with rfl | hbM
      · exact (hab rfl).elim
      · exact hdisj_all b hbM
      · exact (hdisj_all a haM).symm
      · exact hMmatch a haM b hbM hab
    have hle := hM_max (insert p M) hM'_mem
    rw [Finset.card_insert_of_notMem hp_notM] at hle
    omega
  calc
    P.card ≤ (M.biUnion (fun q =>
        P.filter (fun p => ¬ Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α)))).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ q ∈ M, (P.filter (fun p =>
        ¬ Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ M, Δ := Finset.sum_le_sum fun q hq => hdeg q (hMP hq)
    _ = M.card * Δ := by simp

private lemma two_transitive_imprimitive_stab_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (hm : 100 ≤ Fintype.card α) (G : Subgroup (Perm α))
    (h2t : IsMultiplyPretransitive G α 2)
    (x₀ : α) (hnprim : ¬ IsPreprimitive (stabilizer G x₀) (SubMulAction.ofStabilizer G x₀)) :
    Nat.card G ≤ (Fintype.card α) ^ (14 * R2 (Fintype.card α * L (Fintype.card α)) + 2) := by
  classical
  let m := Fintype.card α
  have : IsMultiplyPretransitive G α 2 := h2t
  have : IsPretransitive G α := isPretransitive_of_is_two_pretransitive
  have : IsPretransitive (stabilizer G x₀) (SubMulAction.ofStabilizer G x₀) := by
    have h1 := (SubMulAction.ofStabilizer.isMultiplyPretransitive (G := G) (n := 1) (a := x₀)).mp h2t
    exact is_one_pretransitive_iff.mp h1
  -- Step 1: Extract a nontrivial block B₀ of stabilizer G x₀ on ofStabilizer G x₀
  have hex_B₀ : ∃ B₀ : Set (SubMulAction.ofStabilizer G x₀),
      IsBlock (stabilizer G x₀) B₀ ∧ ¬ IsTrivialBlock B₀ := by
    by_contra h
    push Not at h
    exact hnprim ⟨fun {B} hB => h B hB⟩
  obtain ⟨B₀, hB₀_blk, hB₀_ntriv⟩ := hex_B₀
  have hB₀_not_sub : ¬ B₀.Subsingleton := fun hs => hB₀_ntriv (Or.inl hs)
  have hB₀_not_univ : B₀ ≠ Set.univ := fun hu => hB₀_ntriv (Or.inr hu)
  have hB₀_nontriv : B₀.Nontrivial := Set.not_subsingleton_iff.mp hB₀_not_sub
  have hB₀_ne : B₀.Nonempty := hB₀_nontriv.nonempty
  have hcard_ofStab : Nat.card (SubMulAction.ofStabilizer G x₀) = m - 1 := by
    have heq := Nat.card_congr (Equiv.subtypeEquivRight
      (p := fun x : α => x ∈ SubMulAction.ofStabilizer G x₀)
      (q := fun x : α => x ≠ x₀) (fun _ => Iff.rfl))
    rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  let s := B₀.ncard
  have hs_ge2 : 2 ≤ s := by
    obtain ⟨a, ha, b, hb, hab⟩ := hB₀_nontriv
    have hsub : ({a, b} : Set _) ⊆ B₀ := Set.pair_subset ha hb
    have h2 : ({a, b} : Set _).ncard ≤ B₀.ncard := Set.ncard_le_ncard hsub (Set.toFinite B₀)
    rwa [Set.ncard_pair hab] at h2
  have hs_dvd : s ∣ m - 1 := by
    rw [← hcard_ofStab]
    exact hB₀_blk.ncard_dvd_card hB₀_ne
  have hs_lt : s < m - 1 := by
    rw [← hcard_ofStab, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hB₀_not_univ) (Set.toFinite _)
  have h2s_le : 2 * s ≤ m - 1 := by
    obtain ⟨q, hq⟩ := hs_dvd
    have hq2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq; omega
      · rw [Nat.mul_one] at hq; omega
      · omega
    nlinarith
  -- Step 2: Properties of blkRel G x₀ B₀
  let R := blkRel G x₀ B₀
  have hR_ne : ∀ x u v, R x u v → u ≠ x ∧ v ≠ x := by
    rintro x u v ⟨g, hgx, a, _, b, _, hga, hgb⟩
    have ha : a.1 ≠ x₀ := a.2
    have hb : b.1 ≠ x₀ := b.2
    exact ⟨fun h => ha ((g : Perm α).injective (hga.trans (h.trans hgx.symm))),
           fun h => hb ((g : Perm α).injective (hgb.trans (h.trans hgx.symm)))⟩
  have hR_inv : ∀ g : G, ∀ x u v, R ((g : Perm α) x) ((g : Perm α) u) ((g : Perm α) v) ↔ R x u v := by
    intro g x u v
    constructor
    · rintro ⟨h, hhx, a, ha, b, hb, hha, hhb⟩
      refine ⟨g⁻¹ * h, ?_, a, ha, b, hb, ?_, ?_⟩
      · change (g : Perm α)⁻¹ ((h : Perm α) x₀) = x; rw [hhx]; exact (g : Perm α).symm_apply_apply x
      · change (g : Perm α)⁻¹ ((h : Perm α) a.1) = u; rw [hha]; exact (g : Perm α).symm_apply_apply u
      · change (g : Perm α)⁻¹ ((h : Perm α) b.1) = v; rw [hhb]; exact (g : Perm α).symm_apply_apply v
    · rintro ⟨h, hhx, a, ha, b, hb, hha, hhb⟩
      refine ⟨g * h, ?_, a, ha, b, hb, ?_, ?_⟩
      · change (g : Perm α) ((h : Perm α) x₀) = (g : Perm α) x; rw [hhx]
      · change (g : Perm α) ((h : Perm α) a.1) = (g : Perm α) u; rw [hha]
      · change (g : Perm α) ((h : Perm α) b.1) = (g : Perm α) v; rw [hhb]
  have hR_refl : ∀ x u, u ≠ x → R x u u := by
    intro x u hux
    obtain ⟨a₀, ha₀⟩ := hB₀_ne
    have ha₀_ne : a₀.1 ≠ x₀ := a₀.2
    obtain ⟨g, hgx, hga⟩ := (is_two_pretransitive_iff.mp h2t) ha₀_ne.symm hux.symm
    exact ⟨g, hgx, a₀, ha₀, a₀, ha₀, hga, hga⟩
  have hR_symm : ∀ x u v, R x u v → R x v u := by
    rintro x u v ⟨g, hgx, a, ha, b, hb, hga, hgb⟩
    exact ⟨g, hgx, b, hb, a, ha, hgb, hga⟩
  have hR_trans : ∀ x u v w, R x u v → R x v w → R x u w := by
    rintro x u v w ⟨g₁, h1x, a₁, ha₁, b₁, hb₁, h1a, h1b⟩ ⟨g₂, h2x, a₂, ha₂, b₂, hb₂, h2a, h2b⟩
    have hstab : g₁⁻¹ * g₂ ∈ stabilizer G x₀ := by
      change (g₁ : Perm α)⁻¹ ((g₂ : Perm α) x₀) = x₀
      rw [h2x, ← h1x]; simp
    let k : stabilizer G x₀ := ⟨g₁⁻¹ * g₂, hstab⟩
    have hka₂ : k • a₂ = b₁ := by
      apply Subtype.ext
      change (g₁ : Perm α)⁻¹ ((g₂ : Perm α) a₂.1) = b₁.1
      rw [h2a, ← h1b]; simp
    have hsmul_eq : k • B₀ = B₀ := by
      by_contra hne
      have hdj := hB₀_blk (g₁ := k) (g₂ := 1) (by simpa using hne)
      rw [one_smul] at hdj
      exact Set.disjoint_left.mp hdj ⟨a₂, ha₂, hka₂⟩ hb₁
    have hkb₂ : k • b₂ ∈ B₀ := hsmul_eq ▸ Set.smul_mem_smul_set hb₂
    refine ⟨g₁, h1x, a₁, ha₁, k • b₂, hkb₂, h1a, ?_⟩
    change (g₁ : Perm α) ((g₁ : Perm α)⁻¹ ((g₂ : Perm α) b₂.1)) = w
    simp [h2b]
  have hR_block_card : ∀ x u, u ≠ x → (Finset.univ.filter (fun v => R x u v)).card = s := by
    intro x u hux
    obtain ⟨g, hgx, a₀, ha₀, _, _, hga₀, _⟩ := hR_refl x u hux
    have hbij : Finset.univ.filter (fun v => R x u v) =
        B₀.toFinset.image (fun b => (g : Perm α) b.1) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Set.mem_toFinset]
      constructor
      · rintro ⟨g', hg'x, a', ha', b', hb', hg'a', hg'b'⟩
        have hstab : g⁻¹ * g' ∈ stabilizer G x₀ := by
          change (g : Perm α)⁻¹ ((g' : Perm α) x₀) = x₀
          rw [hg'x, ← hgx]; simp
        let k : stabilizer G x₀ := ⟨g⁻¹ * g', hstab⟩
        have hka' : k • a' = a₀ := by
          apply Subtype.ext
          change (g : Perm α)⁻¹ ((g' : Perm α) a'.1) = a₀.1
          rw [hg'a', ← hga₀]; simp
        have hsmul_eq : k • B₀ = B₀ := by
          by_contra hne
          have hdj := hB₀_blk (g₁ := k) (g₂ := 1) (by simpa using hne)
          rw [one_smul] at hdj
          exact Set.disjoint_left.mp hdj ⟨a', ha', hka'⟩ ha₀
        refine ⟨k • b', hsmul_eq ▸ Set.smul_mem_smul_set hb', ?_⟩
        change (g : Perm α) ((g : Perm α)⁻¹ ((g' : Perm α) b'.1)) = v
        simp [hg'b']
      · rintro ⟨b, hb, rfl⟩
        exact ⟨g, hgx, a₀, ha₀, b, hb, hga₀, rfl⟩
    rw [hbij, Finset.card_image_of_injective _ (fun b₁ b₂ h => Subtype.ext ((g : Perm α).injective h))]
    exact Set.ncard_eq_toFinset_card' B₀ |>.symm
  -- Step 3: Double-count E u v = {x | R x u v} -> card = s - 1 for u ≠ v
  let E (u v : α) : Finset α := Finset.univ.filter (fun x => R x u v)
  have hE_card : ∀ u v : α, u ≠ v → (E u v).card = s - 1 := by
    have hconst : ∀ u₁ v₁ u₂ v₂ : α, u₁ ≠ v₁ → u₂ ≠ v₂ → (E u₁ v₁).card = (E u₂ v₂).card := by
      intro u₁ v₁ u₂ v₂ h1 h2
      obtain ⟨g, hgu, hgv⟩ := (is_two_pretransitive_iff.mp h2t) h1 h2
      have hgu' : (g : Perm α) u₁ = u₂ := hgu
      have hgv' : (g : Perm α) v₁ = v₂ := hgv
      refine Finset.card_bij (fun x _ => (g : Perm α) x) ?_ ?_ ?_
      · intro x hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hgu', ← hgv']
        exact (hR_inv g x u₁ v₁).mpr (Finset.mem_filter.mp hx).2
      · intro x₁ _ x₂ _ h; exact (g : Perm α).injective h
      · intro y hy
        refine ⟨(g : Perm α)⁻¹ y, ?_, by simp⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        exact (hR_inv g _ _ _).mp (by simpa [hgu', hgv'] using (Finset.mem_filter.mp hy).2)
    have hne_pair : ∃ u₀ v₀ : α, u₀ ≠ v₀ := by
      obtain ⟨a, _, b, _, hab⟩ := hB₀_nontriv
      exact ⟨a.1, b.1, fun h => hab (Subtype.ext h)⟩
    obtain ⟨u₀, v₀, hu₀v₀⟩ := hne_pair
    let c := (E u₀ v₀).card
    have hsum1 : ∑ u : α, ∑ v ∈ Finset.univ.erase u, (E u v).card = m * (m - 1) * c := by
      have hinner : ∀ u : α, ∑ v ∈ Finset.univ.erase u, (E u v).card = (m - 1) * c := by
        intro u
        trans ∑ _v ∈ Finset.univ.erase u, c
        · refine Finset.sum_congr rfl fun v hv => hconst u v u₀ v₀ (Finset.mem_erase.mp hv).1.symm hu₀v₀
        · rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, smul_eq_mul]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
      rfl
    have hsum2 : ∑ u : α, ∑ v ∈ Finset.univ.erase u, (E u v).card = m * (m - 1) * (s - 1) := by
      have hl : ∑ u : α, ∑ v ∈ Finset.univ.erase u, (E u v).card =
          ∑ u : α, ∑ v : α, ∑ x : α, (if v ≠ u ∧ R x u v then 1 else 0) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : ∀ v : α, (∑ x : α, if v ≠ u ∧ R x u v then 1 else 0) =
            if v ≠ u then (E u v).card else 0 := by
          intro v
          by_cases hvu : v ≠ u
          · rw [if_pos hvu]
            trans ∑ x : α, (if R x u v then 1 else 0)
            · refine Finset.sum_congr rfl fun x _ => by simp [hvu]
            · exact (Finset.card_filter _ _).symm
          · simp only [hvu, false_and, ite_false, Finset.sum_const_zero]
        simp_rw [h1, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext v; simp
      have hcomm : ∑ u : α, ∑ v : α, ∑ x : α, (if v ≠ u ∧ R x u v then 1 else 0) =
          ∑ x : α, ∑ u : α, ∑ v : α, (if v ≠ u ∧ R x u v then 1 else 0) := by
        calc
          ∑ u : α, ∑ v : α, ∑ x : α, (if v ≠ u ∧ R x u v then 1 else 0)
              = ∑ u : α, ∑ x : α, ∑ v : α, (if v ≠ u ∧ R x u v then 1 else 0) :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x : α, ∑ u : α, ∑ v : α, (if v ≠ u ∧ R x u v then 1 else 0) := Finset.sum_comm
      have hr : ∑ x : α, ∑ u : α, ∑ v : α, (if v ≠ u ∧ R x u v then 1 else 0) =
          m * (m - 1) * (s - 1) := by
        have hinner : ∀ x : α, ∑ u : α, ∑ v : α, (if v ≠ u ∧ R x u v then 1 else 0) =
            (m - 1) * (s - 1) := by
          intro x
          have hu : ∀ u : α, ∑ v : α, (if v ≠ u ∧ R x u v then 1 else 0) =
              if u ≠ x then s - 1 else 0 := by
            intro u
            by_cases hux : u ≠ x
            · rw [if_pos hux, ← Finset.card_filter]
              have hfilt : Finset.univ.filter (fun v => v ≠ u ∧ R x u v) =
                  (Finset.univ.filter (fun v => R x u v)).erase u := by
                ext v; simp [Finset.mem_erase]
              rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_refl x u hux⟩),
                  hR_block_card x u hux]
            · have hux' : u = x := not_not.mp hux
              rw [if_neg hux]
              refine Finset.sum_eq_zero fun v _ => ?_
              rw [if_neg]; rintro ⟨_, hR⟩; exact (hR_ne x u v hR).1 hux'
          simp_rw [hu, ← Finset.sum_filter]
          rw [Finset.sum_const, smul_eq_mul]
          congr 1
          have hfeq : Finset.univ.filter (fun u => u ≠ x) = Finset.univ.erase x := by
            ext u; simp [Finset.mem_erase]
          rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← mul_assoc]
        rfl
      exact hl.trans (hcomm.trans hr)
    have hc_eq : c = s - 1 :=
      Nat.eq_of_mul_eq_mul_left (by nlinarith : 0 < m * (m - 1)) (hsum1.symm.trans hsum2)
    intro u v huv
    rw [hconst u v u₀ v₀ huv hu₀v₀]
    exact hc_eq
  -- Step 4: Construct goodPairs and matching for each u ≠ v
  let goodPairs (u v : α) : Finset (α × α) :=
    Finset.univ.filter (fun p => p.1 ≠ u ∧ p.1 ≠ v ∧ ¬ R p.1 u v ∧ p.2 ≠ u ∧ R p.1 u p.2)
  have hgp_ne : ∀ u v, ∀ p ∈ goodPairs u v, p.1 ≠ p.2 := by
    intro u v p hp
    exact (hR_ne p.1 u p.2 (Finset.mem_filter.mp hp).2.2.2.2.2).2.symm
  have hgp_card : ∀ u v, u ≠ v → (goodPairs u v).card = (m - s - 1) * (s - 1) := by
    intro u v huv
    let Xs : Finset α := ((Finset.univ.erase u).erase v) \ E u v
    have hXs_card : Xs.card = m - s - 1 := by
      have hEsub : E u v ⊆ (Finset.univ.erase u).erase v := by
        intro x hx
        have hR := (Finset.mem_filter.mp hx).2
        have hne := hR_ne x u v hR
        exact Finset.mem_erase.mpr ⟨hne.2.symm, Finset.mem_erase.mpr ⟨hne.1.symm, Finset.mem_univ _⟩⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hEsub,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hE_card u v huv]
      dsimp [m]; omega
    have hbi : goodPairs u v =
        Xs.biUnion (fun x => ((Finset.univ.filter (fun w => R x u w)).erase u).image (fun w => (x, w))) := by
      ext ⟨x, w⟩
      simp only [goodPairs, Xs, E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq, and_true]
      constructor
      · rintro ⟨hxu, hxv, hnR, hwu, hRw⟩
        exact ⟨x, ⟨⟨hxv, hxu⟩, hnR⟩, w, ⟨hwu, hRw⟩, rfl, rfl⟩
      · rintro ⟨x', ⟨⟨hxv, hxu⟩, hnR⟩, w', ⟨hwu, hRw⟩, rfl, rfl⟩
        exact ⟨hxu, hxv, hnR, hwu, hRw⟩
    rw [hbi, Finset.card_biUnion]
    · trans ∑ _x ∈ Xs, (s - 1)
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2).1
        have hu_mem : u ∈ Finset.univ.filter (fun w => R x u w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_refl x u hxu.symm⟩
        rw [Finset.card_erase_of_mem hu_mem, hR_block_card x u hxu.symm]
      · rw [Finset.sum_const, smul_eq_mul, hXs_card]
    · intro x₁ _ x₂ _ hne
      change _root_.Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      obtain ⟨w₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨w₂, _, heq⟩ := Finset.mem_image.mp h2
      exact hne (Prod.mk.inj heq).1.symm
  have hgp_deg : ∀ u v, u ≠ v → ∀ q ∈ goodPairs u v,
      ((goodPairs u v).filter (fun p =>
        ¬ Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α))).card ≤ 4 * (s - 1) := by
    intro u v _ q _
    have htouch : ∀ z : α,
        ((goodPairs u v).filter (fun p => p.1 = z ∨ p.2 = z)).card ≤ 2 * (s - 1) := by
      intro z
      have hsub : (goodPairs u v).filter (fun p => p.1 = z ∨ p.2 = z) ⊆
          (goodPairs u v).filter (fun p => p.1 = z) ∪ (goodPairs u v).filter (fun p => p.2 = z) := by
        intro p hp
        rcases (Finset.mem_filter.mp hp).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, h2⟩)
      have h1 : ((goodPairs u v).filter (fun p => p.1 = z)).card ≤ s - 1 := by
        by_cases hzu : z = u
        · have hempty : (goodPairs u v).filter (fun p => p.1 = z) = ∅ := by
            ext p; simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, hzu]; tauto
          rw [hempty]; simp
        · have hsub1 : ((goodPairs u v).filter (fun p => p.1 = z)).image Prod.snd ⊆
              (Finset.univ.filter (fun w => R z u w)).erase u := by
            intro w hw
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
            have hgp := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hpz : p.1 = z := (Finset.mem_filter.mp hp).2
            rw [hpz] at hgp
            exact Finset.mem_erase.mpr ⟨hgp.2.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp.2.2.2.2⟩⟩
          have hcard_eq : ((goodPairs u v).filter (fun p => p.1 = z)).card =
              (((goodPairs u v).filter (fun p => p.1 = z)).image Prod.snd).card := by
            symm
            refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
            exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) heq
          rw [hcard_eq]
          have hu_mem : u ∈ Finset.univ.filter (fun w => R z u w) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_refl z u (Ne.symm hzu)⟩
          calc
            (((goodPairs u v).filter (fun p => p.1 = z)).image Prod.snd).card
                ≤ ((Finset.univ.filter (fun w => R z u w)).erase u).card := Finset.card_le_card hsub1
            _ = s - 1 := by rw [Finset.card_erase_of_mem hu_mem, hR_block_card z u (Ne.symm hzu)]
      have h2 : ((goodPairs u v).filter (fun p => p.2 = z)).card ≤ s - 1 := by
        by_cases hzu : z = u
        · have hempty : (goodPairs u v).filter (fun p => p.2 = z) = ∅ := by
            ext p; simp only [goodPairs, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.notMem_empty, iff_false, hzu]; tauto
          rw [hempty]; simp
        · have hsub2 : ((goodPairs u v).filter (fun p => p.2 = z)).image Prod.fst ⊆ E u z := by
            intro x hx
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
            have hgp := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hpz : p.2 = z := (Finset.mem_filter.mp hp).2
            rw [hpz] at hgp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgp.2.2.2.2⟩
          have hcard_eq : ((goodPairs u v).filter (fun p => p.2 = z)).card =
              (((goodPairs u v).filter (fun p => p.2 = z)).image Prod.fst).card := by
            symm
            refine Finset.card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq => ?_
            exact Prod.ext heq ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
          rw [hcard_eq]
          exact (Finset.card_le_card hsub2).trans (le_of_eq (hE_card u z (Ne.symm hzu)))
      calc
        ((goodPairs u v).filter (fun p => p.1 = z ∨ p.2 = z)).card
            ≤ ((goodPairs u v).filter (fun p => p.1 = z) ∪
               (goodPairs u v).filter (fun p => p.2 = z)).card := Finset.card_le_card hsub
        _ ≤ ((goodPairs u v).filter (fun p => p.1 = z)).card +
            ((goodPairs u v).filter (fun p => p.2 = z)).card := Finset.card_union_le _ _
        _ ≤ 2 * (s - 1) := by omega
    have hsub_q : (goodPairs u v).filter (fun p =>
          ¬ Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α)) ⊆
        (goodPairs u v).filter (fun p => p.1 = q.1 ∨ p.2 = q.1) ∪
        (goodPairs u v).filter (fun p => p.1 = q.2 ∨ p.2 = q.2) := by
      intro p hp
      have hpG := (Finset.mem_filter.mp hp).1
      have hnd := (Finset.mem_filter.mp hp).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨w, hw1, hw2⟩ := hnd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
      rcases hw2 with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpG, hw1.imp Eq.symm Eq.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpG, hw1.imp Eq.symm Eq.symm⟩)
    calc
      ((goodPairs u v).filter (fun p =>
          ¬ Disjoint ({p.1, p.2} : Finset α) ({q.1, q.2} : Finset α))).card
          ≤ ((goodPairs u v).filter (fun p => p.1 = q.1 ∨ p.2 = q.1) ∪
             (goodPairs u v).filter (fun p => p.1 = q.2 ∨ p.2 = q.2)).card :=
            Finset.card_le_card hsub_q
      _ ≤ ((goodPairs u v).filter (fun p => p.1 = q.1 ∨ p.2 = q.1)).card +
          ((goodPairs u v).filter (fun p => p.1 = q.2 ∨ p.2 = q.2)).card :=
            Finset.card_union_le _ _
      _ ≤ 2 * (s - 1) + 2 * (s - 1) := Nat.add_le_add (htouch q.1) (htouch q.2)
      _ = 4 * (s - 1) := by omega
  -- Step 5: Apply weighted_hitting_set_pairs
  let I : Finset (α × α) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hex_M : ∀ p : α × α, ∃ M : Finset (α × α),
      p ∈ I → M ⊆ goodPairs p.1 p.2 ∧
        (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint ({a.1, a.2} : Finset α) ({b.1, b.2} : Finset α)) ∧
        (m + 8) / 9 ≤ M.card := by
    intro p
    by_cases hp : p ∈ I
    · have huv : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      obtain ⟨M, hMP, hMdisj, hMcard⟩ := exists_large_matching (goodPairs p.1 p.2) (4 * (s - 1))
        (hgp_ne p.1 p.2) (hgp_deg p.1 p.2 huv)
      refine ⟨M, fun _ => ⟨hMP, hMdisj, ?_⟩⟩
      rw [hgp_card p.1 p.2 huv] at hMcard
      have hle4 : m - s - 1 ≤ 4 * M.card := by
        have hpos : 0 < s - 1 := by omega
        have hmul : (m - s - 1) * (s - 1) ≤ (4 * M.card) * (s - 1) := by
          calc (m - s - 1) * (s - 1) ≤ M.card * (4 * (s - 1)) := hMcard
            _ = (4 * M.card) * (s - 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
      have hm_le_9M : m ≤ 9 * M.card := by omega
      omega
    · exact ⟨∅, fun h => (hp h).elim⟩
  choose M hM using hex_M
  let a := 7 * R2 (m * L m) + 1
  by_cases ham : a ≤ m
  · let Mlb := (m + 8) / 9
    have ha0 : 0 < a := by dsimp [a]; omega
    have hcond : 4 * m ^ 2 * L m ≤ Mlb * a ^ 2 := by
      have hL1 : 1 ≤ L m := by unfold L; omega
      have hq5 : 5 ≤ R2 (m * L m) := by
        unfold R2
        exact Nat.le_sqrt.mpr (by nlinarith)
      have h6a : 6 * (R2 (m * L m) + 1) ≤ a := by dsimp [a]; omega
      have hsq : m * L m < (R2 (m * L m) + 1) ^ 2 := by
        unfold R2; simpa [sq] using Nat.lt_succ_sqrt (m * L m)
      have h36 : 36 * (m * L m) ≤ a ^ 2 := by
        have h1 : (6 * (R2 (m * L m) + 1)) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left h6a 2
        nlinarith
      have h9M : m ≤ 9 * Mlb := by dsimp [Mlb]; omega
      nlinarith
    have hIcard : I.card ≤ m ^ 2 := by
      calc I.card ≤ Fintype.card (α × α) := Finset.card_le_univ _
        _ = m ^ 2 := by rw [Fintype.card_prod, sq]
    obtain ⟨B, hBcard, hBhit⟩ := weighted_hitting_set_pairs (by omega) a Mlb ha0 ham hcond
      I hIcard M (fun u hu => (hM u hu).2.2)
      (fun u hu p hp => hgp_ne u.1 u.2 p ((hM u hu).1 hp))
      (fun u hu => (hM u hu).2.1)
    have hbase : ∀ g ∈ G, (∀ x ∈ B, (g : Perm α) x = x) → g = 1 := by
      intro g hgG hfix
      by_contra hne1
      have hex : ∃ u : α, g u ≠ u := by
        by_contra h; push Not at h; exact hne1 (Equiv.Perm.ext h)
      obtain ⟨u, hu⟩ := hex
      have huI : (u, g u) ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.symm⟩
      obtain ⟨p, hpM, hp1B, hp2B⟩ := hBhit (u, g u) huI
      have hpG := (Finset.mem_filter.mp ((hM (u, g u) huI).1 hpM)).2
      have hR_uv : R p.1 (g u) p.2 := by
        have h1 := (hR_inv ⟨g, hgG⟩ p.1 u p.2).mpr hpG.2.2.2.2
        rwa [hfix p.1 hp1B, hfix p.2 hp2B] at h1
      exact hpG.2.2.1 (hR_trans p.1 u p.2 (g u) hpG.2.2.2.2 (hR_symm p.1 (g u) p.2 hR_uv))
    calc
      Nat.card G ≤ m ^ B.card := card_of_base G B hbase
      _ ≤ m ^ (2 * a) := Nat.pow_le_pow_right (by omega) hBcard
      _ = m ^ (14 * R2 (m * L m) + 2) := by dsimp [a]; ring_nf
  · have hgt : m < a := by omega
    calc
      Nat.card G ≤ m ^ (2 * a) := card_le_pow_two_mul_of_gt (by omega) G hgt
      _ = m ^ (14 * R2 (m * L m) + 2) := by dsimp [a]; ring_nf

end Section4

section Section5

private lemma card_image_orbit_dvd {Q α : Type*} [Group Q] [Fintype Q] [DecidableEq α]
    (φ : Q →* Perm α) (x : α) :
    (Finset.univ.image (fun g : Q => φ g x)).card ∣ Fintype.card Q := by
  classical
  let orb : Finset α := Finset.univ.image (fun g : Q => φ g x)
  let fib (y : α) : Finset Q := Finset.univ.filter (fun g : Q => φ g x = y)
  have hfib_eq : ∀ y ∈ orb, (fib y).card = (fib x).card := by
    intro y hy
    obtain ⟨g₀, _, hg₀⟩ := Finset.mem_image.mp hy
    refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      have hgx : φ g x = y := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, map_inv, Equiv.Perm.mul_apply, hgx, ← hg₀]
      simp
    · intro g₁ _ g₂ _ h; exact mul_left_cancel h
    · intro h hh
      have hhx : φ h x = x := (Finset.mem_filter.mp hh).2
      refine ⟨g₀ * h, ?_, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply, hhx, hg₀]
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset Q))
    (t := orb) (f := fun g : Q => φ g x) (fun g _ => Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
  have hrhs : ∑ y ∈ orb, (Finset.univ.filter (fun g : Q => φ g x = y)).card =
      orb.card * (fib x).card := by
    trans ∑ _y ∈ orb, (fib x).card
    · exact Finset.sum_congr rfl fun y hy => hfib_eq y hy
    · simp
  rw [Finset.card_univ, hrhs] at hsum
  exact ⟨(fib x).card, hsum⟩

private lemma two_mul_card_alternating {β : Type*} [Fintype β] [DecidableEq β]
    (h2 : 2 ≤ Fintype.card β) :
    2 * Nat.card (alternatingGroup β) = (Fintype.card β).factorial := by
  classical
  have hne : ∃ a b : β, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
  obtain ⟨a, b, hab⟩ := hne
  have hsurj : Function.Surjective (Equiv.Perm.sign (α := β)) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨Equiv.swap a b, Equiv.Perm.sign_swap hab⟩
  have hidx : (alternatingGroup β).index = 2 := by
    change (Equiv.Perm.sign (α := β)).ker.index = 2
    rw [Subgroup.index_eq_card]
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv
    rw [heq]
    simp [Nat.card_eq_fintype_card]
  have hlag := Subgroup.index_mul_card (alternatingGroup β)
  rw [hidx, Nat.card_perm, Nat.card_eq_fintype_card (α := β)] at hlag
  exact hlag

private lemma alternating_le_map_ker {U β X : Type*} [Group U] [Finite U]
    [Fintype β] [DecidableEq β] [Fintype X] [DecidableEq X]
    (h5 : 5 ≤ Fintype.card β) (hX : Fintype.card X < Fintype.card β)
    (π : U →* Perm β) (hA : alternatingGroup β ≤ π.range)
    (ψ : U →* Perm X) :
    alternatingGroup β ≤ (π.comp ψ.ker.subtype).range := by
  classical
  let V : Subgroup U := (alternatingGroup β).comap π
  let φ : V →* alternatingGroup β :=
    { toFun := fun v => ⟨π v.1, v.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun v₁ v₂ => Subtype.ext (map_mul π v₁.1 v₂.1) }
  have hφ_surj : Function.Surjective φ := by
    intro a
    obtain ⟨u, hu⟩ := hA a.2
    refine ⟨⟨u, by show π u ∈ alternatingGroup β; rw [hu]; exact a.2⟩, Subtype.ext hu⟩
  let K : Subgroup V := ψ.ker.subgroupOf V
  have hK_norm : K.Normal := by
    constructor
    intro k hk v
    change ψ (v.1 * k.1 * v.1⁻¹) = 1
    have hkv : ψ k.1 = 1 := hk
    rw [map_mul, map_mul, map_inv, hkv, mul_one, mul_inv_cancel]
  let N : Subgroup (alternatingGroup β) := K.map φ
  have hN_norm : N.Normal := by
    constructor
    intro n hn g
    obtain ⟨k, hk, rfl⟩ := hn
    obtain ⟨v, rfl⟩ := hφ_surj g
    refine ⟨v * k * v⁻¹, hK_norm.conj_mem k hk v, ?_⟩
    simp [map_mul, map_inv]
  have h5' : 5 ≤ Nat.card β := by rwa [Nat.card_eq_fintype_card]
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top h5' (N := N) with hbot | htop
  · exfalso
    let s : alternatingGroup β → V := Function.surjInv hφ_surj
    have hs : ∀ a, φ (s a) = a := Function.surjInv_eq hφ_surj
    have hinj : Function.Injective (fun a : alternatingGroup β => ψ (s a).1) := by
      intro a₁ a₂ heq
      have hmemK : (s a₁)⁻¹ * s a₂ ∈ K := by
        change ψ ((s a₁).1⁻¹ * (s a₂).1) = 1
        dsimp only at heq
        rw [map_mul, map_inv, heq, inv_mul_cancel]
      have hmemN : φ ((s a₁)⁻¹ * s a₂) ∈ N := ⟨_, hmemK, rfl⟩
      rw [hbot, Subgroup.mem_bot, map_mul, map_inv, hs a₁, hs a₂] at hmemN
      exact (inv_mul_eq_one.mp hmemN)
    have hle : Nat.card (alternatingGroup β) ≤ Nat.card (Perm X) :=
      Nat.card_le_card_of_injective _ hinj
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := X)] at hle
    have h2alt := two_mul_card_alternating (by omega : 2 ≤ Fintype.card β)
    have hfac_step : Fintype.card β * (Fintype.card X).factorial ≤ (Fintype.card β).factorial := by
      have hb1 : Fintype.card β = (Fintype.card β - 1) + 1 := by omega
      have hle_fac : (Fintype.card X).factorial ≤ (Fintype.card β - 1).factorial :=
        Nat.factorial_le (by omega)
      calc
        Fintype.card β * (Fintype.card X).factorial
            ≤ Fintype.card β * (Fintype.card β - 1).factorial := Nat.mul_le_mul_left _ hle_fac
        _ = (Fintype.card β).factorial := by
              conv_rhs => rw [hb1, Nat.factorial_succ]
              rw [← hb1]
    have hpos : 0 < (Fintype.card X).factorial := Nat.factorial_pos _
    nlinarith
  · intro σ hσ
    have hmem : (⟨σ, hσ⟩ : alternatingGroup β) ∈ N := by rw [htop]; trivial
    obtain ⟨k, hk, hφk⟩ := hmem
    refine ⟨⟨k.1, hk⟩, ?_⟩
    exact congrArg Subtype.val hφk

private lemma alternating_le_map_iInf_ker {U β ι : Type*} [Group U] [Finite U]
    [Fintype β] [DecidableEq β] [DecidableEq ι]
    (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (h5 : 5 ≤ Fintype.card β) (π : U →* Perm β) (hA : alternatingGroup β ≤ π.range)
    (ψ : ∀ i, U →* Perm (X i))
    (S : Finset ι) (hX : ∀ i ∈ S, Fintype.card (X i) < Fintype.card β) :
    alternatingGroup β ≤ (π.comp (⨅ i ∈ S, (ψ i).ker).subtype).range := by
  induction S using Finset.induction_on with
  | empty =>
    intro σ hσ
    obtain ⟨u, hu⟩ := hA hσ
    exact ⟨⟨u, by simp⟩, hu⟩
  | @insert i S _ ih =>
    have ih' := ih (fun j hj => hX j (Finset.mem_insert_of_mem hj))
    let US : Subgroup U := ⨅ j ∈ S, (ψ j).ker
    have hstep := alternating_le_map_ker h5 (hX i (Finset.mem_insert_self i S))
      (π.comp US.subtype) ih' ((ψ i).comp US.subtype)
    intro σ hσ
    obtain ⟨⟨⟨u, huS⟩, hui⟩, hπ⟩ := hstep hσ
    refine ⟨⟨u, ?_⟩, hπ⟩
    rw [Finset.iInf_insert]
    exact ⟨hui, huS⟩

private lemma frattini_surj {U V : Type*} [Group U] [Finite U] [Group V]
    (π : U →* V) (hsurj : Function.Surjective π) {q : ℕ} [Fact q.Prime]
    (Q₀ : Sylow q π.ker) :
    Function.Surjective (π.comp (Subgroup.normalizer ((Q₀.1.map π.ker.subtype : Subgroup U) : Set U)).subtype) := by
  classical
  let Qsub : Subgroup U := Q₀.1.map π.ker.subtype
  intro σ
  obtain ⟨g, hg⟩ := hsurj σ
  obtain ⟨n, hn⟩ := MulAction.exists_smul_eq (π.ker) ((MulAut.conjNormal g : MulAut π.ker) • Q₀) Q₀
  have hnorm : n.1 * g ∈ Subgroup.normalizer (Qsub : Set U) := by
    rw [Subgroup.mem_normalizer_iff]
    intro x
    have hconj : (MulAut.conj (n.1 * g)) • Qsub = Qsub := by
      have h1 : (n.1 * g : U) = (n : U) * g := rfl
      rw [Sylow.smul_def, ← mul_smul, ← MulAut.conjNormal_val, ← MulAut.conjNormal.map_mul,
          Sylow.ext_iff, Sylow.pointwise_smul_def, Subgroup.pointwise_smul_def] at hn
      have hmap := congrArg (Subgroup.map π.ker.subtype) hn
      have hcomp :
          (MulDistribMulAction.toMonoidHom U (MulAut.conj n.1 * MulAut.conj g)).comp π.ker.subtype =
          π.ker.subtype.comp (MulDistribMulAction.toMonoidHom (↥π.ker)
            (MulAut.conjNormal (H := π.ker) n.1 * MulAut.conjNormal (H := π.ker) g)) := by
        ext x; rfl
      simpa [Qsub, Subgroup.pointwise_smul_def, Subgroup.map_map, hcomp] using hmap
    constructor
    · intro hx
      have : (MulAut.conj (n.1 * g)) x ∈ (MulAut.conj (n.1 * g)) • Qsub :=
        ⟨x, hx, rfl⟩
      rw [hconj] at this
      exact this
    · intro hx
      rw [← hconj] at hx
      obtain ⟨y, hy, hy_eq⟩ := hx
      have : y = x := (MulAut.conj (n.1 * g)).injective hy_eq
      rwa [← this]
  refine ⟨⟨n.1 * g, hnorm⟩, ?_⟩
  change π (n.1 * g) = σ
  have hn1 : π n.1 = 1 := n.2
  rw [map_mul, hn1, one_mul, hg]

private lemma exists_pGroup_lift {U V : Type*} [Group U] [Finite U] [Group V] [Finite V]
    (π : U →* V) (hsurj : Function.Surjective π) {q : ℕ} [Fact q.Prime]
    (E : Subgroup V) (hEp : IsPGroup q E) :
    ∃ L : Subgroup U, IsPGroup q L ∧ ∀ σ ∈ E, ∃ u ∈ L, π u = σ := by
  classical
  let P : Subgroup U := E.comap π
  let S : Sylow q P := Sylow.nonempty.some
  let L : Subgroup U := S.1.map P.subtype
  refine ⟨L, S.2.map P.subtype, ?_⟩
  intro σ hσ
  let f : P →* E :=
    { toFun := fun p => ⟨π p.1, p.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun p₁ p₂ => Subtype.ext (map_mul π p₁.1 p₂.1) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨τ, hτ⟩
    obtain ⟨u, hu⟩ := hsurj τ
    exact ⟨⟨u, by change π u ∈ E; rw [hu]; exact hτ⟩, Subtype.ext hu⟩
  let Simg : Sylow q E := S.mapSurjective hf_surj
  have hSimg_top : (Simg : Subgroup E) = ⊤ :=
    (Simg.is_maximal' (hEp.to_subgroup ⊤) le_top).symm
  have hmem : (⟨σ, hσ⟩ : E) ∈ (Simg : Subgroup E) := by rw [hSimg_top]; trivial
  obtain ⟨p, hpS, hfp⟩ := hmem
  exact ⟨p.1, ⟨p, hpS, rfl⟩, congrArg Subtype.val hfp⟩

private lemma isPGroup_sup_zpowers_of_mem_normalizer {G : Type*} [Group G] [Finite G]
    {q : ℕ} [Fact q.Prime] (Q : Subgroup G) (hQp : IsPGroup q Q)
    {g : G} (hg_norm : g ∈ Subgroup.normalizer (Q : Set G)) (hg_ord : ∃ k : ℕ, g ^ (q ^ k) = 1) :
    IsPGroup q (Q ⊔ Subgroup.zpowers g : Subgroup G) := by
  classical
  let K : Subgroup G := Q ⊔ Subgroup.zpowers g
  have hQ_le_K : Q ≤ K := le_sup_left
  have hgK : g ∈ K := (le_sup_right : Subgroup.zpowers g ≤ K) (Subgroup.mem_zpowers g)
  let Q' : Subgroup K := Q.subgroupOf K
  have hQ'_norm : Q'.Normal := by
    constructor
    intro x hx y
    have hy_norm : y.1 ∈ Subgroup.normalizer (Q : Set G) := by
      have hKle : K ≤ Subgroup.normalizer (Q : Set G) := sup_le Subgroup.le_normalizer
        (Subgroup.zpowers_le.mpr hg_norm)
      exact hKle y.2
    exact (Subgroup.mem_normalizer_iff.mp hy_norm x.1).mp hx
  let π : K →* K ⧸ Q' := QuotientGroup.mk' Q'
  have hquot_gen : ∀ y : K ⧸ Q', y ∈ Subgroup.zpowers (π ⟨g, hgK⟩) := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Q' y
    let S : Subgroup G := ((Subgroup.zpowers (π ⟨g, hgK⟩)).comap π).map K.subtype
    have hKS : K ≤ S := by
      refine sup_le ?_ ?_
      · intro a ha
        refine ⟨⟨a, hQ_le_K ha⟩, ?_, rfl⟩
        change π ⟨a, hQ_le_K ha⟩ ∈ Subgroup.zpowers (π ⟨g, hgK⟩)
        have hker : π ⟨a, hQ_le_K ha⟩ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ha
        rw [hker]
        exact Subgroup.one_mem _
      · rw [Subgroup.zpowers_le]
        exact ⟨⟨g, hgK⟩, Subgroup.mem_zpowers (π ⟨g, hgK⟩), rfl⟩
    obtain ⟨x', hx', heq⟩ := hKS x.2
    have hx_eq : x' = x := Subtype.ext heq
    rwa [← hx_eq]
  obtain ⟨k, hk⟩ := hg_ord
  have hquot_p : IsPGroup q (K ⧸ Q') := by
    intro y
    obtain ⟨n, hn⟩ := hquot_gen y
    refine ⟨k, ?_⟩
    rw [← hn, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← map_pow]
    have hgk : (⟨g, hgK⟩ : K) ^ (q ^ k) = 1 := Subtype.ext (by simpa using hk)
    rw [hgk, map_one, one_zpow]
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hQp.of_injective (Subgroup.subgroupOfEquivOfLe hQ_le_K).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe hQ_le_K).injective)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hquot_p
  apply IsPGroup.iff_card.mpr
  refine ⟨a + b, ?_⟩
  have hlag := Subgroup.card_mul_index Q'
  rw [Subgroup.index_eq_card] at hlag
  rw [← hlag, ha, hb, pow_add]

private lemma vecHom_injective {β : Type*} {r q : ℕ} [NeZero q]
    (e : Fin r × ZMod q ↪ β) :
    Function.Injective (vecHom e) := by
  intro u v heq
  apply Multiplicative.toAdd.injective
  funext i
  have h1 := congrFun (congrArg DFunLike.coe heq) (e (i, 0))
  change vecFun e (Multiplicative.toAdd u) (e (i, 0)) =
    vecFun e (Multiplicative.toAdd v) (e (i, 0)) at h1
  dsimp [vecFun] at h1
  have hex : ∃ p, e p = e (i, 0) := ⟨(i, 0), rfl⟩
  rw [dif_pos hex, dif_pos hex] at h1
  have hch : hex.choose = (i, 0) := e.injective hex.choose_spec
  rw [hch] at h1
  have hp := Prod.mk.inj (e.injective h1)
  simpa using hp.2

private lemma vecHom_card_fixed {β : Type*} [Fintype β] [DecidableEq β]
    {r q : ℕ} [NeZero q]
    (e : Fin r × ZMod q ↪ β) (v : Fin r → ZMod q) :
    (Finset.univ.filter (fun b : β => vecHom e (Multiplicative.ofAdd v) b = b)).card =
      Fintype.card β - q * (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card := by
  classical
  let moved : Finset β := Finset.univ.filter (fun b : β => vecHom e (Multiplicative.ofAdd v) b ≠ b)
  let fixed : Finset β := Finset.univ.filter (fun b : β => vecHom e (Multiplicative.ofAdd v) b = b)
  have hpart : fixed.card + moved.card = Fintype.card β := by
    have hu : fixed ∪ moved = Finset.univ := by
      ext b; simp only [fixed, moved, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact em _
    have hd : _root_.Disjoint fixed moved := by
      rw [Finset.disjoint_left]; intro b h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ]
  let supp : Finset (Fin r) := Finset.univ.filter (fun i => v i ≠ 0)
  have hmoved_eq : moved = (supp ×ˢ (Finset.univ : Finset (ZMod q))).image e := by
    ext b
    simp only [moved, supp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_product, and_true]
    change vecFun e v b ≠ b ↔ ∃ p, v p.1 ≠ 0 ∧ e p = b
    dsimp [vecFun]
    by_cases h : ∃ p, e p = b
    · rw [dif_pos h]
      constructor
      · intro hne
        refine ⟨h.choose, ?_, h.choose_spec⟩
        intro hv0
        apply hne
        rw [hv0, add_zero]
        exact h.choose_spec
      · rintro ⟨p, hvp, rfl⟩
        have hch : h.choose = p := e.injective h.choose_spec
        rw [hch]
        intro heq
        have hp := Prod.mk.inj (e.injective heq)
        exact hvp (by simpa using hp.2)
    · rw [dif_neg h]
      constructor
      · intro hne; exact (hne rfl).elim
      · rintro ⟨p, _, hp⟩; exact (h ⟨p, hp⟩).elim
  have hmoved_card : moved.card = q * supp.card := by
    rw [hmoved_eq, Finset.card_image_of_injective _ e.injective, Finset.card_product,
        Finset.card_univ, ZMod.card, mul_comm]
  dsimp only [fixed, moved, supp] at hpart hmoved_card
  omega

private lemma card_sdiff_lt_three_mul_q {α : Type*} [Fintype α] [DecidableEq α]
    {q r : ℕ} [Fact q.Prime] [NeZero q]
    (hq18 : 18 ≤ q) (hm_lt_q4 : Fintype.card α < q ^ 4)
    (hr_ge : q ^ 2 + 3 * q + 2 ≤ r)
    (B F : Finset α)
    (ρ : Multiplicative (Fin r → ZMod q) →* Perm F)
    (hFB_inv : ∀ v : Multiplicative (Fin r → ZMod q), ∀ x : F, x.1 ∈ F \ B → (ρ v x).1 ∈ F \ B)
    (hρ_master : ∀ v : Fin r → ZMod q, v ≠ 0 →
      ((F \ B).filter (fun x => ∃ hx : x ∈ F, (ρ (Multiplicative.ofAdd v) ⟨x, hx⟩).1 = x)).card <
        q * (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card) :
    (F \ B).card < 3 * q := by
  classical
  have hq_prime : q.Prime := Fact.out
  let m := Fintype.card α
  let V := Multiplicative (Fin r → ZMod q)
  let vorb (x : F) : Finset F := Finset.univ.image (fun v : V => ρ v x)
  have hV_card : Fintype.card V = q ^ r := by
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have horb_pow : ∀ x : F, ∃ e : ℕ, (vorb x).card = q ^ e := by
    intro x
    have hdvd := card_image_orbit_dvd ρ x
    rw [hV_card] at hdvd
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hq_prime).mp hdvd
    exact ⟨e, he⟩
  have horb_fix : ∀ (v : Fin r → ZMod q) (x : F), ρ (Multiplicative.ofAdd v) x = x →
      ∀ y ∈ vorb x, ρ (Multiplicative.ofAdd v) y = y := by
    intro v x hfx y hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
    have hcomm : Multiplicative.ofAdd v * u = u * Multiplicative.ofAdd v := mul_comm _ _
    calc
      ρ (Multiplicative.ofAdd v) (ρ u x) = ρ (Multiplicative.ofAdd v * u) x := (map_mul ρ _ _).symm ▸ rfl
      _ = ρ (u * Multiplicative.ofAdd v) x := by rw [hcomm]
      _ = ρ u (ρ (Multiplicative.ofAdd v) x) := by rw [map_mul]; rfl
      _ = ρ u x := by rw [hfx]
  -- (i) No V-orbit on F \ B has size ≥ q^2
  have horb_le_q : ∀ x : F, x.1 ∈ F \ B → (vorb x).card = 1 ∨ (vorb x).card = q := by
    intro x hxFB
    obtain ⟨e, he⟩ := horb_pow x
    rcases e with _ | _ | e'
    · left; simpa using he
    · right; simpa using he
    · exfalso
      let e := e' + 2
      have he' : (vorb x).card = q ^ e := he
      have he_le3 : e ≤ 3 := by
        by_contra h4
        have hq4_le : q ^ 4 ≤ q ^ e := Nat.pow_le_pow_right (by omega) (by omega)
        have horb_le_m : (vorb x).card ≤ m :=
          (Finset.card_le_univ _).trans (by rw [Fintype.card_coe]; exact Finset.card_le_univ F)
        dsimp [m] at horb_le_m
        omega
      have he1_le_r : e + 1 ≤ r := by nlinarith
      let f : (Fin (e + 1) → ZMod q) → vorb x := fun c =>
        let v : Fin r → ZMod q := fun i => if hi : i.1 < e + 1 then c ⟨i.1, hi⟩ else 0
        ⟨ρ (Multiplicative.ofAdd v) x, Finset.mem_image.mpr ⟨Multiplicative.ofAdd v, Finset.mem_univ _, rfl⟩⟩
      have hlt_card : Fintype.card (vorb x) < Fintype.card (Fin (e + 1) → ZMod q) := by
        rw [Fintype.card_coe, he', Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self e)
      obtain ⟨c₁, c₂, hcne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_card
      let v₁ : Fin r → ZMod q := fun i => if hi : i.1 < e + 1 then c₁ ⟨i.1, hi⟩ else 0
      let v₂ : Fin r → ZMod q := fun i => if hi : i.1 < e + 1 then c₂ ⟨i.1, hi⟩ else 0
      let v := v₁ - v₂
      have hv_ne : v ≠ 0 := by
        intro hv0
        apply hcne; funext j
        have hji := congrFun hv0 ⟨j.1, by omega⟩
        dsimp [v, v₁, v₂] at hji
        rw [if_pos j.isLt, if_pos j.isLt] at hji
        exact sub_eq_zero.mp hji
      have hv_wt : (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card ≤ e + 1 := by
        have hsub : Finset.univ.filter (fun i : Fin r => v i ≠ 0) ⊆
            (Finset.univ : Finset (Fin (e + 1))).image (fun j => ⟨j.1, by omega⟩) := by
          intro i hi
          have hne := (Finset.mem_filter.mp hi).2
          have hilt : i.1 < e + 1 := by
            by_contra hnot
            apply hne; dsimp [v, v₁, v₂]; rw [dif_neg hnot, dif_neg hnot, sub_self]
          exact Finset.mem_image.mpr ⟨⟨i.1, hilt⟩, Finset.mem_univ _, Fin.ext rfl⟩
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
      have hv_fix_x : ρ (Multiplicative.ofAdd v) x = x := by
        have hval : ρ (Multiplicative.ofAdd v₁) x = ρ (Multiplicative.ofAdd v₂) x :=
          congrArg Subtype.val hfeq
        have hsub_add : Multiplicative.ofAdd v =
            (Multiplicative.ofAdd v₂)⁻¹ * Multiplicative.ofAdd v₁ := by
          apply Multiplicative.toAdd.injective
          simp [v, sub_eq_neg_add]
        rw [hsub_add, map_mul, map_inv, Equiv.Perm.mul_apply, hval]
        simp
      have hfix_sub : (vorb x).image Subtype.val ⊆
          (F \ B).filter (fun z => ∃ hz : z ∈ F, (ρ (Multiplicative.ofAdd v) ⟨z, hz⟩).1 = z) := by
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_filter.mpr ⟨hFB_inv u x hxFB, (ρ u x).2, ?_⟩
        exact congrArg Subtype.val (horb_fix v x hv_fix_x (ρ u x) hy)
      have hge_qe : q ^ e ≤
          ((F \ B).filter (fun z => ∃ hz : z ∈ F, (ρ (Multiplicative.ofAdd v) ⟨z, hz⟩).1 = z)).card := by
        rw [← he', ← Finset.card_image_of_injective (vorb x) Subtype.val_injective]
        exact Finset.card_le_card hfix_sub
      have hlt_m := hρ_master v hv_ne
      have hlt_e : q ^ e < q * (e + 1) := lt_of_le_of_lt hge_qe (lt_of_lt_of_le hlt_m (Nat.mul_le_mul_left q hv_wt))
      have he_cases : e = 2 ∨ e = 3 := by omega
      rcases he_cases with he2 | he3
      · rw [he2] at hlt_e; nlinarith
      · rw [he3] at hlt_e; nlinarith
  -- (ii) At most q - 1 fixed points of V in F \ B
  let fixPts : Finset F := (Finset.univ.filter (fun x : F => x.1 ∈ F \ B)).filter (fun x => (vorb x).card = 1)
  have hfixPts_lt : fixPts.card < q := by
    have hr1 : 0 < r := by nlinarith
    let e0 : Fin r → ZMod q := fun i => if i = ⟨0, hr1⟩ then 1 else 0
    have he0_ne : e0 ≠ 0 := by
      intro h; have := congrFun h ⟨0, hr1⟩; simp [e0] at this
    have he0_wt : (Finset.univ.filter (fun i : Fin r => e0 i ≠ 0)).card = 1 := by
      have : Finset.univ.filter (fun i : Fin r => e0 i ≠ 0) = {⟨0, hr1⟩} := by
        ext i; simp only [e0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hi : i = ⟨0, hr1⟩ <;> simp [hi]
      rw [this, Finset.card_singleton]
    have hsub : fixPts.image Subtype.val ⊆
        (F \ B).filter (fun z => ∃ hz : z ∈ F, (ρ (Multiplicative.ofAdd e0) ⟨z, hz⟩).1 = z) := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have hxFB : x.1 ∈ F \ B := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hx1 : (vorb x).card = 1 := (Finset.mem_filter.mp hx).2
      have hx_in : x ∈ vorb x := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
      have hfx_in : ρ (Multiplicative.ofAdd e0) x ∈ vorb x :=
        Finset.mem_image.mpr ⟨Multiplicative.ofAdd e0, Finset.mem_univ _, rfl⟩
      have hfx : ρ (Multiplicative.ofAdd e0) x = x :=
        Finset.card_le_one.mp (le_of_eq hx1) _ hfx_in _ hx_in
      exact Finset.mem_filter.mpr ⟨hxFB, x.2, congrArg Subtype.val hfx⟩
    have hlt := hρ_master e0 he0_ne
    rw [he0_wt, mul_one] at hlt
    calc
      fixPts.card = (fixPts.image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ < q := hlt
  -- (iii) At most 2 V-orbits of size q in F \ B
  let qOrbs : Finset (Finset F) :=
    ((Finset.univ.filter (fun x : F => x.1 ∈ F \ B)).filter (fun x => (vorb x).card = q)).image vorb
  have hqOrbs_le2 : qOrbs.card ≤ 2 := by
    by_contra h3
    have h3le : 3 ≤ qOrbs.card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3le
    let eT : Fin 3 ≃ T := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hTcard])).symm
    have hO_mem : ∀ j : Fin 3, (eT j).1 ∈ qOrbs := fun j => hTsub (eT j).2
    have hex_rep : ∀ j : Fin 3, ∃ x : F, x.1 ∈ F \ B ∧ (vorb x).card = q ∧ vorb x = (eT j).1 := by
      intro j
      obtain ⟨x, hx, hEq⟩ := Finset.mem_image.mp (hO_mem j)
      exact ⟨x, (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2, (Finset.mem_filter.mp hx).2, hEq⟩
    choose xrep hxrep_FB hxrep_card hxrep_eq using hex_rep
    let x₀ := xrep 0
    let x₁ := xrep 1
    let x₂ := xrep 2
    have hdisj_orbs : ∀ i j : Fin 3, i ≠ j → _root_.Disjoint (vorb (xrep i)) (vorb (xrep j)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro y hyi hyj
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hyi
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hyj
      have heq_orb : vorb (xrep i) = vorb (xrep j) := by
        ext z
        simp only [vorb, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, rfl⟩
          refine ⟨a * u⁻¹ * w, ?_⟩
          rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hw]
          simp
        · rintro ⟨a, rfl⟩
          refine ⟨a * w⁻¹ * u, ?_⟩
          rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← hw]
          simp
      rw [hxrep_eq i, hxrep_eq j] at heq_orb
      exact hij (eT.injective (Subtype.ext heq_orb))
    let basis (i : Fin r) (c : ZMod q) : Fin r → ZMod q := fun k => if k = i then c else 0
    let dom := Fin r × {c : ZMod q // c ≠ 0}
    let cod := vorb x₀ × vorb x₁ × vorb x₂
    let f : dom → cod := fun p =>
      let v := Multiplicative.ofAdd (basis p.1 p.2.1)
      (⟨ρ v x₀, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩,
       ⟨ρ v x₁, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩,
       ⟨ρ v x₂, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩)
    have hcard_dom : Fintype.card dom = r * (q - 1) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl,
          Fintype.card_subtype_eq, ZMod.card]
    have hcard_cod : Fintype.card cod = q ^ 3 := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
          Fintype.card_coe, hxrep_card 0, hxrep_card 1, hxrep_card 2]
      ring
    have hlt_cod : Fintype.card cod < Fintype.card dom := by
      rw [hcard_cod, hcard_dom]
      have : (q ^ 2 + 3 * q + 2) * (q - 1) ≤ r * (q - 1) := Nat.mul_le_mul_right _ hr_ge
      have hq3 : q ^ 3 < (q ^ 2 + 3 * q + 2) * (q - 1) := by
        zify [show 1 ≤ q by omega]
        nlinarith
      omega
    obtain ⟨p₁, p₂, hpne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt_cod
    let v₁ := basis p₁.1 p₁.2.1
    let v₂ := basis p₂.1 p₂.2.1
    let v := v₁ - v₂
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hi1 := congrFun hv0 p₁.1
      by_cases hidx : p₁.1 = p₂.1
      · dsimp [v, v₁, v₂, basis] at hi1
        rw [if_pos rfl, if_pos hidx] at hi1
        have hc : p₁.2 = p₂.2 := Subtype.ext (sub_eq_zero.mp hi1)
        exact hpne (Prod.ext hidx hc)
      · dsimp [v, v₁, v₂, basis] at hi1
        rw [if_pos rfl, if_neg hidx, sub_zero] at hi1
        exact p₁.2.2 hi1
    have hv_wt : (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card ≤ 2 := by
      have hsub : Finset.univ.filter (fun i : Fin r => v i ≠ 0) ⊆ {p₁.1, p₂.1} := by
        intro i hi
        have hne := (Finset.mem_filter.mp hi).2
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        apply hne; dsimp [v, v₁, v₂, basis]; rw [if_neg hnot.1, if_neg hnot.2, sub_self]
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hfix_rep : ∀ j : Fin 3, ρ (Multiplicative.ofAdd v) (xrep j) = xrep j := by
      have hsub_add : Multiplicative.ofAdd v =
          (Multiplicative.ofAdd v₂)⁻¹ * Multiplicative.ofAdd v₁ := by
        apply Multiplicative.toAdd.injective; simp [v, sub_eq_neg_add]
      have h0 : ρ (Multiplicative.ofAdd v₁) x₀ = ρ (Multiplicative.ofAdd v₂) x₀ :=
        congrArg (fun t => t.1.1) hfeq
      have h1 : ρ (Multiplicative.ofAdd v₁) x₁ = ρ (Multiplicative.ofAdd v₂) x₁ :=
        congrArg (fun t => t.2.1.1) hfeq
      have h2 : ρ (Multiplicative.ofAdd v₁) x₂ = ρ (Multiplicative.ofAdd v₂) x₂ :=
        congrArg (fun t => t.2.2.1) hfeq
      intro j
      fin_cases j
      · change ρ (Multiplicative.ofAdd v) x₀ = x₀
        rw [hsub_add, map_mul, map_inv, Equiv.Perm.mul_apply, h0]; simp
      · change ρ (Multiplicative.ofAdd v) x₁ = x₁
        rw [hsub_add, map_mul, map_inv, Equiv.Perm.mul_apply, h1]; simp
      · change ρ (Multiplicative.ofAdd v) x₂ = x₂
        rw [hsub_add, map_mul, map_inv, Equiv.Perm.mul_apply, h2]; simp
    let U : Finset F := vorb x₀ ∪ (vorb x₁ ∪ vorb x₂)
    have hU_card : U.card = 3 * q := by
      have hd01 : _root_.Disjoint (vorb x₀) (vorb x₁ ∪ vorb x₂) :=
        Finset.disjoint_union_right.mpr ⟨hdisj_orbs 0 1 (by decide), hdisj_orbs 0 2 (by decide)⟩
      have hd12 : _root_.Disjoint (vorb x₁) (vorb x₂) := hdisj_orbs 1 2 (by decide)
      rw [Finset.card_union_of_disjoint hd01, Finset.card_union_of_disjoint hd12,
          hxrep_card 0, hxrep_card 1, hxrep_card 2]
      omega
    have hU_sub : U.image Subtype.val ⊆
        (F \ B).filter (fun z => ∃ hz : z ∈ F, (ρ (Multiplicative.ofAdd v) ⟨z, hz⟩).1 = z) := by
      intro z hz
      obtain ⟨y, hyU, rfl⟩ := Finset.mem_image.mp hz
      rcases Finset.mem_union.mp hyU with h0 | h12
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h0
        exact Finset.mem_filter.mpr ⟨hFB_inv u x₀ (hxrep_FB 0), (ρ u x₀).2,
          congrArg Subtype.val (horb_fix v x₀ (hfix_rep 0) (ρ u x₀) h0)⟩
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
          exact Finset.mem_filter.mpr ⟨hFB_inv u x₁ (hxrep_FB 1), (ρ u x₁).2,
            congrArg Subtype.val (horb_fix v x₁ (hfix_rep 1) (ρ u x₁) h1)⟩
        · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
          exact Finset.mem_filter.mpr ⟨hFB_inv u x₂ (hxrep_FB 2), (ρ u x₂).2,
            congrArg Subtype.val (horb_fix v x₂ (hfix_rep 2) (ρ u x₂) h2)⟩
    have hlt := hρ_master v hv_ne
    have h3q : 3 * q ≤
        ((F \ B).filter (fun z => ∃ hz : z ∈ F, (ρ (Multiplicative.ofAdd v) ⟨z, hz⟩).1 = z)).card := by
      rw [← hU_card, ← Finset.card_image_of_injective U Subtype.val_injective]
      exact Finset.card_le_card hU_sub
    have : 3 * q < q * 2 := lt_of_le_of_lt h3q (lt_of_lt_of_le hlt (Nat.mul_le_mul_left q hv_wt))
    omega
  -- Combine (i), (ii), (iii)
  have hFB_cover : (Finset.univ.filter (fun x : F => x.1 ∈ F \ B)) ⊆
      fixPts ∪ qOrbs.biUnion id := by
    intro x hx
    have hxFB : x.1 ∈ F \ B := (Finset.mem_filter.mp hx).2
    rcases horb_le_q x hxFB with h1 | hq
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h1⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨vorb x, ?_, ?_⟩)
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hq⟩, rfl⟩
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩
  have hFB_eq : (F \ B).card = (Finset.univ.filter (fun x : F => x.1 ∈ F \ B)).card := by
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_sdiff.mp hx).1⟩) ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
    · intro _ _ _ _ h; exact congrArg Subtype.val h
    · intro x hx; exact ⟨x.1, (Finset.mem_filter.mp hx).2, Subtype.ext rfl⟩
  have hbi_le : (qOrbs.biUnion id).card ≤ 2 * q := by
    calc
      (qOrbs.biUnion id).card ≤ ∑ O ∈ qOrbs, O.card := Finset.card_biUnion_le
      _ = ∑ _O ∈ qOrbs, q := by
            refine Finset.sum_congr rfl fun O hO => ?_
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
            exact (Finset.mem_filter.mp hx).2
      _ = qOrbs.card * q := by simp
      _ ≤ 2 * q := Nat.mul_le_mul_right q hqOrbs_le2
  calc
    (F \ B).card = (Finset.univ.filter (fun x : F => x.1 ∈ F \ B)).card := hFB_eq
    _ ≤ (fixPts ∪ qOrbs.biUnion id).card := Finset.card_le_card hFB_cover
    _ ≤ fixPts.card + (qOrbs.biUnion id).card := Finset.card_union_le _ _
    _ < q + 2 * q := by omega
    _ = 3 * q := by omega

private lemma transitivity_degree_le {α : Type*} [Fintype α] [DecidableEq α]
    (hm : 100000 ≤ Fintype.card α) (G : Subgroup (Perm α))
    {t : ℕ} (ht_le : t ≤ Fintype.card α)
    (ht : IsMultiplyPretransitive G α t)
    (hnalt : ¬ alternatingGroup α ≤ G) :
    t ≤ 10 * (R4 (Fintype.card α)) ^ 3 := by
  classical
  by_contra hgt
  push Not at hgt
  let m := Fintype.card α
  let a := R4 m
  have ha17 : 17 ≤ a := by
    unfold a R4
    have h1 : 316 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by dsimp [m]; omega)
    exact Nat.le_sqrt.mpr (by omega)
  obtain ⟨q, hq_prime, ha_lt_q, hq_le_2a⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have : Fact q.Prime := ⟨hq_prime⟩
  have : NeZero q := ⟨hq_prime.ne_zero⟩
  have hq18 : 18 ≤ q := by omega
  have hm_lt_q4 : m < q ^ 4 := by
    have h1 : Nat.sqrt (Nat.sqrt m) + 1 ≤ q := by unfold a R4 at ha_lt_q; omega
    have h2 : Nat.sqrt m < q ^ 2 := by
      have hsq := Nat.lt_succ_sqrt (Nat.sqrt m)
      have hpow : (Nat.sqrt (Nat.sqrt m) + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left h1 2
      nlinarith
    have h3 : Nat.sqrt m + 1 ≤ q ^ 2 := by omega
    have hsq2 := Nat.lt_succ_sqrt m
    have hpow2 : (Nat.sqrt m + 1) ^ 2 ≤ (q ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
    have hq4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
    nlinarith
  have hq3_lt_t : q ^ 3 + 3 * q ^ 2 + 2 * q < t := by
    have h1 : q ^ 3 ≤ 8 * a ^ 3 := by
      calc q ^ 3 ≤ (2 * a) ^ 3 := Nat.pow_le_pow_left hq_le_2a 3
        _ = 8 * a ^ 3 := by ring
    have h2 : 3 * q ^ 2 ≤ 12 * a ^ 2 := by
      have : q ^ 2 ≤ (2 * a) ^ 2 := Nat.pow_le_pow_left hq_le_2a 2
      nlinarith
    have h3 : 2 * q ≤ 4 * a := by omega
    have h4 : 12 * a ^ 2 + 4 * a < 2 * a ^ 3 := by
      have ha2 : 17 * 17 ≤ a ^ 2 := by nlinarith
      nlinarith
    have hgt' : 10 * a ^ 3 < t := hgt
    omega
  have ht5 : 5 ≤ t := by nlinarith
  have hm_div_q_lt : m / q < t := by
    have h1 : m / q < q ^ 3 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q)]
      calc m < q ^ 4 := hm_lt_q4
        _ = q ^ 3 * q := by ring
    omega
  let r := t / q
  have hr_ge : q ^ 2 + 3 * q + 2 ≤ r := by
    dsimp [r]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < q)]
    nlinarith
  have hrq_le_t : r * q ≤ t := Nat.div_mul_le_self t q
  -- Step 1: Pick t-subset B, setwise stabilizer G_B, Sylow q-subgroup Q of fixator, normalizer H
  obtain ⟨B, -, hB_card⟩ := Finset.exists_subset_card_eq (show t ≤ (Finset.univ : Finset α).card by
    simpa [m] using ht_le)
  have hB_fcard : Fintype.card B = t := by rw [Fintype.card_coe, hB_card]
  let GB : Subgroup G := setStab G B
  let πB : GB →* Perm B := restrictPerm G B
  have hπB_surj : Function.Surjective πB := by
    intro σ
    let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq hB_fcard).symm
    let f₁ : Fin t ↪ α := ⟨fun i => (eB i).1, fun i j h => eB.injective (Subtype.ext h)⟩
    let f₂ : Fin t ↪ α := ⟨fun i => (σ (eB i)).1, fun i j h => eB.injective (σ.injective (Subtype.ext h))⟩
    obtain ⟨g, hg⟩ := ht.exists_smul_eq f₁ f₂
    have hg_act : ∀ x : B, (g : Perm α) x.1 = (σ x).1 := by
      intro x
      have hi := congrFun (congrArg DFunLike.coe hg) (eB.symm x)
      change (g : Perm α) (eB (eB.symm x)).1 = (σ (eB (eB.symm x))).1 at hi
      simpa using hi
    have hg_stab : g ∈ GB := fun x hx => by
      have := hg_act ⟨x, hx⟩; rw [this]; exact (σ ⟨x, hx⟩).2
    refine ⟨⟨g, hg_stab⟩, ?_⟩
    apply Equiv.Perm.ext; intro x
    exact Subtype.ext (hg_act x)
  let Q₀ : Sylow q πB.ker := Sylow.nonempty.some
  let Qsub : Subgroup GB := Q₀.1.map πB.ker.subtype
  let Q : Subgroup G := Qsub.map GB.subtype
  have hQp : IsPGroup q Q := (Q₀.2.map πB.ker.subtype).map GB.subtype
  have hQ_fixB : ∀ g ∈ Q, ∀ x ∈ B, (g : Perm α) x = x := by
    intro g hg x hx
    obtain ⟨⟨g₁, hg₁⟩, hmem, rfl⟩ := hg
    obtain ⟨⟨g₂, hg₂⟩, -, heq⟩ := hmem
    have hker : πB g₂ = 1 := hg₂
    have hval := congrArg (fun p : Perm B => (p ⟨x, hx⟩).1) hker
    have hg2eq : g₂ = ⟨g₁, hg₁⟩ := heq
    rw [← hg2eq]
    exact hval
  let H : Subgroup GB := Subgroup.normalizer (Qsub : Set GB)
  have hπB_H_surj : Function.Surjective (πB.comp H.subtype) :=
    frattini_surj πB hπB_surj Q₀
  have hH_norm_Q : ∀ h ∈ H, h.1 ∈ Subgroup.normalizer (Q : Set G) := by
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro g
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : h * x * h⁻¹ ∈ Qsub := (Subgroup.mem_normalizer_iff.mp hh x).mp hx
      exact ⟨h * x * h⁻¹, hx', rfl⟩
    · intro hmem
      obtain ⟨y, hy, hy_eq⟩ := hmem
      have hconj : h⁻¹ * y * h ∈ Qsub := by
        have hh' : h⁻¹ ∈ Subgroup.normalizer (Qsub : Set GB) :=
          (Subgroup.normalizer (Qsub : Set GB)).inv_mem hh
        exact (Subgroup.mem_normalizer_iff.mp hh' y).mp hy
      refine ⟨h⁻¹ * y * h, hconj, ?_⟩
      change y.1 = h.1 * g * h.1⁻¹ at hy_eq
      change h.1⁻¹ * y.1 * h.1 = g
      rw [hy_eq]; group
  -- Step 2: Fixed point set F of Q and Sylow maximality
  let F : Finset α := Finset.univ.filter (fun x => ∀ g ∈ Q, (g : Perm α) x = x)
  have hBF : B ⊆ F := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g hg => hQ_fixB g hg x hx⟩
  have hH_stabF : ∀ h : H, h.1.1 ∈ setStab G F := by
    intro h x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g hg => ?_⟩
    have hnorm := hH_norm_Q h.1 h.2
    have hg' : h.1.1⁻¹ * g * h.1.1 ∈ Q := by
      have hinv := (Subgroup.normalizer (Q : Set G)).inv_mem hnorm
      exact (Subgroup.mem_normalizer_iff.mp hinv g).mp hg
    have hfix := (Finset.mem_filter.mp hx).2 (h.1.1⁻¹ * g * h.1.1) hg'
    change ((h.1.1 : Perm α)⁻¹ ((g : Perm α) ((h.1.1 : Perm α) x))) = x at hfix
    exact (h.1.1 : Perm α).inv_eq_iff_eq.mp hfix
  let πF : H →* Perm F :=
    (restrictPerm G F).comp
      { toFun := fun h => ⟨h.1.1, hH_stabF h⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
  have hcard_Q_eq : Nat.card Q = Nat.card Q₀ := by
    have h1 : Nat.card Q₀ = Nat.card Qsub :=
      Nat.card_congr (Equiv.ofBijective (fun x : Q₀.1 => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : Qsub))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
         fun ⟨_, x, hx, heq⟩ => ⟨⟨x, hx⟩, Subtype.ext heq⟩⟩)
    have h2 : Nat.card Qsub = Nat.card Q :=
      Nat.card_congr (Equiv.ofBijective (fun x : Qsub => (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : Q))
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val h)),
         fun ⟨_, x, hx, heq⟩ => ⟨⟨x, hx⟩, Subtype.ext heq⟩⟩)
    exact (h1.trans h2).symm
  have hcard_ker_eq : Nat.card πB.ker = Nat.card (fixingSubgroup G (B : Set α)) := by
    refine Nat.card_congr
      { toFun := fun g => ⟨g.1.1, fun x => by
          have hval := congrArg (fun p : Perm B => (p ⟨x.1, x.2⟩).1) g.2
          exact hval⟩
        invFun := fun g => ⟨⟨g.1, fun x hx => by
          have := g.2 ⟨x, hx⟩; change (g.1 : Perm α) x = x at this; rwa [this]⟩, by
          apply Equiv.Perm.ext; intro x; exact Subtype.ext (g.2 ⟨x.1, x.2⟩)⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
  have hSylow_max : ∀ g : G, g ∈ Subgroup.normalizer (Q : Set G) → (∃ k : ℕ, g ^ (q ^ k) = 1) →
      (∃ B' : Finset α, B'.card = t ∧ B' ⊆ F ∧ ∀ x ∈ B', (g : Perm α) x = x) →
      g ∈ Q := by
    intro g hg_norm hg_ord ⟨B', hB'card, hB'F, hg_fix⟩
    let FixB := fixingSubgroup G (B : Set α)
    let FixB' := fixingSubgroup G (B' : Set α)
    have hcard_fix_eq : Nat.card FixB' = Nat.card FixB := by
      have hB_nc : (B : Set α).ncard = t := by rw [Set.ncard_coe_finset, hB_card]
      have hB'_nc : (B' : Set α).ncard = t := by rw [Set.ncard_coe_finset, hB'card]
      have h1 := ht.index_of_fixingSubgroup_mul (s := (B : Set α)) hB_nc
      have h2 := ht.index_of_fixingSubgroup_mul (s := (B' : Set α)) hB'_nc
      have hidx_eq : FixB'.index = FixB.index :=
        Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos _) (h2.trans h1.symm)
      have hl1 := Subgroup.index_mul_card FixB
      have hl2 := Subgroup.index_mul_card FixB'
      rw [hidx_eq] at hl2
      exact Nat.eq_of_mul_eq_mul_left (by
        have hpos : 0 < FixB.index * Nat.card FixB := by rw [hl1]; exact Nat.card_pos
        exact Nat.pos_of_mul_pos_right hpos) (hl2.trans hl1.symm)
    have hQ_le_FixB' : Q ≤ FixB' := by
      intro x hx b
      exact (Finset.mem_filter.mp (hB'F b.2)).2 x hx
    have hg_FixB' : g ∈ FixB' := fun b => hg_fix b.1 b.2
    let K : Subgroup G := Q ⊔ Subgroup.zpowers g
    have hK_le_FixB' : K ≤ FixB' := sup_le hQ_le_FixB' (Subgroup.zpowers_le.mpr hg_FixB')
    have hKp : IsPGroup q K := isPGroup_sup_zpowers_of_mem_normalizer Q hQp hg_norm hg_ord
    have hQ_dvd_K : Nat.card Q ∣ Nat.card K := Subgroup.card_dvd_of_le le_sup_left
    have hK_dvd_FixB' : Nat.card K ∣ Nat.card FixB' := Subgroup.card_dvd_of_le hK_le_FixB'
    obtain ⟨c, hc⟩ := hQ_dvd_K
    have hc_not_dvd : ¬ q ∣ c := by
      intro hqc
      have hq_dvd_idx : q ∣ Q₀.index := by
        have hlag0 := Subgroup.card_mul_index Q₀.1
        rw [hcard_ker_eq, ← hcard_fix_eq, ← hcard_Q_eq] at hlag0
        obtain ⟨d, hd⟩ := hK_dvd_FixB'
        rw [hc, mul_assoc] at hd
        have heq : Q₀.index = c * d :=
          Nat.eq_of_mul_eq_mul_left Nat.card_pos (hlag0.trans hd)
        rw [heq]
        exact dvd_mul_of_dvd_left hqc d
      exact Q₀.not_dvd_index hq_dvd_idx
    obtain ⟨eK, heK⟩ := IsPGroup.iff_card.mp hKp
    have hc_dvd_pow : c ∣ q ^ eK := ⟨Nat.card Q, by rw [← heK, hc, mul_comm]⟩
    obtain ⟨ec, -, hec⟩ := (Nat.dvd_prime_pow hq_prime).mp hc_dvd_pow
    have hc1 : c = 1 := by
      rcases ec with _ | ec
      · simpa using hec
      · exfalso; apply hc_not_dvd; rw [hec, pow_succ']; exact dvd_mul_right q _
    have hcard_QK : Nat.card Q = Nat.card K := by rw [hc, hc1, mul_one]
    have hQ_eq_K : Q.subgroupOf K = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (le_sup_left : Q ≤ K)).toEquiv).trans hcard_QK
    have hgK : (⟨g, (le_sup_right : Subgroup.zpowers g ≤ K) (Subgroup.mem_zpowers g)⟩ : K) ∈ Q.subgroupOf K := by
      rw [hQ_eq_K]; trivial
    exact hgK
  -- Step 3: Lift Ebar ≅ (ZMod q)^r to Perm F and prove (F \ B).card < 3 * q
  let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq hB_fcard).symm
  let eZ : Fin r × ZMod q ↪ B :=
    { toFun := fun p => eB ⟨p.1.1 * q + p.2.val, by
        have hp1 : p.1.1 + 1 ≤ r := p.1.isLt
        have hp2 : p.2.val < q := ZMod.val_lt p.2
        have hmul1 : p.1.1 * q + q = (p.1.1 + 1) * q := by ring
        have hmul2 : (p.1.1 + 1) * q ≤ r * q := Nat.mul_le_mul_right q hp1
        omega⟩
      inj' := by
        intro p₁ p₂ heq
        have hfin := congrArg Fin.val (eB.injective heq)
        dsimp only at hfin
        have h1lt : p₁.2.val < q := ZMod.val_lt p₁.2
        have h2lt : p₂.2.val < q := ZMod.val_lt p₂.2
        have hdiv : p₁.1.1 = p₂.1.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (p₁.1.1 + 1) * q ≤ p₂.1.1 * q := Nat.mul_le_mul_right q hlt
            nlinarith only [hfin, h1lt, h2lt, this]
          · have : (p₂.1.1 + 1) * q ≤ p₁.1.1 * q := Nat.mul_le_mul_right q hgt
            nlinarith only [hfin, h1lt, h2lt, this]
        have hmod : p₁.2.val = p₂.2.val := by rw [hdiv] at hfin; omega
        exact Prod.ext (Fin.ext hdiv) (ZMod.val_injective q hmod) }
  have hFB_lt : (F \ B).card < 3 * q := by
    let ι : Multiplicative (Fin r → ZMod q) →* Perm B := vecHom eZ
    have hι_inj : Function.Injective ι := vecHom_injective eZ
    let Ebar : Subgroup (Perm B) := ι.range
    have hEbar_p : IsPGroup q Ebar := by
      apply IsPGroup.iff_card.mpr
      refine ⟨r, ?_⟩
      have heq := Nat.card_congr (Equiv.ofBijective (fun v => (⟨ι v, ⟨v, rfl⟩⟩ : Ebar))
        ⟨fun _ _ h => hι_inj (congrArg Subtype.val h), fun ⟨_, v, hv⟩ => ⟨v, Subtype.ext hv⟩⟩)
      rw [← heq, Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
          Fintype.card_fun, ZMod.card, Fintype.card_fin]
    obtain ⟨EH, hEH_p, hEH_surj⟩ := exists_pGroup_lift (πB.comp H.subtype) hπB_H_surj Ebar hEbar_p
    have hEH_kerF : ∀ h ∈ EH, πB h.1 = 1 → πF h = 1 := by
      intro h hh h1
      have hord : ∃ k : ℕ, h.1.1 ^ (q ^ k) = 1 := by
        obtain ⟨k, hk⟩ := hEH_p ⟨h, hh⟩
        exact ⟨k, congrArg (fun x : EH => x.1.1.1) hk⟩
      have hfixB : ∀ x ∈ B, (h.1.1 : Perm α) x = x := by
        intro x hx
        exact congrArg (fun p : Perm B => (p ⟨x, hx⟩).1) h1
      have hmemQ : h.1.1 ∈ Q := hSylow_max h.1.1 (hH_norm_Q h.1 h.2) hord ⟨B, hB_card, hBF, hfixB⟩
      apply Equiv.Perm.ext; intro x
      exact Subtype.ext ((Finset.mem_filter.mp x.2).2 h.1.1 hmemQ)
    -- Construct ρ : Multiplicative (Fin r → ZMod q) →* Perm F
    have hlift_ex : ∀ v : Fin r → ZMod q, ∃ h ∈ EH, πB h.1 = ι (Multiplicative.ofAdd v) :=
      fun v => hEH_surj _ ⟨Multiplicative.ofAdd v, rfl⟩
    choose liftH hliftH_mem hliftH_B using hlift_ex
    let ρ : Multiplicative (Fin r → ZMod q) →* Perm F :=
      { toFun := fun v => πF (liftH (Multiplicative.toAdd v))
        map_one' := by
          apply hEH_kerF _ (hliftH_mem 0)
          rw [hliftH_B 0]; exact map_one ι
        map_mul' := fun u v => by
          let hu := liftH (Multiplicative.toAdd u)
          let hv := liftH (Multiplicative.toAdd v)
          let huv := liftH (Multiplicative.toAdd u + Multiplicative.toAdd v)
          have hmem : (hu * hv)⁻¹ * huv ∈ EH :=
            EH.mul_mem (EH.inv_mem (EH.mul_mem (hliftH_mem _) (hliftH_mem _))) (hliftH_mem _)
          have hB1 : πB ((hu * hv)⁻¹ * huv).1 = 1 := by
            change (πB hu.1 * πB hv.1)⁻¹ * πB huv.1 = 1
            rw [hliftH_B, hliftH_B, hliftH_B]
            change (ι u * ι v)⁻¹ * ι (u * v) = 1
            rw [map_mul, inv_mul_cancel]
          have hF1 := hEH_kerF _ hmem hB1
          rw [map_mul, map_inv, map_mul] at hF1
          exact (inv_mul_eq_one.mp hF1).symm }
    have hρ_master : ∀ v : Fin r → ZMod q, v ≠ 0 →
        ((F \ B).filter (fun x => ∃ hx : x ∈ F, (ρ (Multiplicative.ofAdd v) ⟨x, hx⟩).1 = x)).card <
          q * (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card := by
      intro v hv0
      by_contra hge
      push Not at hge
      let fixB_set : Finset α := (Finset.univ.filter
        (fun b : B => ι (Multiplicative.ofAdd v) b = b)).image Subtype.val
      let fixFB_set : Finset α :=
        (F \ B).filter (fun x => ∃ hx : x ∈ F, (ρ (Multiplicative.ofAdd v) ⟨x, hx⟩).1 = x)
      have hdisj : _root_.Disjoint fixB_set fixFB_set := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h1
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 b.2
      let fixAll := fixB_set ∪ fixFB_set
      have hfixAll_sub : fixAll ⊆ F := by
        refine Finset.union_subset ?_ (fun x hx => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).1)
        intro x hx; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx; exact hBF b.2
      have hfixAll_card : t ≤ fixAll.card := by
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ Subtype.val_injective,
            vecHom_card_fixed eZ v, hB_fcard]
        have hwt_le : q * (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card ≤ t := by
          have hcard : (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card ≤ r := by
            simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.filter (fun i : Fin r => v i ≠ 0))
          have hmul : q * (Finset.univ.filter (fun i : Fin r => v i ≠ 0)).card ≤ q * r :=
            Nat.mul_le_mul_left q hcard
          have hcomm : q * r = r * q := Nat.mul_comm q r
          omega
        dsimp only [fixFB_set] at hge ⊢
        omega
      obtain ⟨B', hB'sub, hB'card⟩ := Finset.exists_subset_card_eq hfixAll_card
      let h := liftH v
      have hord : ∃ k : ℕ, h.1.1 ^ (q ^ k) = 1 := by
        obtain ⟨k, hk⟩ := hEH_p ⟨h, hliftH_mem v⟩
        exact ⟨k, congrArg (fun x : EH => x.1.1.1) hk⟩
      have hfixB' : ∀ x ∈ B', (h.1.1 : Perm α) x = x := by
        intro x hx
        rcases Finset.mem_union.mp (hB'sub hx) with h1 | h2
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h1
          have hb_fix := (Finset.mem_filter.mp hb).2
          rw [← hliftH_B v] at hb_fix
          exact congrArg Subtype.val hb_fix
        · obtain ⟨hxF, hfx⟩ := (Finset.mem_filter.mp h2).2
          exact hfx
      have hmemQ : h.1.1 ∈ Q := hSylow_max h.1.1 (hH_norm_Q h.1 h.2) hord
        ⟨B', hB'card, hB'sub.trans hfixAll_sub, hfixB'⟩
      have hB_id : ι (Multiplicative.ofAdd v) = 1 := by
        rw [← hliftH_B v]
        apply Equiv.Perm.ext; intro b
        exact Subtype.ext (hQ_fixB h.1.1 hmemQ b.1 b.2)
      have hv_eq0 : v = 0 := by
        have := hι_inj (hB_id.trans (map_one ι).symm)
        exact congrArg Multiplicative.toAdd this
      exact hv0 hv_eq0
    have hFB_inv : ∀ v : Multiplicative (Fin r → ZMod q), ∀ x : F, x.1 ∈ F \ B → (ρ v x).1 ∈ F \ B := by
      intro v x hx
      refine Finset.mem_sdiff.mpr ⟨(ρ v x).2, ?_⟩
      intro hmemB
      have hxb : x.1 ∈ B := by
        have hst := (setStab G B).inv_mem (liftH (Multiplicative.toAdd v)).1.2 ((ρ v x).1) hmemB
        change ((liftH (Multiplicative.toAdd v)).1.1 : Perm α)⁻¹
          (((liftH (Multiplicative.toAdd v)).1.1 : Perm α) x.1) ∈ B at hst
        simpa using hst
      exact (Finset.mem_sdiff.mp hx).2 hxb
    exact card_sdiff_lt_three_mul_q hq18 hm_lt_q4 hr_ge B F ρ hFB_inv hρ_master
  -- Step 4: Three calls to alternating_le_map_ker to kill action outside B
  have hAlt_H : alternatingGroup B ≤ (πB.comp H.subtype).range := by
    intro σ _; exact hπB_H_surj σ
  -- Call 1: Action of H on F \ B
  let FB : Finset α := F \ B
  have hH_stabFB : ∀ h : H, h.1.1 ∈ setStab G FB := by
    intro h x hx
    refine Finset.mem_sdiff.mpr ⟨hH_stabF h x (Finset.mem_sdiff.mp hx).1, ?_⟩
    intro hmemB
    have hxb := (setStab G B).inv_mem h.1.2 ((h.1.1 : Perm α) x) hmemB
    change (h.1.1 : Perm α)⁻¹ ((h.1.1 : Perm α) x) ∈ B at hxb
    exact (Finset.mem_sdiff.mp hx).2 (by simpa using hxb)
  let ψFB : H →* Perm FB :=
    (restrictPerm G FB).comp
      { toFun := fun h => ⟨h.1.1, hH_stabFB h⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
  have hFB_lt_B : Fintype.card FB < Fintype.card B := by
    rw [Fintype.card_coe, hB_fcard]; dsimp [FB]
    have hq_le_q2 : q ≤ q ^ 2 := by nlinarith only [hq18]
    omega
  have hAlt_H1 : alternatingGroup B ≤ ((πB.comp H.subtype).comp ψFB.ker.subtype).range :=
    alternating_le_map_ker (by rw [hB_fcard]; exact ht5) hFB_lt_B (πB.comp H.subtype) hAlt_H ψFB
  -- Call 2: Action of H1 := ψFB.ker on Ω_Q (the Q-orbits on α \ F)
  let H1 := ψFB.ker
  let πB1 : H1 →* Perm B := (πB.comp H.subtype).comp H1.subtype
  let qOrb (x : α) : Finset α := Finset.univ.image (fun g : Q => (g.1 : Perm α) x)
  let ΩQ : Finset (Finset α) := (Finset.univ \ F).image qOrb
  have hqOrb_dvd : ∀ x : α, (qOrb x).card ∣ Nat.card Q := by
    intro x
    let φQ : Q →* Perm α :=
      { toFun := fun g => (g.1 : Perm α)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have := card_image_orbit_dvd φQ x
    rwa [← Nat.card_eq_fintype_card] at this
  have hqOrb_bounds : ∀ O ∈ ΩQ, q ≤ O.card ∧ O.card ≤ q ^ 3 := by
    intro O hO
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hQp
    have hdvd : (qOrb x).card ∣ q ^ k := hk ▸ hqOrb_dvd x
    obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hq_prime).mp hdvd
    have hnotF : x ∉ F := (Finset.mem_sdiff.mp hx).2
    have hge2 : 2 ≤ (qOrb x).card := by
      have hex_move : ∃ g ∈ Q, (g : Perm α) x ≠ x := by
        by_contra h; push Not at h
        exact hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      obtain ⟨g, hgQ, hgx⟩ := hex_move
      have h1 : x ∈ qOrb x := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
      have h2 : (g : Perm α) x ∈ qOrb x := Finset.mem_image.mpr ⟨⟨g, hgQ⟩, Finset.mem_univ _, rfl⟩
      have hsub : ({x, (g : Perm α) x} : Finset α) ⊆ qOrb x := by
        intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact h1
        · rw [Finset.mem_singleton.mp hy']; exact h2
      calc 2 = ({x, (g : Perm α) x} : Finset α).card := (Finset.card_pair hgx.symm).symm
        _ ≤ (qOrb x).card := Finset.card_le_card hsub
    have he_pos : 1 ≤ e := by
      rcases e with _ | e
      · simp at he; omega
      · omega
    have he_le3 : e ≤ 3 := by
      by_contra h4
      have hq4_le : q ^ 4 ≤ q ^ e := Nat.pow_le_pow_right (by omega) (by omega)
      have hle_m : (qOrb x).card ≤ m := Finset.card_le_univ _
      omega
    exact ⟨by rw [he]; exact le_trans (by simp) (Nat.pow_le_pow_right (by omega) he_pos),
           by rw [he]; exact Nat.pow_le_pow_right (by omega) he_le3⟩
  have hΩQ_card_lt : Fintype.card ΩQ < Fintype.card B := by
    rw [Fintype.card_coe, hB_fcard]
    have hdisj : Set.PairwiseDisjoint (ΩQ : Set (Finset α)) id := by
      intro O₁ hO₁ O₂ hO₂ hne
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hO₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hO₂
      change _root_.Disjoint (qOrb x₁) (qOrb x₂)
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨g₂, _, hg2⟩ := Finset.mem_image.mp hy2
      apply hne
      ext z
      simp only [qOrb, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨a * g₁⁻¹ * g₂, ?_⟩
        change (a.1 : Perm α) ((g₁.1 : Perm α)⁻¹ ((g₂.1 : Perm α) x₂)) = (a.1 : Perm α) x₁
        rw [hg2]; simp
      · rintro ⟨a, rfl⟩
        refine ⟨a * g₂⁻¹ * g₁, ?_⟩
        change (a.1 : Perm α) ((g₂.1 : Perm α)⁻¹ ((g₁.1 : Perm α) x₁)) = (a.1 : Perm α) x₂
        rw [← hg2]; simp
    have hsum_le : ΩQ.card * q ≤ m := by
      calc
        ΩQ.card * q = ∑ _O ∈ ΩQ, q := by simp
        _ ≤ ∑ O ∈ ΩQ, O.card := Finset.sum_le_sum fun O hO => (hqOrb_bounds O hO).1
        _ = (ΩQ.biUnion id).card := (Finset.card_biUnion hdisj).symm
        _ ≤ m := Finset.card_le_univ _
    have hlt_q3 : ΩQ.card < q ^ 3 := by
      have : ΩQ.card * q < q ^ 3 * q := lt_of_le_of_lt hsum_le (by calc m < q ^ 4 := hm_lt_q4
        _ = q ^ 3 * q := by ring)
      exact Nat.lt_of_mul_lt_mul_right this
    omega
  have hH_image_ΩQ : ∀ (h : H) (O : Finset α), O ∈ ΩQ → O.image (h.1.1 : Perm α) ∈ ΩQ := by
    intro h O hO
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO
    have hx' : (h.1.1 : Perm α) x ∈ Finset.univ \ F := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hmemF
      have hxF := (setStab G F).inv_mem (hH_stabF h) ((h.1.1 : Perm α) x) hmemF
      change (h.1.1 : Perm α)⁻¹ ((h.1.1 : Perm α) x) ∈ F at hxF
      exact (Finset.mem_sdiff.mp hx).2 (by simpa using hxF)
    refine Finset.mem_image.mpr ⟨(h.1.1 : Perm α) x, hx', ?_⟩
    ext y
    simp only [qOrb, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨g, rfl⟩
      have hnorm := hH_norm_Q h.1 h.2
      have hg' : h.1.1⁻¹ * g.1 * h.1.1 ∈ Q := by
        have hinv := (Subgroup.normalizer (Q : Set G)).inv_mem hnorm
        exact (Subgroup.mem_normalizer_iff.mp hinv g.1).mp g.2
      refine ⟨(h.1.1 : Perm α)⁻¹ ((g.1 : Perm α) ((h.1.1 : Perm α) x)),
              ⟨⟨h.1.1⁻¹ * g.1 * h.1.1, hg'⟩, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      have hnorm := hH_norm_Q h.1 h.2
      have hg' : h.1.1 * g.1 * h.1.1⁻¹ ∈ Q :=
        (Subgroup.mem_normalizer_iff.mp hnorm g.1).mp g.2
      refine ⟨⟨h.1.1 * g.1 * h.1.1⁻¹, hg'⟩, ?_⟩
      change (h.1.1 : Perm α) ((g.1 : Perm α) ((h.1.1 : Perm α)⁻¹ ((h.1.1 : Perm α) x))) =
        (h.1.1 : Perm α) ((g.1 : Perm α) x)
      simp
  let ψΩ : H1 →* Perm ΩQ :=
    { toFun := fun h =>
        { toFun := fun O => ⟨O.1.image (h.1.1.1 : Perm α), hH_image_ΩQ h.1 O.1 O.2⟩
          invFun := fun O => ⟨O.1.image ((h.1⁻¹ : H).1.1 : Perm α), hH_image_ΩQ h.1⁻¹ O.1 O.2⟩
          left_inv := fun O => Subtype.ext (by
            ext y; simp only [Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
              change (h.1.1.1 : Perm α)⁻¹ ((h.1.1.1 : Perm α) z) ∈ O.1; simpa using hz
            · intro hy
              exact ⟨(h.1.1.1 : Perm α) y, ⟨y, hy, rfl⟩, by
                change (h.1.1.1 : Perm α)⁻¹ ((h.1.1.1 : Perm α) y) = y; simp⟩)
          right_inv := fun O => Subtype.ext (by
            ext y; simp only [Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
              change (h.1.1.1 : Perm α) ((h.1.1.1 : Perm α)⁻¹ z) ∈ O.1; simpa using hz
            · intro hy
              exact ⟨(h.1.1.1 : Perm α)⁻¹ y, ⟨y, hy, rfl⟩, by simp⟩) }
      map_one' := by
        apply Equiv.Perm.ext; intro O; apply Subtype.ext; ext y; simp
      map_mul' := fun h₁ h₂ => by
        apply Equiv.Perm.ext; intro O; apply Subtype.ext
        change O.1.image ((h₁.1.1.1 : Perm α) * (h₂.1.1.1 : Perm α)) =
          (O.1.image (h₂.1.1.1 : Perm α)).image (h₁.1.1.1 : Perm α)
        rw [Finset.image_image]; rfl }
  have hAlt_H2 : alternatingGroup B ≤ (πB1.comp ψΩ.ker.subtype).range :=
    alternating_le_map_ker (by rw [hB_fcard]; exact ht5) hΩQ_card_lt πB1 hAlt_H1 ψΩ
  -- Call 3: Induction over S : Finset ΩQ to kill action on each Q-orbit O ∈ ΩQ
  let H2 := ψΩ.ker
  let πB2 : H2 →* Perm B := πB1.comp H2.subtype
  have hH2_stabO : ∀ (h : H2) (O : ΩQ), h.1.1.1.1 ∈ setStab G O.1 := by
    intro h O x hx
    have hEq : O.1.image (h.1.1.1.1 : Perm α) = O.1 :=
      congrArg (fun p : Perm ΩQ => (p O).1) h.2
    rw [← hEq]
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
  let ψO_all : ∀ O : ΩQ, H2 →* Perm O.1 := fun O =>
    (restrictPerm G O.1).comp
      { toFun := fun h => ⟨h.1.1.1.1, hH2_stabO h O⟩
        map_one' := Subtype.ext rfl
        map_mul' := fun _ _ => Subtype.ext rfl }
  have hAlt_all : alternatingGroup B ≤ (πB2.comp (⨅ O ∈ (Finset.univ : Finset ΩQ), (ψO_all O).ker).subtype).range :=
    alternating_le_map_iInf_ker (fun O : ΩQ => O.1) (by rw [hB_fcard]; exact ht5) πB2 hAlt_H2 ψO_all Finset.univ
      (fun O _ => by rw [Fintype.card_coe, hB_fcard]; have := (hqOrb_bounds O.1 O.2).2; omega)
  -- Step 5: Extract a 3-cycle in G and invoke Jordan's theorem
  have hB3 : 3 ≤ B.card := by omega
  let eB3 : Fin t ≃ B := (Fintype.equivFinOfCardEq hB_fcard).symm
  let b0 : B := eB3 ⟨0, by omega⟩
  let b1 : B := eB3 ⟨1, by omega⟩
  let b2 : B := eB3 ⟨2, by omega⟩
  have hb01 : b0 ≠ b1 := fun h => by have := congrArg Fin.val (eB3.injective h); simp at this
  have hb02 : b0 ≠ b2 := fun h => by have := congrArg Fin.val (eB3.injective h); simp at this
  have hb12 : b1 ≠ b2 := fun h => by have := congrArg Fin.val (eB3.injective h); simp at this
  let σ3 : Perm B := Equiv.swap b0 b1 * Equiv.swap b0 b2
  have hσ3_cyc : σ3.IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same hb01 hb02 hb12
  obtain ⟨⟨h, hhAll⟩, hπh⟩ := hAlt_all hσ3_cyc.mem_alternatingGroup
  let g : Perm α := (h.1.1.1.1 : Perm α)
  have hgG : g ∈ G := h.1.1.1.1.2
  have hg_eq : g = Equiv.swap b0.1 b1.1 * Equiv.swap b0.1 b2.1 := by
    apply Equiv.Perm.ext; intro x
    by_cases hxB : x ∈ B
    · have hval := congrArg (fun p : Perm B => (p ⟨x, hxB⟩).1) hπh
      change g x = (σ3 ⟨x, hxB⟩).1 at hval
      rw [hval]
      dsimp [σ3]
      by_cases h0 : x = b0.1
      · have h0' : (⟨x, hxB⟩ : B) = b0 := Subtype.ext h0
        rw [h0', h0]
        simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb02.symm hb12.symm,
              Equiv.swap_apply_of_ne_of_ne (fun h => hb02 (Subtype.ext h.symm))
                (fun h => hb12 (Subtype.ext h.symm))]
      · by_cases h1 : x = b1.1
        · have h1' : (⟨x, hxB⟩ : B) = b1 := Subtype.ext h1
          rw [h1', h1]
          simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hb01.symm hb12,
                Equiv.swap_apply_of_ne_of_ne (fun h => hb01 (Subtype.ext h.symm))
                  (fun h => hb12 (Subtype.ext h))]
        · by_cases h2 : x = b2.1
          · have h2' : (⟨x, hxB⟩ : B) = b2 := Subtype.ext h2
            rw [h2', h2]
            simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
          · have h0' : (⟨x, hxB⟩ : B) ≠ b0 := fun e => h0 (congrArg Subtype.val e)
            have h1' : (⟨x, hxB⟩ : B) ≠ b1 := fun e => h1 (congrArg Subtype.val e)
            have h2' : (⟨x, hxB⟩ : B) ≠ b2 := fun e => h2 (congrArg Subtype.val e)
            simp [Equiv.swap_apply_of_ne_of_ne h0 h2, Equiv.swap_apply_of_ne_of_ne h0 h1,
                  Equiv.swap_apply_of_ne_of_ne h0' h2', Equiv.swap_apply_of_ne_of_ne h0' h1']
    · have h0 : x ≠ b0.1 := fun e => hxB (e ▸ b0.2)
      have h1 : x ≠ b1.1 := fun e => hxB (e ▸ b1.2)
      have h2 : x ≠ b2.1 := fun e => hxB (e ▸ b2.2)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0 h2,
          Equiv.swap_apply_of_ne_of_ne h0 h1]
      by_cases hxF : x ∈ F
      · have hxFB : x ∈ FB := Finset.mem_sdiff.mpr ⟨hxF, hxB⟩
        exact congrArg (fun p : Perm FB => (p ⟨x, hxFB⟩).1) h.1.2
      · have hO_mem : qOrb x ∈ ΩQ :=
          Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxF⟩, rfl⟩
        have hhO : h ∈ (ψO_all ⟨qOrb x, hO_mem⟩).ker := by
          have := Subgroup.mem_iInf.mp hhAll ⟨qOrb x, hO_mem⟩
          exact Subgroup.mem_iInf.mp this (Finset.mem_univ _)
        have hxO : x ∈ qOrb x := Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
        exact congrArg (fun p : Perm (qOrb x) => (p ⟨x, hxO⟩).1) hhO
  have hg3 : g.IsThreeCycle := by
    rw [hg_eq]
    exact Equiv.Perm.isThreeCycle_swap_mul_swap_same
      (fun h => hb01 (Subtype.ext h))
      (fun h => hb02 (Subtype.ext h))
      (fun h => hb12 (Subtype.ext h))
  have h2t : IsMultiplyPretransitive G α 2 :=
    isMultiplyPretransitive_of_le' (by omega : 2 ≤ t)
      (by simpa [ENat.card_eq_coe_fintype_card] using (show (t : ENat) ≤ (m : ENat) from by exact_mod_cast ht_le))
  have hprim : IsPreprimitive G α := isPreprimitive_of_is_two_pretransitive h2t
  exact hnalt (Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hg3 hgG)

end Section5

section Section6

private lemma card_subgroups_ge_alternating {α : Type*} [Fintype α] [DecidableEq α]
    (h2 : 2 ≤ Fintype.card α) :
    Nat.card {G : Subgroup (Perm α) // alternatingGroup α ≤ G} ≤ 2 := by
  classical
  have h2alt := two_mul_card_alternating h2
  have hcls : ∀ G : Subgroup (Perm α), alternatingGroup α ≤ G →
      G = alternatingGroup α ∨ G = ⊤ := by
    intro G hle
    by_cases heq : G = alternatingGroup α
    · exact Or.inl heq
    · right
      have hdvd1 : Nat.card (alternatingGroup α) ∣ Nat.card G := Subgroup.card_dvd_of_le hle
      have hdvd2 : Nat.card G ∣ (Fintype.card α).factorial := by
        have h1 := Subgroup.card_subgroup_dvd_card G
        rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α)] at h1
        exact h1
      have hlt : Nat.card (alternatingGroup α) < Nat.card G := by
        rcases eq_or_lt_of_le (Nat.le_of_dvd Nat.card_pos hdvd1) with hcard | hlt
        · exfalso; apply heq; symm
          have hsub : (alternatingGroup α).subgroupOf G = ⊤ := by
            apply Subgroup.eq_top_of_card_eq
            exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans hcard
          apply le_antisymm hle
          intro g hg
          have : (⟨g, hg⟩ : G) ∈ (alternatingGroup α).subgroupOf G := by rw [hsub]; trivial
          exact this
        · exact hlt
      obtain ⟨q, hq⟩ := hdvd1
      obtain ⟨r, hr⟩ := hdvd2
      have hqr : q * r = 2 := by
        have hpos : 0 < Nat.card (alternatingGroup α) := Nat.card_pos
        have : Nat.card (alternatingGroup α) * (q * r) = Nat.card (alternatingGroup α) * 2 := by
          calc
            Nat.card (alternatingGroup α) * (q * r) = (Nat.card (alternatingGroup α) * q) * r := by ring
            _ = Nat.card G * r := by rw [← hq]
            _ = (Fintype.card α).factorial := hr.symm
            _ = 2 * Nat.card (alternatingGroup α) := h2alt.symm
            _ = Nat.card (alternatingGroup α) * 2 := by ring
        exact Nat.eq_of_mul_eq_mul_left hpos this
      have hq2 : q = 2 := by
        have hqge2 : 2 ≤ q := by
          rcases q with _ | _ | q
          · simp at hq
          · rw [Nat.mul_one] at hq; omega
          · omega
        have hr1 : 1 ≤ r := by
          rcases r with _ | r
          · simp at hqr
          · omega
        nlinarith only [hqr, hqge2, hr1]
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_perm, Nat.card_eq_fintype_card (α := α), ← h2alt, hq, hq2, mul_comm]
  let f : {G : Subgroup (Perm α) // alternatingGroup α ≤ G} → Bool := fun G => decide (G.1 = ⊤)
  have hinj : Function.Injective f := by
    intro G₁ G₂ h
    rcases hcls G₁.1 G₁.2 with h1 | h1 <;> rcases hcls G₂.1 G₂.2 with h2' | h2'
    · exact Subtype.ext (h1.trans h2'.symm)
    · exfalso
      have hne : alternatingGroup α ≠ (⊤ : Subgroup (Perm α)) := by
        intro htop
        have hcard : Nat.card (alternatingGroup α) = (Fintype.card α).factorial := by
          rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card (α := α)]
        have : 0 < (Fintype.card α).factorial := Nat.factorial_pos _
        omega
      dsimp [f] at h
      rw [h1, h2', decide_eq_false hne, decide_eq_true rfl] at h
      exact Bool.false_ne_true h
    · exfalso
      have hne : alternatingGroup α ≠ (⊤ : Subgroup (Perm α)) := by
        intro htop
        have hcard : Nat.card (alternatingGroup α) = (Fintype.card α).factorial := by
          rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card (α := α)]
        have : 0 < (Fintype.card α).factorial := Nat.factorial_pos _
        omega
      dsimp [f] at h
      rw [h1, h2', decide_eq_true rfl, decide_eq_false hne] at h
      exact Bool.false_ne_true h.symm
    · exact Subtype.ext (h1.trans h2'.symm)
  have hc := Fintype.card_le_of_injective f hinj
  simpa [Nat.card_eq_fintype_card] using hc

private lemma two_trans_not_three_trans_card_le {β : Type*} [Fintype β] [DecidableEq β]
    {m : ℕ} (hm : 200000 ≤ m) (hm'_ge : m / 2 ≤ Fintype.card β) (hm'_le : Fintype.card β ≤ m)
    (H' : Subgroup (Perm β))
    (h2t : IsMultiplyPretransitive H' β 2) (hn3t : ¬ IsMultiplyPretransitive H' β 3) :
    Nat.card H' ≤ m ^ (32 * (m / R4 m + 1) * L m + 1) := by
  classical
  have ha21 : 21 ≤ R4 m := by
    unfold R4
    have h1 : 447 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
    exact Nat.le_sqrt.mpr (by omega)
  have ha4_le : (R4 m) ^ 4 ≤ m := by
    have h1 : (R4 m) ^ 2 ≤ R2 m := by unfold R4 R2; simpa [sq] using Nat.sqrt_le (Nat.sqrt m)
    have h2 : (R2 m) ^ 2 ≤ m := by unfold R2; simpa [sq] using Nat.sqrt_le m
    calc (R4 m) ^ 4 = ((R4 m) ^ 2) ^ 2 := by ring
      _ ≤ (R2 m) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ m := h2
  have hL_ge18 : 18 ≤ L m := by
    unfold L
    have : 17 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by omega)
    omega
  obtain ⟨x₀⟩ : Nonempty β := Fintype.card_pos_iff.mp (by omega)
  by_cases hstab_prim : IsPreprimitive (stabilizer H' x₀) (SubMulAction.ofStabilizer H' x₀)
  · let γ := SubMulAction.ofStabilizer H' x₀
    let K := stabilizer H' x₀
    have hγ_card : Fintype.card γ = Fintype.card β - 1 := by
      have heq := Fintype.card_congr (Equiv.subtypeEquivRight
        (p := fun x : β => x ∈ SubMulAction.ofStabilizer H' x₀)
        (q := fun x : β => x ≠ x₀) (fun _ => Iff.rfl))
      rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    let ψ : K →* Perm γ :=
      { toFun := fun k =>
          { toFun := fun y => ⟨(k.1 : Perm β) y.1, fun h => y.2 ((k.1 : Perm β).injective (h.trans k.2.symm))⟩
            invFun := fun y => ⟨(k.1 : Perm β)⁻¹ y.1, fun h => y.2 (by
              have := congrArg (k.1 : Perm β) h; simpa [show (k.1 : Perm β) x₀ = x₀ from k.2] using this)⟩
            left_inv := fun y => Subtype.ext (by simp)
            right_inv := fun y => Subtype.ext (by simp) }
        map_one' := by apply Equiv.Perm.ext; intro y; exact Subtype.ext rfl
        map_mul' := fun _ _ => by apply Equiv.Perm.ext; intro y; exact Subtype.ext rfl }
    have hψ_inj : Function.Injective ψ := by
      intro k₁ k₂ heq
      apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro y
      by_cases hy : y = x₀
      · rw [hy]; exact k₁.2.trans k₂.2.symm
      · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨y, hy⟩)
    have hψ_prim : IsPreprimitive ψ.range γ :=
      { exists_smul_eq := fun y₁ y₂ => by
          obtain ⟨k, hk⟩ := hstab_prim.exists_smul_eq y₁ y₂
          exact ⟨⟨ψ k, ⟨k, rfl⟩⟩, hk⟩
        isTrivialBlock_of_isBlock := fun {B} hB => by
          apply hstab_prim.isTrivialBlock_of_isBlock
          intro k₁ k₂ hne
          exact hB (g₁ := ⟨ψ k₁, ⟨k₁, rfl⟩⟩) (g₂ := ⟨ψ k₂, ⟨k₂, rfl⟩⟩) hne }
    have hψ_n2t : ¬ IsMultiplyPretransitive ψ.range γ 2 := by
      intro h2γ
      apply hn3t
      have : IsPretransitive H' β := isPretransitive_of_is_two_pretransitive (h2 := h2t)
      rw [SubMulAction.ofStabilizer.isMultiplyPretransitive (a := x₀)]
      rw [is_two_pretransitive_iff]
      intro a b c d' hab hcd
      obtain ⟨⟨_, k, rfl⟩, hk1, hk2⟩ := (is_two_pretransitive_iff.mp h2γ) hab hcd
      exact ⟨k, hk1, hk2⟩
    have hγ_100 : 100 ≤ Fintype.card γ := by rw [hγ_card]; omega
    have hK_le := uniprimitive_card_le hγ_100 ψ.range hψ_prim hψ_n2t
    have hcard_K : Nat.card K = Nat.card ψ.range :=
      Nat.card_congr (Equiv.ofBijective (fun k => (⟨ψ k, ⟨k, rfl⟩⟩ : ψ.range))
        ⟨fun _ _ h => hψ_inj (congrArg Subtype.val h), fun ⟨_, k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩)
    have hK_idx : K.index ≤ m := by
      let s : (H' ⧸ K) → H' := Quotient.out
      have hinj : Function.Injective (fun q : H' ⧸ K => (s q : Perm β) x₀) := by
        intro q₁ q₂ h
        dsimp only at h
        have hmem : (s q₁)⁻¹ * s q₂ ∈ K := by
          change (s q₁ : Perm β)⁻¹ ((s q₂ : Perm β) x₀) = x₀
          rw [← h]; simp
        simpa [s] using QuotientGroup.eq.mpr hmem
      have hc := Nat.card_le_card_of_injective _ hinj
      rw [← Subgroup.index_eq_card, Nat.card_eq_fintype_card (α := β)] at hc
      exact hc.trans hm'_le
    have hR4_half : R4 m ≤ 2 * R4 (Fintype.card γ) := by
      have hγ_ge_m3 : m / 3 ≤ Fintype.card γ := by rw [hγ_card]; omega
      have hdiv2 : (R4 m + 1) / 2 ≤ R4 (Fintype.card γ) := by
        have hq_le : 2 * ((R4 m + 1) / 2) ≤ R4 m + 1 := Nat.mul_div_le _ 2
        have h4 : ((R4 m + 1) / 2) ^ 4 ≤ m / 3 := by
          have h1 : (2 * ((R4 m + 1) / 2)) ^ 4 ≤ (R4 m + 1) ^ 4 := Nat.pow_le_pow_left hq_le 4
          have h2 : 16 * ((R4 m + 1) / 2) ^ 4 ≤ (R4 m + 1) ^ 4 := by linarith [h1]
          have h3 : 3 * (R4 m + 1) ^ 4 ≤ 16 * (R4 m) ^ 4 := by
            have h21 : 21 ≤ R4 m := ha21
            have hsq : 441 ≤ (R4 m) ^ 2 := by nlinarith only [h21]
            have hcu : 9261 ≤ (R4 m) ^ 3 := by nlinarith only [h21, hsq]
            nlinarith only [h21, hsq, hcu]
          have : 3 * ((R4 m + 1) / 2) ^ 4 ≤ m := by omega
          omega
        have h4' : ((R4 m + 1) / 2) ^ 4 ≤ Fintype.card γ := h4.trans hγ_ge_m3
        unfold R4
        apply Nat.le_sqrt.mpr
        apply Nat.le_sqrt.mpr
        unfold R4 at h4'
        simpa [pow_succ, mul_assoc] using h4'
      omega
    have hdiv_le : Fintype.card γ / R4 (Fintype.card γ) + 1 ≤ 2 * (m / R4 m + 1) := by
      have hγ_le_m : Fintype.card γ ≤ m := by rw [hγ_card]; omega
      have hR4γ_pos : 0 < R4 (Fintype.card γ) := by omega
      have h1 : (Fintype.card γ / R4 (Fintype.card γ)) * R4 (Fintype.card γ) ≤ m :=
        (Nat.div_mul_le_self _ _).trans hγ_le_m
      have h2 : m < (m / R4 m + 1) * R4 m := by
        have hdm := Nat.div_add_mod m (R4 m)
        have hmlt := Nat.mod_lt m (by omega : 0 < R4 m)
        nlinarith only [hdm, hmlt]
      have h3 : (Fintype.card γ / R4 (Fintype.card γ)) * R4 (Fintype.card γ) <
          (2 * (m / R4 m + 1)) * R4 (Fintype.card γ) := by
        calc
          (Fintype.card γ / R4 (Fintype.card γ)) * R4 (Fintype.card γ) ≤ m := h1
          _ < (m / R4 m + 1) * R4 m := h2
          _ ≤ (m / R4 m + 1) * (2 * R4 (Fintype.card γ)) := Nat.mul_le_mul_left _ hR4_half
          _ = (2 * (m / R4 m + 1)) * R4 (Fintype.card γ) := by ring
      have h4 := Nat.lt_of_mul_lt_mul_right h3
      omega
    have hLγ : L (Fintype.card γ) ≤ L m := by
      unfold L; exact Nat.add_le_add_right (Nat.log_mono_right (by rw [hγ_card]; omega)) 1
    have hexp : 16 * (Fintype.card γ / R4 (Fintype.card γ) + 1) * L (Fintype.card γ) ≤
        32 * (m / R4 m + 1) * L m := by
      have h1 : 16 * (Fintype.card γ / R4 (Fintype.card γ) + 1) ≤ 32 * (m / R4 m + 1) := by omega
      exact Nat.mul_le_mul h1 hLγ
    have hlag := Subgroup.index_mul_card K
    calc
      Nat.card H' = K.index * Nat.card K := hlag.symm
      _ ≤ m * (Fintype.card γ) ^ (16 * (Fintype.card γ / R4 (Fintype.card γ) + 1) * L (Fintype.card γ)) := by
            rw [hcard_K]; exact Nat.mul_le_mul hK_idx hK_le
      _ ≤ m * m ^ (16 * (Fintype.card γ / R4 (Fintype.card γ) + 1) * L (Fintype.card γ)) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by rw [hγ_card]; omega) _)
      _ ≤ m * m ^ (32 * (m / R4 m + 1) * L m) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp)
      _ = m ^ (32 * (m / R4 m + 1) * L m + 1) := by rw [pow_succ']
  · have hβ_100 : 100 ≤ Fintype.card β := by omega
    have hφ_le := two_transitive_imprimitive_stab_card_le hβ_100 H' h2t x₀ hstab_prim
    have hR2_le : R2 (Fintype.card β * L (Fintype.card β)) ≤ (m / R4 m + 1) * L m := by
      have hLβ : L (Fintype.card β) ≤ L m := by
        unfold L; exact Nat.add_le_add_right (Nat.log_mono_right hm'_le) 1
      have hm_le_sq : m ≤ (m / R4 m + 1) ^ 2 := by
        have h1 : m < (m / R4 m + 1) * R4 m := by
          have hdm := Nat.div_add_mod m (R4 m)
          have hmlt := Nat.mod_lt m (by omega : 0 < R4 m)
          nlinarith only [hdm, hmlt]
        have h2 : R4 m ≤ m / R4 m + 1 := by
          have hsq : R4 m * R4 m ≤ m := by
            have h2' : (R4 m) ^ 2 ≤ m := by
              have hpos : 1 ≤ R4 m := by omega
              have : (R4 m) ^ 2 ≤ (R4 m) ^ 4 := Nat.pow_le_pow_right hpos (by decide)
              exact this.trans ha4_le
            simpa [sq] using h2'
          have : R4 m ≤ m / R4 m := (Nat.le_div_iff_mul_le (by omega : 0 < R4 m)).mpr hsq
          omega
        have h3 : (m / R4 m + 1) * R4 m ≤ (m / R4 m + 1) * (m / R4 m + 1) :=
          Nat.mul_le_mul_left _ h2
        simpa [sq] using h1.le.trans h3
      have hLm_le_sq : L m ≤ (L m) ^ 2 := by simpa [sq] using Nat.le_mul_self (L m)
      have hprod_le : Fintype.card β * L (Fintype.card β) ≤ ((m / R4 m + 1) * L m) * ((m / R4 m + 1) * L m) := by
        calc
          Fintype.card β * L (Fintype.card β) ≤ m * L m := Nat.mul_le_mul hm'_le hLβ
          _ ≤ (m / R4 m + 1) ^ 2 * (L m) ^ 2 := Nat.mul_le_mul hm_le_sq hLm_le_sq
          _ = ((m / R4 m + 1) * L m) * ((m / R4 m + 1) * L m) := by ring
      by_contra hgt
      have hge1 : (m / R4 m + 1) * L m + 1 ≤ Nat.sqrt (Fintype.card β * L (Fintype.card β)) := by
        unfold R2 at hgt; omega
      have hsq_le := Nat.le_sqrt.mp hge1
      have hstep : ((m / R4 m + 1) * L m + 1) * ((m / R4 m + 1) * L m + 1) =
          ((m / R4 m + 1) * L m) * ((m / R4 m + 1) * L m) + 2 * ((m / R4 m + 1) * L m) + 1 := by ring
      omega
    have hexp : 14 * R2 (Fintype.card β * L (Fintype.card β)) + 2 ≤ 32 * (m / R4 m + 1) * L m + 1 := by
      have h1 : 1 ≤ (m / R4 m + 1) * L m := Nat.mul_pos (Nat.succ_pos _) (by omega)
      nlinarith only [hR2_le, h1]
    calc
      Nat.card H' ≤ (Fintype.card β) ^ (14 * R2 (Fintype.card β * L (Fintype.card β)) + 2) := hφ_le
      _ ≤ m ^ (14 * R2 (Fintype.card β * L (Fintype.card β)) + 2) := Nat.pow_le_pow_left hm'_le _
      _ ≤ m ^ (32 * (m / R4 m + 1) * L m + 1) := Nat.pow_le_pow_right (by omega) hexp

private lemma primitive_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (hm : 200000 ≤ Fintype.card α) (G : Subgroup (Perm α))
    (hprim : IsPreprimitive G α) (hnalt : ¬ alternatingGroup α ≤ G) :
    Nat.card G ≤
      (Fintype.card α) ^ (40 * (Fintype.card α / R4 (Fintype.card α) + 1) * L (Fintype.card α)) := by
  classical
  let m := Fintype.card α
  by_cases h2t : IsMultiplyPretransitive G α 2
  · let T : Finset ℕ := (Finset.range (m + 1)).filter (fun k => IsMultiplyPretransitive G α k)
    have h2T : 2 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h2t⟩
    let t := T.max' ⟨2, h2T⟩
    have ht_mem : t ∈ T := Finset.max'_mem T ⟨2, h2T⟩
    have ht_le : t ≤ m := by
      have := Finset.mem_range.mp (Finset.mem_filter.mp ht_mem).1; omega
    have ht : IsMultiplyPretransitive G α t := (Finset.mem_filter.mp ht_mem).2
    have h2_le_t : 2 ≤ t := Finset.le_max' T 2 h2T
    have ht_max : ∀ k ≤ m, IsMultiplyPretransitive G α k → k ≤ t := fun k hk hkt =>
      Finset.le_max' T k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hkt⟩)
    have ht_ub : t ≤ 10 * (R4 m) ^ 3 :=
      transitivity_degree_le (by omega) G ht_le ht hnalt
    have ha21 : 21 ≤ R4 m := by
      unfold R4
      have h1 : 447 ≤ Nat.sqrt m := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have ha4_le : (R4 m) ^ 4 ≤ m := by
      have h1 : (R4 m) ^ 2 ≤ R2 m := by unfold R4 R2; simpa [sq] using Nat.sqrt_le (Nat.sqrt m)
      have h2 : (R2 m) ^ 2 ≤ m := by unfold R2; simpa [sq] using Nat.sqrt_le m
      calc (R4 m) ^ 4 = ((R4 m) ^ 2) ^ 2 := by ring
        _ ≤ (R2 m) ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ m := h2
    have h2t_lt_m : 2 * t < m := by
      have h1 : 20 * (R4 m) ^ 3 < 21 * (R4 m) ^ 3 := by
        have : 0 < (R4 m) ^ 3 := by positivity
        nlinarith only [this]
      have h2 : 21 * (R4 m) ^ 3 ≤ (R4 m) ^ 4 := by
        calc 21 * (R4 m) ^ 3 ≤ R4 m * (R4 m) ^ 3 := Nat.mul_le_mul_right _ ha21
          _ = (R4 m) ^ 4 := by ring
      omega
    let d := t - 2
    obtain ⟨S, -, hS_card⟩ := Finset.exists_subset_card_eq (show d ≤ (Finset.univ : Finset α).card by
      rw [Finset.card_univ]; dsimp [d, m]; omega)
    let H : Subgroup G := fixingSubgroup G (S : Set α)
    have hH_idx : H.index ≤ m ^ d := by
      let q : Type _ := G ⧸ H
      let s : q → G := Quotient.out
      let f : q → (S → α) := fun x a => (s x : Perm α) a.1
      have hinj : Function.Injective f := by
        intro x y hxy
        have hmem : (s x)⁻¹ * s y ∈ H := by
          intro a
          have ha : (s x : Perm α) a.1 = (s y : Perm α) a.1 := congrFun hxy ⟨a.1, a.2⟩
          change (s x : Perm α)⁻¹ ((s y : Perm α) a.1) = a.1
          rw [← ha]; simp
        have hq : QuotientGroup.mk (s := H) (s x) = QuotientGroup.mk (s := H) (s y) :=
          QuotientGroup.eq.mpr hmem
        simpa [s] using hq
      have hc := Nat.card_le_card_of_injective f hinj
      rw [← Subgroup.index_eq_card, Nat.card_eq_fintype_card (α := S → α),
          Fintype.card_fun, Fintype.card_coe, hS_card] at hc
      exact hc
    let β := SubMulAction.ofFixingSubgroup G (S : Set α)
    have hβ_card : Fintype.card β = m - d := by
      have heq := Fintype.card_congr (Equiv.subtypeEquivRight
        (p := fun x : α => x ∈ SubMulAction.ofFixingSubgroup G (S : Set α))
        (q := fun x : α => x ∉ S) (fun _ => Iff.rfl))
      rw [heq, Fintype.card_subtype_compl, Fintype.card_subtype, Finset.filter_mem_eq_inter,
          Finset.univ_inter, hS_card]
    let φ : H →* Perm β :=
      { toFun := fun h =>
          { toFun := fun x => ⟨(h.1 : Perm α) x.1, by
              intro hxS
              have hfix : (h.1 : Perm α) ((h.1 : Perm α) x.1) = (h.1 : Perm α) x.1 := h.2 ⟨_, hxS⟩
              exact x.2 ((h.1 : Perm α).injective hfix ▸ hxS)⟩
            invFun := fun x => ⟨(h.1 : Perm α)⁻¹ x.1, by
              intro hxS
              have hfix : (h.1 : Perm α) ((h.1 : Perm α)⁻¹ x.1) = (h.1 : Perm α)⁻¹ x.1 := h.2 ⟨_, hxS⟩
              simp at hfix
              exact x.2 (hfix.symm ▸ hxS)⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        map_one' := by apply Equiv.Perm.ext; intro x; exact Subtype.ext rfl
        map_mul' := fun _ _ => by apply Equiv.Perm.ext; intro x; exact Subtype.ext rfl }
    have hφ_inj : Function.Injective φ := by
      intro h₁ h₂ heq
      apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; intro x
      by_cases hxS : x ∈ S
      · exact (h₁.2 ⟨x, hxS⟩).trans (h₂.2 ⟨x, hxS⟩).symm
      · exact congrArg Subtype.val (Equiv.Perm.ext_iff.mp heq ⟨x, hxS⟩)
    have hcard_H : Nat.card H = Nat.card φ.range :=
      Nat.card_congr (Equiv.ofBijective (fun h => (⟨φ h, ⟨h, rfl⟩⟩ : φ.range))
        ⟨fun _ _ h => hφ_inj (congrArg Subtype.val h), fun ⟨_, h, hh⟩ => ⟨h, Subtype.ext hh⟩⟩)
    have ht_d2 : IsMultiplyPretransitive G α (d + 2) := by
      rwa [show d + 2 = t by dsimp [d]; omega]
    have hH_2t : IsMultiplyPretransitive H β 2 :=
      SubMulAction.ofFixingSubgroup.isMultiplyPretransitive G (S : Set α)
        (by rw [Set.ncard_coe_finset, hS_card])
    have hφ_2t : IsMultiplyPretransitive φ.range β 2 := by
      rw [is_two_pretransitive_iff]
      intro a b c d' hab hcd
      obtain ⟨h, hh1, hh2⟩ := (is_two_pretransitive_iff.mp hH_2t) hab hcd
      exact ⟨⟨φ h, ⟨h, rfl⟩⟩, hh1, hh2⟩
    have hφ_n3t : ¬ IsMultiplyPretransitive φ.range β 3 := by
      intro h3t
      have ht1 : IsMultiplyPretransitive G α (t + 1) := by
        rw [isMultiplyPretransitive_iff]
        intro f₁ f₂
        let eS : Fin d ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
        have hd_le_t : d ≤ t := by dsimp [d]; omega
        have hdt : IsMultiplyPretransitive G α d :=
          isMultiplyPretransitive_of_le' hd_le_t
            (by simpa [ENat.card_eq_coe_fintype_card] using (show (t : ENat) ≤ (m : ENat) from by exact_mod_cast ht_le))
        let emb1 : Fin d ↪ α := ⟨fun i => f₁ ⟨i.1, by omega⟩, fun i j h => by
          have := congrArg Fin.val (f₁.injective h); dsimp only at this; exact Fin.ext this⟩
        let emb2 : Fin d ↪ α := ⟨fun i => f₂ ⟨i.1, by omega⟩, fun i j h => by
          have := congrArg Fin.val (f₂.injective h); dsimp only at this; exact Fin.ext this⟩
        let embS : Fin d ↪ α := ⟨fun i => (eS i).1, fun i j h => eS.injective (Subtype.ext h)⟩
        obtain ⟨g₁, hg₁⟩ := hdt.exists_smul_eq emb1 embS
        obtain ⟨g₂, hg₂⟩ := hdt.exists_smul_eq emb2 embS
        have hg₁_eq : ∀ i : Fin d, (g₁ : Perm α) (f₁ ⟨i.1, by omega⟩) = (eS i).1 := fun i =>
          congrFun (congrArg DFunLike.coe hg₁) i
        have hg₂_eq : ∀ i : Fin d, (g₂ : Perm α) (f₂ ⟨i.1, by omega⟩) = (eS i).1 := fun i =>
          congrFun (congrArg DFunLike.coe hg₂) i
        have hnotS1 : ∀ j : Fin 3, (g₁ : Perm α) (f₁ ⟨d + j.1, by dsimp [d]; omega⟩) ∉ S := by
          intro j hmem
          let i := eS.symm ⟨_, hmem⟩
          have hi := hg₁_eq i
          have heq_f : f₁ ⟨i.1, by omega⟩ = f₁ ⟨d + j.1, by dsimp [d]; omega⟩ :=
            (g₁ : Perm α).injective (hi.trans (congrArg Subtype.val (eS.apply_symm_apply _)))
          have := congrArg Fin.val (f₁.injective heq_f)
          dsimp only at this; omega
        have hnotS2 : ∀ j : Fin 3, (g₂ : Perm α) (f₂ ⟨d + j.1, by dsimp [d]; omega⟩) ∉ S := by
          intro j hmem
          let i := eS.symm ⟨_, hmem⟩
          have hi := hg₂_eq i
          have heq_f : f₂ ⟨i.1, by omega⟩ = f₂ ⟨d + j.1, by dsimp [d]; omega⟩ :=
            (g₂ : Perm α).injective (hi.trans (congrArg Subtype.val (eS.apply_symm_apply _)))
          have := congrArg Fin.val (f₂.injective heq_f)
          dsimp only at this; omega
        let e1 : Fin 3 ↪ β :=
          ⟨fun j => ⟨(g₁ : Perm α) (f₁ ⟨d + j.1, by dsimp [d]; omega⟩), hnotS1 j⟩,
           fun j₁ j₂ h => Fin.ext (by
             have := congrArg Fin.val (f₁.injective ((g₁ : Perm α).injective (congrArg Subtype.val h)))
             dsimp only at this; omega)⟩
        let e2 : Fin 3 ↪ β :=
          ⟨fun j => ⟨(g₂ : Perm α) (f₂ ⟨d + j.1, by dsimp [d]; omega⟩), hnotS2 j⟩,
           fun j₁ j₂ h => Fin.ext (by
             have := congrArg Fin.val (f₂.injective ((g₂ : Perm α).injective (congrArg Subtype.val h)))
             dsimp only at this; omega)⟩
        obtain ⟨⟨_, h, rfl⟩, hh⟩ := h3t.exists_smul_eq e1 e2
        refine ⟨g₂⁻¹ * h.1 * g₁, ?_⟩
        ext k
        change (g₂ : Perm α)⁻¹ ((h.1 : Perm α) ((g₁ : Perm α) (f₁ k))) = f₂ k
        by_cases hk : k.1 < d
        · have hk1 : (⟨k.1, by omega⟩ : Fin (t + 1)) = k := Fin.ext rfl
          rw [← hk1, hg₁_eq ⟨k.1, hk⟩]
          have hfix : (h.1 : Perm α) (eS ⟨k.1, hk⟩).1 = (eS ⟨k.1, hk⟩).1 := h.2 (eS ⟨k.1, hk⟩)
          rw [hfix, ← hg₂_eq ⟨k.1, hk⟩]; simp
        · let j : Fin 3 := ⟨k.1 - d, by dsimp [d]; omega⟩
          have hkj : (⟨d + j.1, by dsimp [d]; omega⟩ : Fin (t + 1)) = k := Fin.ext (by dsimp [j]; omega)
          have hact := congrArg Subtype.val (congrFun (congrArg DFunLike.coe hh) j)
          change (h.1 : Perm α) ((g₁ : Perm α) (f₁ ⟨d + j.1, _⟩)) = (g₂ : Perm α) (f₂ ⟨d + j.1, _⟩) at hact
          rw [← hkj, hact]; simp
      have := ht_max (t + 1) (by omega) ht1
      omega
    have hm'_ge : m / 2 ≤ Fintype.card β := by rw [hβ_card]; dsimp [d]; omega
    have hm'_le : Fintype.card β ≤ m := by rw [hβ_card]; omega
    have hL_ge18 : 18 ≤ L m := by
      unfold L
      have : 17 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by decide) (by dsimp [m]; omega)
      omega
    have hd_le_ratio : d + 1 ≤ 10 * (m / R4 m) := by
      have ha3_le : (R4 m) ^ 3 ≤ m / R4 m := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < R4 m)]
        simpa [pow_succ] using ha4_le
      dsimp [d]; omega
    have hcard_φ_le : Nat.card φ.range ≤ m ^ (32 * (m / R4 m + 1) * L m + 1) :=
      two_trans_not_three_trans_card_le (by dsimp [m]; omega) hm'_ge hm'_le φ.range hφ_2t hφ_n3t
    have hlagG := Subgroup.index_mul_card H
    have htotal_exp : d + (32 * (m / R4 m + 1) * L m + 1) ≤ 40 * (m / R4 m + 1) * L m := by
      have h1 : 10 * (m / R4 m) ≤ 8 * (m / R4 m + 1) * L m := by
        calc
          10 * (m / R4 m) ≤ 10 * (m / R4 m + 1) := by omega
          _ ≤ (8 * L m) * (m / R4 m + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = 8 * (m / R4 m + 1) * L m := by ring
      have h2 : 8 * (m / R4 m + 1) * L m + 32 * (m / R4 m + 1) * L m = 40 * (m / R4 m + 1) * L m := by ring
      omega
    calc
      Nat.card G = H.index * Nat.card H := hlagG.symm
      _ ≤ m ^ d * m ^ (32 * (m / R4 m + 1) * L m + 1) := by
            rw [hcard_H]; exact Nat.mul_le_mul hH_idx hcard_φ_le
      _ = m ^ (d + (32 * (m / R4 m + 1) * L m + 1)) := (pow_add _ _ _).symm
      _ ≤ m ^ (40 * (m / R4 m + 1) * L m) := Nat.pow_le_pow_right (by omega) htotal_exp
  · have huni := uniprimitive_card_le (by omega) G hprim h2t
    have hexp : 16 * (Fintype.card α / R4 (Fintype.card α) + 1) * L (Fintype.card α) ≤
        40 * (Fintype.card α / R4 (Fintype.card α) + 1) * L (Fintype.card α) :=
      Nat.mul_le_mul_right _ (by omega)
    exact huni.trans (Nat.pow_le_pow_right (by omega) hexp)

private lemma exists_two_gen_alternating {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ g₁ g₂ : Perm (Fin p), Subgroup.closure ({g₁, g₂} : Set (Perm (Fin p))) = alternatingGroup (Fin p) := by
  let x0 : Fin p := ⟨0, by omega⟩
  let x1 : Fin p := ⟨1, by omega⟩
  let x2 : Fin p := ⟨2, by omega⟩
  have h01 : x0 ≠ x1 := fun h => by have := congrArg Fin.val h; simp [x0, x1] at this
  have h02 : x0 ≠ x2 := fun h => by have := congrArg Fin.val h; simp [x0, x2] at this
  have h12 : x1 ≠ x2 := fun h => by have := congrArg Fin.val h; simp [x1, x2] at this
  let g₁ : Perm (Fin p) := Equiv.swap x0 x1 * Equiv.swap x0 x2
  let g₂ : Perm (Fin p) := finRotate p
  have hg₁3 : g₁.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same h01 h02 h12
  have hg₂_alt : g₂ ∈ alternatingGroup (Fin p) := by
    change Equiv.Perm.sign (finRotate p) = 1
    rw [sign_finRotate]
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd
      · omega
      · exact hodd
    have heven : Even (p - 1) := Nat.even_iff.mpr (by omega)
    exact heven.neg_one_pow
  refine ⟨g₁, g₂, le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact hg₁3.mem_alternatingGroup
    · exact hg₂_alt
  · let H := Subgroup.closure ({g₁, g₂} : Set (Perm (Fin p)))
    have htrans : IsPretransitive H (Fin p) := by
      constructor
      intro a b
      obtain ⟨_, -, hcyc⟩ := isCycle_finRotate_of_le (by omega : 2 ≤ p)
      have hsupp := support_finRotate_of_le (by omega : 2 ≤ p)
      have ha : g₂ a ≠ a := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ a)
      have hb : g₂ b ≠ b := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ b)
      obtain ⟨k, hk⟩ := (hcyc ha).symm.trans (hcyc hb)
      have hg₂H : g₂ ∈ H := Subgroup.subset_closure (Or.inr rfl)
      exact ⟨⟨g₂ ^ k, H.zpow_mem hg₂H k⟩, hk⟩
    have hprim : IsPreprimitive H (Fin p) :=
      IsPreprimitive.of_prime_card (by simpa [Nat.card_eq_fintype_card] using hp)
    exact Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hg₁3
      (Subgroup.subset_closure (Or.inl rfl))

private lemma exists_two_gen_top {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∃ g₁ g₂ : Perm (Fin p), Subgroup.closure ({g₁, g₂} : Set (Perm (Fin p))) = ⊤ := by
  have : NeZero p := ⟨by omega⟩
  let x0 : Fin p := ⟨0, by omega⟩
  let x1 : Fin p := ⟨1, by omega⟩
  let x2 : Fin p := ⟨2, by omega⟩
  have h01 : x0 ≠ x1 := fun h => by have := congrArg Fin.val h; simp [x0, x1] at this
  have h02 : x0 ≠ x2 := fun h => by have := congrArg Fin.val h; simp [x0, x2] at this
  have h12 : x1 ≠ x2 := fun h => by have := congrArg Fin.val h; simp [x1, x2] at this
  let g₁ : Perm (Fin p) := Equiv.swap x0 x1
  let g₂ : Perm (Fin p) := finRotate p
  refine ⟨g₁, g₂, ?_⟩
  let H := Subgroup.closure ({g₁, g₂} : Set (Perm (Fin p)))
  have hg₁H : g₁ ∈ H := Subgroup.subset_closure (Or.inl rfl)
  have hg₂H : g₂ ∈ H := Subgroup.subset_closure (Or.inr rfl)
  have hconj : g₂ * g₁ * g₂⁻¹ = Equiv.swap x1 x2 := by
    have h1 : g₂ x0 = x1 := by
      dsimp [g₂]; rw [finRotate_apply]; exact Fin.ext (by
        rw [Fin.val_add]; change (0 + 1 % p) % p = 1
        rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt (by omega : 0 + 1 < p)])
    have h2 : g₂ x1 = x2 := by
      dsimp [g₂]; rw [finRotate_apply]; exact Fin.ext (by
        rw [Fin.val_add]; change (1 + 1 % p) % p = 2
        rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt (by omega : 1 + 1 < p)])
    have h1' : g₂.symm x1 = x0 := g₂.symm_apply_eq.mpr h1.symm
    have h2' : g₂.symm x2 = x1 := g₂.symm_apply_eq.mpr h2.symm
    apply Equiv.Perm.ext; intro y
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    by_cases hy1 : y = x1
    · rw [hy1]; change g₂ (if g₂.symm x1 = x0 then x1 else if g₂.symm x1 = x1 then x0 else g₂.symm x1) = Equiv.swap x1 x2 x1
      rw [h1', if_pos rfl, h2, Equiv.swap_apply_left]
    · by_cases hy2 : y = x2
      · rw [hy2]; change g₂ (if g₂.symm x2 = x0 then x1 else if g₂.symm x2 = x1 then x0 else g₂.symm x2) = Equiv.swap x1 x2 x2
        rw [h2', if_neg h01.symm, if_pos rfl, h1, Equiv.swap_apply_right]
      · have hne0 : g₂⁻¹ y ≠ x0 := fun e => hy1 (by rw [← h1, ← e]; simp)
        have hne1 : g₂⁻¹ y ≠ x1 := fun e => hy2 (by rw [← h2, ← e]; simp)
        rw [if_neg hne0, if_neg hne1]; simp [Equiv.swap_apply_of_ne_of_ne hy1 hy2]
  have h3_mem : Equiv.swap x1 x0 * Equiv.swap x1 x2 ∈ H := by
    rw [Equiv.swap_comm x1 x0, ← hconj]
    exact H.mul_mem hg₁H (H.mul_mem (H.mul_mem hg₂H hg₁H) (H.inv_mem hg₂H))
  have h3_cyc : (Equiv.swap x1 x0 * Equiv.swap x1 x2).IsThreeCycle :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same h01.symm h12 h02
  have htrans : IsPretransitive H (Fin p) := by
    constructor; intro a b
    obtain ⟨_, -, hcyc⟩ := isCycle_finRotate_of_le (by omega : 2 ≤ p)
    have hsupp := support_finRotate_of_le (by omega : 2 ≤ p)
    have ha : g₂ a ≠ a := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ a)
    have hb : g₂ b ≠ b := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ b)
    obtain ⟨k, hk⟩ := (hcyc ha).symm.trans (hcyc hb)
    exact ⟨⟨g₂ ^ k, H.zpow_mem hg₂H k⟩, hk⟩
  have hprim : IsPreprimitive H (Fin p) :=
    IsPreprimitive.of_prime_card (by simpa [Nat.card_eq_fintype_card] using hp)
  have halt_le : alternatingGroup (Fin p) ≤ H :=
    Equiv.Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim h3_cyc h3_mem
  have hnot_alt : g₁ ∉ alternatingGroup (Fin p) := by
    change Equiv.Perm.sign (Equiv.swap x0 x1) ≠ 1
    rw [Equiv.Perm.sign_swap h01]
    decide
  have hcard_lt : Nat.card (alternatingGroup (Fin p)) < Nat.card H := by
    rcases eq_or_lt_of_le (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le halt_le)) with heq | hlt
    · exfalso
      have htop : (alternatingGroup (Fin p)).subgroupOf H = ⊤ :=
        Subgroup.eq_top_of_card_eq _
          ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe halt_le).toEquiv).trans heq)
      have : (⟨g₁, hg₁H⟩ : H) ∈ (alternatingGroup (Fin p)).subgroupOf H := by rw [htop]; trivial
      exact hnot_alt this
    · exact hlt
  have h2alt := two_mul_card_alternating (β := Fin p) (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h2alt
  have hdvd1 := Subgroup.card_dvd_of_le halt_le
  have hdvd2 : Nat.card H ∣ p.factorial := by
    have h1 := Subgroup.card_subgroup_dvd_card H
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin] at h1
    exact h1
  obtain ⟨q, hq⟩ := hdvd1
  obtain ⟨r, hr⟩ := hdvd2
  have hqr : q * r = 2 := by
    have hpos : 0 < Nat.card (alternatingGroup (Fin p)) := Nat.card_pos
    have : Nat.card (alternatingGroup (Fin p)) * (q * r) = Nat.card (alternatingGroup (Fin p)) * 2 := by
      calc
        Nat.card (alternatingGroup (Fin p)) * (q * r) = (Nat.card (alternatingGroup (Fin p)) * q) * r := by ring
        _ = Nat.card H * r := by rw [← hq]
        _ = p.factorial := hr.symm
        _ = 2 * Nat.card (alternatingGroup (Fin p)) := h2alt.symm
        _ = Nat.card (alternatingGroup (Fin p)) * 2 := by ring
    exact Nat.eq_of_mul_eq_mul_left hpos this
  have hq2 : q = 2 := by
    have hqge2 : 2 ≤ q := by
      rcases q with _ | _ | q
      · simp at hq; have : 0 < Nat.card H := Nat.card_pos; omega
      · rw [Nat.mul_one] at hq; omega
      · omega
    have hr1 : 1 ≤ r := by
      rcases r with _ | r
      · simp at hqr
      · omega
    nlinarith only [hqr, hqge2, hr1]
  apply Subgroup.eq_top_of_card_eq
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin, ← h2alt, hq, hq2, mul_comm]

private lemma card_shift_invariant_le (p : ℕ) (hp : 1 ≤ p) :
    Nat.card {N : AddSubgroup (Fin p → ZMod 2) // ∀ v ∈ N, shiftVec p v ∈ N} ≤ 2 ^ p := by
  classical
  have : NeZero p := ⟨by omega⟩
  let rshift (v : Fin p → ZMod 2) : Fin p → ZMod 2 := fun i => v ((finRotate p).symm i)
  have hrshift_mem : ∀ (N : AddSubgroup (Fin p → ZMod 2)), (∀ v ∈ N, shiftVec p v ∈ N) →
      ∀ v ∈ N, rshift v ∈ N := by
    intro N hN v hv
    have hpow : ∀ k : ℕ, (fun i => v ((finRotate p ^ k) i)) ∈ N := by
      intro k
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        have := hN _ ih
        have heq : shiftVec p (fun i => v ((finRotate p ^ k) i)) =
            fun i => v ((finRotate p ^ (k + 1)) i) := by
          funext i; simp [shiftVec, pow_succ]
        rwa [heq] at this
    have hrot_inv : ∀ i : Fin p, (finRotate p ^ (p - 1)) i = (finRotate p).symm i := by
      have hpow_add : ∀ (k : ℕ) (i : Fin p), (finRotate p ^ k) i = i + Fin.ofNat p k := by
        intro k
        induction k with
        | zero => intro i; simp
        | succ k ih =>
          intro i
          rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply, add_assoc]
          congr 1
          apply Fin.ext
          rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat]
          simp [Nat.add_mod]
      intro i
      apply (finRotate p).injective
      rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ', show p - 1 + 1 = p by omega,
          hpow_add p i]
      have hp0 : Fin.ofNat p p = 0 := Fin.ext (by simp)
      rw [hp0, add_zero]
    have heq : rshift v = fun i => v ((finRotate p ^ (p - 1)) i) := by
      funext i; simp [rshift, hrot_inv i]
    rw [heq]; exact hpow (p - 1)
  have hrshift_iter : ∀ (k : ℕ) (v : Fin p → ZMod 2) (i : Fin p),
      k ≤ i.1 → (rshift^[k] v) i = v ⟨i.1 - k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro v i _; simp
    | succ k ih =>
      intro v i hki
      rw [Function.iterate_succ_apply']
      change (rshift^[k] v) ((finRotate p).symm i) = v ⟨i.1 - (k + 1), by omega⟩
      have hi0 : i ≠ 0 := fun h => by rw [h] at hki; simp at hki
      have hval : ((finRotate p).symm i).1 = i.1 - 1 := coe_finRotate_symm_of_ne_zero hi0
      rw [ih v ((finRotate p).symm i) (by omega)]
      congr 1; exact Fin.ext (by dsimp; omega)
  have hne_nz : ∀ (v : Fin p → ZMod 2), v ≠ 0 →
      (Finset.univ.filter (fun i : Fin p => v i ≠ 0)).Nonempty := by
    intro v hv
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hv; funext i
    by_contra hne
    have : i ∈ (Finset.univ.filter (fun i : Fin p => v i ≠ 0)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [h] at this; exact Finset.notMem_empty _ this
  let lastNZ (v : Fin p → ZMod 2) (hv : v ≠ 0) : Fin p :=
    (Finset.univ.filter (fun i : Fin p => v i ≠ 0)).max' (hne_nz v hv)
  have hlast_ne : ∀ (v : Fin p → ZMod 2) (hv : v ≠ 0), v (lastNZ v hv) = 1 := by
    intro v hv
    have hmem := Finset.max'_mem (Finset.univ.filter (fun i : Fin p => v i ≠ 0)) (hne_nz v hv)
    have hne : v (lastNZ v hv) ≠ 0 := (Finset.mem_filter.mp hmem).2
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 (v (lastNZ v hv)) with h0 | h1
    · exact (hne h0).elim
    · exact h1
  have hlast_zero : ∀ (v : Fin p → ZMod 2) (hv : v ≠ 0) (i : Fin p),
      (lastNZ v hv).1 < i.1 → v i = 0 := by
    intro v hv i hlt
    by_contra hne
    have hle := Finset.le_max' (Finset.univ.filter (fun i : Fin p => v i ≠ 0)) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    change i.1 ≤ (lastNZ v hv).1 at hle
    omega
  have hkey : ∀ (N : AddSubgroup (Fin p → ZMod 2)), (∀ v ∈ N, shiftVec p v ∈ N) →
      ∀ (v : Fin p → ZMod 2) (hv : v ≠ 0), v ∈ N →
      (∀ w ∈ N, (hw : w ≠ 0) → (lastNZ v hv).1 ≤ (lastNZ w hw).1) →
      N = AddSubgroup.closure {u | ∃ k : ℕ, k < p - (lastNZ v hv).1 ∧ rshift^[k] v = u} := by
    intro N hN v hv hvN hv_min
    let d := (lastNZ v hv).1
    let M := AddSubgroup.closure {u | ∃ k : ℕ, k < p - d ∧ rshift^[k] v = u}
    have hMN : M ≤ N := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨k, _, rfl⟩
      have hiter : ∀ n : ℕ, rshift^[n] v ∈ N := by
        intro n; induction n with
        | zero => exact hvN
        | succ n ih => rw [Function.iterate_succ_apply']; exact hrshift_mem N hN _ ih
      exact hiter k
    apply le_antisymm _ hMN
    suffices ∀ m : ℕ, ∀ w ∈ N, (∀ (hw : w ≠ 0), (lastNZ w hw).1 < m) → w ∈ M from
      fun w hwN => this p w hwN (fun hw => (lastNZ w hw).isLt)
    intro m
    induction m with
    | zero =>
      intro w _ hlt
      by_cases hw : w = 0
      · rw [hw]; exact M.zero_mem
      · exfalso; have := hlt hw; omega
    | succ m ih =>
      intro w hwN hlt
      by_cases hw : w = 0
      · rw [hw]; exact M.zero_mem
      · by_cases hm : (lastNZ w hw).1 < m
        · exact ih w hwN (fun hw' => by
            have : lastNZ w hw' = lastNZ w hw := rfl
            omega)
        · have hjm : (lastNZ w hw).1 = m := by have := hlt hw; omega
          have hdm : d ≤ m := by rw [← hjm]; exact hv_min w hwN hw
          have hm_lt : m < p := by rw [← hjm]; exact (lastNZ w hw).isLt
          let k := m - d
          let u := rshift^[k] v
          have huM : u ∈ M := AddSubgroup.subset_closure ⟨k, by dsimp [k]; omega, rfl⟩
          have huN : u ∈ N := hMN huM
          let w' := w + u
          have hw'N : w' ∈ N := N.add_mem hwN huN
          have hw'_lt : ∀ (hw' : w' ≠ 0), (lastNZ w' hw').1 < m := by
            intro hw'ne
            by_contra hge
            let hidx := lastNZ w' hw'ne
            have h1 : w' hidx = 1 := hlast_ne w' hw'ne
            by_cases heq : hidx.1 = m
            · have hidx_eq : hidx = lastNZ w hw := Fin.ext (heq.trans hjm.symm)
              have hw1 : w hidx = 1 := hidx_eq ▸ hlast_ne w hw
              have hu1 : u hidx = 1 := by
                dsimp [u]
                rw [hrshift_iter k v hidx (by dsimp [k]; omega)]
                have hfin : (⟨hidx.1 - k, by omega⟩ : Fin p) = lastNZ v hv :=
                  Fin.ext (by dsimp [k, d]; omega)
                rw [hfin]; exact hlast_ne v hv
              have hsum : w' hidx = 0 := by
                change w hidx + u hidx = 0
                rw [hw1, hu1]; decide
              rw [hsum] at h1; exact zero_ne_one h1
            · have hgt : m < hidx.1 := by dsimp [hidx] at heq ⊢; omega
              have hw0 : w hidx = 0 := hlast_zero w hw hidx (by omega)
              have hu0 : u hidx = 0 := by
                dsimp [u]
                rw [hrshift_iter k v hidx (by dsimp [k]; omega)]
                exact hlast_zero v hv ⟨hidx.1 - k, by omega⟩ (by dsimp [k, d]; omega)
              have hsum : w' hidx = 0 := by
                change w hidx + u hidx = 0
                rw [hw0, hu0]; decide
              rw [hsum] at h1; exact zero_ne_one h1
          have hw'M : w' ∈ M := ih w' hw'N hw'_lt
          have hw_eq : w = w' + u := by
            funext i; change w i = w i + u i + u i
            have hz2 : ∀ z : ZMod 2, z + z = 0 := by decide
            rw [add_assoc, hz2, add_zero]
          rw [hw_eq]
          exact M.add_mem hw'M huM
  -- Construct injective map to (Fin p → ZMod 2)
  have hex_rep : ∀ N : {N : AddSubgroup (Fin p → ZMod 2) // ∀ v ∈ N, shiftVec p v ∈ N},
      ∃ v : Fin p → ZMod 2,
        (N.1 = ⊥ ∧ v = 0) ∨
        (∃ hv : v ≠ 0, v ∈ N.1 ∧ ∀ w ∈ N.1, (hw : w ≠ 0) → (lastNZ v hv).1 ≤ (lastNZ w hw).1) := by
    intro N
    by_cases hbot : N.1 = ⊥
    · exact ⟨0, Or.inl ⟨hbot, rfl⟩⟩
    · let S : Finset (Fin p → ZMod 2) := Finset.univ.filter (fun w => w ∈ N.1 ∧ w ≠ 0)
      have hSne : S.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hbot; apply le_antisymm _ bot_le
        intro w hw; by_contra hne
        have : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, hne⟩
        rw [h] at this; exact Finset.notMem_empty _ this
      obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S
        (fun w => if hw : w ≠ 0 then (lastNZ w hw).1 else p) hSne
      have hvN : v ∈ N.1 := (Finset.mem_filter.mp hvS).2.1
      have hvne : v ≠ 0 := (Finset.mem_filter.mp hvS).2.2
      refine ⟨v, Or.inr ⟨hvne, hvN, ?_⟩⟩
      intro w hwN hwne
      have hle := hvmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwN, hwne⟩)
      simpa [hvne, hwne] using hle
  choose rep hrep using hex_rep
  have hinj : Function.Injective rep := by
    intro N₁ N₂ heq
    apply Subtype.ext
    rcases hrep N₁ with ⟨h1bot, h1v⟩ | ⟨hv1, hv1N, hv1min⟩ <;>
      rcases hrep N₂ with ⟨h2bot, h2v⟩ | ⟨hv2, hv2N, hv2min⟩
    · exact h1bot.trans h2bot.symm
    · exfalso; exact hv2 (heq.symm.trans h1v)
    · exfalso; exact hv1 (heq.trans h2v)
    · have h1 := hkey N₁.1 N₁.2 (rep N₁) hv1 hv1N hv1min
      have h2 := hkey N₂.1 N₂.2 (rep N₂) hv2 hv2N hv2min
      have hlast_eq : lastNZ (rep N₁) hv1 = lastNZ (rep N₂) hv2 := by
        dsimp only [lastNZ]
        congr 1; ext i; simp [heq]
      rw [h1, h2, hlast_eq, heq]
  have hc := Fintype.card_le_of_injective rep hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin] using hc

private lemma wreath2_snd_eq {p : ℕ} (σ : wreath2 p) (i : Fin p) (b : ZMod 2) :
    (σ.1 (i, b)).2 = b + (σ.1 (i, 0)).2 := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 b with rfl | rfl
  · simp
  · have hne : (σ.1 (i, 1)).2 ≠ (σ.1 (i, 0)).2 := by
      intro h2
      have hpair : σ.1 (i, 1) = σ.1 (i, 0) := Prod.ext (σ.2 i 1) h2
      exact one_ne_zero (congrArg Prod.snd (σ.1.injective hpair))
    rcases hz2 (σ.1 (i, 0)).2 with h0 | h0 <;> rcases hz2 (σ.1 (i, 1)).2 with h1 | h1
    · exact (hne (h1.trans h0.symm)).elim
    · rw [h0, h1]; decide
    · rw [h0, h1]; decide
    · exact (hne (h1.trans h0.symm)).elim

private lemma wreath2_ext_of_proj_snd {p : ℕ} {σ τ : wreath2 p}
    (hp : wreath2Proj p σ = wreath2Proj p τ)
    (hs : ∀ i : Fin p, (σ.1 (i, 0)).2 = (τ.1 (i, 0)).2) : σ = τ := by
  apply Subtype.ext; apply Equiv.Perm.ext; rintro ⟨i, b⟩
  apply Prod.ext
  · calc
      (σ.1 (i, b)).1 = (σ.1 (i, 0)).1 := σ.2 i b
      _ = (wreath2Proj p σ) i := rfl
      _ = (wreath2Proj p τ) i := by rw [hp]
      _ = (τ.1 (i, 0)).1 := rfl
      _ = (τ.1 (i, b)).1 := (τ.2 i b).symm
  · rw [wreath2_snd_eq σ i b, wreath2_snd_eq τ i b, hs i]

private lemma wreath2KerVec_one {p : ℕ} : wreath2KerVec p 1 = 0 := by
  funext i; rfl

private lemma wreath2KerVec_mul {p : ℕ} (σ τ : (wreath2Proj p).ker) :
    wreath2KerVec p (σ * τ) = wreath2KerVec p σ + wreath2KerVec p τ := by
  funext i
  change (σ.1.1 (τ.1.1 (i, 0))).2 = (σ.1.1 (i, 0)).2 + (τ.1.1 (i, 0)).2
  have h1 : (τ.1.1 (i, 0)).1 = i := congrFun (congrArg DFunLike.coe τ.2) i
  have hpair : τ.1.1 (i, 0) = (i, (τ.1.1 (i, 0)).2) := Prod.ext h1 rfl
  rw [hpair, wreath2_snd_eq σ.1 i _, add_comm]

private lemma wreath2KerVec_inv {p : ℕ} (σ : (wreath2Proj p).ker) :
    wreath2KerVec p σ⁻¹ = -wreath2KerVec p σ := by
  have h := wreath2KerVec_mul σ⁻¹ σ
  rw [inv_mul_cancel, wreath2KerVec_one] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma wreath2KerVec_conj_rotate {p : ℕ} {g : wreath2 p}
    (hg : wreath2Proj p g = finRotate p) (σ : (wreath2Proj p).ker) :
    wreath2KerVec p ⟨g⁻¹ * σ.1 * g, by
      show wreath2Proj p (g⁻¹ * σ.1 * g) = 1
      have hσ1 : wreath2Proj p σ.1 = 1 := σ.2
      rw [map_mul, map_mul, map_inv, hσ1, mul_one, inv_mul_cancel]⟩ =
      shiftVec p (wreath2KerVec p σ) := by
  funext i
  change (g.1⁻¹ (σ.1.1 (g.1 (i, 0)))).2 = (σ.1.1 (finRotate p i, 0)).2
  have hgi1 : (g.1 (i, 0)).1 = finRotate p i := congrFun (congrArg DFunLike.coe hg) i
  let c := (g.1 (i, 0)).2
  let j := finRotate p i
  have hgi : g.1 (i, 0) = (j, c) := Prod.ext hgi1 rfl
  have hσj1 : (σ.1.1 (j, c)).1 = j := by
    rw [σ.1.2 j c]; exact congrFun (congrArg DFunLike.coe σ.2) j
  have hσj2 : (σ.1.1 (j, c)).2 = c + (σ.1.1 (j, 0)).2 := wreath2_snd_eq σ.1 j c
  have hσ_eq : σ.1.1 (g.1 (i, 0)) = (j, c + (σ.1.1 (j, 0)).2) := by
    rw [hgi]; exact Prod.ext hσj1 hσj2
  have hg_img : g.1 (i, (σ.1.1 (j, 0)).2) = (j, c + (σ.1.1 (j, 0)).2) := by
    apply Prod.ext
    · rw [g.2 i _]; exact hgi1
    · rw [wreath2_snd_eq g i _, add_comm]
  rw [hσ_eq, ← hg_img]
  simp [j]

private lemma card_wreath2_fiber_le {p d : ℕ} (hp : 1 ≤ p)
    (P : Subgroup (Perm (Fin p)) → Prop)
    (hgen : ∀ H : Subgroup (Perm (Fin p)), P H →
      ∃ γ : Fin d → Perm (Fin p), Subgroup.closure (Set.range γ) = H) :
    Nat.card {G' : Subgroup (wreath2 p) //
        finRotate p ∈ G'.map (wreath2Proj p) ∧ P (G'.map (wreath2Proj p))} ≤
      Nat.card {H : Subgroup (Perm (Fin p)) // P H} * 2 ^ (p * (d + 1)) := by
  classical
  let T := {G' : Subgroup (wreath2 p) //
    finRotate p ∈ G'.map (wreath2Proj p) ∧ P (G'.map (wreath2Proj p))}
  let Hs := {H : Subgroup (Perm (Fin p)) // P H}
  let Ns := {N : AddSubgroup (Fin p → ZMod 2) // ∀ v ∈ N, shiftVec p v ∈ N}
  choose γ hγ using hgen
  have hdata : ∀ G' : T,
      ∃ (N : Ns) (flips : Fin d → Fin p → ZMod 2),
        (∀ σ : (wreath2Proj p).ker, σ.1 ∈ G'.1 ↔ wreath2KerVec p σ ∈ N.1) ∧
        (∀ j : Fin d, ∃ g ∈ G'.1,
          wreath2Proj p g = γ (G'.1.map (wreath2Proj p)) G'.2.2 j ∧
          (∀ i : Fin p, (g.1 (i, 0)).2 = flips j i)) := by
    intro G'
    let H := G'.1.map (wreath2Proj p)
    let N0 : AddSubgroup (Fin p → ZMod 2) :=
      { carrier := {v | ∃ σ : (wreath2Proj p).ker, σ.1 ∈ G'.1 ∧ wreath2KerVec p σ = v}
        zero_mem' := ⟨1, G'.1.one_mem, wreath2KerVec_one⟩
        add_mem' := by
          rintro _ _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, rfl⟩
          exact ⟨σ * τ, G'.1.mul_mem hσ hτ, wreath2KerVec_mul σ τ⟩
        neg_mem' := by
          rintro _ ⟨σ, hσ, rfl⟩
          exact ⟨σ⁻¹, G'.1.inv_mem hσ, wreath2KerVec_inv σ⟩ }
    have hN0_shift : ∀ v ∈ N0, shiftVec p v ∈ N0 := by
      rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨g, hgG', hg_rot⟩ := G'.2.1
      refine ⟨⟨g⁻¹ * σ.1 * g, by
        show wreath2Proj p (g⁻¹ * σ.1 * g) = 1
        have hσ1 : wreath2Proj p σ.1 = 1 := σ.2
        rw [map_mul, map_mul, map_inv, hσ1, mul_one, inv_mul_cancel]⟩,
        G'.1.mul_mem (G'.1.mul_mem (G'.1.inv_mem hgG') hσ) hgG',
        wreath2KerVec_conj_rotate hg_rot σ⟩
    have hN0_iff : ∀ σ : (wreath2Proj p).ker, σ.1 ∈ G'.1 ↔ wreath2KerVec p σ ∈ N0 := by
      intro σ
      constructor
      · intro h; exact ⟨σ, h, rfl⟩
      · rintro ⟨τ, hτ, heq⟩
        have hστ : σ = τ := Subtype.ext (wreath2_ext_of_proj_snd (σ.2.trans τ.2.symm)
          (fun i => (congrFun heq i).symm))
        rwa [hστ]
    have hlift : ∀ j : Fin d, ∃ g ∈ G'.1, wreath2Proj p g = γ H G'.2.2 j := by
      intro j
      have hmem : γ H G'.2.2 j ∈ Subgroup.closure (Set.range (γ H G'.2.2)) :=
        Subgroup.subset_closure ⟨j, rfl⟩
      rwa [hγ H G'.2.2] at hmem
    choose g hgG' hgProj using hlift
    refine ⟨⟨N0, hN0_shift⟩, fun j i => ((g j).1 (i, 0)).2, hN0_iff,
      fun j => ⟨g j, hgG' j, hgProj j, fun _ => rfl⟩⟩
  choose Nmap flips hNmap hflips using hdata
  let enc : T → Hs × Ns × (Fin d → Fin p → ZMod 2) :=
    fun G' => (⟨G'.1.map (wreath2Proj p), G'.2.2⟩, Nmap G', flips G')
  have henc_inj : Function.Injective enc := by
    intro G₁ G₂ heq
    have hH : G₁.1.map (wreath2Proj p) = G₂.1.map (wreath2Proj p) :=
      congrArg (fun x => x.1.1) heq
    have hN : Nmap G₁ = Nmap G₂ := congrArg (fun x => x.2.1) heq
    have hF : flips G₁ = flips G₂ := congrArg (fun x => x.2.2) heq
    have hle : ∀ (A B : T),
        A.1.map (wreath2Proj p) = B.1.map (wreath2Proj p) →
        Nmap A = Nmap B → flips A = flips B → A.1 ≤ B.1 := by
      intro A B hHAB hNAB hFAB
      have hgen_in_B : ∀ j : Fin d, ∃ g ∈ A.1, g ∈ B.1 ∧
          wreath2Proj p g = γ (A.1.map (wreath2Proj p)) A.2.2 j := by
        intro j
        obtain ⟨gA, hgA, hpA, hfA⟩ := hflips A j
        obtain ⟨gB, hgB, hpB, hfB⟩ := hflips B j
        have hγeq : γ (A.1.map (wreath2Proj p)) A.2.2 j = γ (B.1.map (wreath2Proj p)) B.2.2 j := by
          congr 1
        have hgeq : gA = gB := wreath2_ext_of_proj_snd (hpA.trans (hγeq.trans hpB.symm))
          (fun i => (hfA i).trans ((congrFun (congrFun hFAB j) i).trans (hfB i).symm))
        exact ⟨gA, hgA, hgeq ▸ hgB, hpA⟩
      choose gAB hgA hgB hgP using hgen_in_B
      let K : Subgroup (wreath2 p) := Subgroup.closure (Set.range gAB)
      have hKA : K ≤ A.1 := (Subgroup.closure_le A.1).mpr (by rintro _ ⟨j, rfl⟩; exact hgA j)
      have hKB : K ≤ B.1 := (Subgroup.closure_le B.1).mpr (by rintro _ ⟨j, rfl⟩; exact hgB j)
      have hKproj : A.1.map (wreath2Proj p) ≤ K.map (wreath2Proj p) := by
        rw [← hγ (A.1.map (wreath2Proj p)) A.2.2, Subgroup.closure_le]
        rintro _ ⟨j, rfl⟩
        exact ⟨gAB j, Subgroup.subset_closure ⟨j, rfl⟩, hgP j⟩
      intro x hxA
      have hx_img : wreath2Proj p x ∈ K.map (wreath2Proj p) := hKproj ⟨x, hxA, rfl⟩
      obtain ⟨k, hkK, hkP⟩ := hx_img
      let σ : (wreath2Proj p).ker := ⟨x * k⁻¹, by
        show wreath2Proj p (x * k⁻¹) = 1
        rw [map_mul, map_inv, hkP, mul_inv_cancel]⟩
      have hσA : σ.1 ∈ A.1 := A.1.mul_mem hxA (A.1.inv_mem (hKA hkK))
      have hσN : wreath2KerVec p σ ∈ (Nmap B).1 := by
        rw [← hNAB]; exact (hNmap A σ).mp hσA
      have hσB : σ.1 ∈ B.1 := (hNmap B σ).mpr hσN
      have hx_eq : x = σ.1 * k := by dsimp [σ]; group
      rw [hx_eq]
      exact B.1.mul_mem hσB (hKB hkK)
    exact Subtype.ext (le_antisymm (hle G₁ G₂ hH hN hF) (hle G₂ G₁ hH.symm hN.symm hF.symm))
  have hc := Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      ZMod.card, Fintype.card_fin, Fintype.card_fin] at hc
  rw [Nat.card_eq_fintype_card (α := T), Nat.card_eq_fintype_card (α := Hs)]
  have hNs : Fintype.card Ns ≤ 2 ^ p := by
    rw [← Nat.card_eq_fintype_card]; exact card_shift_invariant_le p hp
  calc
    Fintype.card T ≤ Fintype.card Hs * (Fintype.card Ns * (2 ^ p) ^ d) := hc
    _ ≤ Fintype.card Hs * (2 ^ p * (2 ^ p) ^ d) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hNs)
    _ = Fintype.card Hs * 2 ^ (p * (d + 1)) := by
          rw [← pow_mul, ← pow_add, mul_add, mul_one, add_comm]

private lemma card_wreath2_with_rotate_le {p : ℕ} (hp : p.Prime) (hp_big : 200000 ≤ p) :
    Nat.card {G' : Subgroup (wreath2 p) // finRotate p ∈ G'.map (wreath2Proj p)} ≤
      2 * 2 ^ (3 * p) +
        (p.factorial) ^ (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p))) *
          2 ^ (p * (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p)) + 1)) := by
  classical
  let d₁ := Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p))
  let P₁ (H : Subgroup (Perm (Fin p))) : Prop := alternatingGroup (Fin p) ≤ H
  let P₂ (H : Subgroup (Perm (Fin p))) : Prop := IsPreprimitive H (Fin p) ∧ ¬ alternatingGroup (Fin p) ≤ H
  have hpart : ∀ G' : Subgroup (wreath2 p), finRotate p ∈ G'.map (wreath2Proj p) →
      P₁ (G'.map (wreath2Proj p)) ∨ P₂ (G'.map (wreath2Proj p)) := by
    intro G' hrot
    by_cases hA : alternatingGroup (Fin p) ≤ G'.map (wreath2Proj p)
    · exact Or.inl hA
    · right
      refine ⟨?_, hA⟩
      let H := G'.map (wreath2Proj p)
      have htrans : IsPretransitive H (Fin p) := by
        constructor; intro a b
        obtain ⟨_, -, hcyc⟩ := isCycle_finRotate_of_le (by omega : 2 ≤ p)
        have hsupp := support_finRotate_of_le (by omega : 2 ≤ p)
        have ha : finRotate p a ≠ a := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ a)
        have hb : finRotate p b ≠ b := Equiv.Perm.mem_support.mp (by rw [hsupp]; exact Finset.mem_univ b)
        obtain ⟨k, hk⟩ := (hcyc ha).symm.trans (hcyc hb)
        exact ⟨⟨finRotate p ^ k, H.zpow_mem hrot k⟩, hk⟩
      exact IsPreprimitive.of_prime_card (by simpa [Nat.card_eq_fintype_card] using hp)
  have h1 : Nat.card {G' : Subgroup (wreath2 p) // finRotate p ∈ G'.map (wreath2Proj p) ∧ P₁ (G'.map (wreath2Proj p))} ≤
      2 * 2 ^ (3 * p) := by
    have hgen1 : ∀ H : Subgroup (Perm (Fin p)), P₁ H →
        ∃ γ : Fin 2 → Perm (Fin p), Subgroup.closure (Set.range γ) = H := by
      intro H hH
      have h2alt := two_mul_card_alternating (β := Fin p) (by rw [Fintype.card_fin]; omega)
      rw [Fintype.card_fin] at h2alt
      by_cases heq : H = alternatingGroup (Fin p)
      · obtain ⟨g₁, g₂, hcl⟩ := exists_two_gen_alternating hp (by omega)
        refine ⟨![g₁, g₂], ?_⟩
        rw [heq, ← hcl]; congr 1; ext x; simp; tauto
      · have htop : H = ⊤ := by
          have hdvd1 := Subgroup.card_dvd_of_le hH
          have hdvd2 : Nat.card H ∣ p.factorial := by
            have h := Subgroup.card_subgroup_dvd_card H
            rwa [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin] at h
          have hlt : Nat.card (alternatingGroup (Fin p)) < Nat.card H := by
            rcases eq_or_lt_of_le (Nat.le_of_dvd Nat.card_pos hdvd1) with hc | hlt
            · exfalso; apply heq; symm
              have hs : (alternatingGroup (Fin p)).subgroupOf H = ⊤ :=
                Subgroup.eq_top_of_card_eq _
                  ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hH).toEquiv).trans hc)
              exact le_antisymm hH fun g hg => by
                have : (⟨g, hg⟩ : H) ∈ (alternatingGroup (Fin p)).subgroupOf H := by rw [hs]; trivial
                exact this
            · exact hlt
          obtain ⟨q, hq⟩ := hdvd1
          obtain ⟨r, hr⟩ := hdvd2
          have hqr : q * r = 2 := by
            have hpos : 0 < Nat.card (alternatingGroup (Fin p)) := Nat.card_pos
            have : Nat.card (alternatingGroup (Fin p)) * (q * r) = Nat.card (alternatingGroup (Fin p)) * 2 := by
              calc
                Nat.card (alternatingGroup (Fin p)) * (q * r) = (Nat.card (alternatingGroup (Fin p)) * q) * r := by ring
                _ = Nat.card H * r := by rw [← hq]
                _ = p.factorial := hr.symm
                _ = 2 * Nat.card (alternatingGroup (Fin p)) := h2alt.symm
                _ = Nat.card (alternatingGroup (Fin p)) * 2 := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos this
          have hq2 : q = 2 := by
            have hqge2 : 2 ≤ q := by
              rcases q with _ | _ | q
              · simp at hq
              · rw [Nat.mul_one] at hq; omega
              · omega
            have hr1 : 1 ≤ r := by
              rcases r with _ | r
              · simp at hqr
              · omega
            nlinarith only [hqr, hqge2, hr1]
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin, ← h2alt, hq, hq2, mul_comm]
        obtain ⟨g₁, g₂, hcl⟩ := exists_two_gen_top hp (by omega)
        refine ⟨![g₁, g₂], ?_⟩
        rw [htop, ← hcl]; congr 1; ext x; simp; tauto
    have hfib := card_wreath2_fiber_le (d := 2) (by omega) P₁ hgen1
    have hA2 : Nat.card {H : Subgroup (Perm (Fin p)) // P₁ H} ≤ 2 :=
      card_subgroups_ge_alternating (by rw [Fintype.card_fin]; omega)
    calc
      _ ≤ Nat.card {H : Subgroup (Perm (Fin p)) // P₁ H} * 2 ^ (p * (2 + 1)) := hfib
      _ ≤ 2 * 2 ^ (p * (2 + 1)) := Nat.mul_le_mul_right _ hA2
      _ = 2 * 2 ^ (3 * p) := by ring_nf
  have h2 : Nat.card {G' : Subgroup (wreath2 p) // finRotate p ∈ G'.map (wreath2Proj p) ∧ P₂ (G'.map (wreath2Proj p))} ≤
      (p.factorial) ^ d₁ * 2 ^ (p * (d₁ + 1)) := by
    have hcard_P₂ : ∀ H : Subgroup (Perm (Fin p)), P₂ H →
        Nat.card H ≤ p ^ (40 * (p / R4 p + 1) * L p) := by
      intro H ⟨hprim, hnalt⟩
      simpa [Fintype.card_fin] using primitive_card_le (by rw [Fintype.card_fin]; omega) H hprim hnalt
    have hgen2 : ∀ H : Subgroup (Perm (Fin p)), P₂ H →
        ∃ γ : Fin d₁ → Perm (Fin p), Subgroup.closure (Set.range γ) = H := by
      intro H hPH
      obtain ⟨S, hScard, hScl⟩ := exists_generating_finset_card_le H
      have hle : S.card ≤ d₁ := hScard.trans (Nat.log_mono_right (hcard_P₂ H hPH))
      let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let γ : Fin d₁ → Perm (Fin p) := fun i => if hi : i.1 < S.card then (e ⟨i.1, hi⟩).1 else 1
      refine ⟨γ, le_antisymm ?_ ?_⟩
      · rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        dsimp [γ]; split_ifs with hi
        · rw [← hScl]; exact Subgroup.subset_closure (e ⟨i.1, hi⟩).2
        · exact H.one_mem
      · rw [← hScl, Subgroup.closure_le]
        intro x hx
        let j := e.symm ⟨x, hx⟩
        have hj : j.1 < d₁ := lt_of_lt_of_le j.isLt hle
        refine Subgroup.subset_closure ⟨⟨j.1, hj⟩, ?_⟩
        dsimp [γ]; rw [if_pos j.isLt]
        exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    have hfib := card_wreath2_fiber_le (d := d₁) (by omega) P₂ hgen2
    have hcnt := card_subgroups_le_of_card_le P₂ (p ^ (40 * (p / R4 p + 1) * L p)) hcard_P₂
    rw [Fintype.card_perm, Fintype.card_fin] at hcnt
    exact hfib.trans (Nat.mul_le_mul_right _ hcnt)
  let SAll := {G' : Subgroup (wreath2 p) // finRotate p ∈ G'.map (wreath2Proj p)}
  let S1 := {G' : Subgroup (wreath2 p) // finRotate p ∈ G'.map (wreath2Proj p) ∧ P₁ (G'.map (wreath2Proj p))}
  let S2 := {G' : Subgroup (wreath2 p) // finRotate p ∈ G'.map (wreath2Proj p) ∧ P₂ (G'.map (wreath2Proj p))}
  let splitF : SAll → S1 ⊕ S2 := fun G' =>
    if h : P₁ (G'.1.map (wreath2Proj p)) then Sum.inl ⟨G'.1, G'.2, h⟩
    else Sum.inr ⟨G'.1, G'.2, (hpart G'.1 G'.2).resolve_left h⟩
  have hsplit_inj : Function.Injective splitF := by
    intro G₁ G₂ heq
    dsimp [splitF] at heq
    by_cases h1 : P₁ (G₁.1.map (wreath2Proj p)) <;> by_cases h2 : P₁ (G₂.1.map (wreath2Proj p))
    · simp only [dif_pos h1, dif_pos h2] at heq
      exact Subtype.ext (congrArg (fun x : S1 => x.1) (Sum.inl.inj heq))
    · simp only [dif_pos h1, dif_neg h2] at heq; cases heq
    · simp only [dif_neg h1, dif_pos h2] at heq; cases heq
    · simp only [dif_neg h1, dif_neg h2] at heq
      exact Subtype.ext (congrArg (fun x : S2 => x.1) (Sum.inr.inj heq))
  have hc := Fintype.card_le_of_injective splitF hsplit_inj
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card (α := SAll),
      ← Nat.card_eq_fintype_card (α := S1), ← Nat.card_eq_fintype_card (α := S2)] at hc
  exact hc.trans (Nat.add_le_add h1 h2)

private lemma card_caseB_le {p : ℕ} (hp : p.Prime) (hp_big : 200000 ≤ p) :
    Nat.card {G : Subgroup (Perm (Fin (2 * p))) //
        IsPretransitive G (Fin (2 * p)) ∧ ∃ B : Set (Fin (2 * p)), IsBlock G B ∧ B.ncard = 2} ≤
      (2 * p).factorial *
        (2 * 2 ^ (3 * p) +
          (p.factorial) ^ (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p))) *
            2 ^ (p * (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p)) + 1))) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨by omega⟩
  let T := {G : Subgroup (Perm (Fin (2 * p))) //
    IsPretransitive G (Fin (2 * p)) ∧ ∃ B : Set (Fin (2 * p)), IsBlock G B ∧ B.ncard = 2}
  let W := {G' : Subgroup (wreath2 p) // finRotate p ∈ G'.map (wreath2Proj p)}
  have hconj_ex : ∀ G : T, ∃ (e : Fin (2 * p) ≃ Fin p × ZMod 2) (G' : W),
      G.1 = (G'.1.map (wreath2 p).subtype).map (permCongrMul e).symm.toMonoidHom := by
    intro G
    obtain ⟨hGtrans, B, hBblk, hBcard⟩ := G.2
    let Bfin : Finset (Fin (2 * p)) := B.toFinset
    have hBfin_card : Bfin.card = 2 := by
      rw [← Set.ncard_eq_toFinset_card' B]; exact hBcard
    let ℬ : Finset (Finset (Fin (2 * p))) :=
      Finset.univ.image (fun g : G.1 => Bfin.image (g : Perm (Fin (2 * p))))
    have hℬ_card2 : ∀ C ∈ ℬ, C.card = 2 := by
      intro C hC
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hC
      rw [Finset.card_image_of_injective _ (g : Perm (Fin (2 * p))).injective, hBfin_card]
    have hℬ_disj : Set.PairwiseDisjoint (ℬ : Set (Finset (Fin (2 * p)))) id := by
      intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨g₁, _, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨g₂, _, rfl⟩ := Finset.mem_image.mp hC₂
      change _root_.Disjoint _ _
      have hset_ne : g₁ • B ≠ g₂ • B := by
        intro heq; apply hne
        ext x
        have : x ∈ g₁ • B ↔ x ∈ g₂ • B := by rw [heq]
        simpa [Bfin, Set.mem_smul_set, Subgroup.smul_def, Equiv.Perm.smul_def] using this
      have hdj := hBblk hset_ne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 : x ∈ g₁ • B := by simpa [Bfin, Set.mem_smul_set, Subgroup.smul_def, Equiv.Perm.smul_def] using hx1
      have h2 : x ∈ g₂ • B := by simpa [Bfin, Set.mem_smul_set, Subgroup.smul_def, Equiv.Perm.smul_def] using hx2
      exact Set.disjoint_left.mp hdj h1 h2
    have hℬ_cover : ℬ.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      obtain ⟨b₀, hb₀⟩ : Bfin.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨g, hg⟩ := hGtrans.exists_smul_eq b₀ x
      exact ⟨Bfin.image (g : Perm (Fin (2 * p))),
        Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩,
        Finset.mem_image.mpr ⟨b₀, hb₀, hg⟩⟩
    have hℬ_card : ℬ.card = p := by
      have hsum : ℬ.card * 2 = 2 * p := by
        calc
          ℬ.card * 2 = ∑ _C ∈ ℬ, 2 := by simp
          _ = ∑ C ∈ ℬ, C.card := Finset.sum_congr rfl fun C hC => (hℬ_card2 C hC).symm
          _ = (ℬ.biUnion id).card := (Finset.card_biUnion hℬ_disj).symm
          _ = 2 * p := by rw [hℬ_cover, Finset.card_univ, Fintype.card_fin]
      omega
    have hG_img_ℬ : ∀ (g : G.1) (C : Finset (Fin (2 * p))), C ∈ ℬ →
        C.image (g : Perm (Fin (2 * p))) ∈ ℬ := by
      intro g C hC
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hC
      refine Finset.mem_image.mpr ⟨g * h, Finset.mem_univ _, ?_⟩
      rw [Finset.image_image]; rfl
    let ψ : G.1 →* Perm ℬ :=
      { toFun := fun g =>
          { toFun := fun C => ⟨C.1.image (g : Perm (Fin (2 * p))), hG_img_ℬ g C.1 C.2⟩
            invFun := fun C => ⟨C.1.image ((g⁻¹ : G.1) : Perm (Fin (2 * p))), hG_img_ℬ g⁻¹ C.1 C.2⟩
            left_inv := fun C => Subtype.ext (by
              ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
                change (g : Perm (Fin (2 * p)))⁻¹ ((g : Perm (Fin (2 * p))) z) ∈ C.1; simpa using hz
              · intro hy; exact ⟨(g : Perm (Fin (2 * p))) y, ⟨y, hy, rfl⟩, by simp⟩)
            right_inv := fun C => Subtype.ext (by
              ext y; simp only [Finset.mem_image]
              constructor
              · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
                change (g : Perm (Fin (2 * p))) ((g : Perm (Fin (2 * p)))⁻¹ z) ∈ C.1; simpa using hz
              · intro hy; exact ⟨(g : Perm (Fin (2 * p)))⁻¹ y, ⟨y, hy, rfl⟩, by simp⟩) }
        map_one' := by apply Equiv.Perm.ext; intro C; apply Subtype.ext; ext y; simp
        map_mul' := fun g₁ g₂ => by
          apply Equiv.Perm.ext; intro C; apply Subtype.ext
          change C.1.image ((g₁ : Perm (Fin (2 * p))) * (g₂ : Perm (Fin (2 * p)))) =
            (C.1.image (g₂ : Perm (Fin (2 * p)))).image (g₁ : Perm (Fin (2 * p)))
          rw [Finset.image_image]; rfl }
    let C₀ : ℬ := ⟨Bfin, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by simp⟩⟩
    have hψ_orb_univ : Finset.univ.image (fun g : G.1 => ψ g C₀) = Finset.univ := by
      ext C
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      obtain ⟨g, _, hg⟩ := Finset.mem_image.mp C.2
      exact ⟨g, Subtype.ext hg⟩
    have hp_dvd_ψ : p ∣ Nat.card ψ.range := by
      let φr : ψ.range →* Perm ℬ := Subgroup.subtype ψ.range
      have horb : Finset.univ.image (fun σ : ψ.range => φr σ C₀) = Finset.univ := by
        ext C
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        have : C ∈ Finset.univ.image (fun g : G.1 => ψ g C₀) := by rw [hψ_orb_univ]; exact Finset.mem_univ _
        obtain ⟨g, _, hg⟩ := Finset.mem_image.mp this
        exact ⟨⟨ψ g, ⟨g, rfl⟩⟩, hg⟩
      have hdvd := card_image_orbit_dvd φr C₀
      rw [horb, Finset.card_univ, Fintype.card_coe, hℬ_card, ← Nat.card_eq_fintype_card] at hdvd
      exact hdvd
    obtain ⟨c, hc_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_ψ
    have hc_pow_p : (c.1 : Perm ℬ) ^ p = 1 := by
      have h1 : c ^ p = 1 := by
        have h0 := pow_orderOf_eq_one c
        rw [hc_ord] at h0
        exact h0
      exact congrArg Subtype.val h1
    have hc_ne1 : (c.1 : Perm ℬ) ≠ 1 := by
      intro h1
      have hc1 : c = 1 := Subtype.ext h1
      rw [hc1, orderOf_one] at hc_ord
      omega
    have hc_no_fix : ∀ C : ℬ, c.1 C ≠ C := by
      intro C hfix
      have horb_size : ∀ D : ℬ, (Finset.univ.image (fun k : ZMod p => (c.1 ^ k.val) D)).card = 1 := by
        intro D
        let cpow : Multiplicative (ZMod p) →* Perm ℬ :=
          { toFun := fun k => c.1 ^ (Multiplicative.toAdd k).val
            map_one' := by simp
            map_mul' := fun k₁ k₂ => by
              change c.1 ^ ((Multiplicative.toAdd k₁ + Multiplicative.toAdd k₂).val) =
                c.1 ^ (Multiplicative.toAdd k₁).val * c.1 ^ (Multiplicative.toAdd k₂).val
              rw [← pow_add, ZMod.val_add]
              have hdm := Nat.div_add_mod ((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) p
              have hmod : c.1 ^ ((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) =
                  c.1 ^ (p * (((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) / p) +
                    ((Multiplicative.toAdd k₁).val + (Multiplicative.toAdd k₂).val) % p) := by rw [hdm]
              rw [hmod, pow_add, pow_mul, hc_pow_p, one_pow, one_mul] }
        have hdvd := card_image_orbit_dvd cpow D
        rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card] at hdvd
        rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
        · rw [show Finset.univ.image (fun k : ZMod p => (c.1 ^ k.val) D) =
              Finset.univ.image (fun k : Multiplicative (ZMod p) => cpow k D) by
            ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            exact ⟨fun ⟨k, hk⟩ => ⟨Multiplicative.ofAdd k, hk⟩,
                   fun ⟨k, hk⟩ => ⟨Multiplicative.toAdd k, hk⟩⟩]
          exact h1
        · exfalso
          have hC_not : C ∉ Finset.univ.image (fun k : Multiplicative (ZMod p) => cpow k D) := by
            intro hmem
            obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
            have hD_eq_C : D = C := by
              have hcfix : ∀ n : ℕ, (c.1 ^ n) C = C := by
                intro n; induction n with
                | zero => rfl
                | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
              have := congrArg (fun x => (c.1 ^ (p - (Multiplicative.toAdd k).val)) x) hk
              dsimp [cpow] at this
              rw [← Equiv.Perm.mul_apply, ← pow_add,
                  show p - (Multiplicative.toAdd k).val + (Multiplicative.toAdd k).val = p by
                    have := ZMod.val_lt (Multiplicative.toAdd k); omega,
                  hc_pow_p, hcfix] at this
              simpa using this
            have horb1 : (Finset.univ.image (fun k : Multiplicative (ZMod p) => cpow k D)).card ≤ 1 := by
              have hsub : Finset.univ.image (fun k : Multiplicative (ZMod p) => cpow k D) ⊆ {C} := by
                intro y hy; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hy
                rw [hD_eq_C]
                have hcfix : ∀ n : ℕ, (c.1 ^ n) C = C := by
                  intro n; induction n with
                  | zero => rfl
                  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
                exact Finset.mem_singleton.mpr (hcfix _)
              exact (Finset.card_le_card hsub).trans (by simp)
            omega
          have hlt : (Finset.univ.image (fun k : Multiplicative (ZMod p) => cpow k D)).card < p := by
            have hss : Finset.univ.image (fun k : Multiplicative (ZMod p) => cpow k D) ⊂ Finset.univ :=
              Finset.ssubset_univ_iff.mpr (fun hu => hC_not (hu ▸ Finset.mem_univ C))
            have := Finset.card_lt_card hss
            rwa [Finset.card_univ, Fintype.card_coe, hℬ_card] at this
          omega
      apply hc_ne1; apply Equiv.Perm.ext; intro D
      have h1 := horb_size D
      have h0_in : D ∈ Finset.univ.image (fun k : ZMod p => (c.1 ^ k.val) D) :=
        Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
      have h1_in : c.1 D ∈ Finset.univ.image (fun k : ZMod p => (c.1 ^ k.val) D) :=
        Finset.mem_image.mpr ⟨1, Finset.mem_univ _, by
          rw [ZMod.val_one]; simp⟩
      exact Finset.card_le_one.mp (le_of_eq h1) _ h1_in _ h0_in
    have hc_inj : Function.Injective (fun i : Fin p => (c.1 ^ i.1) C₀) := by
      intro i₁ i₂ heq
      dsimp only at heq
      by_contra hne
      have hne' : i₁.1 ≠ i₂.1 := fun h => hne (Fin.ext h)
      have hfix_k : ∃ k : ℕ, 0 < k ∧ k < p ∧ (c.1 ^ k) C₀ = C₀ := by
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · refine ⟨i₂.1 - i₁.1, by omega, by omega, ?_⟩
          have h1 : (c.1 ^ i₁.1) ((c.1 ^ (i₂.1 - i₁.1)) C₀) = (c.1 ^ i₁.1) C₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show i₁.1 + (i₂.1 - i₁.1) = i₂.1 by omega, heq]
          exact (c.1 ^ i₁.1).injective h1
        · refine ⟨i₁.1 - i₂.1, by omega, by omega, ?_⟩
          have h1 : (c.1 ^ i₂.1) ((c.1 ^ (i₁.1 - i₂.1)) C₀) = (c.1 ^ i₂.1) C₀ := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, show i₂.1 + (i₁.1 - i₂.1) = i₁.1 by omega, heq]
          exact (c.1 ^ i₂.1).injective h1
      obtain ⟨k, hk0, hkp, hkfix⟩ := hfix_k
      have hk0_z : (k : ZMod p) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt hk0 hkp
      let u : ℕ := ((k : ZMod p)⁻¹).val
      have hu : (k * u) % p = 1 := by
        have h1 : ((k * u : ℕ) : ZMod p) = 1 := by
          push_cast
          rw [show (u : ZMod p) = (k : ZMod p)⁻¹ from ZMod.natCast_zmod_val _, mul_inv_cancel₀ hk0_z]
        have h2 := congrArg ZMod.val h1
        rw [ZMod.val_natCast, ZMod.val_one] at h2
        exact h2
      have hfix1 : c.1 C₀ = C₀ := by
        have hku : (c.1 ^ (k * u)) C₀ = C₀ := by
          rw [pow_mul]
          clear hu hk0_z
          induction u with
          | zero => rfl
          | succ u ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hkfix]
        have hdm := Nat.div_add_mod (k * u) p
        rw [hu] at hdm
        rw [← hdm, pow_add, pow_mul, hc_pow_p, one_pow, one_mul, pow_one] at hku
        exact hku
      exact hc_no_fix C₀ hfix1
    let eBlk : Fin p ≃ ℬ := Equiv.ofBijective (fun i : Fin p => (c.1 ^ i.1) C₀)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hc_inj, by rw [Fintype.card_fin, Fintype.card_coe, hℬ_card]⟩)
    have heBlk_rot : ∀ i : Fin p, c.1 (eBlk i) = eBlk (finRotate p i) := by
      intro i
      change c.1 ((c.1 ^ i.1) C₀) = (c.1 ^ (finRotate p i).1) C₀
      rw [← Equiv.Perm.mul_apply, ← pow_succ', finRotate_apply]
      by_cases hlast : i.1 + 1 < p
      · have hval : (i + 1).1 = i.1 + 1 := by
          rw [Fin.val_add]; change (i.1 + 1 % p) % p = i.1 + 1
          rw [Nat.mod_eq_of_lt (by omega : 1 < p), Nat.mod_eq_of_lt hlast]
        rw [hval]
      · have hi_eq : i.1 + 1 = p := by omega
        have hval : (i + 1).1 = 0 := by
          rw [Fin.val_add]; change (i.1 + 1 % p) % p = 0
          rw [Nat.mod_eq_of_lt (by omega : 1 < p), hi_eq, Nat.mod_self]
        rw [hi_eq, hval, hc_pow_p]; rfl
    let eInner : ∀ i : Fin p, ZMod 2 ≃ (eBlk i).1 := fun i =>
      Fintype.equivOfCardEq (by rw [ZMod.card, Fintype.card_coe, hℬ_card2 _ (eBlk i).2])
    let eInv : Fin p × ZMod 2 → Fin (2 * p) := fun x => (eInner x.1 x.2).1
    have heInv_inj : Function.Injective eInv := by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ heq
      dsimp [eInv] at heq
      have h1 : (eInner i₁ b₁).1 ∈ (eBlk i₁).1 := (eInner i₁ b₁).2
      have h2 : (eInner i₁ b₁).1 ∈ (eBlk i₂).1 := heq ▸ (eInner i₂ b₂).2
      have hi : i₁ = i₂ := by
        by_contra hne
        have hblk_ne : (eBlk i₁).1 ≠ (eBlk i₂).1 := fun h => hne (eBlk.injective (Subtype.ext h))
        exact Finset.disjoint_left.mp (hℬ_disj (eBlk i₁).2 (eBlk i₂).2 hblk_ne) h1 h2
      subst hi
      exact Prod.ext rfl ((eInner i₁).injective (Subtype.ext heq))
    let e : Fin (2 * p) ≃ Fin p × ZMod 2 := (Equiv.ofBijective eInv
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨heInv_inj, by
        rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, Fintype.card_fin]; ring⟩)).symm
    have he_apply : ∀ i b, e (eInner i b).1 = (i, b) := fun i b => e.apply_symm_apply (i, b)
    have hG_le_W : G.1.map (permCongrMul e).toMonoidHom ≤ wreath2 p := by
      rintro _ ⟨g, hgG, rfl⟩ i b
      change (e (g (e.symm (i, b)))).1 = (e (g (e.symm (i, 0)))).1
      let j := eBlk.symm (ψ ⟨g, hgG⟩ (eBlk i))
      have hmem : ∀ b' : ZMod 2, (e (g (e.symm (i, b')))).1 = j := by
        intro b'
        have hx_in : g (e.symm (i, b')) ∈ (eBlk j).1 := by
          have hj : (eBlk j).1 = (eBlk i).1.image g := by
            dsimp [j]; rw [eBlk.apply_symm_apply]; rfl
          rw [hj]
          exact Finset.mem_image.mpr ⟨e.symm (i, b'), (eInner i b').2, rfl⟩
        let y := (eInner j).symm ⟨g (e.symm (i, b')), hx_in⟩
        have hy : (eInner j y).1 = g (e.symm (i, b')) :=
          congrArg Subtype.val ((eInner j).apply_symm_apply _)
        rw [← hy, he_apply]
      rw [hmem b, hmem 0]
    let G'sub : Subgroup (wreath2 p) := (G.1.map (permCongrMul e).toMonoidHom).subgroupOf (wreath2 p)
    have hrot_mem : finRotate p ∈ G'sub.map (wreath2Proj p) := by
      obtain ⟨gc, hgc⟩ := c.2
      have hmem : permCongrMul e gc.1 ∈ wreath2 p := hG_le_W ⟨gc.1, gc.2, rfl⟩
      refine ⟨⟨permCongrMul e gc.1, hmem⟩, ⟨gc.1, gc.2, rfl⟩, ?_⟩
      apply Equiv.Perm.ext; intro i
      change (e (gc.1 (e.symm (i, 0)))).1 = finRotate p i
      have hx_in : gc.1 (e.symm (i, 0)) ∈ (eBlk (finRotate p i)).1 := by
        have h1 : (eBlk (finRotate p i)).1 = (c.1 (eBlk i)).1 := by rw [heBlk_rot]
        rw [h1, ← hgc]
        exact Finset.mem_image.mpr ⟨e.symm (i, 0), (eInner i 0).2, rfl⟩
      let y := (eInner (finRotate p i)).symm ⟨gc.1 (e.symm (i, 0)), hx_in⟩
      have hy : (eInner (finRotate p i) y).1 = gc.1 (e.symm (i, 0)) :=
        congrArg Subtype.val ((eInner (finRotate p i)).apply_symm_apply _)
      rw [← hy, he_apply]
    refine ⟨e, ⟨G'sub, hrot_mem⟩, ?_⟩
    have hmap_sub : G'sub.map (wreath2 p).subtype = G.1.map (permCongrMul e).toMonoidHom :=
      Subgroup.map_subgroupOf_eq_of_le hG_le_W
    rw [hmap_sub]
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    constructor
    · intro hg; exact ⟨permCongrMul e g, ⟨g, hg, rfl⟩, (permCongrMul e).symm_apply_apply g⟩
    · rintro ⟨_, ⟨h, hh, rfl⟩, heq⟩
      rw [(permCongrMul e).symm_apply_apply h] at heq
      rwa [← heq]
  choose eW G'W hW using hconj_ex
  have hinj : Function.Injective (fun G : T => (eW G, G'W G)) := by
    intro G₁ G₂ heq
    have he : eW G₁ = eW G₂ := congrArg Prod.fst heq
    have hG : G'W G₁ = G'W G₂ := congrArg Prod.snd heq
    exact Subtype.ext (by rw [hW G₁, hW G₂, he, hG])
  have hc := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := T),
      ← Nat.card_eq_fintype_card (α := W)] at hc
  have hcard_e : Fintype.card (Fin (2 * p) ≃ Fin p × ZMod 2) = (2 * p).factorial := by
    let e0 : Fin (2 * p) ≃ Fin p × ZMod 2 :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, ZMod.card]; ring)
    have hcongr : (Fin (2 * p) ≃ Fin p × ZMod 2) ≃ Perm (Fin (2 * p)) :=
      { toFun := fun f => f.trans e0.symm
        invFun := fun f => f.trans e0
        left_inv := fun f => Equiv.ext (fun x => by simp)
        right_inv := fun f => Equiv.ext (fun x => by simp) }
    rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
  rw [hcard_e] at hc
  exact hc.trans (Nat.mul_le_mul_left _ (card_wreath2_with_rotate_le hp hp_big))

private lemma centralizer_alternating_eq_bot {p : ℕ} (hp5 : 5 ≤ p)
    (k : Perm (Fin p)) (hk : ∀ a ∈ alternatingGroup (Fin p), k * a = a * k) : k = 1 := by
  by_contra hne1
  have hex : ∃ x : Fin p, k x ≠ x := by
    by_contra h; push Not at h; exact hne1 (Equiv.Perm.ext h)
  obtain ⟨x, hx⟩ := hex
  let y := k x
  let R : Finset (Fin p) := (Finset.univ.erase x).erase y
  have hR_card : 2 ≤ R.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  have hkz : ∀ z ∈ R, k z = x := by
    intro z hz
    have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
    let c : Perm (Fin p) := Equiv.swap x y * Equiv.swap x z
    have hc3 : c.IsThreeCycle := Equiv.Perm.isThreeCycle_swap_mul_swap_same hx.symm hzx.symm hzy.symm
    have hcomm := congrFun (congrArg DFunLike.coe (hk c hc3.mem_alternatingGroup)) x
    change k (c x) = c (k x) at hcomm
    have hcx : c x = z := by
      dsimp [c]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hcy : c y = x := by
      dsimp [c]; rw [Equiv.swap_apply_of_ne_of_ne hx hzy.symm, Equiv.swap_apply_right]
    rw [hcx] at hcomm
    exact hcomm.trans hcy
  exact hz12 (k.injective ((hkz z₁ hz₁).trans (hkz z₂ hz₂).symm))

private lemma card_wreathP_alt_subgroups_le {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    Nat.card {G' : Subgroup (wreathP p (by omega)) //
        alternatingGroup (Fin p) ≤ ((G'.subgroupOf (wreathPFix p (by omega))).map (wreathPProj p (by omega) 0)) ∧
        ∃ τ ∈ G', (τ.1 (0, ⟨0, by omega⟩)).1 = 1} ≤
      (16 + 2 * (p.factorial) ^ 2) * (2 * p).factorial := by
  classical
  have hp0 : 0 < p := by omega
  let W := wreathP p hp0
  let WF := wreathPFix p hp0
  let p0 := wreathPProj p hp0 0
  let p1 := wreathPProj p hp0 1
  let T := {G' : Subgroup W // alternatingGroup (Fin p) ≤ ((G'.subgroupOf WF).map p0) ∧
    ∃ τ ∈ G', (τ.1 (0, ⟨0, hp0⟩)).1 = 1}
  have hproj_inj : ∀ σ τ : WF, p0 σ = p0 τ → p1 σ = p1 τ → σ = τ := by
    intro σ τ h0 h1
    apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext; rintro ⟨b, j⟩
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl
    · exact Prod.ext ((σ.2 0 j).trans (τ.2 0 j).symm) (congrFun (congrArg DFunLike.coe h0) j)
    · exact Prod.ext ((σ.2 1 j).trans (τ.2 1 j).symm) (congrFun (congrArg DFunLike.coe h1) j)
  have hfin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
  have hsub2 : ∀ a b : Fin 2, a = 1 - b → b = 1 - a := by decide
  have hsub2_inv : ∀ i : Fin 2, 1 - (1 - i) = i := by decide
  have hWF_conj : ∀ (τ : W), (τ.1 (0, ⟨0, hp0⟩)).1 = 1 → ∀ m : WF, τ * m.1 * τ⁻¹ ∈ WF := by
    intro τ hτ0 m i j
    have hτ1 : (τ.1 (1, ⟨0, hp0⟩)).1 = 0 := by
      have hinj := wreathP_fst_inj hp0 τ.2
      have hne : (τ.1 (1, ⟨0, hp0⟩)).1 ≠ 1 :=
        fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hτ0.symm))
      have hlt : (τ.1 (1, ⟨0, hp0⟩)).1.1 < 2 := (τ.1 (1, ⟨0, hp0⟩)).1.isLt
      have : (τ.1 (1, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne (Fin.ext e)
      exact Fin.ext (by omega)
    have hτi : ∀ x : Fin 2 × Fin p, (τ.1 x).1 = 1 - x.1 := by
      rintro ⟨a, b⟩; rcases hfin2_cases a with rfl | rfl
      · rw [τ.2 0 b, hτ0]; rfl
      · rw [τ.2 1 b, hτ1]; rfl
    have hτinv : ∀ x : Fin 2 × Fin p, (τ.1⁻¹ x).1 = 1 - x.1 := by
      intro x; have h := hτi (τ.1⁻¹ x); simp at h; exact hsub2 _ _ h
    change (τ.1 (m.1.1 (τ.1⁻¹ (i, j)))).1 = i
    rw [hτi, m.2, hτinv, hsub2_inv]
  have hconj_swap : ∀ (τ : W) (hτ0 : (τ.1 (0, ⟨0, hp0⟩)).1 = 1),
      ∃ u₀ : Perm (Fin p), ∀ m : WF, p0 ⟨τ * m.1 * τ⁻¹, hWF_conj τ hτ0 m⟩ = u₀ * p1 m * u₀⁻¹ := by
    intro τ hτ0
    have hτ1 : (τ.1 (1, ⟨0, hp0⟩)).1 = 0 := by
      have hinj := wreathP_fst_inj hp0 τ.2
      have hne : (τ.1 (1, ⟨0, hp0⟩)).1 ≠ 1 :=
        fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hτ0.symm))
      have hlt : (τ.1 (1, ⟨0, hp0⟩)).1.1 < 2 := (τ.1 (1, ⟨0, hp0⟩)).1.isLt
      have : (τ.1 (1, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne (Fin.ext e)
      exact Fin.ext (by omega)
    have hτi : ∀ x : Fin 2 × Fin p, (τ.1 x).1 = 1 - x.1 := by
      rintro ⟨a, b⟩; rcases hfin2_cases a with rfl | rfl
      · rw [τ.2 0 b, hτ0]; rfl
      · rw [τ.2 1 b, hτ1]; rfl
    have hτinv : ∀ x : Fin 2 × Fin p, (τ.1⁻¹ x).1 = 1 - x.1 := by
      intro x; have h := hτi (τ.1⁻¹ x); simp at h; exact hsub2 _ _ h
    let u₀ : Perm (Fin p) :=
      { toFun := fun j => (τ.1 (1, j)).2
        invFun := fun j => (τ.1⁻¹ (0, j)).2
        left_inv := fun j => by
          dsimp only
          have hpair : (0, (τ.1 (1, j)).2) = τ.1 (1, j) := Prod.ext (by rw [hτi]; rfl) rfl
          rw [hpair]; simp
        right_inv := fun j => by
          dsimp only
          have hpair : (1, (τ.1⁻¹ (0, j)).2) = τ.1⁻¹ (0, j) := Prod.ext (by rw [hτinv]; rfl) rfl
          rw [hpair]; simp }
    refine ⟨u₀, fun m => ?_⟩
    apply Equiv.Perm.ext; intro j
    change (τ.1 (m.1.1 (τ.1⁻¹ (0, j)))).2 = u₀ ((p1 m) (u₀⁻¹ j))
    have hpair1 : τ.1⁻¹ (0, j) = (1, u₀⁻¹ j) := Prod.ext (by rw [hτinv]; rfl) rfl
    rw [hpair1]
    have hpair2 : m.1.1 (1, u₀⁻¹ j) = (1, (p1 m) (u₀⁻¹ j)) := Prod.ext (m.2 1 _) rfl
    rw [hpair2]; rfl
  -- Count valid normal subgroups N ≤ WF that occur as G'.subgroupOf WF for G' ∈ T
  let Nvalid (N : Subgroup WF) : Prop :=
    ∃ G' : T, G'.1.subgroupOf WF = N
  have hN_bound : Nat.card {N : Subgroup WF // Nvalid N} ≤ 16 + 2 * (p.factorial) ^ 2 := by
    let Ntype := {N : Subgroup WF // Nvalid N}
    let K0 (N : Subgroup WF) : Subgroup (Perm (Fin p)) := (N.subgroupOf p1.ker).map (p0.comp p1.ker.subtype)
    let N1 := {N : Ntype // alternatingGroup (Fin p) ≤ K0 N.1}
    let N2 := {N : Ntype // ¬ alternatingGroup (Fin p) ≤ K0 N.1}
    have hN1_le : Nat.card N1 ≤ 16 := by
      let sig (n : WF) : ℤˣ × ℤˣ := (Equiv.Perm.sign (p0 n), Equiv.Perm.sign (p1 n))
      let toSet : N1 → Finset (ℤˣ × ℤˣ) := fun N => Finset.univ.filter (fun s => ∃ n ∈ N.1.1, sig n = s)
      have hinj : Function.Injective toSet := by
        intro M₁ M₂ heq
        have hAA : ∀ M : N1, ∀ n : WF, p0 n ∈ alternatingGroup (Fin p) → p1 n ∈ alternatingGroup (Fin p) →
            n ∈ M.1.1 := by
          intro M n h0 h1
          obtain ⟨G', hG'eq⟩ := M.1.2
          obtain ⟨τ, hτG', hτ0⟩ := G'.2.2
          obtain ⟨n0, hn0_mem, hn0_p0⟩ := M.2 h0
          have hn0_in : n0.1 ∈ M.1.1 := hn0_mem
          have hn0_p0' : p0 n0.1 = p0 n := hn0_p0
          have hn0_p1 : p1 n0.1 = 1 := n0.2
          have h1_in_K1 : ∃ n1 ∈ M.1.1, p0 n1 = 1 ∧ p1 n1 = p1 n := by
            obtain ⟨u₀, hu₀⟩ := hconj_swap τ hτ0
            have hconj_alt : u₀ * p1 n * u₀⁻¹ ∈ alternatingGroup (Fin p) := by
              change Equiv.Perm.sign (u₀ * p1 n * u₀⁻¹) = 1
              have h1' : Equiv.Perm.sign (p1 n) = 1 := h1
              rw [map_mul, map_mul, map_inv, h1', mul_one, mul_inv_cancel]
            obtain ⟨m0, hm0_mem, hm0_p0⟩ := M.2 hconj_alt
            have hτinv0 : (τ⁻¹.1 (0, ⟨0, hp0⟩)).1 = 1 := by
              by_contra hne1
              have h0' : (τ⁻¹.1 (0, ⟨0, hp0⟩)).1 = 0 := by
                have hlt := (τ⁻¹.1 (0, ⟨0, hp0⟩)).1.isLt
                have : (τ⁻¹.1 (0, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne1 (Fin.ext e)
                exact Fin.ext (by omega)
              have hbad : (τ.1 (τ⁻¹.1 (0, ⟨0, hp0⟩))).1 = 1 := by
                rw [τ.2 _ _, h0', hτ0]
              simp at hbad
            let m1 : WF := ⟨τ⁻¹ * m0.1.1 * τ, hWF_conj τ⁻¹ hτinv0 m0.1⟩
            have hm0_G' : m0.1.1 ∈ G'.1 := by
              have h : m0.1 ∈ G'.1.subgroupOf WF := hG'eq.symm ▸ hm0_mem
              exact h
            have hm1_in : m1 ∈ M.1.1 := by
              rw [← hG'eq]
              exact G'.1.mul_mem (G'.1.mul_mem (G'.1.inv_mem hτG') hm0_G') hτG'
            have hm1_conj : (⟨τ * m1.1 * τ⁻¹, hWF_conj τ hτ0 m1⟩ : WF) = m0.1 := by
              apply Subtype.ext; dsimp [m1]; group
            have hm1_p1 : p1 m1 = p1 n := by
              have h := hu₀ m1
              rw [hm1_conj] at h
              have hp0_m0 : p0 m0.1 = u₀ * p1 n * u₀⁻¹ := hm0_p0
              rw [hp0_m0] at h
              exact mul_left_cancel (mul_right_cancel h.symm)
            have hm1_p0 : p0 m1 = 1 := by
              obtain ⟨v₀, hv₀⟩ := hconj_swap τ⁻¹ hτinv0
              have h := hv₀ m0.1
              have hm0_p1 : p1 m0.1 = 1 := m0.2
              rw [hm0_p1, mul_one, mul_inv_cancel] at h
              exact h
            exact ⟨m1, hm1_in, hm1_p0, hm1_p1⟩
          obtain ⟨n1, hn1_in, hn1_p0, hn1_p1⟩ := h1_in_K1
          have heq_n : n = n0.1 * n1 := hproj_inj n (n0.1 * n1)
            (by rw [map_mul, hn0_p0', hn1_p0, mul_one])
            (by rw [map_mul, hn0_p1, hn1_p1, one_mul])
          rw [heq_n]
          exact M.1.1.mul_mem hn0_in hn1_in
        have hsub : ∀ A B : N1, toSet A = toSet B → A.1.1 ≤ B.1.1 := by
          intro A B hAB n hnA
          have hmem : sig n ∈ toSet B := by
            rw [← hAB]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, n, hnA, rfl⟩
          obtain ⟨m, hmB, hsig⟩ := (Finset.mem_filter.mp hmem).2
          have h0 : p0 (n * m⁻¹) ∈ alternatingGroup (Fin p) := by
            change Equiv.Perm.sign (p0 (n * m⁻¹)) = 1
            rw [map_mul, map_inv, map_mul, map_inv, (Prod.mk.inj hsig).1, mul_inv_cancel]
          have h1 : p1 (n * m⁻¹) ∈ alternatingGroup (Fin p) := by
            change Equiv.Perm.sign (p1 (n * m⁻¹)) = 1
            rw [map_mul, map_inv, map_mul, map_inv, (Prod.mk.inj hsig).2, mul_inv_cancel]
          have hnmB : n * m⁻¹ ∈ B.1.1 := hAA B (n * m⁻¹) h0 h1
          have : n = (n * m⁻¹) * m := by group
          rw [this]; exact B.1.1.mul_mem hnmB hmB
        exact Subtype.ext (Subtype.ext (le_antisymm (hsub M₁ M₂ heq) (hsub M₂ M₁ heq.symm)))
      have hc := Fintype.card_le_of_injective toSet hinj
      rw [← Nat.card_eq_fintype_card (α := N1), Fintype.card_finset, Fintype.card_prod] at hc
      have hcard_u : Fintype.card ℤˣ = 2 := by decide
      rw [hcard_u] at hc
      exact hc
    have hN2_le : Nat.card N2 ≤ 2 * (p.factorial) ^ 2 := by
      obtain ⟨ga1, ga2, hga⟩ := exists_two_gen_alternating hp hp5
      obtain ⟨gt1, gt2, hgt⟩ := exists_two_gen_top hp hp5
      have hK0_bot : ∀ M : N2, K0 M.1.1 = ⊥ := by
        intro M
        obtain ⟨G', hG'eq⟩ := M.1.2
        have hA_le_H0 : alternatingGroup (Fin p) ≤ M.1.1.map p0 := by
          rw [← hG'eq]; exact G'.2.1
        have hK0_norm : (K0 M.1.1).subgroupOf (alternatingGroup (Fin p)) |>.Normal := by
          constructor
          rintro ⟨x, hxA⟩ hxK ⟨a, haA⟩
          obtain ⟨⟨n, hn1⟩, hnM, hnp0⟩ := hxK
          obtain ⟨m, hmM, hmp0⟩ := hA_le_H0 haA
          refine ⟨⟨m * n * m⁻¹, by
            show p1 (m * n * m⁻¹) = 1
            have hn1' : p1 n = 1 := hn1
            rw [map_mul, map_mul, map_inv, hn1', mul_one, mul_inv_cancel]⟩,
            M.1.1.mul_mem (M.1.1.mul_mem hmM hnM) (M.1.1.inv_mem hmM), ?_⟩
          change p0 (m * n * m⁻¹) = a * x * a⁻¹
          have hnp0' : p0 n = x := hnp0
          rw [map_mul, map_mul, map_inv, hmp0, hnp0']
        have h5' : 5 ≤ Nat.card (Fin p) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega
        rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top h5'
            (N := (K0 M.1.1).subgroupOf (alternatingGroup (Fin p))) with hbot | htop
        · apply le_antisymm _ bot_le
          intro k hk
          apply Subgroup.mem_bot.mpr
          apply centralizer_alternating_eq_bot hp5 k
          intro a ha
          have hcomm_in_K0 : k * a * k⁻¹ * a⁻¹ ∈ K0 M.1.1 := by
            obtain ⟨⟨n, hn1⟩, hnM, hnp0⟩ := hk
            obtain ⟨m, hmM, hmp0⟩ := hA_le_H0 ha
            refine ⟨⟨n * m * n⁻¹ * m⁻¹, by
              show p1 (n * m * n⁻¹ * m⁻¹) = 1
              have hn1' : p1 n = 1 := hn1
              rw [map_mul, map_mul, map_mul, map_inv, map_inv, hn1', one_mul, inv_one, mul_one, mul_inv_cancel]⟩,
              M.1.1.mul_mem (M.1.1.mul_mem (M.1.1.mul_mem hnM hmM) (M.1.1.inv_mem hnM)) (M.1.1.inv_mem hmM), ?_⟩
            change p0 (n * m * n⁻¹ * m⁻¹) = k * a * k⁻¹ * a⁻¹
            have hnp0' : p0 n = k := hnp0
            rw [map_mul, map_mul, map_mul, map_inv, map_inv, hnp0', hmp0]
          have hcomm_in_A : k * a * k⁻¹ * a⁻¹ ∈ alternatingGroup (Fin p) := by
            change Equiv.Perm.sign (k * a * k⁻¹ * a⁻¹) = 1
            rw [map_mul, map_mul, map_mul, map_inv, map_inv]
            have ha1 : Equiv.Perm.sign a = 1 := ha
            rw [ha1, inv_one, mul_one, mul_one, mul_inv_cancel]
          have hmem : (⟨k * a * k⁻¹ * a⁻¹, hcomm_in_A⟩ : alternatingGroup (Fin p)) ∈
              (K0 M.1.1).subgroupOf (alternatingGroup (Fin p)) := hcomm_in_K0
          rw [hbot, Subgroup.mem_bot] at hmem
          have h1 : k * a * k⁻¹ * a⁻¹ = 1 := congrArg Subtype.val hmem
          have := congrArg (fun x => x * a * k) h1
          simpa [mul_assoc] using this
        · exfalso; apply M.2
          intro a ha
          have : (⟨a, ha⟩ : alternatingGroup (Fin p)) ∈ (K0 M.1.1).subgroupOf (alternatingGroup (Fin p)) := by
            rw [htop]; trivial
          exact this
      have hK1_bot : ∀ M : N2, ∀ n ∈ M.1.1, p0 n = 1 → p1 n = 1 := by
        intro M n hnM hn0
        obtain ⟨G', hG'eq⟩ := M.1.2
        obtain ⟨τ, hτG', hτ0⟩ := G'.2.2
        obtain ⟨u₀, hu₀⟩ := hconj_swap τ hτ0
        let m : WF := ⟨τ * n.1 * τ⁻¹, hWF_conj τ hτ0 n⟩
        have hn_G' : n.1 ∈ G'.1 := by
          have h : n ∈ G'.1.subgroupOf WF := hG'eq.symm ▸ hnM
          exact h
        have hmM : m ∈ M.1.1 := by
          rw [← hG'eq]
          exact G'.1.mul_mem (G'.1.mul_mem hτG' hn_G') (G'.1.inv_mem hτG')
        have hm1 : p1 m = 1 := by
          have hτinv0 : (τ⁻¹.1 (0, ⟨0, hp0⟩)).1 = 1 := by
            by_contra hne1
            have h0' : (τ⁻¹.1 (0, ⟨0, hp0⟩)).1 = 0 := by
              have hlt := (τ⁻¹.1 (0, ⟨0, hp0⟩)).1.isLt
              have : (τ⁻¹.1 (0, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne1 (Fin.ext e)
              exact Fin.ext (by omega)
            have hbad : (τ.1 (τ⁻¹.1 (0, ⟨0, hp0⟩))).1 = 1 := by rw [τ.2 _ _, h0', hτ0]
            simp at hbad
          obtain ⟨v₀, hv₀⟩ := hconj_swap τ⁻¹ hτinv0
          have h := hv₀ m
          have hback : (⟨τ⁻¹ * m.1 * (τ⁻¹)⁻¹, hWF_conj τ⁻¹ hτinv0 m⟩ : WF) = n := by
            apply Subtype.ext; dsimp [m]; group
          rw [hback, hn0] at h
          have := congrArg (fun x => v₀⁻¹ * x * v₀) h.symm
          simpa [mul_assoc] using this
        have hmp0_K0 : p0 m ∈ K0 M.1.1 := ⟨⟨m, hm1⟩, hmM, rfl⟩
        rw [hK0_bot M, Subgroup.mem_bot] at hmp0_K0
        have h := hu₀ n
        rw [show (⟨τ * n.1 * τ⁻¹, hWF_conj τ hτ0 n⟩ : WF) = m from rfl, hmp0_K0] at h
        have := congrArg (fun x => u₀⁻¹ * x * u₀) h.symm
        simpa [mul_assoc] using this
      have hH0_cls : ∀ M : N2, M.1.1.map p0 = alternatingGroup (Fin p) ∨ M.1.1.map p0 = ⊤ := by
        intro M
        obtain ⟨G', hG'eq⟩ := M.1.2
        have hA : alternatingGroup (Fin p) ≤ M.1.1.map p0 := by rw [← hG'eq]; exact G'.2.1
        by_cases heq : M.1.1.map p0 = alternatingGroup (Fin p)
        · exact Or.inl heq
        · right
          have h2alt := two_mul_card_alternating (β := Fin p) (by rw [Fintype.card_fin]; omega)
          rw [Fintype.card_fin] at h2alt
          have hdvd1 := Subgroup.card_dvd_of_le hA
          have hdvd2 : Nat.card (M.1.1.map p0) ∣ p.factorial := by
            have h := Subgroup.card_subgroup_dvd_card (M.1.1.map p0)
            rwa [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin] at h
          have hlt : Nat.card (alternatingGroup (Fin p)) < Nat.card (M.1.1.map p0) := by
            rcases eq_or_lt_of_le (Nat.le_of_dvd Nat.card_pos hdvd1) with hc | hlt
            · exfalso; apply heq; symm
              have hs : (alternatingGroup (Fin p)).subgroupOf (M.1.1.map p0) = ⊤ :=
                Subgroup.eq_top_of_card_eq _
                  ((Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv).trans hc)
              exact le_antisymm hA fun g hg => by
                have : (⟨g, hg⟩ : M.1.1.map p0) ∈ (alternatingGroup (Fin p)).subgroupOf (M.1.1.map p0) := by
                  rw [hs]; trivial
                exact this
            · exact hlt
          obtain ⟨q, hq⟩ := hdvd1
          obtain ⟨r, hr⟩ := hdvd2
          have hqr : q * r = 2 := by
            have hpos : 0 < Nat.card (alternatingGroup (Fin p)) := Nat.card_pos
            have : Nat.card (alternatingGroup (Fin p)) * (q * r) = Nat.card (alternatingGroup (Fin p)) * 2 := by
              calc
                Nat.card (alternatingGroup (Fin p)) * (q * r) = (Nat.card (alternatingGroup (Fin p)) * q) * r := by ring
                _ = Nat.card (M.1.1.map p0) * r := by rw [← hq]
                _ = p.factorial := hr.symm
                _ = 2 * Nat.card (alternatingGroup (Fin p)) := h2alt.symm
                _ = Nat.card (alternatingGroup (Fin p)) * 2 := by ring
            exact Nat.eq_of_mul_eq_mul_left hpos this
          have hq2 : q = 2 := by
            have hqge2 : 2 ≤ q := by
              rcases q with _ | _ | q
              · simp at hq; have : 0 < Nat.card (M.1.1.map p0) := Nat.card_pos; omega
              · rw [Nat.mul_one] at hq; omega
              · omega
            have hr1 : 1 ≤ r := by
              rcases r with _ | r
              · simp at hqr
              · omega
            nlinarith only [hqr, hqge2, hr1]
          apply Subgroup.eq_top_of_card_eq
          rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin, ← h2alt, hq, hq2, mul_comm]
      have hex_code : ∀ M : N2, ∃ (isTop : Bool) (b1 b2 : Perm (Fin p)),
          (isTop = decide (M.1.1.map p0 = ⊤)) ∧
          ∃ n1 ∈ M.1.1, ∃ n2 ∈ M.1.1,
            p0 n1 = (if isTop then gt1 else ga1) ∧ p1 n1 = b1 ∧
            p0 n2 = (if isTop then gt2 else ga2) ∧ p1 n2 = b2 := by
        intro M
        rcases hH0_cls M with hA | hT
        · have hne : alternatingGroup (Fin p) ≠ (⊤ : Subgroup (Perm (Fin p))) := by
            intro htop
            have h2alt := two_mul_card_alternating (β := Fin p) (by rw [Fintype.card_fin]; omega)
            rw [Fintype.card_fin] at h2alt
            have hcard : Nat.card (alternatingGroup (Fin p)) = p.factorial := by
              rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin]
            have : 0 < p.factorial := Nat.factorial_pos p
            omega
          have h1 : ga1 ∈ M.1.1.map p0 := by
            rw [hA, ← hga]; exact Subgroup.subset_closure (Or.inl rfl)
          have h2 : ga2 ∈ M.1.1.map p0 := by
            rw [hA, ← hga]; exact Subgroup.subset_closure (Or.inr rfl)
          obtain ⟨n1, hn1, hp1⟩ := h1
          obtain ⟨n2, hn2, hp2⟩ := h2
          exact ⟨false, p1 n1, p1 n2, by rw [hA, decide_eq_false hne], n1, hn1, n2, hn2, hp1, rfl, hp2, rfl⟩
        · have h1 : gt1 ∈ M.1.1.map p0 := by
            rw [hT, ← hgt]; exact Subgroup.subset_closure (Or.inl rfl)
          have h2 : gt2 ∈ M.1.1.map p0 := by
            rw [hT, ← hgt]; exact Subgroup.subset_closure (Or.inr rfl)
          obtain ⟨n1, hn1, hp1⟩ := h1
          obtain ⟨n2, hn2, hp2⟩ := h2
          exact ⟨true, p1 n1, p1 n2, by rw [hT, decide_eq_true rfl], n1, hn1, n2, hn2, hp1, rfl, hp2, rfl⟩
      choose cTop cb1 cb2 hcTop hcGens using hex_code
      let enc : N2 → Bool × Perm (Fin p) × Perm (Fin p) := fun M => (cTop M, cb1 M, cb2 M)
      have henc_inj : Function.Injective enc := by
        intro M₁ M₂ heq
        have hT : cTop M₁ = cTop M₂ := congrArg Prod.fst heq
        have hb1 : cb1 M₁ = cb1 M₂ := congrArg (fun x => x.2.1) heq
        have hb2 : cb2 M₁ = cb2 M₂ := congrArg (fun x => x.2.2) heq
        have hle : ∀ A B : N2, cTop A = cTop B → cb1 A = cb1 B → cb2 A = cb2 B → A.1.1 ≤ B.1.1 := by
          intro A B hABt hAB1 hAB2
          obtain ⟨n1A, hn1A, n2A, hn2A, hp01A, hp11A, hp02A, hp12A⟩ := hcGens A
          obtain ⟨n1B, hn1B, n2B, hn2B, hp01B, hp11B, hp02B, hp12B⟩ := hcGens B
          have hn1eq : n1A = n1B := hproj_inj n1A n1B (by rw [hp01A, hp01B, hABt]) (by rw [hp11A, hp11B, hAB1])
          have hn2eq : n2A = n2B := hproj_inj n2A n2B (by rw [hp02A, hp02B, hABt]) (by rw [hp12A, hp12B, hAB2])
          let K : Subgroup WF := Subgroup.closure ({n1A, n2A} : Set WF)
          have hKA : K ≤ A.1.1 := (Subgroup.closure_le A.1.1).mpr (by rintro _ (rfl | rfl); exact hn1A; exact hn2A)
          have hKB : K ≤ B.1.1 := (Subgroup.closure_le B.1.1).mpr (by rintro _ (rfl | rfl); exact hn1eq ▸ hn1B; exact hn2eq ▸ hn2B)
          have hKproj : A.1.1.map p0 ≤ K.map p0 := by
            have hAcl : A.1.1.map p0 = Subgroup.closure ({if cTop A then gt1 else ga1, if cTop A then gt2 else ga2} : Set (Perm (Fin p))) := by
              rcases hH0_cls A with hA | hTop
              · have hne : alternatingGroup (Fin p) ≠ (⊤ : Subgroup (Perm (Fin p))) := by
                  intro htop
                  have h2alt := two_mul_card_alternating (β := Fin p) (by rw [Fintype.card_fin]; omega)
                  rw [Fintype.card_fin] at h2alt
                  have hcard : Nat.card (alternatingGroup (Fin p)) = p.factorial := by
                    rw [htop, Subgroup.card_top, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin p), Fintype.card_fin]
                  have : 0 < p.factorial := Nat.factorial_pos p
                  omega
                have hf : cTop A = false := by rw [hcTop A, hA, decide_eq_false hne]
                rw [hf, hA, ← hga]; simp
              · have ht : cTop A = true := by rw [hcTop A, hTop, decide_eq_true rfl]
                rw [ht, hTop, ← hgt]; simp
            rw [hAcl, Subgroup.closure_le]
            rintro _ (rfl | rfl)
            · exact ⟨n1A, Subgroup.subset_closure (Or.inl rfl), hp01A⟩
            · exact ⟨n2A, Subgroup.subset_closure (Or.inr rfl), hp02A⟩
          intro x hxA
          obtain ⟨k, hkK, hkp⟩ := hKproj ⟨x, hxA, rfl⟩
          have h0 : p0 (x * k⁻¹) = 1 := by rw [map_mul, map_inv, hkp, mul_inv_cancel]
          have h1 : p1 (x * k⁻¹) = 1 := hK1_bot A (x * k⁻¹) (A.1.1.mul_mem hxA (A.1.1.inv_mem (hKA hkK))) h0
          have hxk : x * k⁻¹ = 1 := hproj_inj (x * k⁻¹) 1 (by simpa using h0) (by simpa using h1)
          have hxeq : x = k := mul_inv_eq_one.mp hxk
          rw [hxeq]; exact hKB hkK
        exact Subtype.ext (Subtype.ext (le_antisymm (hle M₁ M₂ hT hb1 hb2) (hle M₂ M₁ hT.symm hb1.symm hb2.symm)))
      have hc := Fintype.card_le_of_injective enc henc_inj
      rw [← Nat.card_eq_fintype_card (α := N2), Fintype.card_prod, Fintype.card_prod,
          Fintype.card_bool, Fintype.card_perm, Fintype.card_fin, ← sq] at hc
      exact hc
    let splitN : Ntype → N1 ⊕ N2 := fun N =>
      if h : alternatingGroup (Fin p) ≤ K0 N.1 then Sum.inl ⟨N, h⟩ else Sum.inr ⟨N, h⟩
    have hsplitN_inj : Function.Injective splitN := by
      intro M₁ M₂ heq
      dsimp [splitN] at heq
      by_cases h1 : alternatingGroup (Fin p) ≤ K0 M₁.1 <;> by_cases h2 : alternatingGroup (Fin p) ≤ K0 M₂.1
      · simp only [dif_pos h1, dif_pos h2] at heq
        exact congrArg (fun x : N1 => x.1) (Sum.inl.inj heq)
      · simp only [dif_pos h1, dif_neg h2] at heq; cases heq
      · simp only [dif_neg h1, dif_pos h2] at heq; cases heq
      · simp only [dif_neg h1, dif_neg h2] at heq
        exact congrArg (fun x : N2 => x.1) (Sum.inr.inj heq)
    have hc := Fintype.card_le_of_injective splitN hsplitN_inj
    rw [Fintype.card_sum, ← Nat.card_eq_fintype_card (α := Ntype),
        ← Nat.card_eq_fintype_card (α := N1), ← Nat.card_eq_fintype_card (α := N2)] at hc
    exact hc.trans (Nat.add_le_add hN1_le hN2_le)
  -- Each G' ∈ T is uniquely determined by (G'.subgroupOf WF, τ)
  choose τG hτG_mem hτG_swap using fun G' : T => G'.2.2
  let encT : T → {N : Subgroup WF // Nvalid N} × Perm (Fin 2 × Fin p) :=
    fun G' => (⟨G'.1.subgroupOf WF, ⟨G', rfl⟩⟩, (τG G').1)
  have hencT_inj : Function.Injective encT := by
    intro G₁ G₂ heq
    have hN : G₁.1.subgroupOf WF = G₂.1.subgroupOf WF := congrArg (fun x => x.1.1) heq
    have hτ : τG G₁ = τG G₂ := Subtype.ext (congrArg Prod.snd heq)
    have hle : ∀ A B : T, A.1.subgroupOf WF = B.1.subgroupOf WF → τG A = τG B → A.1 ≤ B.1 := by
      intro A B hNAB hτAB g hgA
      by_cases hgWF : g ∈ WF
      · have : (⟨g, hgWF⟩ : WF) ∈ B.1.subgroupOf WF := by rw [← hNAB]; exact hgA
        exact this
      · have hg0 : (g.1 (0, ⟨0, hp0⟩)).1 = 1 := by
          by_contra hne1
          have h0 : (g.1 (0, ⟨0, hp0⟩)).1 = 0 := by
            have hlt := (g.1 (0, ⟨0, hp0⟩)).1.isLt
            have : (g.1 (0, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne1 (Fin.ext e)
            exact Fin.ext (by omega)
          have h1 : (g.1 (1, ⟨0, hp0⟩)).1 = 1 := by
            have hinj := wreathP_fst_inj hp0 g.2
            have hne0 : (g.1 (1, ⟨0, hp0⟩)).1 ≠ 0 := by
              rw [← h0]; exact fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj h)
            have hlt := (g.1 (1, ⟨0, hp0⟩)).1.isLt
            have : (g.1 (1, ⟨0, hp0⟩)).1.1 ≠ 0 := fun e => hne0 (Fin.ext e)
            exact Fin.ext (by omega)
          apply hgWF; intro i j
          rcases hfin2_cases i with rfl | rfl
          · rw [g.2 0 j, h0]
          · rw [g.2 1 j, h1]
        have hgt_WF : g * (τG A)⁻¹ ∈ WF := by
          intro i j
          have hτ0 := hτG_swap A
          have hτ1 : ((τG A).1 (1, ⟨0, hp0⟩)).1 = 0 := by
            have hinj := wreathP_fst_inj hp0 (τG A).2
            have hne : ((τG A).1 (1, ⟨0, hp0⟩)).1 ≠ 1 :=
              fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hτ0.symm))
            have hlt := ((τG A).1 (1, ⟨0, hp0⟩)).1.isLt
            have : ((τG A).1 (1, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne (Fin.ext e)
            exact Fin.ext (by omega)
          have hg1 : (g.1 (1, ⟨0, hp0⟩)).1 = 0 := by
            have hinj := wreathP_fst_inj hp0 g.2
            have hne : (g.1 (1, ⟨0, hp0⟩)).1 ≠ 1 :=
              fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hg0.symm))
            have hlt := (g.1 (1, ⟨0, hp0⟩)).1.isLt
            have : (g.1 (1, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne (Fin.ext e)
            exact Fin.ext (by omega)
          have hgi : ∀ x : Fin 2 × Fin p, (g.1 x).1 = 1 - x.1 := by
            rintro ⟨a, b⟩; rcases hfin2_cases a with rfl | rfl
            · rw [g.2 0 b, hg0]; rfl
            · rw [g.2 1 b, hg1]; rfl
          have hτi : ∀ x : Fin 2 × Fin p, ((τG A).1 x).1 = 1 - x.1 := by
            rintro ⟨a, b⟩; rcases hfin2_cases a with rfl | rfl
            · rw [(τG A).2 0 b, hτ0]; rfl
            · rw [(τG A).2 1 b, hτ1]; rfl
          have hτinv : ∀ x : Fin 2 × Fin p, ((τG A).1⁻¹ x).1 = 1 - x.1 := by
            intro x
            have h := hτi ((τG A).1⁻¹ x)
            simp at h
            exact hsub2 _ _ h
          change (g.1 ((τG A).1⁻¹ (i, j))).1 = i
          rw [hgi, hτinv, hsub2_inv]
        have hmemA : (⟨g * (τG A)⁻¹, hgt_WF⟩ : WF) ∈ A.1.subgroupOf WF :=
          A.1.mul_mem hgA (A.1.inv_mem (hτG_mem A))
        have hmemB : g * (τG A)⁻¹ ∈ B.1 := by rw [hNAB] at hmemA; exact hmemA
        have hgeq : g = (g * (τG A)⁻¹) * τG B := by rw [← hτAB]; group
        rw [hgeq]
        exact B.1.mul_mem hmemB (hτG_mem B)
    exact Subtype.ext (le_antisymm (hle G₁ G₂ hN hτ) (hle G₂ G₁ hN.symm hτ.symm))
  have hc := Fintype.card_le_of_injective encT hencT_inj
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := T),
      ← Nat.card_eq_fintype_card (α := {N : Subgroup WF // Nvalid N}),
      Fintype.card_perm, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  exact hc.trans (Nat.mul_le_mul_right _ hN_bound)

private lemma card_caseC_le {p : ℕ} (hp : p.Prime) (hp_big : 200000 ≤ p) :
    Nat.card {G : Subgroup (Perm (Fin (2 * p))) //
        IsPretransitive G (Fin (2 * p)) ∧ ∃ B : Set (Fin (2 * p)), IsBlock G B ∧ B.ncard = p} ≤
      ((2 * p).factorial) ^ (Nat.log 2 (2 * p ^ (80 * (p / R4 p + 1) * L p))) +
        (2 * p).factorial * ((16 + 2 * (p.factorial) ^ 2) * (2 * p).factorial) := by
  classical
  have hp0 : 0 < p := by omega
  let T := {G : Subgroup (Perm (Fin (2 * p))) //
    IsPretransitive G (Fin (2 * p)) ∧ ∃ B : Set (Fin (2 * p)), IsBlock G B ∧ B.ncard = p}
  let W := wreathP p hp0
  let WF := wreathPFix p hp0
  let p0 := wreathPProj p hp0 0
  let p1 := wreathPProj p hp0 1
  let WAlt := {G' : Subgroup W //
    alternatingGroup (Fin p) ≤ ((G'.subgroupOf WF).map p0) ∧ ∃ τ ∈ G', (τ.1 (0, ⟨0, hp0⟩)).1 = 1}
  have hsplit_G : ∀ G : T,
      Nat.card G.1 ≤ 2 * p ^ (80 * (p / R4 p + 1) * L p) ∨
      ∃ (e : Fin (2 * p) ≃ Fin 2 × Fin p) (G' : WAlt),
        G.1 = (G'.1.map W.subtype).map (permCongrMul e).symm.toMonoidHom := by
    intro G
    obtain ⟨hGtrans, B, hBblk, hBcard⟩ := G.2
    have hBfin_card : B.toFinset.card = p := by rw [← Set.ncard_eq_toFinset_card' B]; exact hBcard
    have hBc_card : (Finset.univ \ B.toFinset).card = p := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hBfin_card]; omega
    let e0 : Fin p ≃ B.toFinset := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBfin_card])).symm
    let e1 : Fin p ≃ (Finset.univ \ B.toFinset : Finset (Fin (2 * p))) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBc_card])).symm
    let eInv : Fin 2 × Fin p → Fin (2 * p) := fun x => if x.1 = 0 then (e0 x.2).1 else (e1 x.2).1
    have heInv_inj : Function.Injective eInv := by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
      dsimp [eInv] at heq
      by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
      · rw [if_pos h1, if_pos h2] at heq
        exact Prod.ext (h1.trans h2.symm) (e0.injective (Subtype.ext heq))
      · exfalso
        rw [if_pos h1, if_neg h2] at heq
        exact (Finset.mem_sdiff.mp (e1 j₂).2).2 (heq ▸ (e0 j₁).2)
      · exfalso
        rw [if_neg h1, if_pos h2] at heq
        exact (Finset.mem_sdiff.mp (e1 j₁).2).2 (heq.symm ▸ (e0 j₂).2)
      · rw [if_neg h1, if_neg h2] at heq
        have hi : i₁ = i₂ := by fin_cases i₁ <;> fin_cases i₂ <;> simp_all
        exact Prod.ext hi (e1.injective (Subtype.ext heq))
    let e : Fin (2 * p) ≃ Fin 2 × Fin p := (Equiv.ofBijective eInv
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨heInv_inj, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]⟩)).symm
    have he_memB : ∀ x : Fin (2 * p), (e x).1 = 0 ↔ x ∈ B := by
      intro x
      have hx : eInv (e x) = x := e.symm_apply_apply x
      constructor
      · intro h0
        have : (e0 (e x).2).1 = x := by dsimp [eInv] at hx; rw [if_pos h0] at hx; exact hx
        rw [← this]; exact Set.mem_toFinset.mp (e0 (e x).2).2
      · intro hxB
        by_contra hne0
        have : (e1 (e x).2).1 = x := by dsimp [eInv] at hx; rw [if_neg hne0] at hx; exact hx
        exact (Finset.mem_sdiff.mp (e1 (e x).2).2).2 (this.symm ▸ Set.mem_toFinset.mpr hxB)
    have hG_le_W : G.1.map (permCongrMul e).toMonoidHom ≤ W := by
      rintro _ ⟨g, hgG, rfl⟩ i j
      change (e (g (e.symm (i, j)))).1 = (e (g (e.symm (i, ⟨0, hp0⟩)))).1
      have hsame : ∀ a b : Fin (2 * p), (a ∈ B ↔ b ∈ B) → (g a ∈ B ↔ g b ∈ B) := by
        intro a b hab
        have hblk : g • B = B ∨ _root_.Disjoint (g • B) B := by
          by_cases h : g • B = B
          · exact Or.inl h
          · right
            have := hBblk (g₁ := ⟨g, hgG⟩) (g₂ := 1) (by simpa using h)
            simpa [one_smul] using this
        rcases hblk with heq | hdj
        · have hmem : ∀ z : Fin (2 * p), g z ∈ B ↔ z ∈ B := by
            intro z; constructor
            · intro hgz
              rw [← heq] at hgz
              obtain ⟨w, hwB, hgw⟩ := hgz
              exact (g.injective hgw) ▸ hwB
            · intro hz; rw [← heq]; exact ⟨z, hz, rfl⟩
          rw [hmem a, hmem b, hab]
        · have hcompl : g • B = Bᶜ := by
            apply Set.eq_of_subset_of_ncard_le (show g • B ⊆ Bᶜ from fun x hx hxB => Set.disjoint_left.mp hdj hx hxB)
            have h1 : (g • B).ncard = p := by
              change (g '' B).ncard = p
              rw [Set.ncard_image_of_injective B g.injective]; exact hBcard
            have h2 : Bᶜ.ncard = p := by
              rw [Set.ncard_eq_toFinset_card' Bᶜ]
              have : Bᶜ.toFinset = Finset.univ \ B.toFinset := by ext z; simp
              rw [this, hBc_card]
            rw [h1, h2]
          have hmem : ∀ z : Fin (2 * p), g z ∈ B ↔ z ∉ B := by
            intro z; constructor
            · intro hgz hzB
              have : g z ∈ Bᶜ := hcompl ▸ ⟨z, hzB, rfl⟩
              exact this hgz
            · intro hznB
              by_contra hgznB
              have : g z ∈ g • B := hcompl.symm ▸ hgznB
              obtain ⟨w, hwB, hgw⟩ := this
              exact hznB ((g.injective hgw) ▸ hwB)
          rw [hmem a, hmem b, hab]
      have h1 : e.symm (i, j) ∈ B ↔ e.symm (i, ⟨0, hp0⟩) ∈ B := by
        rw [← he_memB, ← he_memB, e.apply_symm_apply, e.apply_symm_apply]
      have h2 := hsame _ _ h1
      rw [← he_memB, ← he_memB] at h2
      have hfin2 : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b := by decide
      exact hfin2 _ _ h2
    let G' : Subgroup W := (G.1.map (permCongrMul e).toMonoidHom).subgroupOf W
    have hcard_GG' : Nat.card G.1 = Nat.card G' := by
      have h1 : Nat.card G.1 = Nat.card (G.1.map (permCongrMul e).toMonoidHom) :=
        Nat.card_congr (Equiv.ofBijective (fun g : G.1 => (⟨permCongrMul e g.1, ⟨g.1, g.2, rfl⟩⟩ : G.1.map (permCongrMul e).toMonoidHom))
          ⟨fun _ _ h => Subtype.ext ((permCongrMul e).injective (congrArg Subtype.val h)),
           fun ⟨_, g, hg, heq⟩ => ⟨⟨g, hg⟩, Subtype.ext heq⟩⟩)
      have h2 : Nat.card G' = Nat.card (G.1.map (permCongrMul e).toMonoidHom) :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hG_le_W).toEquiv
      exact h1.trans h2.symm
    have hex_τ : ∃ τ ∈ G', (τ.1 (0, ⟨0, hp0⟩)).1 = 1 := by
      obtain ⟨g, hg⟩ := hGtrans.exists_smul_eq (e.symm (0, ⟨0, hp0⟩)) (e.symm (1, ⟨0, hp0⟩))
      have hmemW : permCongrMul e g.1 ∈ W := hG_le_W ⟨g.1, g.2, rfl⟩
      refine ⟨⟨permCongrMul e g.1, hmemW⟩, ⟨g.1, g.2, rfl⟩, ?_⟩
      change (e (g.1 (e.symm (0, ⟨0, hp0⟩)))).1 = 1
      have hg' : (g.1 : Perm (Fin (2 * p))) (e.symm (0, ⟨0, hp0⟩)) = e.symm (1, ⟨0, hp0⟩) := hg
      rw [hg', e.apply_symm_apply]
    let N := G'.subgroupOf WF
    let H0 := N.map p0
    have hH0_trans : IsPretransitive H0 (Fin p) := by
      constructor; intro a b
      obtain ⟨g, hg⟩ := hGtrans.exists_smul_eq (e.symm (0, a)) (e.symm (0, b))
      have hg' : (g.1 : Perm (Fin (2 * p))) (e.symm (0, a)) = e.symm (0, b) := hg
      have hmemW : permCongrMul e g.1 ∈ W := hG_le_W ⟨g.1, g.2, rfl⟩
      let gw : W := ⟨permCongrMul e g.1, hmemW⟩
      have hgw_0 : (gw.1 (0, ⟨0, hp0⟩)).1 = 0 := by
        rw [← gw.2 0 a]
        change (e (g.1 (e.symm (0, a)))).1 = 0
        rw [hg', e.apply_symm_apply]
      have hgw_WF : gw ∈ WF := by
        intro i j
        have h1 : (gw.1 (1, ⟨0, hp0⟩)).1 = 1 := by
          have hinj := wreathP_fst_inj hp0 gw.2
          have hne : (gw.1 (1, ⟨0, hp0⟩)).1 ≠ 0 :=
            fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hgw_0.symm))
          have hlt := (gw.1 (1, ⟨0, hp0⟩)).1.isLt
          have : (gw.1 (1, ⟨0, hp0⟩)).1.1 ≠ 0 := fun h => hne (Fin.ext h)
          exact Fin.ext (by omega)
        rcases (by decide : ∀ a : Fin 2, a = 0 ∨ a = 1) i with rfl | rfl
        · rw [gw.2 0 j, hgw_0]
        · rw [gw.2 1 j, h1]
      refine ⟨⟨p0 ⟨gw, hgw_WF⟩, ⟨⟨gw, hgw_WF⟩, ⟨g.1, g.2, rfl⟩, rfl⟩⟩, ?_⟩
      change (e (g.1 (e.symm (0, a)))).2 = b
      rw [hg', e.apply_symm_apply]
    have hH0_prim : IsPreprimitive H0 (Fin p) :=
      IsPreprimitive.of_prime_card (by simpa [Nat.card_eq_fintype_card] using hp)
    by_cases hAlt : alternatingGroup (Fin p) ≤ H0
    · right
      refine ⟨e, ⟨G', hAlt, hex_τ⟩, ?_⟩
      have hmap_sub : G'.map W.subtype = G.1.map (permCongrMul e).toMonoidHom :=
        Subgroup.map_subgroupOf_eq_of_le hG_le_W
      rw [hmap_sub]
      ext g
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
      constructor
      · intro hg; exact ⟨permCongrMul e g, ⟨g, hg, rfl⟩, (permCongrMul e).symm_apply_apply g⟩
      · rintro ⟨_, ⟨h, hh, rfl⟩, heq⟩
        rw [(permCongrMul e).symm_apply_apply h] at heq
        rwa [← heq]
    · left
      have hH0_card : Nat.card H0 ≤ p ^ (40 * (p / R4 p + 1) * L p) := by
        simpa [Fintype.card_fin] using primitive_card_le (by rw [Fintype.card_fin]; omega) H0 hH0_prim hAlt
      obtain ⟨τ, hτG', hτ0⟩ := hex_τ
      have hH1_card : Nat.card (N.map p1) ≤ Nat.card H0 := by
        have hfin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
        have hτ1 : (τ.1 (1, ⟨0, hp0⟩)).1 = 0 := by
          have hinj := wreathP_fst_inj hp0 τ.2
          have hne : (τ.1 (1, ⟨0, hp0⟩)).1 ≠ 1 :=
            fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hτ0.symm))
          have hlt := (τ.1 (1, ⟨0, hp0⟩)).1.isLt
          have : (τ.1 (1, ⟨0, hp0⟩)).1.1 ≠ 1 := fun h => hne (Fin.ext h)
          exact Fin.ext (by omega)
        have hτi : ∀ x : Fin 2 × Fin p, (τ.1 x).1 = 1 - x.1 := by
          rintro ⟨i, j'⟩; rcases hfin2_cases i with rfl | rfl
          · rw [τ.2 0 j', hτ0]; rfl
          · rw [τ.2 1 j', hτ1]; rfl
        have hτinv : ∀ x : Fin 2 × Fin p, (τ.1⁻¹ x).1 = 1 - x.1 := by
          intro x; have h := hτi (τ.1⁻¹ x); simp at h
          exact (by decide : ∀ a b : Fin 2, a = 1 - b → b = 1 - a) _ _ h
        let u₀ : Perm (Fin p) :=
          { toFun := fun j => (τ.1 (1, j)).2
            invFun := fun j => (τ.1⁻¹ (0, j)).2
            left_inv := fun j => by
              dsimp only
              have hpair : (0, (τ.1 (1, j)).2) = τ.1 (1, j) := Prod.ext (by rw [hτi]; rfl) rfl
              rw [hpair]; simp
            right_inv := fun j => by
              dsimp only
              have hpair : (1, (τ.1⁻¹ (0, j)).2) = τ.1⁻¹ (0, j) := Prod.ext (by rw [hτinv]; rfl) rfl
              rw [hpair]; simp }
        let conjU : N.map p1 → H0 := fun b =>
          ⟨u₀ * b.1 * u₀⁻¹, by
            obtain ⟨n, hnN, hnp1⟩ := b.2
            have hmWF : τ * n.1 * τ⁻¹ ∈ WF := by
              intro i j; change (τ.1 (n.1.1 (τ.1⁻¹ (i, j)))).1 = i
              rw [hτi, n.2, hτinv]; exact (by decide : ∀ a : Fin 2, 1 - (1 - a) = a) i
            refine ⟨⟨τ * n.1 * τ⁻¹, hmWF⟩, G'.mul_mem (G'.mul_mem hτG' hnN) (G'.inv_mem hτG'), ?_⟩
            apply Equiv.Perm.ext; intro j
            change (τ.1 (n.1.1 (τ.1⁻¹ (0, j)))).2 = (u₀ * b.1 * u₀⁻¹) j
            have hpair1 : τ.1⁻¹ (0, j) = (1, u₀⁻¹ j) := Prod.ext (by rw [hτinv]; rfl) rfl
            rw [hpair1]
            have hpair2 : n.1.1 (1, u₀⁻¹ j) = (1, (p1 n) (u₀⁻¹ j)) := Prod.ext (n.2 1 _) rfl
            rw [hpair2, hnp1]; rfl⟩
        have hinj : Function.Injective conjU := by
          intro b₁ b₂ h
          have h1 : u₀ * b₁.1 * u₀⁻¹ = u₀ * b₂.1 * u₀⁻¹ := congrArg Subtype.val h
          exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
        exact Nat.card_le_card_of_injective conjU hinj
      have hN_le : Nat.card N ≤ Nat.card H0 * Nat.card (N.map p1) := by
        let emb : N → H0 × (N.map p1) := fun n => (⟨p0 n.1, ⟨n.1, n.2, rfl⟩⟩, ⟨p1 n.1, ⟨n.1, n.2, rfl⟩⟩)
        have hinj : Function.Injective emb := by
          intro n₁ n₂ h
          have h0 : p0 n₁.1 = p0 n₂.1 := congrArg (fun x => x.1.1) h
          have h1 : p1 n₁.1 = p1 n₂.1 := congrArg (fun x => x.2.1) h
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Equiv.Perm.ext
          rintro ⟨b, j⟩
          fin_cases b
          · exact Prod.ext ((n₁.1.2 0 j).trans (n₂.1.2 0 j).symm) (congrFun (congrArg DFunLike.coe h0) j)
          · exact Prod.ext ((n₁.1.2 1 j).trans (n₂.1.2 1 j).symm) (congrFun (congrArg DFunLike.coe h1) j)
        have hc := Nat.card_le_card_of_injective emb hinj
        rwa [Nat.card_prod] at hc
      have hG'_le_2N : Nat.card G' ≤ 2 * Nat.card N := by
        let f : G' → Bool × N := fun g =>
          if h : g.1 ∈ WF then (false, ⟨⟨g.1, h⟩, g.2⟩)
          else (true, ⟨⟨g.1 * τ⁻¹, by
            have hfin2_cases : ∀ a : Fin 2, a = 0 ∨ a = 1 := by decide
            have hg0 : (g.1.1 (0, ⟨0, hp0⟩)).1 = 1 := by
              by_contra hne1
              have h0 : (g.1.1 (0, ⟨0, hp0⟩)).1 = 0 := by
                have hlt := (g.1.1 (0, ⟨0, hp0⟩)).1.isLt
                have : (g.1.1 (0, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne1 (Fin.ext e)
                exact Fin.ext (by omega)
              have h1 : (g.1.1 (1, ⟨0, hp0⟩)).1 = 1 := by
                have hinj := wreathP_fst_inj hp0 g.1.2
                have hne0 : (g.1.1 (1, ⟨0, hp0⟩)).1 ≠ 0 :=
                  fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans h0.symm))
                have hlt := (g.1.1 (1, ⟨0, hp0⟩)).1.isLt
                have : (g.1.1 (1, ⟨0, hp0⟩)).1.1 ≠ 0 := fun e => hne0 (Fin.ext e)
                exact Fin.ext (by omega)
              apply h; intro i j; rcases hfin2_cases i with rfl | rfl
              · rw [g.1.2 0 j, h0]
              · rw [g.1.2 1 j, h1]
            have hg1 : (g.1.1 (1, ⟨0, hp0⟩)).1 = 0 := by
              have hinj := wreathP_fst_inj hp0 g.1.2
              have hne : (g.1.1 (1, ⟨0, hp0⟩)).1 ≠ 1 :=
                fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hg0.symm))
              have hlt := (g.1.1 (1, ⟨0, hp0⟩)).1.isLt
              have : (g.1.1 (1, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne (Fin.ext e)
              exact Fin.ext (by omega)
            have hτ1 : (τ.1 (1, ⟨0, hp0⟩)).1 = 0 := by
              have hinj := wreathP_fst_inj hp0 τ.2
              have hne : (τ.1 (1, ⟨0, hp0⟩)).1 ≠ 1 :=
                fun h => (by decide : (1 : Fin 2) ≠ 0) (hinj (h.trans hτ0.symm))
              have hlt := (τ.1 (1, ⟨0, hp0⟩)).1.isLt
              have : (τ.1 (1, ⟨0, hp0⟩)).1.1 ≠ 1 := fun e => hne (Fin.ext e)
              exact Fin.ext (by omega)
            have hgi : ∀ x : Fin 2 × Fin p, (g.1.1 x).1 = 1 - x.1 := by
              rintro ⟨a, b⟩; rcases hfin2_cases a with rfl | rfl
              · rw [g.1.2 0 b, hg0]; rfl
              · rw [g.1.2 1 b, hg1]; rfl
            have hτi : ∀ x : Fin 2 × Fin p, (τ.1 x).1 = 1 - x.1 := by
              rintro ⟨a, b⟩; rcases hfin2_cases a with rfl | rfl
              · rw [τ.2 0 b, hτ0]; rfl
              · rw [τ.2 1 b, hτ1]; rfl
            have hτinv : ∀ x : Fin 2 × Fin p, (τ.1⁻¹ x).1 = 1 - x.1 := by
              intro x; have hx := hτi (τ.1⁻¹ x); simp at hx
              exact (by decide : ∀ a b : Fin 2, a = 1 - b → b = 1 - a) _ _ hx
            intro i j; change (g.1.1 (τ.1⁻¹ (i, j))).1 = i
            rw [hgi, hτinv]; exact (by decide : ∀ a : Fin 2, 1 - (1 - a) = a) i⟩, G'.mul_mem g.2 (G'.inv_mem hτG')⟩)
        have hinj : Function.Injective f := by
          intro g₁ g₂ h
          dsimp [f] at h
          split_ifs at h with h1 h2
          · exact Subtype.ext (congrArg (fun x => x.2.1.1) h)
          · exact (Bool.false_ne_true (congrArg Prod.fst h)).elim
          · exact (Bool.false_ne_true (congrArg Prod.fst h).symm).elim
          · have hmul : g₁.1 * τ⁻¹ = g₂.1 * τ⁻¹ := congrArg (fun x => x.2.1.1) h
            exact Subtype.ext (mul_right_cancel hmul)
        have hc := Nat.card_le_card_of_injective f hinj
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hc
        exact hc
      calc
        Nat.card G.1 = Nat.card G' := hcard_GG'
        _ ≤ 2 * Nat.card N := hG'_le_2N
        _ ≤ 2 * (Nat.card H0 * Nat.card (N.map p1)) := Nat.mul_le_mul_left 2 hN_le
        _ ≤ 2 * (Nat.card H0 * Nat.card H0) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hH1_card)
        _ ≤ 2 * (p ^ (40 * (p / R4 p + 1) * L p) * p ^ (40 * (p / R4 p + 1) * L p)) :=
              Nat.mul_le_mul_left 2 (Nat.mul_le_mul hH0_card hH0_card)
        _ = 2 * p ^ (80 * (p / R4 p + 1) * L p) := by rw [← pow_add]; ring_nf
  -- Split T into T1 (small card) and T2 (conjugate into WAlt)
  let T1 := {G : Subgroup (Perm (Fin (2 * p))) // Nat.card G ≤ 2 * p ^ (80 * (p / R4 p + 1) * L p)}
  let T2 := {G : T // ∃ (e : Fin (2 * p) ≃ Fin 2 × Fin p) (G' : WAlt),
    G.1 = (G'.1.map W.subtype).map (permCongrMul e).symm.toMonoidHom}
  have hT1_le : Nat.card T1 ≤ ((2 * p).factorial) ^ (Nat.log 2 (2 * p ^ (80 * (p / R4 p + 1) * L p))) := by
    have h := card_subgroups_le_of_card_le (fun G : Subgroup (Perm (Fin (2 * p))) =>
        Nat.card G ≤ 2 * p ^ (80 * (p / R4 p + 1) * L p))
      (2 * p ^ (80 * (p / R4 p + 1) * L p)) (fun _ h => h)
    rwa [Fintype.card_perm, Fintype.card_fin] at h
  have hT2_le : Nat.card T2 ≤ (2 * p).factorial * ((16 + 2 * (p.factorial) ^ 2) * (2 * p).factorial) := by
    choose eC G'C hC using fun G : T2 => G.2
    have hinj : Function.Injective (fun G : T2 => (eC G, G'C G)) := by
      intro G₁ G₂ h
      dsimp only at h
      exact Subtype.ext (Subtype.ext (by rw [hC G₁, hC G₂, (Prod.mk.inj h).1, (Prod.mk.inj h).2]))
    have hc := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card (α := T2), ← Nat.card_eq_fintype_card (α := WAlt)] at hc
    have hcard_e : Fintype.card (Fin (2 * p) ≃ Fin 2 × Fin p) = (2 * p).factorial := by
      let e0 : Fin (2 * p) ≃ Fin 2 × Fin p :=
        Fintype.equivOfCardEq (by rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin])
      have hcongr : (Fin (2 * p) ≃ Fin 2 × Fin p) ≃ Perm (Fin (2 * p)) :=
        { toFun := fun f => f.trans e0.symm
          invFun := fun f => f.trans e0
          left_inv := fun f => Equiv.ext (fun x => by simp)
          right_inv := fun f => Equiv.ext (fun x => by simp) }
      rw [Fintype.card_congr hcongr, Fintype.card_perm, Fintype.card_fin]
    rw [hcard_e] at hc
    exact hc.trans (Nat.mul_le_mul_left _ (card_wreathP_alt_subgroups_le hp (by omega)))
  let splitT : T → T1 ⊕ T2 := fun G =>
    if h : Nat.card G.1 ≤ 2 * p ^ (80 * (p / R4 p + 1) * L p) then Sum.inl ⟨G.1, h⟩
    else Sum.inr ⟨G, (hsplit_G G).resolve_left h⟩
  have hsplit_inj : Function.Injective splitT := by
    intro G₁ G₂ h
    dsimp [splitT] at h
    by_cases h1 : Nat.card G₁.1 ≤ 2 * p ^ (80 * (p / R4 p + 1) * L p) <;>
      by_cases h2 : Nat.card G₂.1 ≤ 2 * p ^ (80 * (p / R4 p + 1) * L p)
    · simp only [dif_pos h1, dif_pos h2] at h
      exact Subtype.ext (congrArg (fun x : T1 => x.1) (Sum.inl.inj h))
    · simp only [dif_pos h1, dif_neg h2] at h; cases h
    · simp only [dif_neg h1, dif_pos h2] at h; cases h
    · simp only [dif_neg h1, dif_neg h2] at h
      exact congrArg (fun x : T2 => x.1) (Sum.inr.inj h)
  have hc := Fintype.card_le_of_injective splitT hsplit_inj
  rw [Fintype.card_sum, ← Nat.card_eq_fintype_card (α := T),
      ← Nat.card_eq_fintype_card (α := T1), ← Nat.card_eq_fintype_card (α := T2)] at hc
  exact hc.trans (Nat.add_le_add hT1_le hT2_le)

private lemma a_two_mul_prime_le {p : ℕ} (hp : p.Prime) (hp_big : 200000 ≤ p) :
    OMA.S_oeis_a337015.a (2 * p) ≤
      2 +
      ((2 * p).factorial) ^ (Nat.log 2 ((2 * p) ^ (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)))) +
      (2 * p).factorial *
        (2 * 2 ^ (3 * p) +
          (p.factorial) ^ (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p))) *
            2 ^ (p * (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p)) + 1))) +
      (((2 * p).factorial) ^ (Nat.log 2 (2 * p ^ (80 * (p / R4 p + 1) * L p))) +
        (2 * p).factorial * ((16 + 2 * (p.factorial) ^ 2) * (2 * p).factorial)) := by
  classical
  let All := {G : Subgroup (Perm (Fin (2 * p))) // IsPretransitive G (Fin (2 * p))}
  let C_A1 := {G : Subgroup (Perm (Fin (2 * p))) // alternatingGroup (Fin (2 * p)) ≤ G}
  let C_A2 := {G : Subgroup (Perm (Fin (2 * p))) // IsPreprimitive G (Fin (2 * p)) ∧ ¬ alternatingGroup (Fin (2 * p)) ≤ G}
  let C_B := {G : Subgroup (Perm (Fin (2 * p))) //
    IsPretransitive G (Fin (2 * p)) ∧ ∃ B : Set (Fin (2 * p)), IsBlock G B ∧ B.ncard = 2}
  let C_C := {G : Subgroup (Perm (Fin (2 * p))) //
    IsPretransitive G (Fin (2 * p)) ∧ ∃ B : Set (Fin (2 * p)), IsBlock G B ∧ B.ncard = p}
  have hclassify : ∀ G : All,
      alternatingGroup (Fin (2 * p)) ≤ G.1 ∨
      (IsPreprimitive G.1 (Fin (2 * p)) ∧ ¬ alternatingGroup (Fin (2 * p)) ≤ G.1) ∨
      (∃ B : Set (Fin (2 * p)), IsBlock G.1 B ∧ B.ncard = 2) ∨
      (∃ B : Set (Fin (2 * p)), IsBlock G.1 B ∧ B.ncard = p) := by
    intro G
    by_cases hprim : IsPreprimitive G.1 (Fin (2 * p))
    · by_cases hA : alternatingGroup (Fin (2 * p)) ≤ G.1
      · exact Or.inl hA
      · exact Or.inr (Or.inl ⟨hprim, hA⟩)
    · right; right
      let _ : IsPretransitive G.1 (Fin (2 * p)) := G.2
      have hexB : ∃ B : Set (Fin (2 * p)), IsBlock G.1 B ∧ ¬ IsTrivialBlock B := by
        by_contra h; push Not at h
        exact hprim ⟨fun {B} hB => h B hB⟩
      obtain ⟨B, hBblk, hBntriv⟩ := hexB
      have hB_nontriv : B.Nontrivial := Set.not_subsingleton_iff.mp (fun hs => hBntriv (Or.inl hs))
      have hB_ne : B.Nonempty := hB_nontriv.nonempty
      have hB_ge2 : 2 ≤ B.ncard := by
        obtain ⟨x, hx, y, hy, hxy⟩ := hB_nontriv
        have h := Set.ncard_le_ncard (Set.pair_subset hx hy) (Set.toFinite B)
        rwa [Set.ncard_pair hxy] at h
      have hB_lt : B.ncard < 2 * p := by
        have hss : B ⊂ Set.univ := Set.ssubset_univ_iff.mpr (fun hu => hBntriv (Or.inr hu))
        have h := Set.ncard_lt_ncard hss (Set.toFinite _)
        rwa [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
      have hB_dvd : B.ncard ∣ 2 * p := by
        have := hBblk.ncard_dvd_card hB_ne
        rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at this
      have h2_or_p : B.ncard = 2 ∨ B.ncard = p := by
        by_cases hpdvd : p ∣ B.ncard
        · right
          obtain ⟨k, hk⟩ := hpdvd
          rcases k with _ | _ | k
          · simp at hk; omega
          · simpa using hk
          · have : 2 * p ≤ p * (k + 1 + 1) := by nlinarith only [hp_big]
            omega
        · left
          have hcop : Nat.Coprime B.ncard p := (hp.coprime_iff_not_dvd.mpr hpdvd).symm
          have h2 : B.ncard ∣ 2 := hcop.dvd_of_dvd_mul_right hB_dvd
          have hle2 := Nat.le_of_dvd (by decide) h2
          omega
      rcases h2_or_p with h2 | hp'
      · exact Or.inl ⟨B, hBblk, h2⟩
      · exact Or.inr ⟨B, hBblk, hp'⟩
  let f : All → (C_A1 ⊕ C_A2) ⊕ (C_B ⊕ C_C) := fun G =>
    if h1 : alternatingGroup (Fin (2 * p)) ≤ G.1 then Sum.inl (Sum.inl ⟨G.1, h1⟩)
    else if h2 : IsPreprimitive G.1 (Fin (2 * p)) then Sum.inl (Sum.inr ⟨G.1, h2, h1⟩)
    else if h3 : ∃ B : Set (Fin (2 * p)), IsBlock G.1 B ∧ B.ncard = 2 then Sum.inr (Sum.inl ⟨G.1, G.2, h3⟩)
    else Sum.inr (Sum.inr ⟨G.1, G.2, by
      rcases hclassify G with ha | ⟨hb, _⟩ | hc | hd
      · exact (h1 ha).elim
      · exact (h2 hb).elim
      · exact (h3 hc).elim
      · exact hd⟩)
  have hf_inj : Function.Injective f := by
    intro G₁ G₂ heq
    dsimp [f] at heq
    split_ifs at heq
    all_goals try cases heq
    · exact Subtype.ext (congrArg (fun x : C_A1 => x.1) (Sum.inl.inj (Sum.inl.inj heq)))
    · exact Subtype.ext (congrArg (fun x : C_A2 => x.1) (Sum.inr.inj (Sum.inl.inj heq)))
    · exact Subtype.ext (congrArg (fun x : C_B => x.1) (Sum.inl.inj (Sum.inr.inj heq)))
    · exact Subtype.ext (congrArg (fun x : C_C => x.1) (Sum.inr.inj (Sum.inr.inj heq)))
  have hc := Fintype.card_le_of_injective f hf_inj
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum,
      ← Nat.card_eq_fintype_card (α := All), ← Nat.card_eq_fintype_card (α := C_A1),
      ← Nat.card_eq_fintype_card (α := C_A2), ← Nat.card_eq_fintype_card (α := C_B),
      ← Nat.card_eq_fintype_card (α := C_C)] at hc
  have hA1 : Nat.card C_A1 ≤ 2 := card_subgroups_ge_alternating (by rw [Fintype.card_fin]; omega)
  have hA2 : Nat.card C_A2 ≤
      ((2 * p).factorial) ^ (Nat.log 2 ((2 * p) ^ (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)))) := by
    have h := card_subgroups_le_of_card_le
      (fun G : Subgroup (Perm (Fin (2 * p))) => IsPreprimitive G (Fin (2 * p)) ∧ ¬ alternatingGroup (Fin (2 * p)) ≤ G)
      ((2 * p) ^ (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)))
      (fun G ⟨hprim, hnalt⟩ => by
        simpa [Fintype.card_fin] using primitive_card_le (by rw [Fintype.card_fin]; omega) G hprim hnalt)
    rwa [Fintype.card_perm, Fintype.card_fin] at h
  have hB : Nat.card C_B ≤ _ := card_caseB_le hp hp_big
  have hC : Nat.card C_C ≤ _ := card_caseC_le hp hp_big
  change Nat.card All ≤ _
  omega

private lemma poly_lt_two_pow (n : ℕ) (hn : 250 ≤ n) :
    12000 * (4 * n + 6) ^ 3 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : 12000 * (4 * 250 + 6) ^ 3 < 2 ^ 45 := by norm_num
    have h2 : 2 ^ 45 ≤ 2 ^ 250 := Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le h1 h2
  | succ n hn ih =>
    have hstep : (4 * (n + 1) + 6) ^ 3 ≤ 2 * (4 * n + 6) ^ 3 := by
      have hsq : 250 * 250 ≤ n ^ 2 := by nlinarith only [hn]
      nlinarith only [hn, hsq]
    calc
      12000 * (4 * (n + 1) + 6) ^ 3 ≤ 12000 * (2 * (4 * n + 6) ^ 3) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (12000 * (4 * n + 6) ^ 3) := by ring
      _ < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 ^ (n + 1) := by rw [pow_succ']

private lemma main_disproof : ¬ (type_of% @OMA.S_oeis_a337015.main) := by
  intro hmain
  have hex_p : ∃ p : ℕ, 200000 ≤ p ∧ 1000 ≤ Nat.log 2 p ∧ p.Prime := by
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes ((2 ^ 250) ^ 4)
    have h1 : 200000 ≤ (2 ^ 250) ^ 4 := by
      have ha : 200000 ≤ 2 ^ 18 := by norm_num
      have hb : 2 ^ 18 ≤ 2 ^ 250 := Nat.pow_le_pow_right (by decide) (by decide)
      have hc : 2 ^ 250 ≤ (2 ^ 250) ^ 4 := Nat.le_self_pow (by decide) _
      exact ha.trans (hb.trans hc)
    have hlog : 1000 ≤ Nat.log 2 p := by
      have h250 : 250 * 4 ≤ Nat.log 2 p := by
        apply Nat.le_log_of_pow_le (by decide)
        rw [pow_mul]; exact hp_ge
      exact h250
    exact ⟨p, h1.trans hp_ge, hlog, hp_prime⟩
  obtain ⟨p, hp_big, hk_ge', hp_prime⟩ := hex_p
  let k := Nat.log 2 p
  have hk_ge : 1000 ≤ k := hk_ge'
  have h2k_le : 2 ^ k ≤ p := Nat.pow_log_le_self 2 (by omega)
  have hp_lt : p < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) p
  have h2p_lt : 2 * p < 2 ^ (k + 2) := by
    have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega
  have hLp : L p ≤ k + 2 := by
    unfold L; omega
  have hL2p : L (2 * p) ≤ k + 2 := by
    unfold L
    have : Nat.log 2 (2 * p) < k + 2 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr h2p_lt
    omega
  have hR4_p : 2 ^ (k / 4) ≤ R4 p := by
    unfold R4
    apply Nat.le_sqrt.mpr
    apply Nat.le_sqrt.mpr
    have h4 : 2 ^ (k / 4) * 2 ^ (k / 4) * (2 ^ (k / 4) * 2 ^ (k / 4)) = 2 ^ (4 * (k / 4)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [h4]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans h2k_le
  have hR4_2p : 2 ^ (k / 4) ≤ R4 (2 * p) :=
    hR4_p.trans (Nat.sqrt_le_sqrt (Nat.sqrt_le_sqrt (by omega)))
  have hdiv_2p : 2 * p / R4 (2 * p) + 1 ≤ 2 ^ (k + 2 - k / 4) := by
    have hpos : 0 < R4 (2 * p) := lt_of_lt_of_le (by positivity) hR4_2p
    have hlt : 2 * p / R4 (2 * p) < 2 ^ (k + 2 - k / 4) := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      calc
        2 * p < 2 ^ (k + 2) := h2p_lt
        _ = 2 ^ (k + 2 - k / 4) * 2 ^ (k / 4) := by rw [← pow_add, show k + 2 - k / 4 + k / 4 = k + 2 by omega]
        _ ≤ 2 ^ (k + 2 - k / 4) * R4 (2 * p) := Nat.mul_le_mul_left _ hR4_2p
    omega
  have hdiv_p : p / R4 p + 1 ≤ 2 ^ (k + 2 - k / 4) := by
    have hpos : 0 < R4 p := lt_of_lt_of_le (by positivity) hR4_p
    have hlt : p / R4 p < 2 ^ (k + 2 - k / 4) := by
      rw [Nat.div_lt_iff_lt_mul hpos]
      calc
        p < 2 ^ (k + 2) := lt_trans hp_lt (Nat.pow_lt_pow_right (by decide) (by omega))
        _ = 2 ^ (k + 2 - k / 4) * 2 ^ (k / 4) := by rw [← pow_add, show k + 2 - k / 4 + k / 4 = k + 2 by omega]
        _ ≤ 2 ^ (k + 2 - k / 4) * R4 p := Nat.mul_le_mul_left _ hR4_p
    omega
  let D := 80 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 + 1
  have hd1_le : Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p)) ≤ D := by
    have h1 : p ^ (40 * (p / R4 p + 1) * L p) ≤ 2 ^ D := by
      have hexp : (k + 2) * (40 * (p / R4 p + 1) * L p) ≤ D := by
        have ha : p / R4 p + 1 ≤ 2 ^ (k + 2 - k / 4) := hdiv_p
        have hb : L p ≤ k + 2 := hLp
        have hc : (p / R4 p + 1) * L p ≤ 2 ^ (k + 2 - k / 4) * (k + 2) := Nat.mul_le_mul ha hb
        dsimp [D]
        have hmul := Nat.mul_le_mul_left (40 * (k + 2)) hc
        have hl : 40 * (k + 2) * ((p / R4 p + 1) * L p) = (k + 2) * (40 * (p / R4 p + 1) * L p) := by ring
        have hr : 40 * (k + 2) * (2 ^ (k + 2 - k / 4) * (k + 2)) = 40 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 := by ring
        have h40 : 40 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 ≤ 80 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 40 ≤ 80))
        rw [hl, hr] at hmul; omega
      calc
        p ^ (40 * (p / R4 p + 1) * L p) ≤ (2 ^ (k + 2)) ^ (40 * (p / R4 p + 1) * L p) :=
          Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ ((k + 2) * (40 * (p / R4 p + 1) * L p)) := (pow_mul _ _ _).symm
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hexp
    exact (Nat.log_mono_right h1).trans (by rw [Nat.log_pow (by decide)])
  have hd2_le : Nat.log 2 ((2 * p) ^ (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p))) ≤ D := by
    have h1 : (2 * p) ^ (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)) ≤ 2 ^ D := by
      have hexp : (k + 2) * (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)) ≤ D := by
        have hc : (2 * p / R4 (2 * p) + 1) * L (2 * p) ≤ 2 ^ (k + 2 - k / 4) * (k + 2) :=
          Nat.mul_le_mul hdiv_2p hL2p
        dsimp [D]
        have hmul := Nat.mul_le_mul_left (40 * (k + 2)) hc
        have hl : 40 * (k + 2) * ((2 * p / R4 (2 * p) + 1) * L (2 * p)) =
            (k + 2) * (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)) := by ring
        have hr : 40 * (k + 2) * (2 ^ (k + 2 - k / 4) * (k + 2)) = 40 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 := by ring
        have h40 : 40 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 ≤ 80 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 40 ≤ 80))
        rw [hl, hr] at hmul; omega
      calc
        (2 * p) ^ (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)) ≤
            (2 ^ (k + 2)) ^ (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)) :=
          Nat.pow_le_pow_left h2p_lt.le _
        _ = 2 ^ ((k + 2) * (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p))) := (pow_mul _ _ _).symm
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hexp
    exact (Nat.log_mono_right h1).trans (by rw [Nat.log_pow (by decide)])
  have hd3_le : Nat.log 2 (2 * p ^ (80 * (p / R4 p + 1) * L p)) ≤ D := by
    have h1 : 2 * p ^ (80 * (p / R4 p + 1) * L p) ≤ 2 ^ D := by
      have hexp : 1 + (k + 2) * (80 * (p / R4 p + 1) * L p) ≤ D := by
        have hc : (p / R4 p + 1) * L p ≤ 2 ^ (k + 2 - k / 4) * (k + 2) := Nat.mul_le_mul hdiv_p hLp
        dsimp [D]
        have hmul := Nat.mul_le_mul_left (80 * (k + 2)) hc
        have hl : 80 * (k + 2) * ((p / R4 p + 1) * L p) = (k + 2) * (80 * (p / R4 p + 1) * L p) := by ring
        have hr : 80 * (k + 2) * (2 ^ (k + 2 - k / 4) * (k + 2)) = 80 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 := by ring
        rw [hl, hr] at hmul; omega
      calc
        2 * p ^ (80 * (p / R4 p + 1) * L p) ≤ 2 * (2 ^ (k + 2)) ^ (80 * (p / R4 p + 1) * L p) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (by omega) _)
        _ = 2 ^ (1 + (k + 2) * (80 * (p / R4 p + 1) * L p)) := by rw [← pow_mul, pow_add, pow_one]
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by decide) hexp
    exact (Nat.log_mono_right h1).trans (by rw [Nat.log_pow (by decide)])
  have hfac_2p : (2 * p).factorial ≤ 2 ^ (2 * p * (k + 2)) := by
    calc
      (2 * p).factorial ≤ (2 * p) ^ (2 * p) := Nat.factorial_le_pow (2 * p)
      _ ≤ (2 ^ (k + 2)) ^ (2 * p) := Nat.pow_le_pow_left h2p_lt.le _
      _ = 2 ^ (2 * p * (k + 2)) := by rw [← pow_mul, mul_comm]
  have hfac_p : p.factorial ≤ 2 ^ (2 * p * (k + 2)) :=
    (Nat.factorial_le (by omega)).trans hfac_2p
  let B := 4 * p * (k + 2) * D
  have hD_ge10 : 10 ≤ D := by
    dsimp [D]
    have h1 : 1 ≤ 2 ^ (k + 2 - k / 4) := Nat.one_le_two_pow
    have h2 : 1 ≤ (k + 2) ^ 2 := Nat.succ_le_of_lt (by positivity)
    nlinarith only [h1, h2]
  have h1_le_B : 1 ≤ B := by
    dsimp [B]
    have : 0 < 4 * p * (k + 2) * D := by
      have : 0 < p := by omega
      have : 0 < k + 2 := by omega
      have : 0 < D := by omega
      positivity
    omega
  have hpiece1 : 2 ≤ 2 ^ B := by
    simpa [pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1_le_B
  have hpiece2 : ((2 * p).factorial) ^ (Nat.log 2 ((2 * p) ^ (40 * (2 * p / R4 (2 * p) + 1) * L (2 * p)))) ≤ 2 ^ B := by
    calc
      _ ≤ (2 ^ (2 * p * (k + 2))) ^ D :=
            (Nat.pow_le_pow_left hfac_2p _).trans (Nat.pow_le_pow_right (by positivity) hd2_le)
      _ = 2 ^ (2 * p * (k + 2) * D) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (k + 2) (Nat.mul_le_mul_right p (by decide : 2 ≤ 4))))
  have hpiece3a : (2 * p).factorial * (2 * 2 ^ (3 * p)) ≤ 2 ^ B := by
    have hexp : 2 * p * (k + 2) + (1 + 3 * p) ≤ B := by
      dsimp [B]
      have h1 : 2 * p * (k + 2) + (1 + 3 * p) ≤ 6 * p * (k + 2) := by
        have h13 : 1 + 3 * p ≤ 4 * p * (k + 2) := by nlinarith only [hp_big, hk_ge]
        have hsum : 2 * p * (k + 2) + 4 * p * (k + 2) = 6 * p * (k + 2) := by ring
        omega
      have h2 : 6 * p * (k + 2) ≤ 4 * p * (k + 2) * D := by
        have : 6 ≤ 4 * D := by omega
        calc 6 * p * (k + 2) = 6 * (p * (k + 2)) := by ring
          _ ≤ (4 * D) * (p * (k + 2)) := Nat.mul_le_mul_right _ this
          _ = 4 * p * (k + 2) * D := by ring
      exact h1.trans h2
    calc
      (2 * p).factorial * (2 * 2 ^ (3 * p)) ≤ 2 ^ (2 * p * (k + 2)) * 2 ^ (1 + 3 * p) := by
        rw [pow_add, pow_one]; exact Nat.mul_le_mul_right _ hfac_2p
      _ = 2 ^ (2 * p * (k + 2) + (1 + 3 * p)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hexp
  have hpiece3b : (2 * p).factorial * ((p.factorial) ^ (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p))) *
      2 ^ (p * (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p)) + 1))) ≤ 2 ^ B := by
    have hexp : 2 * p * (k + 2) + (2 * p * (k + 2) * D + p * (D + 1)) ≤ B := by
      dsimp [B]
      have h1 : 2 * p * (k + 2) ≤ p * (k + 2) * D := by
        calc 2 * p * (k + 2) = (p * (k + 2)) * 2 := by ring
          _ ≤ (p * (k + 2)) * D := Nat.mul_le_mul_left _ (by omega)
      have h2 : p * (D + 1) ≤ p * (k + 2) * D := by
        have hD1 : D + 1 ≤ 2 * D := by omega
        calc p * (D + 1) ≤ p * (2 * D) := Nat.mul_le_mul_left p hD1
          _ = (p * D) * 2 := by ring
          _ ≤ (p * D) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
          _ = p * (k + 2) * D := by ring
      have hsum : 2 * p * (k + 2) * D + p * (k + 2) * D + p * (k + 2) * D = 4 * p * (k + 2) * D := by ring
      omega
    calc
      _ ≤ 2 ^ (2 * p * (k + 2)) * ((2 ^ (2 * p * (k + 2))) ^ D * 2 ^ (p * (D + 1))) := by
            refine Nat.mul_le_mul hfac_2p (Nat.mul_le_mul ?_ ?_)
            · exact (Nat.pow_le_pow_left hfac_p _).trans (Nat.pow_le_pow_right (by positivity) hd1_le)
            · exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left p (by omega))
      _ = 2 ^ (2 * p * (k + 2) + (2 * p * (k + 2) * D + p * (D + 1))) := by
            rw [← pow_mul, ← pow_add, ← pow_add]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hexp
  have hpiece4 : ((2 * p).factorial) ^ (Nat.log 2 (2 * p ^ (80 * (p / R4 p + 1) * L p))) ≤ 2 ^ B := by
    calc
      _ ≤ (2 ^ (2 * p * (k + 2))) ^ D :=
            (Nat.pow_le_pow_left hfac_2p _).trans (Nat.pow_le_pow_right (by positivity) hd3_le)
      _ = 2 ^ (2 * p * (k + 2) * D) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_right D (Nat.mul_le_mul_right (k + 2) (Nat.mul_le_mul_right p (by decide : 2 ≤ 4))))
  have hpiece5 : (2 * p).factorial * ((16 + 2 * (p.factorial) ^ 2) * (2 * p).factorial) ≤ 2 ^ B := by
    have hmid : 16 + 2 * (p.factorial) ^ 2 ≤ 2 ^ (5 + 4 * p * (k + 2)) := by
      have h16 : 16 ≤ 2 ^ (4 + 4 * p * (k + 2)) := by
        show 2 ^ 4 ≤ 2 ^ (4 + 4 * p * (k + 2))
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have h2f : 2 * (p.factorial) ^ 2 ≤ 2 ^ (4 + 4 * p * (k + 2)) := by
        calc
          2 * (p.factorial) ^ 2 ≤ 2 * (2 ^ (2 * p * (k + 2))) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hfac_p 2)
          _ = 2 ^ (1 + 4 * p * (k + 2)) := by rw [← pow_mul, ← pow_succ']; ring_nf
          _ ≤ 2 ^ (4 + 4 * p * (k + 2)) := Nat.pow_le_pow_right (by decide) (by omega)
      have : 2 ^ (5 + 4 * p * (k + 2)) = 2 ^ (4 + 4 * p * (k + 2)) + 2 ^ (4 + 4 * p * (k + 2)) := by
        rw [show 5 + 4 * p * (k + 2) = (4 + 4 * p * (k + 2)) + 1 by omega, pow_succ']; ring
      omega
    have hexp : 2 * p * (k + 2) + ((5 + 4 * p * (k + 2)) + 2 * p * (k + 2)) ≤ B := by
      dsimp [B]
      have h1 : 5 ≤ p * (k + 2) := by nlinarith only [hp_big, hk_ge]
      have h2 : 9 * (p * (k + 2)) ≤ (4 * D) * (p * (k + 2)) := Nat.mul_le_mul_right _ (by omega)
      have h3 : (4 * D) * (p * (k + 2)) = 4 * p * (k + 2) * D := by ring
      have h8 : 2 * p * (k + 2) + ((5 + 4 * p * (k + 2)) + 2 * p * (k + 2)) = 5 + 8 * (p * (k + 2)) := by ring
      omega
    calc
      (2 * p).factorial * ((16 + 2 * (p.factorial) ^ 2) * (2 * p).factorial)
          ≤ 2 ^ (2 * p * (k + 2)) * (2 ^ (5 + 4 * p * (k + 2)) * 2 ^ (2 * p * (k + 2))) :=
            Nat.mul_le_mul hfac_2p (Nat.mul_le_mul hmid hfac_2p)
      _ = 2 ^ (2 * p * (k + 2) + ((5 + 4 * p * (k + 2)) + 2 * p * (k + 2))) := by
            rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hexp
  have ha_ub : OMA.S_oeis_a337015.a (2 * p) ≤ 2 ^ (B + 3) := by
    have hmain_ub := a_two_mul_prime_le hp_prime hp_big
    have h3 : (2 * p).factorial * (2 * 2 ^ (3 * p) +
        (p.factorial) ^ (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p))) *
          2 ^ (p * (Nat.log 2 (p ^ (40 * (p / R4 p + 1) * L p)) + 1))) ≤ 2 ^ B + 2 ^ B := by
      rw [mul_add]; exact Nat.add_le_add hpiece3a hpiece3b
    have hsum6 : OMA.S_oeis_a337015.a (2 * p) ≤ 6 * 2 ^ B := by omega
    have h68 : 6 * 2 ^ B ≤ 2 ^ (B + 3) := by
      rw [pow_add, show (2 : ℕ) ^ 3 = 8 by norm_num]; omega
    exact hsum6.trans h68
  -- Compare exponents: B + 3 + 2 * p ≤ ((p - 1) / 2) * ((p - 1) / 2)
  have hexp_win : B + 3 + 2 * p ≤ ((p - 1) / 2) * ((p - 1) / 2) := by
    have hpoly := poly_lt_two_pow (k / 4) (by omega)
    have h4k : k + 2 ≤ 4 * (k / 4) + 6 := by omega
    have hpoly_k : 12000 * (k + 2) ^ 3 < 2 ^ (k / 4) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 12000 (Nat.pow_le_pow_left h4k 3)) hpoly
    have hB_ub : B + 3 + 2 * p ≤ p * (330 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) := by
      have hD_le : D ≤ 81 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2 := by
        dsimp [D]
        have h1 : 1 ≤ 2 ^ (k + 2 - k / 4) := Nat.one_le_two_pow
        have h2 : 1 ≤ (k + 2) ^ 2 := Nat.succ_le_of_lt (by positivity)
        nlinarith only [h1, h2]
      have hB1 : B ≤ p * (324 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) := by
        dsimp [B]
        calc
          4 * p * (k + 2) * D ≤ 4 * p * (k + 2) * (81 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 2) :=
            Nat.mul_le_mul_left _ hD_le
          _ = p * (324 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) := by ring
      have h32p : 3 + 2 * p ≤ p * (6 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) := by
        have h1 : 0 < 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3 := by positivity
        have h2 : 3 + 2 * p ≤ 6 * p := by omega
        calc
          3 + 2 * p ≤ 6 * p := h2
          _ ≤ 6 * p * (2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) := Nat.le_mul_of_pos_right _ h1
          _ = p * (6 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) := by ring
      have hsum : p * (324 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) +
          p * (6 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) =
          p * (330 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) := by ring
      omega
    have hcoeff_lt : 9 * (330 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) < 2 ^ k := by
      have h2pow : 2 ^ (k + 2 - k / 4) = 4 * 2 ^ (k - k / 4) := by
        rw [show k + 2 - k / 4 = (k - k / 4) + 2 by omega, pow_add]; ring
      rw [h2pow]
      have h9 : 9 * (330 * (4 * 2 ^ (k - k / 4)) * (k + 2) ^ 3) =
          (11880 * (k + 2) ^ 3) * 2 ^ (k - k / 4) := by ring
      rw [h9]
      have hlt1 : 11880 * (k + 2) ^ 3 < 2 ^ (k / 4) := by
        have : 11880 * (k + 2) ^ 3 ≤ 12000 * (k + 2) ^ 3 := Nat.mul_le_mul_right _ (by omega)
        exact lt_of_le_of_lt this hpoly_k
      calc
        (11880 * (k + 2) ^ 3) * 2 ^ (k - k / 4) < 2 ^ (k / 4) * 2 ^ (k - k / 4) :=
          Nat.mul_lt_mul_of_pos_right hlt1 (by positivity)
        _ = 2 ^ k := by rw [← pow_add, show k / 4 + (k - k / 4) = k by omega]
    have hsq_lb : p * (330 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3) ≤ ((p - 1) / 2) * ((p - 1) / 2) := by
      have hp3 : p ≤ 3 * ((p - 1) / 2) := by omega
      have h9sq : p * p ≤ 9 * (((p - 1) / 2) * ((p - 1) / 2)) := by
        calc
          p * p ≤ (3 * ((p - 1) / 2)) * (3 * ((p - 1) / 2)) := Nat.mul_le_mul hp3 hp3
          _ = 9 * (((p - 1) / 2) * ((p - 1) / 2)) := by ring
      have h1 : 9 * (p * (330 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3)) ≤ p * p := by
        calc
          9 * (p * (330 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3))
              = p * (9 * (330 * 2 ^ (k + 2 - k / 4) * (k + 2) ^ 3)) := by ring
          _ ≤ p * 2 ^ k := Nat.mul_le_mul_left p hcoeff_lt.le
          _ ≤ p * p := Nat.mul_le_mul_left p h2k_le
      have h2 := h1.trans h9sq
      omega
    exact hB_ub.trans hsq_lb
  -- Combine with A005432_lower_bound and contradict hmain.2 at 2 * p
  have hA_lb := A005432_lower_bound p (by omega)
  have hnat_win : OMA.S_oeis_a337015.a (2 * p) * 2 ^ (2 * p) ≤ OMA.S_oeis_a337015.A005432 (2 * p) := by
    calc
      OMA.S_oeis_a337015.a (2 * p) * 2 ^ (2 * p) ≤ 2 ^ (B + 3) * 2 ^ (2 * p) :=
        Nat.mul_le_mul_right _ ha_ub
      _ = 2 ^ (B + 3 + 2 * p) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (((p - 1) / 2) * ((p - 1) / 2)) := Nat.pow_le_pow_right (by decide) hexp_win
      _ ≤ OMA.S_oeis_a337015.A005432 (2 * p) := hA_lb
  have ha_pos : 0 < OMA.S_oeis_a337015.a (2 * p) := by
    have htop_trans : IsPretransitive (⊤ : Subgroup (Perm (Fin (2 * p)))) (Fin (2 * p)) := by
      constructor; intro x y
      exact ⟨⟨Equiv.swap x y, trivial⟩, Equiv.swap_apply_left x y⟩
    have : Nonempty {H : Subgroup (Perm (Fin (2 * p))) // IsPretransitive H (Fin (2 * p))} :=
      ⟨⟨⊤, htop_trans⟩⟩
    exact Nat.card_pos
  have hexp_lt : Real.exp (((2 * p : ℕ) - 1 : ℝ) / 2) < ((2 ^ (2 * p) : ℕ) : ℝ) := by
    have h1 : Real.exp (((2 * p : ℕ) - 1 : ℝ) / 2) < Real.exp (p : ℝ) := by
      apply Real.exp_lt_exp.mpr
      push_cast; linarith
    have h2 : Real.exp (p : ℝ) < (4 : ℝ) ^ p := by
      rw [← mul_one (p : ℝ), Real.exp_nat_mul]
      exact pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le (by omega)
    have h3 : (4 : ℝ) ^ p = ((2 ^ (2 * p) : ℕ) : ℝ) := by
      push_cast; rw [pow_mul]; norm_num
    exact h1.trans (h3 ▸ h2)
  have hreal_win : (OMA.S_oeis_a337015.a (2 * p) : ℝ) * Real.exp (((2 * p : ℕ) - 1 : ℝ) / 2) <
      (OMA.S_oeis_a337015.A005432 (2 * p) : ℝ) := by
    have ha_posR : (0 : ℝ) < (OMA.S_oeis_a337015.a (2 * p) : ℝ) := by exact_mod_cast ha_pos
    have hnatR : (OMA.S_oeis_a337015.a (2 * p) : ℝ) * ((2 ^ (2 * p) : ℕ) : ℝ) ≤
        (OMA.S_oeis_a337015.A005432 (2 * p) : ℝ) := by exact_mod_cast hnat_win
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hexp_lt ha_posR) hnatR
  have hdiv_gt : Real.exp (((2 * p : ℕ) - 1 : ℝ) / 2) <
      (OMA.S_oeis_a337015.A005432 (2 * p) : ℝ) / (OMA.S_oeis_a337015.a (2 * p) : ℝ) := by
    have ha_posR : (0 : ℝ) < (OMA.S_oeis_a337015.a (2 * p) : ℝ) := by exact_mod_cast ha_pos
    rwa [lt_div_iff₀ ha_posR, mul_comm]
  have hlog_gt : (((2 * p : ℕ) : ℝ) - 1) / 2 <
      Real.log ((OMA.S_oeis_a337015.A005432 (2 * p) : ℝ) / (OMA.S_oeis_a337015.a (2 * p) : ℝ)) := by
    have h := Real.log_lt_log (Real.exp_pos _) hdiv_gt
    rwa [Real.log_exp] at h
  have hnot_prime : ¬ (2 * p).Prime := Nat.not_prime_mul (by omega) (by omega)
  have hconj := hmain.2 (2 * p) (by omega) hnot_prime
  linarith

end Section6

end OMA.A337015Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337015.main) :=
  OMA.A337015Disproof.main_disproof
