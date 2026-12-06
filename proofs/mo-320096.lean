import OMAStatements.S_mo_320096

-- Problem: Is each Choquet topological group strong Choquet?
-- Upstream: formal-conjectures statements/mo-320096.lean:0 (declaration OMA.S_mo_320096.main)
-- Credit: @csjune (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo320096

open Set Topology

section Defs

variable {G : Type} [Group G] [TopologicalSpace G]

private def mulInvSet (A D : Set G) : Set G :=
  {v | ∃ a ∈ A, ∃ d ∈ D, v = a * d⁻¹}

private def GoodStep (A D U : Set G) (x a d : G) (W : Set G) : Prop :=
  a ∈ A ∧ d ∈ D ∧ x = a * d⁻¹ ∧ IsOpen W ∧ (1 : G) ∈ W ∧
    (∀ w ∈ W, a * w ∈ A) ∧ (∀ w ∈ W, d * w ∈ D) ∧
    (∀ w₁ ∈ W, ∀ w₂ ∈ W, (a * w₁) * (d * w₂)⁻¹ ∈ U)

private noncomputable def chooseStep (A D U : Set G) (x : G) : G × G × Set G :=
  open scoped Classical in
  if h : ∃ a d W, GoodStep A D U x a d W then
    let a := h.choose
    let h1 := h.choose_spec
    let d := h1.choose
    let h2 := h1.choose_spec
    (a, d, h2.choose)
  else (x, 1, Set.univ)

private noncomputable def revState (σ : List (Set G) → Set G) :
    List (G × Set G) → List (Set G) × List (Set G)
  | [] => ([], [])
  | (x, U) :: rest =>
      let prev :=
        if rest.isEmpty then ([], [], (Set.univ : Set G), (Set.univ : Set G))
        else
          let r := revState σ rest
          (r.1, r.2, σ r.1, σ r.2)
      let st := chooseStep prev.2.2.1 prev.2.2.2 U x
      let Bnext : Set G := (fun w => st.1 * w) '' st.2.2
      let Bs' := prev.1 ++ [Bnext]
      let Anext := σ Bs'
      let Cnext : Set G := (fun a => x⁻¹ * a) '' Anext
      let Cs' := prev.2.1 ++ [Cnext]
      (Bs', Cs')

private noncomputable def strategy (σ : List (Set G) → Set G) (l : List (G × Set G)) : Set G :=
  let st := revState σ l.reverse
  mulInvSet (σ st.1) (σ st.2)

private noncomputable def playB (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) : Set G :=
  (revState σ (List.ofFn fun i : Fin (n + 1) => P i).reverse).1.getLastD Set.univ

private noncomputable def playC (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) : Set G :=
  (revState σ (List.ofFn fun i : Fin (n + 1) => P i).reverse).2.getLastD Set.univ

end Defs

section BasicLemmas

variable {G : Type} [Group G] [TopologicalSpace G]

private lemma chooseStep_spec {A D U : Set G} {x : G}
    (h : ∃ a d W, GoodStep A D U x a d W) :
    let st := chooseStep A D U x
    GoodStep A D U x st.1 st.2.1 st.2.2 := by
  dsimp only [chooseStep]
  rw [dif_pos h]
  exact h.choose_spec.choose_spec.choose_spec

private lemma ofFn_succ_eq_append {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 2) => f i) =
      (List.ofFn fun i : Fin (n + 1) => f i) ++ [f (n + 1)] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

private lemma ofFn_reverse_succ {α : Type*} (f : ℕ → α) (n : ℕ) :
    (List.ofFn fun i : Fin (n + 2) => f i).reverse =
      f (n + 1) :: (List.ofFn fun i : Fin (n + 1) => f i).reverse := by
  rw [ofFn_succ_eq_append, List.reverse_append]
  rfl

private lemma revState_ofFn (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    revState σ (List.ofFn fun i : Fin (n + 1) => P i).reverse =
      (List.ofFn fun i : Fin (n + 1) => playB σ P i,
       List.ofFn fun i : Fin (n + 1) => playC σ P i) := by
  induction n with
  | zero =>
      have h1 : (List.ofFn fun i : Fin 1 => P i).reverse = [P 0] := rfl
      have hB : List.ofFn (fun i : Fin 1 => playB σ P i) = [playB σ P 0] := rfl
      have hC : List.ofFn (fun i : Fin 1 => playC σ P i) = [playC σ P 0] := rfl
      rw [hB, hC]
      unfold playB playC
      rw [h1]
      simp only [revState, List.isEmpty_nil, ↓reduceIte, List.nil_append]
      rfl
  | succ n ih =>
      rw [ofFn_succ_eq_append (playB σ P), ofFn_succ_eq_append (playC σ P)]
      have hne : ((List.ofFn fun i : Fin (n + 1) => P i).reverse).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        refine ⟨P 0, List.mem_reverse.mpr ?_⟩
        exact List.mem_ofFn.mpr ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩
      have hstep : revState σ (List.ofFn fun i : Fin (n + 2) => P i).reverse =
          let r := revState σ (List.ofFn fun i : Fin (n + 1) => P i).reverse
          let st := chooseStep (σ r.1) (σ r.2) (P (n + 1)).2 (P (n + 1)).1
          let Bnext : Set G := (fun w => st.1 * w) '' st.2.2
          let Cnext : Set G := (fun a => (P (n + 1)).1⁻¹ * a) '' σ (r.1 ++ [Bnext])
          (r.1 ++ [Bnext], r.2 ++ [Cnext]) := by
        rw [ofFn_reverse_succ]
        dsimp only [revState]
        rw [hne]
        rfl
      have hBlast : playB σ P (n + 1) =
          (let r := revState σ (List.ofFn fun i : Fin (n + 1) => P i).reverse
           let st := chooseStep (σ r.1) (σ r.2) (P (n + 1)).2 (P (n + 1)).1
           (fun w => st.1 * w) '' st.2.2) := by
        unfold playB
        rw [hstep]
        exact List.getLastD_concat
      have hClast : playC σ P (n + 1) =
          (let r := revState σ (List.ofFn fun i : Fin (n + 1) => P i).reverse
           let st := chooseStep (σ r.1) (σ r.2) (P (n + 1)).2 (P (n + 1)).1
           let Bnext : Set G := (fun w => st.1 * w) '' st.2.2
           (fun a => (P (n + 1)).1⁻¹ * a) '' σ (r.1 ++ [Bnext])) := by
        unfold playC
        rw [hstep]
        exact List.getLastD_concat
      rw [hstep, ih, hBlast, hClast, ih]

private lemma strategy_ofFn (σ : List (Set G) → Set G) (P : ℕ → G × Set G) (n : ℕ) :
    strategy σ (List.ofFn fun i : Fin (n + 1) => P i) =
      mulInvSet (σ (List.ofFn fun i : Fin (n + 1) => playB σ P i))
                (σ (List.ofFn fun i : Fin (n + 1) => playC σ P i)) := by
  unfold strategy
  rw [revState_ofFn]

end BasicLemmas

section Proofs

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private lemma isOpen_mulInvSet {A D : Set G} (hA : IsOpen A) : IsOpen (mulInvSet A D) := by
  have heq : mulInvSet A D = ⋃ d ∈ D, (fun a => a * d⁻¹) '' A := by
    ext v
    simp only [mulInvSet, mem_iUnion, mem_image]
    constructor
    · rintro ⟨a, ha, d, hd, rfl⟩
      exact ⟨d, hd, a, ha, rfl⟩
    · rintro ⟨d, hd, a, ha, rfl⟩
      exact ⟨a, ha, d, hd, rfl⟩
  rw [heq]
  exact isOpen_biUnion fun d _ => (Homeomorph.mulRight d⁻¹).isOpenMap _ hA

private lemma isOpen_leftMul_image (g : G) {S : Set G} (hS : IsOpen S) :
    IsOpen ((fun w => g * w) '' S) :=
  (Homeomorph.mulLeft g).isOpenMap _ hS

private lemma exists_goodStep {A D U : Set G} {x a d : G}
    (hA : IsOpen A) (hD : IsOpen D) (hU : IsOpen U)
    (ha : a ∈ A) (hd : d ∈ D) (hx : x = a * d⁻¹) (hxU : x ∈ U) :
    ∃ W, GoodStep A D U x a d W := by
  have hcont : Continuous (fun q : G × G => (a * q.1) * (d * q.2)⁻¹) :=
    (continuous_const.mul continuous_fst).mul (continuous_const.mul continuous_snd).inv
  have hmem : (fun q : G × G => (a * q.1) * (d * q.2)⁻¹) ⁻¹' U ∈ 𝓝 ((1 : G), (1 : G)) := by
    apply (hU.preimage hcont).mem_nhds
    simpa [hx] using hxU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
  rcases hmem with ⟨S1, hS1, S2, hS2, hsub⟩
  rcases mem_nhds_iff.mp hS1 with ⟨U1, hU1S1, hU1open, h1U1⟩
  rcases mem_nhds_iff.mp hS2 with ⟨U2, hU2S2, hU2open, h1U2⟩
  let W1 : Set G := (fun w => a * w) ⁻¹' A
  let W2 : Set G := (fun w => d * w) ⁻¹' D
  let W : Set G := W1 ∩ W2 ∩ U1 ∩ U2
  refine ⟨W, ha, hd, hx, ?_, ?_, ?_, ?_, ?_⟩
  · exact (((hA.preimage (continuous_const_mul a)).inter
      (hD.preimage (continuous_const_mul d))).inter hU1open).inter hU2open
  · exact ⟨⟨⟨by simpa [W1] using ha, by simpa [W2] using hd⟩, h1U1⟩, h1U2⟩
  · intro w hw
    exact hw.1.1.1
  · intro w hw
    exact hw.1.1.2
  · intro w1 hw1 w2 hw2
    exact hsub (show (w1, w2) ∈ S1 ×ˢ S2 from ⟨hU1S1 hw1.1.2, hU2S2 hw2.2⟩)

private lemma coupled_legal (σ : List (Set G) → Set G)
    (hσ : ∀ (U : ℕ → Set G) (n : ℕ),
      (∀ k ≤ n, IsOpen (U k) ∧ (U k).Nonempty ∧
        ∀ j, k = j + 1 → U k ⊆ σ (List.ofFn fun i : Fin (j + 1) => U i)) →
      IsOpen (σ (List.ofFn fun i : Fin (n + 1) => U i)) ∧
        (σ (List.ofFn fun i : Fin (n + 1) => U i)).Nonempty ∧
        σ (List.ofFn fun i : Fin (n + 1) => U i) ⊆ U n)
    (P : ℕ → G × Set G) (n : ℕ)
    (hP : ∀ k ≤ n, IsOpen (P k).2 ∧ (P k).1 ∈ (P k).2 ∧
      ∀ j, k = j + 1 → (P k).2 ⊆ strategy σ (List.ofFn fun i : Fin (j + 1) => P i)) :
    (∀ k ≤ n, IsOpen (playB σ P k) ∧ (playB σ P k).Nonempty ∧
      ∀ j, k = j + 1 → playB σ P k ⊆ σ (List.ofFn fun i : Fin (j + 1) => playB σ P i)) ∧
    (∀ k ≤ n, IsOpen (playC σ P k) ∧ (playC σ P k).Nonempty ∧
      ∀ j, k = j + 1 → playC σ P k ⊆ σ (List.ofFn fun i : Fin (j + 1) => playC σ P i)) ∧
    (IsOpen (strategy σ (List.ofFn fun i : Fin (n + 1) => P i)) ∧
      (P n).1 ∈ strategy σ (List.ofFn fun i : Fin (n + 1) => P i) ∧
      strategy σ (List.ofFn fun i : Fin (n + 1) => P i) ⊆ (P n).2) := by
  induction n with
  | zero =>
      obtain ⟨hU0, hx0, _⟩ := hP 0 le_rfl
      have hex : ∃ a d W, GoodStep Set.univ Set.univ (P 0).2 (P 0).1 a d W := by
        obtain ⟨W, hW⟩ := exists_goodStep isOpen_univ isOpen_univ hU0 (mem_univ (P 0).1)
          (mem_univ 1) (by simp) hx0
        exact ⟨(P 0).1, 1, W, hW⟩
      have hst := chooseStep_spec hex
      set st := chooseStep Set.univ Set.univ (P 0).2 (P 0).1
      have hB0eq : playB σ P 0 = (fun w => st.1 * w) '' st.2.2 := by
        unfold playB
        have h1 : (List.ofFn fun i : Fin 1 => P i).reverse = [P 0] := rfl
        rw [h1]
        simp only [revState, List.isEmpty_nil, ↓reduceIte, List.nil_append]
        rfl
      have hC0eq : playC σ P 0 =
          (fun a => (P 0).1⁻¹ * a) '' σ (List.ofFn fun i : Fin 1 => playB σ P i) := by
        unfold playC
        have h1 : (List.ofFn fun i : Fin 1 => P i).reverse = [P 0] := rfl
        have hlist : (List.ofFn fun i : Fin 1 => playB σ P i) = [playB σ P 0] := rfl
        rw [h1, hlist, hB0eq]
        simp only [revState, List.isEmpty_nil, ↓reduceIte, List.nil_append]
        rfl
      have hB0open : IsOpen (playB σ P 0) := by
        rw [hB0eq]
        exact isOpen_leftMul_image st.1 hst.2.2.2.1
      have hB0ne : (playB σ P 0).Nonempty := by
        rw [hB0eq]
        exact ⟨st.1 * 1, 1, hst.2.2.2.2.1, rfl⟩
      have hBlegal : ∀ k ≤ 0, IsOpen (playB σ P k) ∧ (playB σ P k).Nonempty ∧
          ∀ j, k = j + 1 → playB σ P k ⊆ σ (List.ofFn fun i : Fin (j + 1) => playB σ P i) := by
        intro k hk
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        exact ⟨hB0open, hB0ne, fun j hj => by omega⟩
      obtain ⟨hA0open, hA0ne, hA0sub⟩ := hσ (playB σ P) 0 hBlegal
      have hC0open : IsOpen (playC σ P 0) := by
        rw [hC0eq]
        exact isOpen_leftMul_image (P 0).1⁻¹ hA0open
      have hC0ne : (playC σ P 0).Nonempty := by
        rw [hC0eq]
        exact hA0ne.image _
      have hClegal : ∀ k ≤ 0, IsOpen (playC σ P k) ∧ (playC σ P k).Nonempty ∧
          ∀ j, k = j + 1 → playC σ P k ⊆ σ (List.ofFn fun i : Fin (j + 1) => playC σ P i) := by
        intro k hk
        have hk0 : k = 0 := Nat.le_zero.mp hk
        subst hk0
        exact ⟨hC0open, hC0ne, fun j hj => by omega⟩
      obtain ⟨hD0open, hD0ne, hD0sub⟩ := hσ (playC σ P) 0 hClegal
      refine ⟨hBlegal, hClegal, ?_, ?_, ?_⟩
      · rw [strategy_ofFn]
        exact isOpen_mulInvSet hA0open
      · rw [strategy_ofFn]
        rcases hD0ne with ⟨d', hd'⟩
        have hd'C : d' ∈ playC σ P 0 := hD0sub hd'
        rw [hC0eq] at hd'C
        rcases hd'C with ⟨a', ha', rfl⟩
        refine ⟨a', ha', (P 0).1⁻¹ * a', hd', ?_⟩
        group
      · rw [strategy_ofFn]
        rintro v ⟨a', ha', d', hd', rfl⟩
        have ha'B : a' ∈ playB σ P 0 := hA0sub ha'
        rw [hB0eq] at ha'B
        rcases ha'B with ⟨w1, hw1, rfl⟩
        have hd'C : d' ∈ playC σ P 0 := hD0sub hd'
        rw [hC0eq] at hd'C
        rcases hd'C with ⟨a'', ha'', rfl⟩
        have ha''B : a'' ∈ playB σ P 0 := hA0sub ha''
        rw [hB0eq] at ha''B
        rcases ha''B with ⟨w2, hw2, rfl⟩
        have hkey : (P 0).1⁻¹ * (st.1 * w2) = st.2.1 * w2 := by
          rw [hst.2.2.1]
          group
        dsimp only
        rw [hkey]
        exact hst.2.2.2.2.2.2.2 w1 hw1 w2 hw2
  | succ n ih =>
      have hPprev : ∀ k ≤ n, IsOpen (P k).2 ∧ (P k).1 ∈ (P k).2 ∧
          ∀ j, k = j + 1 → (P k).2 ⊆ strategy σ (List.ofFn fun i : Fin (j + 1) => P i) :=
        fun k hk => hP k (Nat.le_succ_of_le hk)
      obtain ⟨hBprev, hCprev, _⟩ := ih hPprev
      obtain ⟨hAnopen, _, _⟩ := hσ (playB σ P) n hBprev
      obtain ⟨hDnopen, _, _⟩ := hσ (playC σ P) n hCprev
      obtain ⟨hUn1, hxn1, hsubn1⟩ := hP (n + 1) le_rfl
      have hxn1V : (P (n + 1)).1 ∈
          mulInvSet (σ (List.ofFn fun i : Fin (n + 1) => playB σ P i))
                    (σ (List.ofFn fun i : Fin (n + 1) => playC σ P i)) := by
        rw [← strategy_ofFn]
        exact hsubn1 n rfl hxn1
      rcases hxn1V with ⟨a0, ha0, d0, hd0, hxeqd⟩
      have hex : ∃ a d W, GoodStep
          (σ (List.ofFn fun i : Fin (n + 1) => playB σ P i))
          (σ (List.ofFn fun i : Fin (n + 1) => playC σ P i))
          (P (n + 1)).2 (P (n + 1)).1 a d W := by
        obtain ⟨W, hW⟩ := exists_goodStep hAnopen hDnopen hUn1 ha0 hd0 hxeqd hxn1
        exact ⟨a0, d0, W, hW⟩
      have hst := chooseStep_spec hex
      set st := chooseStep
          (σ (List.ofFn fun i : Fin (n + 1) => playB σ P i))
          (σ (List.ofFn fun i : Fin (n + 1) => playC σ P i))
          (P (n + 1)).2 (P (n + 1)).1
      have hne : ((List.ofFn fun i : Fin (n + 1) => P i).reverse).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff_exists_mem]
        exact ⟨P 0, List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨⟨0, Nat.zero_lt_succ n⟩, rfl⟩)⟩
      have hBn1eq : playB σ P (n + 1) = (fun w => st.1 * w) '' st.2.2 := by
        unfold playB
        rw [ofFn_reverse_succ]
        dsimp only [revState]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [revState_ofFn]
        exact List.getLastD_concat
      have hCn1eq : playC σ P (n + 1) =
          (fun a => (P (n + 1)).1⁻¹ * a) '' σ (List.ofFn fun i : Fin (n + 2) => playB σ P i) := by
        unfold playC
        rw [ofFn_reverse_succ]
        dsimp only [revState]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [revState_ofFn, ofFn_succ_eq_append (playB σ P), hBn1eq]
        exact List.getLastD_concat
      have hBn1open : IsOpen (playB σ P (n + 1)) := by
        rw [hBn1eq]
        exact isOpen_leftMul_image st.1 hst.2.2.2.1
      have hBn1ne : (playB σ P (n + 1)).Nonempty := by
        rw [hBn1eq]
        exact ⟨st.1 * 1, 1, hst.2.2.2.2.1, rfl⟩
      have hBn1sub : playB σ P (n + 1) ⊆ σ (List.ofFn fun i : Fin (n + 1) => playB σ P i) := by
        rw [hBn1eq]
        rintro _ ⟨w, hw, rfl⟩
        exact hst.2.2.2.2.2.1 w hw
      have hBlegal : ∀ k ≤ n + 1, IsOpen (playB σ P k) ∧ (playB σ P k).Nonempty ∧
          ∀ j, k = j + 1 → playB σ P k ⊆ σ (List.ofFn fun i : Fin (j + 1) => playB σ P i) := by
        intro k hk
        rcases eq_or_lt_of_le hk with rfl | hlt
        · refine ⟨hBn1open, hBn1ne, fun j hj => ?_⟩
          have hjn : j = n := by omega
          subst hjn
          exact hBn1sub
        · exact hBprev k (Nat.lt_succ_iff.mp hlt)
      obtain ⟨hAn1open, hAn1ne, hAn1sub⟩ := hσ (playB σ P) (n + 1) hBlegal
      have hCn1open : IsOpen (playC σ P (n + 1)) := by
        rw [hCn1eq]
        exact isOpen_leftMul_image (P (n + 1)).1⁻¹ hAn1open
      have hCn1ne : (playC σ P (n + 1)).Nonempty := by
        rw [hCn1eq]
        exact hAn1ne.image _
      have hCn1subW : playC σ P (n + 1) ⊆ (fun w => st.2.1 * w) '' st.2.2 := by
        rw [hCn1eq]
        rintro _ ⟨a', ha', rfl⟩
        have ha'B : a' ∈ playB σ P (n + 1) := hAn1sub ha'
        rw [hBn1eq] at ha'B
        rcases ha'B with ⟨w, hw, rfl⟩
        refine ⟨w, hw, ?_⟩
        rw [hst.2.2.1]
        group
      have hCn1sub : playC σ P (n + 1) ⊆ σ (List.ofFn fun i : Fin (n + 1) => playC σ P i) := by
        intro y hy
        rcases hCn1subW hy with ⟨w, hw, rfl⟩
        exact hst.2.2.2.2.2.2.1 w hw
      have hClegal : ∀ k ≤ n + 1, IsOpen (playC σ P k) ∧ (playC σ P k).Nonempty ∧
          ∀ j, k = j + 1 → playC σ P k ⊆ σ (List.ofFn fun i : Fin (j + 1) => playC σ P i) := by
        intro k hk
        rcases eq_or_lt_of_le hk with rfl | hlt
        · refine ⟨hCn1open, hCn1ne, fun j hj => ?_⟩
          have hjn : j = n := by omega
          subst hjn
          exact hCn1sub
        · exact hCprev k (Nat.lt_succ_iff.mp hlt)
      obtain ⟨_, hDn1ne, hDn1sub⟩ := hσ (playC σ P) (n + 1) hClegal
      refine ⟨hBlegal, hClegal, ?_, ?_, ?_⟩
      · rw [strategy_ofFn]
        exact isOpen_mulInvSet hAn1open
      · rw [strategy_ofFn]
        rcases hDn1ne with ⟨d', hd'⟩
        have hd'C : d' ∈ playC σ P (n + 1) := hDn1sub hd'
        rw [hCn1eq] at hd'C
        rcases hd'C with ⟨a', ha', rfl⟩
        refine ⟨a', ha', (P (n + 1)).1⁻¹ * a', hd', ?_⟩
        group
      · rw [strategy_ofFn]
        rintro v ⟨a', ha', d', hd', rfl⟩
        have ha'B : a' ∈ playB σ P (n + 1) := hAn1sub ha'
        rw [hBn1eq] at ha'B
        rcases ha'B with ⟨w1, hw1, rfl⟩
        have hd'W : d' ∈ (fun w => st.2.1 * w) '' st.2.2 := hCn1subW (hDn1sub hd')
        rcases hd'W with ⟨w2, hw2, rfl⟩
        exact hst.2.2.2.2.2.2.2 w1 hw1 w2 hw2

end Proofs

end OMA.Mo320096

theorem OMA.solution : type_of% @OMA.S_mo_320096.main := by
  intro G _ _ _ hChoquet
  rcases hChoquet with ⟨σ, hσ_legal, hσ_win⟩
  refine ⟨OMA.Mo320096.strategy σ, ?_, ?_⟩
  · intro P n hP
    exact (OMA.Mo320096.coupled_legal σ hσ_legal P n hP).2.2
  · intro P hP
    have hB : ∀ k, IsOpen (OMA.Mo320096.playB σ P k) ∧ (OMA.Mo320096.playB σ P k).Nonempty ∧
        ∀ j, k = j + 1 → OMA.Mo320096.playB σ P k ⊆
          σ (List.ofFn fun i : Fin (j + 1) => OMA.Mo320096.playB σ P i) := by
      intro k
      exact (OMA.Mo320096.coupled_legal σ hσ_legal P k (fun m _ => hP m)).1 k le_rfl
    have hC : ∀ k, IsOpen (OMA.Mo320096.playC σ P k) ∧ (OMA.Mo320096.playC σ P k).Nonempty ∧
        ∀ j, k = j + 1 → OMA.Mo320096.playC σ P k ⊆
          σ (List.ofFn fun i : Fin (j + 1) => OMA.Mo320096.playC σ P i) := by
      intro k
      exact (OMA.Mo320096.coupled_legal σ hσ_legal P k (fun m _ => hP m)).2.1 k le_rfl
    obtain ⟨a, ha⟩ := hσ_win (OMA.Mo320096.playB σ P) hB
    obtain ⟨d, hd⟩ := hσ_win (OMA.Mo320096.playC σ P) hC
    refine ⟨a * d⁻¹, Set.mem_iInter.mpr fun n => ?_⟩
    rw [OMA.Mo320096.strategy_ofFn]
    exact ⟨a, Set.mem_iInter.mp ha n, d, Set.mem_iInter.mp hd n, rfl⟩
