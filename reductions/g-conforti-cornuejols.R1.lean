import OMAStatements.S_g_conforti_cornuejols

-- Reduction g-conforti-cornuejols.R1 of Conforti–Cornuéjols conjecture
-- Credit: @csjune
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_g_conforti_cornuejols_R1

open Finset OMA.S_g_conforti_cornuejols

/-- H1 (Lehman 1990 / Cornuéjols–Novick 1994): every clutter with the packing property is ideal,
equivalently has the fractional MFMC property for every nonnegative integer capacity vector. -/
def H1 : Prop :=
  ∀ (n : ℕ) (F : Family n), clutter F →
    (∀ U V, Disjoint U V → properEdges (minor F U V) → packs (minor F U V)) →
    ∀ c : Fin n → ℕ, ∃ (k : ℕ) (y : Finset (Fin n) → ℕ) (S : Finset (Fin n)),
      0 < k ∧ hits F S ∧ (∀ x, (∑ E ∈ F.filter (fun E => x ∈ E), y E) ≤ k * c x) ∧
      (∑ E ∈ F, y E) = k * ∑ x ∈ S, c x

/-- H2 (single-element Replication Conjecture for ideal packing clutters): for every ideal clutter
with the packing property and every element `v`, the clutter obtained by replicating `v` once packs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (F : Family n) (v : Fin n), clutter F →
    (∀ U V, Disjoint U V → properEdges (minor F U V) → packs (minor F U V)) →
    (∀ c : Fin n → ℕ, ∃ (k : ℕ) (y : Finset (Fin n) → ℕ) (S : Finset (Fin n)),
      0 < k ∧ hits F S ∧ (∀ x, (∑ E ∈ F.filter (fun E => x ∈ E), y E) ≤ k * c x) ∧
      (∑ E ∈ F, y E) = k * ∑ x ∈ S, c x) →
    packs
      (F.image (fun E => E.image Fin.castSucc) ∪
        (F.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc)))

section

private lemma min_eq_of_subset_of_lower {n : ℕ} {H₁ H₂ : Family n}
    (hsub : H₁ ⊆ H₂) (hlow : ∀ A ∈ H₂, ∃ B ∈ H₁, B ⊆ A) :
    H₁.filter (fun E => ∀ D ∈ H₁, D ⊆ E → D = E) =
      H₂.filter (fun E => ∀ D ∈ H₂, D ⊆ E → D = E) := by
  ext X
  simp only [mem_filter]
  constructor
  · rintro ⟨hX, hmin⟩
    refine ⟨hsub hX, fun D hD hDX => ?_⟩
    obtain ⟨B, hB, hBD⟩ := hlow D hD
    have hBX : B = X := hmin B hB (hBD.trans hDX)
    exact le_antisymm hDX (hBX ▸ hBD)
  · rintro ⟨hX, hmin⟩
    obtain ⟨B, hB, hBX⟩ := hlow X hX
    have hEq : B = X := hmin B (hsub hB) hBX
    exact ⟨hEq ▸ hB, fun D hD hDX => hmin D (hsub hD) hDX⟩

private lemma exists_min_subset {n : ℕ} (H : Family n) :
    ∀ {A : Finset (Fin n)}, A ∈ H →
      ∃ B ∈ H.filter (fun E => ∀ D ∈ H, D ⊆ E → D = E), B ⊆ A := by
  suffices h : ∀ (k : ℕ) (A : Finset (Fin n)), A.card ≤ k → A ∈ H →
      ∃ B ∈ H.filter (fun E => ∀ D ∈ H, D ⊆ E → D = E), B ⊆ A from
    fun {A} hA => h A.card A le_rfl hA
  intro k
  induction k with
  | zero =>
    intro A hcard hA
    have hAe : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hAe
    refine ⟨∅, mem_filter.mpr ⟨hA, fun D _ hD => subset_empty.mp hD⟩, Subset.rfl⟩
  | succ k ih =>
    intro A hcard hA
    by_cases hmin : ∀ D ∈ H, D ⊆ A → D = A
    · exact ⟨A, mem_filter.mpr ⟨hA, hmin⟩, Subset.rfl⟩
    · push Not at hmin
      obtain ⟨D, hD, hDA, hne⟩ := hmin
      have hss : D ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hDA, hne⟩
      have hDcard : D.card ≤ k := Nat.le_of_lt_succ ((card_lt_card hss).trans_le hcard)
      obtain ⟨B, hB, hBD⟩ := ih D hDcard hD
      exact ⟨B, hB, hBD.trans hDA⟩

private lemma minor_self_of_clutter {n : ℕ} {F : Family n} (hcl : clutter F) :
    minor F ∅ ∅ = F := by
  unfold minor
  have hH : (F.filter fun E => Disjoint E ∅).image (fun E => E \ ∅) = F := by
    ext E
    simp [disjoint_empty_right]
  rw [hH]
  ext E
  simp only [mem_filter, and_iff_left_iff_imp]
  intro hE D hD hDE
  exact hcl.2 D hD E hE hDE

private lemma minor_antichain {n : ℕ} (F : Family n) (U V : Finset (Fin n)) :
    ∀ E ∈ minor F U V, ∀ D ∈ minor F U V, E ⊆ D → E = D := by
  intro E hE D hD hED
  unfold minor at hE hD
  exact (mem_filter.mp hD).2 E (mem_filter.mp hE).1 hED

private lemma minor_filter_disjoint {n : ℕ} {F : Family n} (hcl : clutter F)
    (U : Finset (Fin n)) :
    minor F U ∅ = F.filter (fun E => Disjoint E U) := by
  unfold minor
  have hH : (F.filter fun E => Disjoint E U).image (fun E => E \ ∅) =
      F.filter (fun E => Disjoint E U) := by
    ext E
    simp
  rw [hH]
  ext E
  simp only [mem_filter, and_iff_left_iff_imp]
  rintro ⟨hE, _⟩ D ⟨hD, _⟩ hDE
  exact hcl.2 D hD E hE hDE

private lemma minor_minor {n : ℕ} (F : Family n) (U₁ V₁ U₂ V₂ : Finset (Fin n)) :
    minor (minor F U₁ V₁) U₂ V₂ = minor F (U₁ ∪ (U₂ \ V₁)) (V₁ ∪ (V₂ \ U₁)) := by
  unfold minor
  set H₁ := (F.filter fun E => Disjoint E U₁).image fun E => E \ V₁
  set F₁ := H₁.filter fun E => ∀ D ∈ H₁, D ⊆ E → D = E
  set H₂ := (F₁.filter fun E => Disjoint E U₂).image fun E => E \ V₂
  set H := (F.filter fun E => Disjoint E (U₁ ∪ (U₂ \ V₁))).image
    fun E => E \ (V₁ ∪ (V₂ \ U₁))
  apply min_eq_of_subset_of_lower
  · intro B hB
    rcases mem_image.mp hB with ⟨E₁, hE₁, rfl⟩
    rcases mem_filter.mp hE₁ with ⟨hE₁F, hdisj₂⟩
    rcases mem_image.mp (mem_filter.mp hE₁F).1 with ⟨E, hE, rfl⟩
    rcases mem_filter.mp hE with ⟨hEF, hdisj₁⟩
    refine mem_image.mpr ⟨E, mem_filter.mpr ⟨hEF, ?_⟩, ?_⟩
    · rw [disjoint_union_right]
      refine ⟨hdisj₁, disjoint_left.mpr fun x hxE hxU₂V₁ => ?_⟩
      rcases mem_sdiff.mp hxU₂V₁ with ⟨hxU₂, hxV₁⟩
      exact disjoint_left.mp hdisj₂ (mem_sdiff.mpr ⟨hxE, hxV₁⟩) hxU₂
    · ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxE, hnot⟩
        exact ⟨⟨hxE, fun hxV₁ => hnot (Or.inl hxV₁)⟩,
          fun hxV₂ => hnot (Or.inr ⟨hxV₂, disjoint_left.mp hdisj₁ hxE⟩)⟩
      · rintro ⟨⟨hxE, hxV₁⟩, hxV₂⟩
        refine ⟨hxE, ?_⟩
        rintro (h | ⟨h, _⟩)
        · exact hxV₁ h
        · exact hxV₂ h
  · intro A hA
    rcases mem_image.mp hA with ⟨E, hE, rfl⟩
    rcases mem_filter.mp hE with ⟨hEF, hdisj⟩
    have hdisj₁ : Disjoint E U₁ := (disjoint_union_right.mp hdisj).1
    have hdisj₂' : Disjoint E (U₂ \ V₁) := (disjoint_union_right.mp hdisj).2
    have hEV₁ : E \ V₁ ∈ H₁ := mem_image.mpr ⟨E, mem_filter.mpr ⟨hEF, hdisj₁⟩, rfl⟩
    obtain ⟨E₁, hE₁F, hE₁sub⟩ := exists_min_subset H₁ hEV₁
    have hE₁disj : Disjoint E₁ U₂ := by
      refine disjoint_left.mpr fun x hxE₁ hxU₂ => ?_
      rcases mem_sdiff.mp (hE₁sub hxE₁) with ⟨hxE, hxV₁⟩
      exact disjoint_left.mp hdisj₂' hxE (mem_sdiff.mpr ⟨hxU₂, hxV₁⟩)
    refine ⟨E₁ \ V₂, mem_image.mpr ⟨E₁, mem_filter.mpr ⟨hE₁F, hE₁disj⟩, rfl⟩, ?_⟩
    intro x hx
    rcases mem_sdiff.mp hx with ⟨hxE₁, hxV₂⟩
    rcases mem_sdiff.mp (hE₁sub hxE₁) with ⟨hxE, hxV₁⟩
    refine mem_sdiff.mpr ⟨hxE, fun h => ?_⟩
    rcases mem_union.mp h with h | h
    · exact hxV₁ h
    · exact hxV₂ (mem_sdiff.mp h).1

private lemma disjoint_minor_minor {n : ℕ} {U₁ V₁ U₂ V₂ : Finset (Fin n)}
    (h₁ : Disjoint U₁ V₁) (h₂ : Disjoint U₂ V₂) :
    Disjoint (U₁ ∪ (U₂ \ V₁)) (V₁ ∪ (V₂ \ U₁)) := by
  rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
  refine ⟨⟨h₁, disjoint_sdiff_self_right⟩, ⟨disjoint_sdiff_self_left, ?_⟩⟩
  exact disjoint_left.mpr fun x hx₁ hx₂ =>
    disjoint_left.mp h₂ (mem_sdiff.mp hx₁).1 (mem_sdiff.mp hx₂).1

private lemma packing_minor {n : ℕ} {F : Family n}
    (hpack : ∀ U V, Disjoint U V → properEdges (minor F U V) → packs (minor F U V))
    {U₁ V₁ : Finset (Fin n)} (hd₁ : Disjoint U₁ V₁) :
    ∀ U₂ V₂, Disjoint U₂ V₂ → properEdges (minor (minor F U₁ V₁) U₂ V₂) →
      packs (minor (minor F U₁ V₁) U₂ V₂) := by
  intro U₂ V₂ hd₂ hprop
  rw [minor_minor] at hprop ⊢
  exact hpack _ _ (disjoint_minor_minor hd₁ hd₂) hprop

private lemma weak_duality {n : ℕ} (F : Family n) (c : Fin n → ℕ)
    (y : Finset (Fin n) → ℕ) (S : Finset (Fin n))
    (hhits : hits F S)
    (hcap : ∀ x, (∑ E ∈ F.filter (fun E => x ∈ E), y E) ≤ c x) :
    (∑ E ∈ F, y E) ≤ ∑ x ∈ S, c x := by
  calc
    (∑ E ∈ F, y E) ≤ ∑ E ∈ F, ∑ x ∈ S, (if x ∈ E then y E else 0) := by
      apply sum_le_sum
      intro E hE
      obtain ⟨x₀, hx₀E, hx₀S⟩ := hhits E hE
      calc
        y E = (if x₀ ∈ E then y E else 0) := by simp [hx₀E]
        _ ≤ ∑ x ∈ S, (if x ∈ E then y E else 0) :=
          single_le_sum (f := fun x => if x ∈ E then y E else 0) (fun _ _ => Nat.zero_le _) hx₀S
    _ = ∑ x ∈ S, ∑ E ∈ F, (if x ∈ E then y E else 0) := sum_comm
    _ = ∑ x ∈ S, ∑ E ∈ F.filter (fun E => x ∈ E), y E := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_filter]
    _ ≤ ∑ x ∈ S, c x := sum_le_sum fun x _ => hcap x

private lemma finset_image_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    Function.Injective (fun E : Finset α => E.image f) := by
  intro E D hEq
  dsimp only at hEq
  ext x
  have hx : f x ∈ E.image f ↔ f x ∈ D.image f := by rw [hEq]
  simpa [mem_image, hf.eq_iff] using hx

private lemma packs_image_inj {m k : ℕ} {f : Fin m → Fin k} (hf : Function.Injective f)
    {F : Family m} (hp : packs F) :
    packs (F.image (fun E => E.image f)) := by
  obtain ⟨P, S, hPF, hdisj, hhits, hcard⟩ := hp
  refine ⟨P.image (fun E => E.image f), S.image f, ?_, ?_, ?_, ?_⟩
  · intro E' hE'
    rcases mem_image.mp hE' with ⟨E, hEP, rfl⟩
    exact mem_image.mpr ⟨E, hPF hEP, rfl⟩
  · intro E' hE' D' hD' hne
    rcases mem_image.mp hE' with ⟨E, hEP, rfl⟩
    rcases mem_image.mp hD' with ⟨D, hDP, rfl⟩
    have hED : E ≠ D := fun h => hne (by rw [h])
    refine disjoint_left.mpr fun z hzE hzD => ?_
    rcases mem_image.mp hzE with ⟨x, hxE, rfl⟩
    rcases mem_image.mp hzD with ⟨y, hyD, hxy⟩
    exact disjoint_left.mp (hdisj E hEP D hDP hED) hxE (hf hxy ▸ hyD)
  · intro E' hE'
    rcases mem_image.mp hE' with ⟨E, hEF, rfl⟩
    obtain ⟨x, hxE, hxS⟩ := hhits E hEF
    exact ⟨f x, mem_image_of_mem f hxE, mem_image_of_mem f hxS⟩
  · rw [card_image_of_injective P (finset_image_injective hf), card_image_of_injective S hf, hcard]

private lemma image_swap_invol {n : ℕ} (v : Fin n) (z : Fin (n + 1)) :
    (fun w : Fin (n + 1) =>
      if w = Fin.castSucc v then Fin.last n
      else if w = Fin.last n then Fin.castSucc v else w)
      ((if z = Fin.castSucc v then Fin.last n
        else if z = Fin.last n then Fin.castSucc v else z)) = z := by
  have hne : Fin.castSucc v ≠ Fin.last n := Fin.castSucc_ne_last v
  by_cases h1 : z = Fin.castSucc v
  · subst h1; simp
  · by_cases h2 : z = Fin.last n
    · subst h2; simp [hne.symm]
    · simp [h1, h2]

private lemma image_invol_cancel {k : ℕ} {τ : Fin k → Fin k}
    (hτ : Function.Involutive τ) (E : Finset (Fin k)) :
    (E.image τ).image τ = E := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa [hτ z] using hz
  · intro hx
    exact ⟨τ x, ⟨x, hx, rfl⟩, hτ x⟩

private lemma minor_image_invol {k : ℕ} {τ : Fin k → Fin k} (hτ : Function.Involutive τ)
    (F : Family k) (U V : Finset (Fin k)) :
    minor (F.image (fun E => E.image τ)) U V =
      (minor F (U.image τ) (V.image τ)).image (fun E => E.image τ) := by
  have hinj : Function.Injective τ := hτ.injective
  have hfinj : Function.Injective (fun E : Finset (Fin k) => E.image τ) :=
    finset_image_injective hinj
  have hsub_iff : ∀ A B : Finset (Fin k), A.image τ ⊆ B.image τ ↔ A ⊆ B := by
    intro A B
    constructor
    · intro h x hx
      have h1 : τ x ∈ B.image τ := h (mem_image_of_mem τ hx)
      rcases mem_image.mp h1 with ⟨y, hyB, hyx⟩
      exact hinj hyx ▸ hyB
    · intro h
      exact image_subset_image h
  have hdisj_iff : ∀ E : Finset (Fin k), Disjoint (E.image τ) U ↔ Disjoint E (U.image τ) := by
    intro E
    constructor
    · intro h
      refine disjoint_left.mpr fun x hxE hxU => ?_
      rcases mem_image.mp hxU with ⟨u, huU, hux⟩
      exact disjoint_left.mp h (mem_image_of_mem τ hxE) (by rw [← hux, hτ u]; exact huU)
    · intro h
      refine disjoint_left.mpr fun y hyE hyU => ?_
      rcases mem_image.mp hyE with ⟨x, hxE, rfl⟩
      exact disjoint_left.mp h hxE (by rw [← hτ x]; exact mem_image_of_mem τ hyU)
  have hsdiff : ∀ E : Finset (Fin k), (E.image τ) \ V = (E \ (V.image τ)).image τ := by
    intro E
    ext y
    simp only [mem_sdiff, mem_image]
    constructor
    · rintro ⟨⟨x, hxE, rfl⟩, hyV⟩
      refine ⟨x, ⟨hxE, ?_⟩, rfl⟩
      rintro ⟨u, huV, hux⟩
      exact hyV (by rw [← hux, hτ u]; exact huV)
    · rintro ⟨x, ⟨hxE, hxV⟩, rfl⟩
      exact ⟨⟨x, hxE, rfl⟩, fun h => hxV ⟨τ x, h, hτ x⟩⟩
  unfold minor
  set H := (F.filter fun E => Disjoint E (U.image τ)).image fun E => E \ (V.image τ)
  have hH' : ((F.image (fun E => E.image τ)).filter fun E => Disjoint E U).image
      (fun E => E \ V) = H.image (fun E => E.image τ) := by
    ext X
    simp only [mem_image, mem_filter, H]
    constructor
    · rintro ⟨E', ⟨⟨E, hEF, rfl⟩, hdisj⟩, rfl⟩
      refine ⟨E \ (V.image τ), ⟨E, ⟨hEF, (hdisj_iff E).mp hdisj⟩, rfl⟩, (hsdiff E).symm⟩
    · rintro ⟨Y, ⟨E, ⟨hEF, hdisj⟩, rfl⟩, rfl⟩
      exact ⟨E.image τ, ⟨⟨E, hEF, rfl⟩, (hdisj_iff E).mpr hdisj⟩, hsdiff E⟩
  rw [hH']
  ext X
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨Y, hYH, rfl⟩, hmin⟩
    refine ⟨Y, ⟨hYH, fun D hDH hDY => ?_⟩, rfl⟩
    exact hfinj (hmin (D.image τ) ⟨D, hDH, rfl⟩ (image_subset_image hDY))
  · rintro ⟨Y, ⟨hYH, hmin⟩, rfl⟩
    refine ⟨⟨Y, hYH, rfl⟩, ?_⟩
    rintro D' ⟨D, hDH, rfl⟩ hDY
    rw [hmin D hDH ((hsub_iff D Y).mp hDY)]

private lemma rep_swap_invariant {n : ℕ} (F : Family n) (v : Fin n) :
    let τ : Fin (n + 1) → Fin (n + 1) := fun w =>
      if w = Fin.castSucc v then Fin.last n
      else if w = Fin.last n then Fin.castSucc v else w
    let F' : Family (n + 1) :=
      F.image (fun E => E.image Fin.castSucc) ∪
        (F.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))
    F'.image (fun E => E.image τ) = F' := by
  intro τ F'
  have hne : Fin.castSucc v ≠ Fin.last n := Fin.castSucc_ne_last v
  have hlift_not : ∀ E : Finset (Fin n), v ∉ E →
      (E.image Fin.castSucc).image τ = E.image Fin.castSucc := by
    intro E hvE
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨w, ⟨x, hxE, rfl⟩, rfl⟩
      have hxv : Fin.castSucc x ≠ Fin.castSucc v := fun h => hvE (Fin.castSucc_injective n h ▸ hxE)
      have hxl : Fin.castSucc x ≠ Fin.last n := Fin.castSucc_ne_last x
      exact ⟨x, hxE, by simp [τ, hxv, hxl]⟩
    · rintro ⟨x, hxE, rfl⟩
      have hxv : Fin.castSucc x ≠ Fin.castSucc v := fun h => hvE (Fin.castSucc_injective n h ▸ hxE)
      have hxl : Fin.castSucc x ≠ Fin.last n := Fin.castSucc_ne_last x
      exact ⟨Fin.castSucc x, ⟨x, hxE, rfl⟩, by simp [τ, hxv, hxl]⟩
  have hlift_mem : ∀ E : Finset (Fin n), v ∈ E →
      (E.image Fin.castSucc).image τ = insert (Fin.last n) ((E.erase v).image Fin.castSucc) := by
    intro E hvE
    ext z
    simp only [mem_image, mem_insert, mem_erase]
    constructor
    · rintro ⟨w, ⟨x, hxE, rfl⟩, rfl⟩
      by_cases hxv : x = v
      · subst hxv; left; simp [τ]
      · right
        have h1 : Fin.castSucc x ≠ Fin.castSucc v := fun h => hxv (Fin.castSucc_injective n h)
        have h2 : Fin.castSucc x ≠ Fin.last n := Fin.castSucc_ne_last x
        exact ⟨x, ⟨hxv, hxE⟩, by simp [τ, h1, h2]⟩
    · rintro (rfl | ⟨x, ⟨hxv, hxE⟩, rfl⟩)
      · exact ⟨Fin.castSucc v, ⟨v, hvE, rfl⟩, by simp [τ]⟩
      · have h1 : Fin.castSucc x ≠ Fin.castSucc v := fun h => hxv (Fin.castSucc_injective n h)
        have h2 : Fin.castSucc x ≠ Fin.last n := Fin.castSucc_ne_last x
        exact ⟨Fin.castSucc x, ⟨x, hxE, rfl⟩, by simp [τ, h1, h2]⟩
  have hswap_mem : ∀ E : Finset (Fin n), v ∈ E →
      (insert (Fin.last n) ((E.erase v).image Fin.castSucc)).image τ = E.image Fin.castSucc := by
    intro E hvE
    have hτ : Function.Involutive τ := image_swap_invol v
    rw [← hlift_mem E hvE]
    exact image_invol_cancel hτ (E.image Fin.castSucc)
  ext X
  simp only [mem_image, mem_union, mem_filter, F']
  constructor
  · rintro ⟨Y, ⟨E, hEF, rfl⟩ | ⟨E, ⟨hEF, hvE⟩, rfl⟩, rfl⟩
    · by_cases hvE : v ∈ E
      · right; exact ⟨E, ⟨hEF, hvE⟩, (hlift_mem E hvE).symm⟩
      · left; exact ⟨E, hEF, (hlift_not E hvE).symm⟩
    · left; exact ⟨E, hEF, (hswap_mem E hvE).symm⟩
  · rintro (⟨E, hEF, rfl⟩ | ⟨E, ⟨hEF, hvE⟩, rfl⟩)
    · by_cases hvE : v ∈ E
      · exact ⟨insert (Fin.last n) ((E.erase v).image Fin.castSucc),
          Or.inr ⟨E, ⟨hEF, hvE⟩, rfl⟩, hswap_mem E hvE⟩
      · exact ⟨E.image Fin.castSucc, Or.inl ⟨E, hEF, rfl⟩, hlift_not E hvE⟩
    · exact ⟨E.image Fin.castSucc, Or.inl ⟨E, hEF, rfl⟩, hlift_mem E hvE⟩

private lemma rep_antichain {n : ℕ} (G : Family n) (v : Fin n)
    (hanti : ∀ E ∈ G, ∀ D ∈ G, E ⊆ D → E = D) :
    let G' : Family (n + 1) :=
      G.image (fun E => E.image Fin.castSucc) ∪
        (G.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))
    ∀ E ∈ G', ∀ D ∈ G', E ⊆ D → E = D := by
  intro G' E' hE' D' hD' hsub
  have hlast_not : ∀ A : Finset (Fin n), Fin.last n ∉ A.image Fin.castSucc := by
    intro A h
    rcases mem_image.mp h with ⟨x, _, hx⟩
    exact Fin.castSucc_ne_last x hx
  rcases mem_union.mp hE' with hE' | hE'
  · rcases mem_image.mp hE' with ⟨E, hEG, rfl⟩
    rcases mem_union.mp hD' with hD' | hD'
    · rcases mem_image.mp hD' with ⟨D, hDG, rfl⟩
      have hED : E ⊆ D := by
        intro x hxE
        rcases mem_image.mp (hsub (mem_image_of_mem Fin.castSucc hxE)) with ⟨y, hyD, hyx⟩
        exact Fin.castSucc_injective n hyx ▸ hyD
      rw [hanti E hEG D hDG hED]
    · rcases mem_image.mp hD' with ⟨D, hDG, rfl⟩
      rcases mem_filter.mp hDG with ⟨hDG, hvD⟩
      have hED : E ⊆ D.erase v := by
        intro x hxE
        have hx := hsub (mem_image_of_mem Fin.castSucc hxE)
        rcases mem_insert.mp hx with h | h
        · exact False.elim (Fin.castSucc_ne_last x h)
        · rcases mem_image.mp h with ⟨y, hyD, hyx⟩
          exact Fin.castSucc_injective n hyx ▸ hyD
      have hEq : E = D := hanti E hEG D hDG (hED.trans (erase_subset v D))
      exact False.elim ((mem_erase.mp (hED (hEq ▸ hvD))).1 rfl)
  · rcases mem_image.mp hE' with ⟨E, hEG, rfl⟩
    rcases mem_filter.mp hEG with ⟨hEG, hvE⟩
    rcases mem_union.mp hD' with hD' | hD'
    · rcases mem_image.mp hD' with ⟨D, _, rfl⟩
      exact False.elim (hlast_not D (hsub (mem_insert_self _ _)))
    · rcases mem_image.mp hD' with ⟨D, hDG, rfl⟩
      rcases mem_filter.mp hDG with ⟨hDG, hvD⟩
      have hED : E ⊆ D := by
        intro x hxE
        by_cases hxv : x = v
        · exact hxv ▸ hvD
        · have hx := hsub (mem_insert_of_mem (mem_image_of_mem Fin.castSucc (mem_erase.mpr ⟨hxv, hxE⟩)))
          rcases mem_insert.mp hx with h | h
          · exact False.elim (Fin.castSucc_ne_last x h)
          · rcases mem_image.mp h with ⟨y, hyD, hyx⟩
            exact (mem_erase.mp (Fin.castSucc_injective n hyx ▸ hyD)).2
      rw [hanti E hEG D hDG hED]

private lemma rep_clutter {n : ℕ} {F : Family n} (hcl : clutter F) (v : Fin n) :
    clutter
      (F.image (fun E => E.image Fin.castSucc) ∪
        (F.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))) := by
  refine ⟨?_, rep_antichain F v hcl.2⟩
  intro E' hE'
  rcases mem_union.mp hE' with hE' | hE'
  · rcases mem_image.mp hE' with ⟨E, hEF, rfl⟩
    exact (hcl.1 E hEF).image Fin.castSucc
  · rcases mem_image.mp hE' with ⟨E, _, rfl⟩
    exact insert_nonempty _ _

private lemma minor_rep_last_mem_U {n : ℕ} (F : Family n) (v : Fin n)
    (U' V' : Finset (Fin (n + 1))) (hlastU : Fin.last n ∈ U') :
    let F' : Family (n + 1) :=
      F.image (fun E => E.image Fin.castSucc) ∪
        (F.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))
    let U : Finset (Fin n) := univ.filter (fun x => Fin.castSucc x ∈ U')
    let V : Finset (Fin n) := univ.filter (fun x => Fin.castSucc x ∈ V')
    minor F' U' V' = (minor F U V).image (fun E => E.image Fin.castSucc) := by
  intro F' U V
  have hfinj : Function.Injective (fun E : Finset (Fin n) => E.image Fin.castSucc) :=
    finset_image_injective (Fin.castSucc_injective n)
  have hsub_iff : ∀ A B : Finset (Fin n), A.image Fin.castSucc ⊆ B.image Fin.castSucc ↔ A ⊆ B := by
    intro A B
    constructor
    · intro h x hx
      rcases mem_image.mp (h (mem_image_of_mem Fin.castSucc hx)) with ⟨y, hyB, hyx⟩
      exact Fin.castSucc_injective n hyx ▸ hyB
    · exact image_subset_image
  have hdisj_iff : ∀ E : Finset (Fin n), Disjoint (E.image Fin.castSucc) U' ↔ Disjoint E U := by
    intro E
    constructor
    · intro h
      refine disjoint_left.mpr fun x hxE hxU =>
        disjoint_left.mp h (mem_image_of_mem Fin.castSucc hxE) (mem_filter.mp hxU).2
    · intro h
      refine disjoint_left.mpr fun z hzE hzU' => ?_
      rcases mem_image.mp hzE with ⟨x, hxE, rfl⟩
      exact disjoint_left.mp h hxE (mem_filter.mpr ⟨mem_univ x, hzU'⟩)
  have hsdiff : ∀ E : Finset (Fin n), (E.image Fin.castSucc) \ V' = (E \ V).image Fin.castSucc := by
    intro E
    ext z
    simp only [mem_sdiff, mem_image, mem_filter, mem_univ, true_and, V]
    constructor
    · rintro ⟨⟨x, hxE, rfl⟩, hzV'⟩
      exact ⟨x, ⟨hxE, hzV'⟩, rfl⟩
    · rintro ⟨x, ⟨hxE, hxV⟩, rfl⟩
      exact ⟨⟨x, hxE, rfl⟩, hxV⟩
  unfold minor
  set H := (F.filter fun E => Disjoint E U).image fun E => E \ V
  have hH' : (F'.filter fun E => Disjoint E U').image (fun E => E \ V') =
      H.image (fun E => E.image Fin.castSucc) := by
    ext X
    simp only [mem_image, mem_filter, mem_union, F', H]
    constructor
    · rintro ⟨E', ⟨⟨E, hEF, rfl⟩ | ⟨E, _, rfl⟩, hdisj⟩, rfl⟩
      · exact ⟨E \ V, ⟨E, ⟨hEF, (hdisj_iff E).mp hdisj⟩, rfl⟩, (hsdiff E).symm⟩
      · exact False.elim (disjoint_left.mp hdisj (mem_insert_self _ _) hlastU)
    · rintro ⟨Y, ⟨E, ⟨hEF, hdisj⟩, rfl⟩, rfl⟩
      exact ⟨E.image Fin.castSucc, ⟨Or.inl ⟨E, hEF, rfl⟩, (hdisj_iff E).mpr hdisj⟩, hsdiff E⟩
  rw [hH']
  ext X
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨⟨Y, hYH, rfl⟩, hmin⟩
    refine ⟨Y, ⟨hYH, fun D hDH hDY => ?_⟩, rfl⟩
    exact hfinj (hmin (D.image Fin.castSucc) ⟨D, hDH, rfl⟩ (image_subset_image hDY))
  · rintro ⟨Y, ⟨hYH, hmin⟩, rfl⟩
    refine ⟨⟨Y, hYH, rfl⟩, ?_⟩
    rintro D' ⟨D, hDH, rfl⟩ hDY
    rw [hmin D hDH ((hsub_iff D Y).mp hDY)]

private lemma minor_rep_last_mem_V {n : ℕ} (F : Family n) (v : Fin n)
    (U' V' : Finset (Fin (n + 1)))
    (hvU : Fin.castSucc v ∉ U') (hlastU : Fin.last n ∉ U') (hlastV : Fin.last n ∈ V') :
    let F' : Family (n + 1) :=
      F.image (fun E => E.image Fin.castSucc) ∪
        (F.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))
    let U : Finset (Fin n) := univ.filter (fun x => Fin.castSucc x ∈ U')
    let V : Finset (Fin n) := insert v (univ.filter (fun x => Fin.castSucc x ∈ V'))
    minor F' U' V' = (minor F U V).image (fun E => E.image Fin.castSucc) := by
  intro F' U V
  have hfinj : Function.Injective (fun E : Finset (Fin n) => E.image Fin.castSucc) :=
    finset_image_injective (Fin.castSucc_injective n)
  have hsub_iff : ∀ A B : Finset (Fin n), A.image Fin.castSucc ⊆ B.image Fin.castSucc ↔ A ⊆ B := by
    intro A B
    constructor
    · intro h x hx
      rcases mem_image.mp (h (mem_image_of_mem Fin.castSucc hx)) with ⟨y, hyB, hyx⟩
      exact Fin.castSucc_injective n hyx ▸ hyB
    · exact image_subset_image
  have hdisj_lift : ∀ E : Finset (Fin n), Disjoint (E.image Fin.castSucc) U' ↔ Disjoint E U := by
    intro E
    constructor
    · intro h
      refine disjoint_left.mpr fun x hxE hxU =>
        disjoint_left.mp h (mem_image_of_mem Fin.castSucc hxE) (mem_filter.mp hxU).2
    · intro h
      refine disjoint_left.mpr fun z hzE hzU' => ?_
      rcases mem_image.mp hzE with ⟨x, hxE, rfl⟩
      exact disjoint_left.mp h hxE (mem_filter.mpr ⟨mem_univ x, hzU'⟩)
  have hdisj_swap : ∀ E : Finset (Fin n),
      Disjoint (insert (Fin.last n) ((E.erase v).image Fin.castSucc)) U' ↔ Disjoint E U := by
    intro E
    constructor
    · intro h
      refine disjoint_left.mpr fun x hxE hxU => ?_
      have hxU' : Fin.castSucc x ∈ U' := (mem_filter.mp hxU).2
      have hxv : x ≠ v := fun heq => hvU (heq ▸ hxU')
      exact disjoint_left.mp h
        (mem_insert_of_mem (mem_image_of_mem Fin.castSucc (mem_erase.mpr ⟨hxv, hxE⟩))) hxU'
    · intro h
      refine disjoint_left.mpr fun z hzS hzU' => ?_
      rcases mem_insert.mp hzS with rfl | hz
      · exact hlastU hzU'
      · rcases mem_image.mp hz with ⟨x, hxE, rfl⟩
        exact disjoint_left.mp h (mem_erase.mp hxE).2 (mem_filter.mpr ⟨mem_univ x, hzU'⟩)
  have hsdiff_not : ∀ E : Finset (Fin n), v ∉ E →
      (E.image Fin.castSucc) \ V' = (E \ V).image Fin.castSucc := by
    intro E hvE
    ext z
    simp only [mem_sdiff, mem_image, mem_insert, mem_filter, mem_univ, true_and, V]
    constructor
    · rintro ⟨⟨x, hxE, rfl⟩, hzV'⟩
      exact ⟨x, ⟨hxE, by rintro (rfl | h); exact hvE hxE; exact hzV' h⟩, rfl⟩
    · rintro ⟨x, ⟨hxE, hxV⟩, rfl⟩
      exact ⟨⟨x, hxE, rfl⟩, fun h => hxV (Or.inr h)⟩
  have hsdiff_swap : ∀ E : Finset (Fin n),
      (insert (Fin.last n) ((E.erase v).image Fin.castSucc)) \ V' =
        (E \ V).image Fin.castSucc := by
    intro E
    ext z
    simp only [mem_sdiff, mem_insert, mem_image, mem_erase, mem_filter, mem_univ, true_and, V]
    constructor
    · rintro ⟨rfl | ⟨x, ⟨hxv, hxE⟩, rfl⟩, hzV'⟩
      · exact False.elim (hzV' hlastV)
      · exact ⟨x, ⟨hxE, by rintro (rfl | h); exact hxv rfl; exact hzV' h⟩, rfl⟩
    · rintro ⟨x, ⟨hxE, hxV⟩, rfl⟩
      have hxv : x ≠ v := fun h => hxV (Or.inl h)
      exact ⟨Or.inr ⟨x, ⟨hxv, hxE⟩, rfl⟩, fun h => hxV (Or.inr h)⟩
  have hsdiff_lift_sub : ∀ E : Finset (Fin n),
      (E \ V).image Fin.castSucc ⊆ (E.image Fin.castSucc) \ V' := by
    intro E z hz
    rcases mem_image.mp hz with ⟨x, hxEV, rfl⟩
    rcases mem_sdiff.mp hxEV with ⟨hxE, hxV⟩
    refine mem_sdiff.mpr ⟨mem_image_of_mem Fin.castSucc hxE, fun h => hxV ?_⟩
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ x, h⟩)
  unfold minor
  set H := (F.filter fun E => Disjoint E U).image fun E => E \ V
  set H₀ := H.image (fun E => E.image Fin.castSucc)
  set H' := (F'.filter fun E => Disjoint E U').image fun E => E \ V'
  have hmin_eq : H'.filter (fun E => ∀ D ∈ H', D ⊆ E → D = E) =
      H₀.filter (fun E => ∀ D ∈ H₀, D ⊆ E → D = E) := by
    symm
    apply min_eq_of_subset_of_lower
    · intro X hX
      rcases mem_image.mp hX with ⟨Y, hYH, rfl⟩
      rcases mem_image.mp hYH with ⟨E, hE, rfl⟩
      rcases mem_filter.mp hE with ⟨hEF, hdisj⟩
      by_cases hvE : v ∈ E
      · refine mem_image.mpr ⟨insert (Fin.last n) ((E.erase v).image Fin.castSucc),
          mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨E, mem_filter.mpr ⟨hEF, hvE⟩, rfl⟩),
            (hdisj_swap E).mpr hdisj⟩, hsdiff_swap E⟩
      · refine mem_image.mpr ⟨E.image Fin.castSucc,
          mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr ⟨E, hEF, rfl⟩),
            (hdisj_lift E).mpr hdisj⟩, hsdiff_not E hvE⟩
    · intro A hA
      rcases mem_image.mp hA with ⟨E', hE', rfl⟩
      rcases mem_filter.mp hE' with ⟨hE'F, hdisj'⟩
      rcases mem_union.mp hE'F with hE' | hE'
      · rcases mem_image.mp hE' with ⟨E, hEF, rfl⟩
        have hdisj : Disjoint E U := (hdisj_lift E).mp hdisj'
        refine ⟨(E \ V).image Fin.castSucc,
          mem_image.mpr ⟨E \ V, mem_image.mpr ⟨E, mem_filter.mpr ⟨hEF, hdisj⟩, rfl⟩, rfl⟩,
          hsdiff_lift_sub E⟩
      · rcases mem_image.mp hE' with ⟨E, hEFv, rfl⟩
        have hEF : E ∈ F := (mem_filter.mp hEFv).1
        have hdisj : Disjoint E U := (hdisj_swap E).mp hdisj'
        refine ⟨(E \ V).image Fin.castSucc,
          mem_image.mpr ⟨E \ V, mem_image.mpr ⟨E, mem_filter.mpr ⟨hEF, hdisj⟩, rfl⟩, rfl⟩,
          by rw [hsdiff_swap E]⟩
  rw [hmin_eq]
  ext X
  simp only [mem_filter, mem_image, H₀]
  constructor
  · rintro ⟨⟨Y, hYH, rfl⟩, hmin⟩
    refine ⟨Y, ⟨hYH, fun D hDH hDY => ?_⟩, rfl⟩
    exact hfinj (hmin (D.image Fin.castSucc) ⟨D, hDH, rfl⟩ (image_subset_image hDY))
  · rintro ⟨Y, ⟨hYH, hmin⟩, rfl⟩
    refine ⟨⟨Y, hYH, rfl⟩, ?_⟩
    rintro D' ⟨D, hDH, rfl⟩ hDY
    rw [hmin D hDH ((hsub_iff D Y).mp hDY)]

private lemma minor_rep_neither {n : ℕ} (F : Family n) (v : Fin n)
    (U' V' : Finset (Fin (n + 1)))
    (hvU : Fin.castSucc v ∉ U') (hlastU : Fin.last n ∉ U')
    (hvV : Fin.castSucc v ∉ V') (hlastV : Fin.last n ∉ V') :
    let F' : Family (n + 1) :=
      F.image (fun E => E.image Fin.castSucc) ∪
        (F.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))
    let U : Finset (Fin n) := univ.filter (fun x => Fin.castSucc x ∈ U')
    let V : Finset (Fin n) := univ.filter (fun x => Fin.castSucc x ∈ V')
    minor F' U' V' =
      (minor F U V).image (fun E => E.image Fin.castSucc) ∪
        ((minor F U V).filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc)) := by
  intro F' U V
  have hvV' : v ∉ V := fun h => hvV (mem_filter.mp h).2
  have hdisj_lift : ∀ E : Finset (Fin n), Disjoint (E.image Fin.castSucc) U' ↔ Disjoint E U := by
    intro E
    constructor
    · intro h
      refine disjoint_left.mpr fun x hxE hxU =>
        disjoint_left.mp h (mem_image_of_mem Fin.castSucc hxE) (mem_filter.mp hxU).2
    · intro h
      refine disjoint_left.mpr fun z hzE hzU' => ?_
      rcases mem_image.mp hzE with ⟨x, hxE, rfl⟩
      exact disjoint_left.mp h hxE (mem_filter.mpr ⟨mem_univ x, hzU'⟩)
  have hdisj_swap : ∀ E : Finset (Fin n),
      Disjoint (insert (Fin.last n) ((E.erase v).image Fin.castSucc)) U' ↔ Disjoint E U := by
    intro E
    constructor
    · intro h
      refine disjoint_left.mpr fun x hxE hxU => ?_
      have hxU' : Fin.castSucc x ∈ U' := (mem_filter.mp hxU).2
      have hxv : x ≠ v := fun heq => hvU (heq ▸ hxU')
      exact disjoint_left.mp h
        (mem_insert_of_mem (mem_image_of_mem Fin.castSucc (mem_erase.mpr ⟨hxv, hxE⟩))) hxU'
    · intro h
      refine disjoint_left.mpr fun z hzS hzU' => ?_
      rcases mem_insert.mp hzS with rfl | hz
      · exact hlastU hzU'
      · rcases mem_image.mp hz with ⟨x, hxE, rfl⟩
        exact disjoint_left.mp h (mem_erase.mp hxE).2 (mem_filter.mpr ⟨mem_univ x, hzU'⟩)
  have hsdiff_lift : ∀ E : Finset (Fin n),
      (E.image Fin.castSucc) \ V' = (E \ V).image Fin.castSucc := by
    intro E
    ext z
    simp only [mem_sdiff, mem_image, mem_filter, mem_univ, true_and, V]
    constructor
    · rintro ⟨⟨x, hxE, rfl⟩, hzV'⟩
      exact ⟨x, ⟨hxE, hzV'⟩, rfl⟩
    · rintro ⟨x, ⟨hxE, hxV⟩, rfl⟩
      exact ⟨⟨x, hxE, rfl⟩, hxV⟩
  have hsdiff_swap : ∀ E : Finset (Fin n),
      (insert (Fin.last n) ((E.erase v).image Fin.castSucc)) \ V' =
        insert (Fin.last n) (((E \ V).erase v).image Fin.castSucc) := by
    intro E
    ext z
    simp only [mem_sdiff, mem_insert, mem_image, mem_erase, mem_filter, mem_univ, true_and, V]
    constructor
    · rintro ⟨rfl | ⟨x, ⟨hxv, hxE⟩, rfl⟩, hzV'⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨x, ⟨hxv, hxE, hzV'⟩, rfl⟩
    · rintro (rfl | ⟨x, ⟨hxv, hxE, hxV⟩, rfl⟩)
      · exact ⟨Or.inl rfl, hlastV⟩
      · exact ⟨Or.inr ⟨x, ⟨hxv, hxE⟩, rfl⟩, hxV⟩
  unfold minor
  set H := (F.filter fun E => Disjoint E U).image fun E => E \ V
  set M := H.filter fun E => ∀ D ∈ H, D ⊆ E → D = E
  set H' := (F'.filter fun E => Disjoint E U').image fun E => E \ V'
  set M' := M.image (fun E => E.image Fin.castSucc) ∪
    (M.filter (fun E => v ∈ E)).image
      (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))
  have hsub : M' ⊆ H' := by
    intro X hX
    rcases mem_union.mp hX with hX | hX
    · rcases mem_image.mp hX with ⟨Y, hYM, rfl⟩
      rcases mem_image.mp (mem_filter.mp hYM).1 with ⟨E, hE, rfl⟩
      rcases mem_filter.mp hE with ⟨hEF, hdisj⟩
      exact mem_image.mpr ⟨E.image Fin.castSucc,
        mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr ⟨E, hEF, rfl⟩),
          (hdisj_lift E).mpr hdisj⟩, hsdiff_lift E⟩
    · rcases mem_image.mp hX with ⟨Y, hYMv, rfl⟩
      rcases mem_filter.mp hYMv with ⟨hYM, hvY⟩
      rcases mem_image.mp (mem_filter.mp hYM).1 with ⟨E, hE, rfl⟩
      rcases mem_filter.mp hE with ⟨hEF, hdisj⟩
      have hvE : v ∈ E := (mem_sdiff.mp hvY).1
      exact mem_image.mpr ⟨insert (Fin.last n) ((E.erase v).image Fin.castSucc),
        mem_filter.mpr ⟨mem_union_right _ (mem_image.mpr ⟨E, mem_filter.mpr ⟨hEF, hvE⟩, rfl⟩),
          (hdisj_swap E).mpr hdisj⟩, hsdiff_swap E⟩
  have hlow : ∀ A ∈ H', ∃ B ∈ M', B ⊆ A := by
    intro A hA
    rcases mem_image.mp hA with ⟨E', hE', rfl⟩
    rcases mem_filter.mp hE' with ⟨hE'F, hdisj'⟩
    rcases mem_union.mp hE'F with hE' | hE'
    · rcases mem_image.mp hE' with ⟨E, hEF, rfl⟩
      have hEV : E \ V ∈ H := mem_image.mpr ⟨E, mem_filter.mpr ⟨hEF, (hdisj_lift E).mp hdisj'⟩, rfl⟩
      obtain ⟨Y, hYM, hYsub⟩ := exists_min_subset H hEV
      refine ⟨Y.image Fin.castSucc, mem_union_left _ (mem_image.mpr ⟨Y, hYM, rfl⟩), ?_⟩
      rw [hsdiff_lift E]
      exact image_subset_image hYsub
    · rcases mem_image.mp hE' with ⟨E, hEFv, rfl⟩
      rcases mem_filter.mp hEFv with ⟨hEF, hvE⟩
      have hEV : E \ V ∈ H := mem_image.mpr ⟨E, mem_filter.mpr ⟨hEF, (hdisj_swap E).mp hdisj'⟩, rfl⟩
      obtain ⟨Y, hYM, hYsub⟩ := exists_min_subset H hEV
      by_cases hvY : v ∈ Y
      · refine ⟨insert (Fin.last n) ((Y.erase v).image Fin.castSucc),
          mem_union_right _ (mem_image.mpr ⟨Y, mem_filter.mpr ⟨hYM, hvY⟩, rfl⟩), ?_⟩
        rw [hsdiff_swap E]
        exact insert_subset_insert _ (image_subset_image (erase_subset_erase v hYsub))
      · refine ⟨Y.image Fin.castSucc, mem_union_left _ (mem_image.mpr ⟨Y, hYM, rfl⟩), ?_⟩
        rw [hsdiff_swap E]
        intro z hz
        rcases mem_image.mp hz with ⟨x, hxY, rfl⟩
        have hxv : x ≠ v := fun h => hvY (h ▸ hxY)
        exact mem_insert_of_mem (mem_image_of_mem Fin.castSucc (mem_erase.mpr ⟨hxv, hYsub hxY⟩))
  rw [← min_eq_of_subset_of_lower hsub hlow]
  have hantiM : ∀ E ∈ M, ∀ D ∈ M, E ⊆ D → E = D :=
    fun E hE D hD hED => (mem_filter.mp hD).2 E (mem_filter.mp hE).1 hED
  have hantiM' := rep_antichain M v hantiM
  ext X
  simp only [mem_filter, and_iff_left_iff_imp]
  intro hX D hD hDX
  exact hantiM' D hD X hX hDX

private lemma rep_packing {n : ℕ} (h1 : H1) (h2 : H2) {F : Family n}
    (hpack : ∀ U V, Disjoint U V → properEdges (minor F U V) → packs (minor F U V))
    (v : Fin n) :
    let F' : Family (n + 1) :=
      F.image (fun E => E.image Fin.castSucc) ∪
        (F.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))
    ∀ U' V', Disjoint U' V' → properEdges (minor F' U' V') → packs (minor F' U' V') := by
  intro F' U' V' hd' hprop'
  let τ : Fin (n + 1) → Fin (n + 1) := fun w =>
    if w = Fin.castSucc v then Fin.last n
    else if w = Fin.last n then Fin.castSucc v else w
  have hτ : Function.Involutive τ := image_swap_invol v
  have hτ_inv : F'.image (fun E => E.image τ) = F' := rep_swap_invariant F v
  have hcase_lastU : ∀ (A B : Finset (Fin (n + 1))), Disjoint A B →
      Fin.last n ∈ A → properEdges (minor F' A B) → packs (minor F' A B) := by
    intro A B hdAB hlastA hpropAB
    have heq := minor_rep_last_mem_U F v A B hlastA
    rw [heq] at hpropAB ⊢
    set U := univ.filter (fun x : Fin n => Fin.castSucc x ∈ A)
    set V := univ.filter (fun x : Fin n => Fin.castSucc x ∈ B)
    have hdUV : Disjoint U V := by
      refine disjoint_left.mpr fun x hxU hxV =>
        disjoint_left.mp hdAB (mem_filter.mp hxU).2 (mem_filter.mp hxV).2
    have hpropUV : properEdges (minor F U V) := by
      intro E hE
      have hne := hpropAB (E.image Fin.castSucc) (mem_image_of_mem _ hE)
      rcases hne with ⟨z, hz⟩
      rcases mem_image.mp hz with ⟨x, hxE, _⟩
      exact ⟨x, hxE⟩
    exact packs_image_inj (Fin.castSucc_injective n) (hpack U V hdUV hpropUV)
  have hcase_lastV : ∀ (A B : Finset (Fin (n + 1))), Disjoint A B →
      Fin.castSucc v ∉ A → Fin.last n ∉ A → Fin.last n ∈ B →
      properEdges (minor F' A B) → packs (minor F' A B) := by
    intro A B hdAB hvA hlastA hlastB hpropAB
    have heq := minor_rep_last_mem_V F v A B hvA hlastA hlastB
    rw [heq] at hpropAB ⊢
    set U := univ.filter (fun x : Fin n => Fin.castSucc x ∈ A)
    set V := insert v (univ.filter (fun x : Fin n => Fin.castSucc x ∈ B))
    have hdUV : Disjoint U V := by
      refine disjoint_left.mpr fun x hxU hxV => ?_
      have hxA : Fin.castSucc x ∈ A := (mem_filter.mp hxU).2
      rcases mem_insert.mp hxV with rfl | hxB
      · exact hvA hxA
      · exact disjoint_left.mp hdAB hxA (mem_filter.mp hxB).2
    have hpropUV : properEdges (minor F U V) := by
      intro E hE
      have hne := hpropAB (E.image Fin.castSucc) (mem_image_of_mem _ hE)
      rcases hne with ⟨z, hz⟩
      rcases mem_image.mp hz with ⟨x, hxE, _⟩
      exact ⟨x, hxE⟩
    exact packs_image_inj (Fin.castSucc_injective n) (hpack U V hdUV hpropUV)
  have hsym : ∀ (A B : Finset (Fin (n + 1))),
      minor F' A B = (minor F' (A.image τ) (B.image τ)).image (fun E => E.image τ) := by
    intro A B
    conv_lhs => rw [← hτ_inv]
    exact minor_image_invol hτ F' A B
  have hdisj_τ : Disjoint (U'.image τ) (V'.image τ) := by
    refine disjoint_left.mpr fun z hzU hzV => ?_
    rcases mem_image.mp hzU with ⟨x, hxU, rfl⟩
    rcases mem_image.mp hzV with ⟨y, hyV, hyx⟩
    exact disjoint_left.mp hd' hxU (hτ.injective hyx ▸ hyV)
  have hprop_τ : properEdges (minor F' (U'.image τ) (V'.image τ)) := by
    intro E hE
    have hne : (E.image τ).Nonempty := by
      have hmem : E.image τ ∈ minor F' U' V' := by
        rw [hsym U' V']
        exact mem_image_of_mem _ hE
      exact hprop' _ hmem
    rcases hne with ⟨z, hz⟩
    rcases mem_image.mp hz with ⟨x, hxE, _⟩
    exact ⟨x, hxE⟩
  by_cases hlastU : Fin.last n ∈ U'
  · exact hcase_lastU U' V' hd' hlastU hprop'
  · by_cases hvU : Fin.castSucc v ∈ U'
    · rw [hsym U' V']
      apply packs_image_inj hτ.injective
      have hlastUτ : Fin.last n ∈ U'.image τ := by
        refine mem_image.mpr ⟨Fin.castSucc v, hvU, ?_⟩
        simp [τ]
      exact hcase_lastU (U'.image τ) (V'.image τ) hdisj_τ hlastUτ hprop_τ
    · by_cases hlastV : Fin.last n ∈ V'
      · exact hcase_lastV U' V' hd' hvU hlastU hlastV hprop'
      · by_cases hvV : Fin.castSucc v ∈ V'
        · rw [hsym U' V']
          apply packs_image_inj hτ.injective
          have hne_vl : Fin.castSucc v ≠ Fin.last n := Fin.castSucc_ne_last v
          have hvUτ : Fin.castSucc v ∉ U'.image τ := by
            intro h
            rcases mem_image.mp h with ⟨x, hxU, hx⟩
            have hxlast : x = Fin.last n := by
              have h1 := congrArg τ hx
              rw [hτ x] at h1
              simpa [τ, hne_vl.symm] using h1
            exact hlastU (hxlast ▸ hxU)
          have hlastUτ : Fin.last n ∉ U'.image τ := by
            intro h
            rcases mem_image.mp h with ⟨x, hxU, hx⟩
            have hxv : x = Fin.castSucc v := by
              have h1 := congrArg τ hx
              rw [hτ x] at h1
              simpa [τ, hne_vl.symm] using h1
            exact hvU (hxv ▸ hxU)
          have hlastVτ : Fin.last n ∈ V'.image τ := by
            refine mem_image.mpr ⟨Fin.castSucc v, hvV, ?_⟩
            simp [τ]
          exact hcase_lastV (U'.image τ) (V'.image τ) hdisj_τ hvUτ hlastUτ hlastVτ hprop_τ
        · have heq := minor_rep_neither F v U' V' hvU hlastU hvV hlastV
          rw [heq] at hprop' ⊢
          set U := univ.filter (fun x : Fin n => Fin.castSucc x ∈ U')
          set V := univ.filter (fun x : Fin n => Fin.castSucc x ∈ V')
          have hdUV : Disjoint U V := by
            refine disjoint_left.mpr fun x hxU hxV =>
              disjoint_left.mp hd' (mem_filter.mp hxU).2 (mem_filter.mp hxV).2
          have hpropUV : properEdges (minor F U V) := by
            intro E hE
            have hne := hprop' (E.image Fin.castSucc)
              (mem_union_left _ (mem_image_of_mem _ hE))
            rcases hne with ⟨z, hz⟩
            rcases mem_image.mp hz with ⟨x, hxE, _⟩
            exact ⟨x, hxE⟩
          have hclUV : clutter (minor F U V) := ⟨hpropUV, minor_antichain F U V⟩
          have hpackUV := packing_minor hpack hdUV
          have hidealUV := h1 n (minor F U V) hclUV hpackUV
          exact h2 n (minor F U V) v hclUV hpackUV hidealUV

private lemma fin_succ_sum {n : ℕ} (f : Fin (n + 1) → ℕ) :
    (∑ z : Fin (n + 1), f z) = f (Fin.last n) + ∑ u : Fin n, f (Fin.castSucc u) := by
  have huniv : (univ : Finset (Fin (n + 1))) = insert (Fin.last n) (univ.image Fin.castSucc) := by
    ext z
    simp only [mem_univ, mem_insert, mem_image, true_and, true_iff]
    refine Fin.lastCases (Or.inl rfl) (fun u => Or.inr ⟨u, rfl⟩) z
  have hnot : Fin.last n ∉ (univ : Finset (Fin n)).image Fin.castSucc := by
    intro h
    rcases mem_image.mp h with ⟨u, _, hu⟩
    exact Fin.castSucc_ne_last u hu
  rw [huniv, sum_insert hnot, sum_image (fun a _ b _ h => Fin.castSucc_injective n h)]

private lemma mfmc_of_pos (h1 : H1) (h2 : H2) :
    ∀ (W : ℕ) (n : ℕ) (F : Family n) (c : Fin n → ℕ),
      clutter F →
      (∀ U V, Disjoint U V → properEdges (minor F U V) → packs (minor F U V)) →
      (∀ x, 1 ≤ c x) →
      (∑ x : Fin n, (c x - 1)) = W →
      ∃ (y : Finset (Fin n) → ℕ) (S : Finset (Fin n)),
        hits F S ∧ (∀ x, (∑ E ∈ F.filter (fun E => x ∈ E), y E) ≤ c x) ∧
        (∑ E ∈ F, y E) = ∑ x ∈ S, c x := by
  intro W
  induction W with
  | zero =>
    intro n F c hcl hpack hcpos hW
    have hc1 : ∀ x : Fin n, c x = 1 := by
      intro x
      have hx0 : c x - 1 = 0 := by
        have hle : c x - 1 ≤ ∑ u : Fin n, (c u - 1) :=
          single_le_sum (f := fun u => c u - 1) (fun _ _ => Nat.zero_le _) (mem_univ x)
        omega
      have := hcpos x
      omega
    have hprop : properEdges (minor F ∅ ∅) := by
      rw [minor_self_of_clutter hcl]
      exact hcl.1
    have hp : packs F := by
      simpa [minor_self_of_clutter hcl] using hpack ∅ ∅ (disjoint_empty_left ∅) hprop
    obtain ⟨P, S, hPF, hdisj, hhits, hcard⟩ := hp
    refine ⟨fun E => if E ∈ P then 1 else 0, S, hhits, ?_, ?_⟩
    · intro x
      rw [hc1 x]
      have hsum : (∑ E ∈ F.filter (fun E => x ∈ E), if E ∈ P then 1 else 0) =
          (P.filter (fun E => x ∈ E)).card := by
        rw [← sum_filter, card_eq_sum_ones]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext E
        simp only [mem_filter]
        exact ⟨fun ⟨⟨_, hxE⟩, hEP⟩ => ⟨hEP, hxE⟩, fun ⟨hEP, hxE⟩ => ⟨⟨hPF hEP, hxE⟩, hEP⟩⟩
      rw [hsum]
      refine card_le_one.mpr fun E hE D hD => ?_
      by_contra hne
      exact disjoint_left.mp (hdisj E (mem_filter.mp hE).1 D (mem_filter.mp hD).1 hne)
        (mem_filter.mp hE).2 (mem_filter.mp hD).2
    · have hL : (∑ E ∈ F, if E ∈ P then 1 else 0) = P.card := by
        rw [← sum_filter, card_eq_sum_ones]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext E
        simp only [mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hPF h, h⟩⟩
      have hR : (∑ x ∈ S, c x) = S.card := by
        rw [card_eq_sum_ones]
        exact sum_congr rfl fun x _ => hc1 x
      rw [hL, hR, hcard]
  | succ W ih =>
    intro n F c hcl hpack hcpos hW
    have hex : ∃ v : Fin n, 2 ≤ c v := by
      by_contra hall
      push Not at hall
      have hz : (∑ x : Fin n, (c x - 1)) = 0 :=
        sum_eq_zero fun x _ => by have := hall x; omega
      omega
    obtain ⟨v, hcv⟩ := hex
    set F' : Family (n + 1) :=
      F.image (fun E => E.image Fin.castSucc) ∪
        (F.filter (fun E => v ∈ E)).image
          (fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc))
    let c' : Fin (n + 1) → ℕ :=
      Fin.lastCases 1 (fun u => if u = v then c v - 1 else c u)
    have hcl' : clutter F' := rep_clutter hcl v
    have hpack' := rep_packing h1 h2 hpack v
    have hc'pos : ∀ z : Fin (n + 1), 1 ≤ c' z := by
      intro z
      refine Fin.lastCases ?_ (fun u => ?_) z
      · simp [c']
      · simp only [c', Fin.lastCases_castSucc]
        by_cases huv : u = v
        · subst huv; simp; omega
        · simp [huv, hcpos u]
    have hW' : (∑ z : Fin (n + 1), (c' z - 1)) = W := by
      rw [fin_succ_sum]
      have hlast : c' (Fin.last n) - 1 = 0 := by simp [c']
      rw [hlast, zero_add]
      have hcs : ∀ u : Fin n, c' (Fin.castSucc u) - 1 =
          if u = v then c v - 2 else c u - 1 := by
        intro u
        simp only [c', Fin.lastCases_castSucc]
        by_cases huv : u = v
        · subst huv; simp; omega
        · simp [huv]
      simp_rw [hcs]
      have hsplit1 : (∑ u : Fin n, if u = v then c v - 2 else c u - 1) + 1 =
          ∑ u : Fin n, (c u - 1) := by
        rw [← add_sum_erase _ _ (mem_univ v), ← add_sum_erase (univ : Finset (Fin n)) (fun u => c u - 1) (mem_univ v)]
        have hrest : (∑ u ∈ univ.erase v, if u = v then c v - 2 else c u - 1) =
            ∑ u ∈ univ.erase v, (c u - 1) := by
          refine sum_congr rfl fun u hu => ?_
          simp [(mem_erase.mp hu).1]
        rw [hrest]
        simp only [ite_true]
        omega
      omega
    obtain ⟨y', S', hhits', hcap', heq'⟩ := ih (n + 1) F' c' hcl' hpack' hc'pos hW'
    let lift : Finset (Fin n) → Finset (Fin (n + 1)) := fun E => E.image Fin.castSucc
    let swp : Finset (Fin n) → Finset (Fin (n + 1)) :=
      fun E => insert (Fin.last n) ((E.erase v).image Fin.castSucc)
    let y : Finset (Fin n) → ℕ :=
      fun E => if v ∈ E then y' (lift E) + y' (swp E) else y' (lift E)
    let S : Finset (Fin n) :=
      univ.filter fun u =>
        if u = v then Fin.castSucc v ∈ S' ∧ Fin.last n ∈ S' else Fin.castSucc u ∈ S'
    have hlift_inj : Function.Injective lift := finset_image_injective (Fin.castSucc_injective n)
    have hswp_inj : ∀ E ∈ F.filter (fun E => v ∈ E), ∀ D ∈ F.filter (fun E => v ∈ E),
        swp E = swp D → E = D := by
      intro E hE D hD hEq
      have hvE : v ∈ E := (mem_filter.mp hE).2
      have hvD : v ∈ D := (mem_filter.mp hD).2
      ext x
      by_cases hxv : x = v
      · subst hxv; exact ⟨fun _ => hvD, fun _ => hvE⟩
      · have hmem : Fin.castSucc x ∈ swp E ↔ Fin.castSucc x ∈ swp D := by rw [hEq]
        simp only [swp, mem_insert, Fin.castSucc_ne_last, false_or, mem_image,
          (Fin.castSucc_injective n).eq_iff, exists_eq_right, mem_erase, hxv, ne_eq,
          not_false_eq_true, true_and] at hmem
        exact hmem
    have hdisj_parts : Disjoint (F.image lift) ((F.filter (fun E => v ∈ E)).image swp) := by
      refine disjoint_left.mpr fun X h1 h2 => ?_
      rcases mem_image.mp h1 with ⟨E, _, rfl⟩
      rcases mem_image.mp h2 with ⟨D, _, hEq⟩
      have hlast : Fin.last n ∈ lift E := by rw [← hEq]; exact mem_insert_self _ _
      rcases mem_image.mp hlast with ⟨x, _, hx⟩
      exact Fin.castSucc_ne_last x hx
    have hsum_y : (∑ E ∈ F, y E) = ∑ E' ∈ F', y' E' := by
      have hF'eq : F' = F.image lift ∪ (F.filter (fun E => v ∈ E)).image swp := rfl
      rw [hF'eq, sum_union hdisj_parts,
        sum_image (fun a _ b _ h => hlift_inj h),
        sum_image (fun a ha b hb h => hswp_inj a ha b hb h)]
      rw [← sum_filter_add_sum_filter_not F (fun E => v ∈ E) y]
      have h1_part : (∑ E ∈ F.filter (fun E => v ∈ E), y E) =
          (∑ E ∈ F.filter (fun E => v ∈ E), y' (lift E)) +
            (∑ E ∈ F.filter (fun E => v ∈ E), y' (swp E)) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun E hE => by simp [y, (mem_filter.mp hE).2]
      have h2_part : (∑ E ∈ F.filter (fun E => v ∉ E), y E) =
          ∑ E ∈ F.filter (fun E => v ∉ E), y' (lift E) := by
        exact sum_congr rfl fun E hE => by simp [y, (mem_filter.mp hE).2]
      rw [h1_part, h2_part]
      have hsplit_lift : (∑ E ∈ F, y' (lift E)) =
          (∑ E ∈ F.filter (fun E => v ∈ E), y' (lift E)) +
            (∑ E ∈ F.filter (fun E => v ∉ E), y' (lift E)) :=
        (sum_filter_add_sum_filter_not F (fun E => v ∈ E) (fun E => y' (lift E))).symm
      omega
    have hhits_S : hits F S := by
      intro E hE
      by_cases hvE : v ∈ E
      · obtain ⟨z₁, hz₁E, hz₁S⟩ := hhits' (lift E) (mem_union_left _ (mem_image_of_mem lift hE))
        obtain ⟨z₂, hz₂E, hz₂S⟩ := hhits' (swp E)
          (mem_union_right _ (mem_image_of_mem swp (mem_filter.mpr ⟨hE, hvE⟩)))
        rcases mem_image.mp hz₁E with ⟨x₁, hx₁E, rfl⟩
        by_cases hx₁v : x₁ = v
        · rcases mem_insert.mp hz₂E with rfl | hz₂'
          · exact ⟨v, hvE, mem_filter.mpr ⟨mem_univ v, by simp [hx₁v ▸ hz₁S, hz₂S]⟩⟩
          · rcases mem_image.mp hz₂' with ⟨x₂, hx₂E, rfl⟩
            rcases mem_erase.mp hx₂E with ⟨hx₂v, hx₂E⟩
            exact ⟨x₂, hx₂E, mem_filter.mpr ⟨mem_univ x₂, by simp [hx₂v, hz₂S]⟩⟩
        · exact ⟨x₁, hx₁E, mem_filter.mpr ⟨mem_univ x₁, by simp [hx₁v, hz₁S]⟩⟩
      · obtain ⟨z₁, hz₁E, hz₁S⟩ := hhits' (lift E) (mem_union_left _ (mem_image_of_mem lift hE))
        rcases mem_image.mp hz₁E with ⟨x₁, hx₁E, rfl⟩
        have hx₁v : x₁ ≠ v := fun h => hvE (h ▸ hx₁E)
        exact ⟨x₁, hx₁E, mem_filter.mpr ⟨mem_univ x₁, by simp [hx₁v, hz₁S]⟩⟩
    have hcap_y : ∀ u : Fin n, (∑ E ∈ F.filter (fun E => u ∈ E), y E) ≤ c u := by
      intro u
      by_cases huv : u = v
      · rw [huv]
        have hL : (∑ E ∈ F.filter (fun E => v ∈ E), y E) =
            (∑ E ∈ F.filter (fun E => v ∈ E), y' (lift E)) +
              (∑ E ∈ F.filter (fun E => v ∈ E), y' (swp E)) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun E hE => by simp [y, (mem_filter.mp hE).2]
        have hF'v : F'.filter (fun E' => Fin.castSucc v ∈ E') =
            (F.filter (fun E => v ∈ E)).image lift := by
          ext X
          simp only [mem_filter, mem_union, mem_image, F', lift]
          constructor
          · rintro ⟨⟨E, hEF, rfl⟩ | ⟨E, ⟨hEF, hvE⟩, rfl⟩, hvX⟩
            · rcases mem_image.mp hvX with ⟨x, hxE, hxv⟩
              exact ⟨E, ⟨hEF, Fin.castSucc_injective n hxv ▸ hxE⟩, rfl⟩
            · rcases mem_insert.mp hvX with h | h
              · exact False.elim (Fin.castSucc_ne_last v h)
              · rcases mem_image.mp h with ⟨x, hxE, hxv⟩
                exact False.elim ((mem_erase.mp hxE).1 (Fin.castSucc_injective n hxv))
          · rintro ⟨E, ⟨hEF, hvE⟩, rfl⟩
            exact ⟨Or.inl ⟨E, hEF, rfl⟩, mem_image_of_mem Fin.castSucc hvE⟩
        have hF'l : F'.filter (fun E' => Fin.last n ∈ E') =
            (F.filter (fun E => v ∈ E)).image swp := by
          ext X
          simp only [mem_filter, mem_union, mem_image, F', swp]
          constructor
          · rintro ⟨⟨E, hEF, rfl⟩ | ⟨E, ⟨hEF, hvE⟩, rfl⟩, hlX⟩
            · rcases mem_image.mp hlX with ⟨x, _, hxl⟩
              exact False.elim (Fin.castSucc_ne_last x hxl)
            · exact ⟨E, ⟨hEF, hvE⟩, rfl⟩
          · rintro ⟨E, ⟨hEF, hvE⟩, rfl⟩
            exact ⟨Or.inr ⟨E, ⟨hEF, hvE⟩, rfl⟩, mem_insert_self _ _⟩
        have hsum1 : (∑ E ∈ F.filter (fun E => v ∈ E), y' (lift E)) ≤ c' (Fin.castSucc v) := by
          have := hcap' (Fin.castSucc v)
          rw [hF'v, sum_image (fun a _ b _ h => hlift_inj h)] at this
          exact this
        have hsum2 : (∑ E ∈ F.filter (fun E => v ∈ E), y' (swp E)) ≤ c' (Fin.last n) := by
          have := hcap' (Fin.last n)
          rw [hF'l, sum_image (fun a ha b hb h => hswp_inj a ha b hb h)] at this
          exact this
        have hc'v : c' (Fin.castSucc v) = c v - 1 := by simp [c']
        have hc'l : c' (Fin.last n) = 1 := by simp [c']
        omega
      · have hF'u : F'.filter (fun E' => Fin.castSucc u ∈ E') =
            (F.filter (fun E => u ∈ E)).image lift ∪
              ((F.filter (fun E => u ∈ E)).filter (fun E => v ∈ E)).image swp := by
          ext X
          simp only [mem_filter, mem_union, mem_image, F', lift, swp]
          constructor
          · rintro ⟨⟨E, hEF, rfl⟩ | ⟨E, ⟨hEF, hvE⟩, rfl⟩, huX⟩
            · rcases mem_image.mp huX with ⟨x, hxE, hxu⟩
              exact Or.inl ⟨E, ⟨hEF, Fin.castSucc_injective n hxu ▸ hxE⟩, rfl⟩
            · rcases mem_insert.mp huX with h | h
              · exact False.elim (Fin.castSucc_ne_last u h)
              · rcases mem_image.mp h with ⟨x, hxE, hxu⟩
                exact Or.inr ⟨E, ⟨⟨hEF, (mem_erase.mp (Fin.castSucc_injective n hxu ▸ hxE)).2⟩,
                  hvE⟩, rfl⟩
          · rintro (⟨E, ⟨hEF, huE⟩, rfl⟩ | ⟨E, ⟨⟨hEF, huE⟩, hvE⟩, rfl⟩)
            · exact ⟨Or.inl ⟨E, hEF, rfl⟩, mem_image_of_mem Fin.castSucc huE⟩
            · exact ⟨Or.inr ⟨E, ⟨hEF, hvE⟩, rfl⟩,
                mem_insert_of_mem (mem_image_of_mem Fin.castSucc (mem_erase.mpr ⟨huv, huE⟩))⟩
        have hdisj_u : Disjoint ((F.filter (fun E => u ∈ E)).image lift)
            (((F.filter (fun E => u ∈ E)).filter (fun E => v ∈ E)).image swp) := by
          refine disjoint_left.mpr fun X h1 h2 => ?_
          rcases mem_image.mp h1 with ⟨E, _, rfl⟩
          rcases mem_image.mp h2 with ⟨D, _, hEq⟩
          have hlast : Fin.last n ∈ lift E := by rw [← hEq]; exact mem_insert_self _ _
          rcases mem_image.mp hlast with ⟨x, _, hx⟩
          exact Fin.castSucc_ne_last x hx
        have hL : (∑ E ∈ F.filter (fun E => u ∈ E), y E) =
            ∑ E' ∈ F'.filter (fun E' => Fin.castSucc u ∈ E'), y' E' := by
          rw [hF'u, sum_union hdisj_u,
            sum_image (fun a _ b _ h => hlift_inj h),
            sum_image (fun a ha b hb h =>
              hswp_inj a (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ha).1).1, (mem_filter.mp ha).2⟩)
                b (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1, (mem_filter.mp hb).2⟩) h)]
          set Fu := F.filter (fun E => u ∈ E)
          rw [← sum_filter_add_sum_filter_not Fu (fun E => v ∈ E) y]
          have h1p : (∑ E ∈ Fu.filter (fun E => v ∈ E), y E) =
              (∑ E ∈ Fu.filter (fun E => v ∈ E), y' (lift E)) +
                (∑ E ∈ Fu.filter (fun E => v ∈ E), y' (swp E)) := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun E hE => by simp [y, (mem_filter.mp hE).2]
          have h2p : (∑ E ∈ Fu.filter (fun E => v ∉ E), y E) =
              ∑ E ∈ Fu.filter (fun E => v ∉ E), y' (lift E) :=
            sum_congr rfl fun E hE => by simp [y, (mem_filter.mp hE).2]
          rw [h1p, h2p]
          have hsp : (∑ E ∈ Fu, y' (lift E)) =
              (∑ E ∈ Fu.filter (fun E => v ∈ E), y' (lift E)) +
                (∑ E ∈ Fu.filter (fun E => v ∉ E), y' (lift E)) :=
            (sum_filter_add_sum_filter_not Fu (fun E => v ∈ E) (fun E => y' (lift E))).symm
          omega
        have hc'u : c' (Fin.castSucc u) = c u := by simp [c', huv]
        rw [hL, ← hc'u]
        exact hcap' (Fin.castSucc u)
    have hcost_le : (∑ x ∈ S, c x) ≤ ∑ z ∈ S', c' z := by
      have hS'_sum : (∑ z ∈ S', c' z) =
          (if Fin.last n ∈ S' then c' (Fin.last n) else 0) +
            ∑ u : Fin n, if Fin.castSucc u ∈ S' then c' (Fin.castSucc u) else 0 := by
        rw [← fin_succ_sum (fun z => if z ∈ S' then c' z else 0), ← sum_filter,
          filter_mem_eq_inter, univ_inter]
      have hS_sum : (∑ x ∈ S, c x) = ∑ u : Fin n, if u ∈ S then c u else 0 := by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter]
      rw [hS_sum, hS'_sum]
      rw [← add_sum_erase (univ : Finset (Fin n)) (fun u => if u ∈ S then c u else 0) (mem_univ v),
        ← add_sum_erase (univ : Finset (Fin n))
          (fun u => if Fin.castSucc u ∈ S' then c' (Fin.castSucc u) else 0) (mem_univ v)]
      have hrest : (∑ u ∈ univ.erase v, if u ∈ S then c u else 0) =
          ∑ u ∈ univ.erase v, if Fin.castSucc u ∈ S' then c' (Fin.castSucc u) else 0 := by
        refine sum_congr rfl fun u hu => ?_
        have huv : u ≠ v := (mem_erase.mp hu).1
        simp [S, c', huv]
      rw [hrest]
      have hv_term : (if v ∈ S then c v else 0) ≤
          (if Fin.last n ∈ S' then c' (Fin.last n) else 0) +
            (if Fin.castSucc v ∈ S' then c' (Fin.castSucc v) else 0) := by
        by_cases h1S : Fin.castSucc v ∈ S'
        · by_cases h2S : Fin.last n ∈ S'
          · simp only [S, mem_filter, mem_univ, ite_true, h1S, h2S, and_self, c',
              Fin.lastCases_last, Fin.lastCases_castSucc]
            omega
          · simp [S, h2S]
        · simp [S, h1S]
      omega
    have hwd : (∑ E ∈ F, y E) ≤ ∑ x ∈ S, c x := weak_duality F c y S hhits_S hcap_y
    exact ⟨y, S, hhits_S, hcap_y, le_antisymm hwd (hcost_le.trans (heq'.symm.trans hsum_y.symm).le)⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_g_conforti_cornuejols.main := by
  intro h1 h2 n F hcl hpack c
  set U₀ : Finset (Fin n) := univ.filter (fun x => c x = 0)
  set F₀ : Family n := minor F U₀ ∅
  have hF₀eq : F₀ = F.filter (fun E => Disjoint E U₀) := minor_filter_disjoint hcl U₀
  have hcl₀ : clutter F₀ := by
    refine ⟨?_, minor_antichain F U₀ ∅⟩
    intro E hE
    rw [hF₀eq] at hE
    exact hcl.1 E (mem_filter.mp hE).1
  have hpack₀ := packing_minor hpack (disjoint_empty_right U₀)
  let c₀ : Fin n → ℕ := fun x => if c x = 0 then 1 else c x
  have hc₀pos : ∀ x, 1 ≤ c₀ x := by
    intro x
    simp only [c₀]
    split_ifs with h <;> omega
  obtain ⟨y₀, S₀, hhits₀, hcap₀, heq₀⟩ :=
    mfmc_of_pos h1 h2 (∑ x : Fin n, (c₀ x - 1)) n F₀ c₀ hcl₀ hpack₀ hc₀pos rfl
  let y : Finset (Fin n) → ℕ := fun E => if E ∈ F₀ then y₀ E else 0
  let S : Finset (Fin n) := (S₀ \ U₀) ∪ U₀
  have hhits₀' : hits F₀ (S₀ \ U₀) := by
    intro E hE
    obtain ⟨x, hxE, hxS₀⟩ := hhits₀ E hE
    rw [hF₀eq] at hE
    have hxU₀ : x ∉ U₀ := disjoint_left.mp (mem_filter.mp hE).2 hxE
    exact ⟨x, hxE, mem_sdiff.mpr ⟨hxS₀, hxU₀⟩⟩
  have hhits_S : hits F S := by
    intro E hE
    by_cases hd : Disjoint E U₀
    · obtain ⟨x, hxE, hxS⟩ := hhits₀' E (hF₀eq ▸ mem_filter.mpr ⟨hE, hd⟩)
      exact ⟨x, hxE, mem_union_left _ hxS⟩
    · rw [Finset.not_disjoint_iff] at hd
      obtain ⟨x, hxE, hxU₀⟩ := hd
      exact ⟨x, hxE, mem_union_right _ hxU₀⟩
  have hcap_y : ∀ x, (∑ E ∈ F.filter (fun E => x ∈ E), y E) ≤ c x := by
    intro x
    by_cases hx0 : c x = 0
    · have hxU₀ : x ∈ U₀ := mem_filter.mpr ⟨mem_univ x, hx0⟩
      have hzero : (∑ E ∈ F.filter (fun E => x ∈ E), y E) = 0 := by
        refine sum_eq_zero fun E hE => ?_
        have hnotF₀ : E ∉ F₀ := by
          rw [hF₀eq]
          intro h
          exact disjoint_left.mp (mem_filter.mp h).2 (mem_filter.mp hE).2 hxU₀
        simp [y, hnotF₀]
      omega
    · have hEq : (∑ E ∈ F.filter (fun E => x ∈ E), y E) =
          ∑ E ∈ F₀.filter (fun E => x ∈ E), y₀ E := by
        rw [← sum_filter (p := fun E => E ∈ F₀)]
        refine sum_congr ?_ (fun _ _ => rfl)
        ext E
        simp only [mem_filter, hF₀eq]
        exact ⟨fun ⟨⟨hEF, hxE⟩, ⟨_, hd⟩⟩ => ⟨⟨hEF, hd⟩, hxE⟩,
          fun ⟨⟨hEF, hd⟩, hxE⟩ => ⟨⟨hEF, hxE⟩, ⟨hEF, hd⟩⟩⟩
      rw [hEq]
      have := hcap₀ x
      simpa [c₀, hx0] using this
  have hsum_y : (∑ E ∈ F, y E) = ∑ E ∈ F₀, y₀ E := by
    rw [← sum_filter (p := fun E => E ∈ F₀)]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext E
    simp only [mem_filter, hF₀eq]
    exact ⟨fun ⟨hEF, _, hd⟩ => ⟨hEF, hd⟩, fun ⟨hEF, hd⟩ => ⟨hEF, hEF, hd⟩⟩
  have hsum_S : (∑ x ∈ S, c x) = ∑ x ∈ S₀ \ U₀, c₀ x := by
    rw [sum_union disjoint_sdiff_self_left]
    have hU₀z : (∑ x ∈ U₀, c x) = 0 :=
      sum_eq_zero fun x hx => (mem_filter.mp hx).2
    rw [hU₀z, add_zero]
    refine sum_congr rfl fun x hx => ?_
    have hx0 : c x ≠ 0 := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ x, h⟩)
    simp [c₀, hx0]
  have hcost_le : (∑ x ∈ S, c x) ≤ ∑ E ∈ F, y E := by
    rw [hsum_S, hsum_y, heq₀]
    exact sum_le_sum_of_subset sdiff_subset
  have hwd : (∑ E ∈ F, y E) ≤ ∑ x ∈ S, c x := weak_duality F c y S hhits_S hcap_y
  exact ⟨y, S, hhits_S, hcap_y, le_antisymm hwd hcost_le⟩

end OMA.R_g_conforti_cornuejols_R1
