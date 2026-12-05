import OMAReductions.R_wp_hilbert_arnold_problem_R1_H1_R1

/-!
# Repeated Rolle theorem (`wp-hilbert-arnold-problem.R1.H1.R1.H3`)

Credit: @csjune

By induction on `m`, a `C^m` function on `(l, u)` whose `m`-th derivative never vanishes
on `(l, u)` admits no strictly increasing sequence of `m + 1` zeros in `(l, u)`.
Therefore `{t ∈ Ioo l u | g t = 0}.encard ≤ m`.
-/

namespace RepeatedRolle

open Set

private lemma no_strictMono_zeros :
    ∀ (m : ℕ) (l u : ℝ) (g : ℝ → ℝ),
      ContDiffOn ℝ m g (Ioo l u) →
      (∀ t ∈ Ioo l u, iteratedDeriv m g t ≠ 0) →
      ∀ f : Fin (m + 1) → ℝ, StrictMono f →
        (∀ i, f i ∈ Ioo l u) → (∀ i, g (f i) = 0) → False
  | 0, _, _, g, _, hderiv, f, _, hmem, hzero => by
      have h0 := hderiv (f 0) (hmem 0)
      rw [iteratedDeriv_zero] at h0
      exact h0 (hzero 0)
  | m + 1, l, u, g, hg, hderiv, f, hf, hmem, hzero => by
      have hrol : ∀ i : Fin (m + 1),
          ∃ c ∈ Ioo (f i.castSucc) (f i.succ), deriv g c = 0 := by
        intro i
        have hlt : f i.castSucc < f i.succ := hf Fin.castSucc_lt_succ
        have hsub : Icc (f i.castSucc) (f i.succ) ⊆ Ioo l u := fun x hx =>
          ⟨lt_of_lt_of_le (hmem i.castSucc).1 hx.1,
           lt_of_le_of_lt hx.2 (hmem i.succ).2⟩
        exact exists_deriv_eq_zero hlt (hg.continuousOn.mono hsub)
          ((hzero i.castSucc).trans (hzero i.succ).symm)
      choose f' hf'_mem hf'_zero using hrol
      have hf'_mono : StrictMono f' := by
        intro i j hij
        have hle : i.succ ≤ j.castSucc := by
          change i.val + 1 ≤ j.val
          exact hij
        exact lt_trans (lt_of_lt_of_le (hf'_mem i).2 (hf.monotone hle)) (hf'_mem j).1
      have hf'_in : ∀ i, f' i ∈ Ioo l u := fun i =>
        ⟨lt_trans (hmem i.castSucc).1 (hf'_mem i).1,
         lt_trans (hf'_mem i).2 (hmem i.succ).2⟩
      have hg' : ContDiffOn ℝ m (deriv g) (Ioo l u) :=
        hg.deriv_of_isOpen isOpen_Ioo (by norm_cast)
      have hderiv' : ∀ t ∈ Ioo l u, iteratedDeriv m (deriv g) t ≠ 0 := by
        intro t ht
        rw [← iteratedDeriv_succ']
        exact hderiv t ht
      exact no_strictMono_zeros m l u (deriv g) hg' hderiv' f' hf'_mono hf'_in hf'_zero

private lemma encard_le_of_no_strictMono {s : Set ℝ} {m : ℕ}
    (h : ∀ f : Fin (m + 1) → ℝ, StrictMono f → (∀ i, f i ∈ s) → False) :
    s.encard ≤ m := by
  by_contra! hgt
  have hle : ((m + 1 : ℕ) : ENat) ≤ s.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt hgt
  obtain ⟨t, htsub, htc⟩ := Set.exists_subset_encard_eq hle
  have htfin : t.Finite := Set.finite_of_encard_eq_coe htc
  have hcard : htfin.toFinset.card = m + 1 :=
    Nat.cast_injective (htfin.encard_eq_coe_toFinset_card.symm.trans htc)
  let emb := htfin.toFinset.orderEmbOfFin hcard
  exact h emb emb.strictMono fun i =>
    htsub (htfin.mem_toFinset.mp (Finset.orderEmbOfFin_mem _ hcard i))

end RepeatedRolle

theorem OMA.solution : OMA.R_wp_hilbert_arnold_problem_R1_H1_R1.H3 := by
  intro m l u g hg hderiv
  exact RepeatedRolle.encard_le_of_no_strictMono fun f hf hmem =>
    RepeatedRolle.no_strictMono_zeros m l u g hg hderiv f hf
      (fun i => (hmem i).1) (fun i => (hmem i).2)
