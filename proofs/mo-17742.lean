import OMAStatements.S_mo_17742

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_17742.main) := by
  intro h
  have : Countable (Multiplicative (ℕ →₀ ℤ)) := inferInstanceAs (Countable (ℕ →₀ ℤ))
  obtain ⟨A, _, _, act, rep⟩ := h (Multiplicative (ℕ →₀ ℤ))
  have h1 : Function.Surjective act := fun a =>
    let ⟨f, hf⟩ := (rep PUnit).2 fun _ => a
    ⟨f ⟨⟩, congrFun hf ⟨⟩⟩
  let φ (s : ℕ → Bool) (f : ℕ →₀ ℤ) : ℕ →₀ ℤ :=
    ⟨f.support, fun n => if s n then f n else -f n, fun n => by split_ifs <;> simp⟩
  have hφ (s : ℕ → Bool) (f : ℕ →₀ ℤ) : φ s (φ s f) = f := by
    ext n; simp [φ]; split_ifs <;> simp
  have h2 : Function.Injective fun s : ℕ → Bool =>
      (⟨⟨φ s, φ s, hφ s, hφ s⟩, fun f g => by ext n; simp [φ]; split_ifs <;> omega⟩ :
        (ℕ →₀ ℤ) ≃+ (ℕ →₀ ℤ)) := by
    intro s t e
    funext n
    have := congrArg (fun g => g (Finsupp.single n 1) n) e
    cases hs : s n <;> cases ht : t n <;> simp [φ, hs, ht] at this ⊢
  have := h1.countable
  have := (AddEquiv.toMultiplicative.injective.comp h2).countable
  obtain ⟨d, hd⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨k, hk⟩ := hd fun n => !d n n
  have := congrFun hk k
  cases hb : d k k <;> simp [hb] at this
