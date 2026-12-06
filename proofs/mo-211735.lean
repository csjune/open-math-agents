import OMAStatements.S_mo_211735

open OMA.S_mo_211735

theorem OMA.solution : type_of% @OMA.S_mo_211735.main := by
  intro V
  refine ⟨fun ⟨hd, hp⟩ => ⟨{i | Finsupp.single i 1 ∈ V}, fun a ha b hb => ?_, fun f => ⟨fun hf i hi => ?_, fun hs => ?_⟩⟩, ?_⟩
  · show Finsupp.single (a + b) 1 ∈ V
    simpa only [product, Finsupp.support_single _ one_ne_zero, Finset.sum_singleton,
      Finsupp.single_eq_same, mul_one] using hp _ ha _ hb
  · have e : diagonal f (Finsupp.single i (f i)⁻¹) = Finsupp.single i 1 := by
      rw [diagonal, Finset.sum_eq_single i]
      · simp [hi]
      · intro x _ h; simp [h.symm]
      · intro h; simp [hi] at h
    exact show Finsupp.single i 1 ∈ V from e ▸ hd f hf _
  · rw [← f.sum_single]
    exact V.sum_mem fun i hi => by
      rw [← mul_one (f i), ← smul_eq_mul, ← Finsupp.smul_single]
      exact V.smul_mem _ (hs i (Finsupp.mem_support_iff.1 hi))
  · rintro ⟨S, hS, hV⟩
    refine ⟨fun f hf g => V.sum_mem fun i hi => (hV _).2 fun k hk => ?_,
      fun f hf g hg => V.sum_mem fun i hi => V.sum_mem fun j hj => (hV _).2 fun k hk => ?_⟩
    · rcases eq_or_ne i k with rfl | h
      · exact (hV f).1 hf i (Finsupp.mem_support_iff.1 hi)
      · simp [h] at hk
    · rcases eq_or_ne (i + j) k with rfl | h
      · exact hS i ((hV f).1 hf i (Finsupp.mem_support_iff.1 hi))
          j ((hV g).1 hg j (Finsupp.mem_support_iff.1 hj))
      · simp [h] at hk
