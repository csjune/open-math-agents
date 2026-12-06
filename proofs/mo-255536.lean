import OMAStatements.S_mo_255536

open Matrix Equiv

theorem OMA.solution : type_of% @OMA.S_mo_255536.main := by
  intro n m _ h k hk hn
  classical
  have : NeZero k := ⟨by omega⟩
  let e : ZMod k ⊕ Fin (n - k) ≃ Fin n := Fintype.equivFinOfCardEq (by simp; omega)
  let pm : Perm (Fin n) →* unitaryGroup (Fin n) ℂ :=
    (Matrix.permMatrixHom (R := ℂ)).codRestrict _ fun p => by
      rw [Matrix.mem_unitaryGroup_iff]
      change (p⁻¹).permMatrix ℂ * ((p⁻¹).permMatrix ℂ)ᴴ = 1
      rw [Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul]; simp
  let f := pm.comp e.permCongrHom.toMonoidHom
  let a : Perm (ZMod k ⊕ Fin (n - k)) := Equiv.sumCongr (Equiv.addRight 1) (Equiv.refl _)
  let z : ZMod k ⊕ Fin (n - k) := Sum.inl 0
  let w : ZMod k ⊕ Fin (n - k) := Sum.inr ⟨0, by omega⟩
  let s := Equiv.swap z w
  let b := s * a * s⁻¹
  have hc := (h f.range (Finite.of_surjective _ f.rangeRestrict_surjective)
    (f.rangeRestrict a) (f.rangeRestrict b)).eq
  have hab : a ^ m * b ^ m = b ^ m * a ^ m := e.permCongrHom.injective <| inv_injective <|
    Equiv.ext fun i => Fin.ext <| by
      have h1 : f (a ^ m * b ^ m) = f (b ^ m * a ^ m) :=
        congrArg Subtype.val (by simpa only [← map_pow, ← map_mul] using hc)
      have h2 := congrFun (congrArg (· *ᵥ fun j : Fin n => (j.1 : ℂ)) (congrArg Subtype.val h1)) i
      simpa [f, pm, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec] using h2
  have ha (j : ℕ) : a ^ j = Equiv.sumCongr (Equiv.addRight (j : ZMod k)) (Equiv.refl _) := by
    induction j with
    | zero => ext x; cases x <;> simp
    | succ j ih => ext x; rw [pow_succ', Perm.mul_apply, ih]; cases x <;> simp [a, add_assoc]
  by_contra hd
  have hz : (m : ZMod k) ≠ 0 := fun hh => hd ((ZMod.natCast_eq_zero_iff ..).mp hh)
  have ht : s (Sum.inl (m : ZMod k)) = Sum.inl (m : ZMod k) :=
    Equiv.swap_apply_of_ne_of_ne (by simpa [z] using hz) (by simp [w])
  have he := congrArg (fun p : Perm _ => p w) hab
  rw [show b ^ m = s * a ^ m * s⁻¹ from conj_pow ..] at he
  simp [Perm.mul_apply, ha, s, Equiv.swap_inv, z, w, ht] at he
  exact hz he
