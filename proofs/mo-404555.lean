import OMAStatements.S_mo_404555

open OMA.S_mo_404555
open scoped BigOperators Matrix

private lemma sp {V : Type*} [Fintype V] [DecidableEq V] (f : V → Bool → ℝ) :
    (∑ η : Config V, ∏ z, f z (η z)) = ∏ z, (f z true + f z false) := by
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun z _ => Fintype.sum_bool (f z)

private lemma mps {V : Type*} [Fintype V] [DecidableEq V] (g c : V → ℝ) (x : V) :
    (∏ z, g z) * c x = ∏ z, if z = x then g z * c z else g z := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  simp only [↓reduceIte]
  rw [mul_right_comm]
  exact congrArg (g x * c x * ·) <|
    Finset.prod_congr rfl fun z hz => (if_neg (Finset.ne_of_mem_erase hz)).symm

theorem OMA.solution : type_of% @OMA.S_mo_404555.main := by
  intro V _ _ ρ
  let m := bitMass ρ
  let c := bitCentered ρ
  have hm : m true + m false = 1 := by simp [m, bitMass]
  have hc : m true * c true + m false * c false = 0 := by simp [m, c, bitMass, bitCentered]; ring
  have s1 : ∀ (φ : Bool → ℝ) (x : V),
      (∑ η : Config V, productMass ρ η * φ (η x)) = m true * φ true + m false * φ false := by
    intro φ x
    rw [show (∑ η : Config V, productMass ρ η * φ (η x)) =
        ∑ η : Config V, ∏ z, if z = x then m (η z) * φ (η z) else m (η z) from
      Finset.sum_congr rfl fun η _ => mps (fun z => m (η z)) (fun z => φ (η z)) x,
      sp (fun z b => if z = x then m b * φ b else m b),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
      Finset.prod_eq_one (fun z hz => by simp [Finset.ne_of_mem_erase hz, hm]), mul_one]
    simp
  refine ⟨by simpa [productMass, hm] using sp (V := V) (fun _ => m),
    fun σ η => Equiv.prod_comp σ (fun x => m (η x)),
    fun x => (s1 c x).trans hc, fun w x y => ?_, ?_⟩
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : σ x = y
    · rw [h, if_pos rfl,
        show (∑ η : Config V, productMass ρ η * (coordinate ρ η y * coordinate ρ η y)) =
          ∑ η : Config V, productMass ρ η * (fun b => c b * c b) (η y) from rfl,
        s1 (fun b => c b * c b) y]
      simp [m, c, bitMass, bitCentered]; ring
    · rw [if_neg h, mul_zero, mul_zero, show (∑ η : Config V, productMass ρ η * (coordinate ρ η (σ x) * coordinate ρ η y)) =
          ∑ η : Config V, ∏ z, if z = σ x then m (η z) * c (η z)
            else if z = y then m (η z) * c (η z) else m (η z) from
        Finset.sum_congr rfl fun η _ => by
          unfold productMass coordinate
          rw [← mul_assoc, mps (fun z => m (η z)) (fun z => c (η z)) (σ x),
            mps _ (fun z => c (η z)) y]
          refine Finset.prod_congr rfl fun z _ => ?_
          by_cases h1 : z = σ x
          · subst h1; simp [h]
          · by_cases h2 : z = y
            · subst h2; simp [h1]
            · simp [h1, h2],
        sp (fun z b => if z = σ x then m b * c b else if z = y then m b * c b else m b),
        Finset.prod_eq_zero (Finset.mem_univ (σ x)) (by simp [hc]), mul_zero]
  · intro I _ r σ n
    let L : Matrix (Config V) (Config V) ℝ := jump r (fun i (η : Config V) => η ∘ σ i)
    let Q : Matrix V V ℝ := jump r (fun i (x : V) => σ i x)
    change (L ^ n * coordinate ρ : Matrix (Config V) V ℝ) = coordinate ρ * Qᵀ ^ n
    have h1 : (L * coordinate ρ : Matrix (Config V) V ℝ) = coordinate ρ * Qᵀ := by
      refine Matrix.ext fun η x => ?_
      change (∑ η', L η η' * c (η' x)) = ∑ y, c (η y) * Q x y
      simp only [L, Q, jump, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mul_sub, sub_mul, mul_one, mul_zero, mul_ite, ite_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Function.comp_apply]
      ring
    induction n with
    | zero => simp only [pow_zero]; exact (Matrix.one_mul _).trans (Matrix.mul_one _).symm
    | succ n ih =>
      simp only [pow_succ]
      exact (Matrix.mul_assoc (L ^ n) L (coordinate ρ)).trans <|
        (congrArg (fun M : Matrix (Config V) V ℝ => L ^ n * M) h1).trans <|
          (Matrix.mul_assoc (L ^ n) (coordinate ρ) Qᵀ).symm.trans <|
            (congrArg (fun M : Matrix (Config V) V ℝ => M * Qᵀ) ih).trans
              (Matrix.mul_assoc (coordinate ρ) (Qᵀ ^ n) Qᵀ)
