import OMAStatements.S_mo_491958
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.ULift

namespace OMA.S_mo_491958

universe w

open Ideal IsLocalRing LinearMap TensorProduct

private abbrev R := ULift.{w} (ZMod 4)

private lemma u3 : IsUnit (ULift.up.{w} (3 : ZMod 4)) := ⟨⟨ULift.up 3, ULift.up 3, rfl, rfl⟩, rfl⟩

private instance : Nontrivial R.{w} := ⟨⟨ULift.up 0, ULift.up 1, by decide⟩⟩

private instance : IsLocalRing R.{w} := .of_isUnit_or_isUnit_one_sub_self fun
  | ⟨⟨0, _⟩⟩ => .inr isUnit_one | ⟨⟨1, _⟩⟩ => .inl isUnit_one
  | ⟨⟨2, _⟩⟩ => .inr u3 | ⟨⟨3, _⟩⟩ => .inl u3

private def Good {S A B : Type*} [CommRing S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] (x : S) (f : A →ₗ[S] B) : Prop :=
  ∀ a, f a = 0 → x • a = 0 → ∃ a', f a' = 0 ∧ x • a' = a

private lemma flat_x {S F : Type*} [CommRing S] [AddCommGroup F] [Module S F]
    [Module.Flat S F] {x : S} (hex : Function.Exact (lsmul S S x) (lsmul S S x))
    (y : F) (hy : x • y = 0) : ∃ z : F, x • z = y := by
  have h1 : lTensor F (lsmul S S x) (y ⊗ₜ[S] (1 : S)) = 0 := by
    change y ⊗ₜ[S] (x • (1 : S)) = 0; rw [← smul_tmul, hy, zero_tmul]
  obtain ⟨t, ht⟩ := (Module.Flat.lTensor_exact F hex (y ⊗ₜ[S] (1 : S))).mp h1
  have hc : ∀ u : F ⊗[S] S, TensorProduct.rid S F (lTensor F (lsmul S S x) u) =
      x • TensorProduct.rid S F u := fun u =>
    u.induction_on (by simp) (fun _ _ => by simp [lTensor_tmul, smul_smul])
      (fun _ _ h1 h2 => by simp [map_add, smul_add, h1, h2])
  exact ⟨TensorProduct.rid S F t, by rw [← hc t, ht]; simp⟩

private lemma step {S A B C : Type*} [CommRing S] [AddCommGroup A] [Module S A]
    [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C] {x : S} (hx2 : x * x = 0)
    (f : A →ₗ[S] B) (g : B →ₗ[S] C) (hA : ∀ a : A, x • a = 0 → ∃ z : A, x • z = a)
    (hk : Good x f) (hex : Function.Exact f g) : Good x g := by
  intro b hgb hxb
  obtain ⟨a, rfl⟩ := (hex b).mp hgb
  obtain ⟨a', hfa', hxa'⟩ := hk (x • a) (by rw [map_smul, hxb]) (by rw [smul_smul, hx2, zero_smul])
  obtain ⟨z, hz⟩ := hA (a - a') (by rw [smul_sub, hxa', sub_self])
  exact ⟨f z, (hex _).mpr ⟨z, rfl⟩, by rw [← map_smul, hz, map_sub, hfa', sub_zero]⟩

private lemma down {P : ℕ → Prop} {n : ℕ} (hs : ∀ k, P (k + 1) → P k) (hn : P n) : P 0 := by
  induction n with | zero => exact hn | succ k ih => exact ih (hs k hn)

end OMA.S_mo_491958

open OMA.S_mo_491958 Ideal IsLocalRing LinearMap

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491958.main) := by
  intro h
  obtain ⟨S, _, _, hinj, htop, _, ⟨heq⟩, ⟨C, ε, n, hsurj, hex0, hex, hflat, hzero⟩⟩ := h R
  let mS := (maximalIdeal R).map (algebraMap R S)
  let mk := Ideal.Quotient.mk mS
  let x : S := algebraMap R S (ULift.up 2)
  have hx0 : x ≠ 0 := fun h0 => (by decide : (2 : ZMod 4) ≠ 0)
    (congrArg ULift.down (hinj (h0.trans (map_zero _).symm)))
  have hx2 : x * x = 0 := by rw [← map_mul]; exact (map_eq_zero_iff _ hinj).mpr rfl
  have hnu : ¬ IsUnit (ULift.up 2 : R) := by
    rintro ⟨⟨a, b, _, hb⟩, (rfl : a = ULift.up 2)⟩
    exact (by decide : ∀ y : ZMod 4, y * 2 ≠ 1) b.down (congrArg ULift.down hb)
  have hxm : x ∈ mS := mem_map_of_mem _ ((mem_maximalIdeal _).mpr hnu)
  have hmS : mS = span {x} := le_antisymm
    (map_le_iff_le_comap.mpr fun
      | ⟨⟨0, _⟩⟩, _ => zero_mem _
      | ⟨⟨1, _⟩⟩, ha => absurd isUnit_one ((mem_maximalIdeal _).mp ha)
      | ⟨⟨2, _⟩⟩, _ => subset_span rfl
      | ⟨⟨3, _⟩⟩, ha => absurd u3 ((mem_maximalIdeal _).mp ha))
    ((span_singleton_le_iff_mem _).mpr hxm)
  have hex_x : Function.Exact (lsmul S S x) (lsmul S S x) := by
    intro a; constructor
    · intro hxa; change x * a = 0 at hxa
      by_cases ha : a ∈ mS
      · obtain ⟨s, rfl⟩ := mem_span_singleton.mp (hmS ▸ ha); exact ⟨s, rfl⟩
      · have hq : heq (mk a) ≠ 0 := fun h0 =>
          ha (Ideal.Quotient.eq_zero_iff_mem.mp (heq.injective (h0.trans (map_zero _).symm)))
        obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (heq.symm (heq (mk a))⁻¹)
        have h1 : mk (1 - a * t) = 0 := heq.injective (by
          rw [map_zero, map_sub, map_one, map_mul, show mk t = _ from ht,
            map_sub, map_one, map_mul, heq.apply_symm_apply, mul_inv_cancel₀ hq, sub_self])
        obtain ⟨s, hs⟩ := mem_span_singleton.mp (hmS ▸ Ideal.Quotient.eq_zero_iff_mem.mp h1)
        have h1' := congrArg (x * ·) hs
        rw [mul_sub, mul_one, ← mul_assoc, hxa, zero_mul, sub_zero, ← mul_assoc, hx2, zero_mul] at h1'
        exact absurd h1' hx0
    · rintro ⟨s, rfl⟩; change x * (x * s) = 0; rw [← mul_assoc, hx2, zero_mul]
  have hP : ∀ i (y : C.X i), x • y = 0 → ∃ z : C.X i, x • z = y :=
    fun i => letI := hflat i; flat_x hex_x
  have hker : Good x (C.d 1 0).hom := down (n := n) (P := fun k => Good x (C.d (k + 1) k).hom)
    (fun k hk => step hx2 _ _ (hP _) hk (hex k))
    (fun a _ _ => by
      have : Subsingleton (C.X (n + 1)) :=
        ModuleCat.isZero_iff_subsingleton.mp (hzero _ (Nat.lt_succ_self n))
      exact ⟨0, map_zero _, by rw [smul_zero]; exact Subsingleton.elim _ _⟩)
  have hxq : ∀ q : S ⧸ mS, x • q = 0 := fun q => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (mS.mul_mem_right r hxm)
  obtain ⟨q, _, hq⟩ := step hx2 ε (0 : (S ⧸ mS) →ₗ[S] S ⧸ mS) (hP 0)
    (step hx2 _ ε (hP 1) hker hex0) (fun b => ⟨fun _ => hsurj b, fun _ => rfl⟩) 1 rfl (hxq 1)
  exact htop (eq_top_of_isUnit_mem mS (Ideal.Quotient.eq_zero_iff_mem.mp (hq.symm.trans (hxq q))) isUnit_one)
