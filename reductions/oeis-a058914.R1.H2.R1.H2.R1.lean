import OMAReductions.R_oeis_a058914_R1_H2_R1

-- Reduction oeis-a058914.R1.H2.R1.H2.R1 of step oeis-a058914.R1.H2.R1.H2
-- Credit: @csjune

namespace OMA.R_oeis_a058914_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) →
    MonotoneOn f (Set.Icc 0 1)

def H2 : Prop :=
  ∀ f : ℝ → ℝ, MonotoneOn f (Set.Icc 0 1) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) →
    ∀ x ∈ Set.Icc (5 / 12 : ℝ) (3 / 7), Irrational x → f x = x →
    x ∈ Set.Icc (21 / 50 : ℝ) (8 / 19)

def H3 : Prop :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → MonotoneOn f (Set.Icc 0 1) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) →
    ∀ x ∈ Set.Icc (21 / 50 : ℝ) (8 / 19), Irrational x → f x = x →
    ∀ y ∈ Set.Icc (21 / 50 : ℝ) (8 / 19), Irrational y → f y = y → x = y

theorem main : H1 → H2 → H3 → OMA.R_oeis_a058914_R1_H2_R1.H2 := by
  intro h1 h2 h3 f hf left refl x hx ix fx y hy iy fy
  have hmono : MonotoneOn f (Set.Icc 0 1) := h1 f hf left refl
  have hx' : x ∈ Set.Icc (21 / 50 : ℝ) (8 / 19) := h2 f hmono left refl x hx ix fx
  have hy' : y ∈ Set.Icc (21 / 50 : ℝ) (8 / 19) := h2 f hmono left refl y hy iy fy
  exact h3 f hf hmono left refl x hx' ix fx y hy' iy fy

end OMA.R_oeis_a058914_R1_H2_R1_H2_R1
