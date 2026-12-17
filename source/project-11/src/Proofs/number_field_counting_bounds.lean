import Proofs.malle_conjecture_counting_2

section

namespace malle_conjecture_number_field_counting
open NumberField Module

def bounded_discriminant_counting (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ m M : ℕ, 0 < m → m ≤ M →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs ≤ M ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m}
    (C g * (M : ℝ) ^ (1 / (g + 1) : ℝ))

def ramification_counting (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ m : ℕ, 0 < m →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K.1 → p ∣ m} (C g * (m : ℝ) ^ (1 / (g + 1) : ℝ))

def fixed_discriminant_counting (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ D : ℕ, 0 < D →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ (discr K.1).natAbs = D} (C g * (D : ℝ) ^ (1 / (g + 1) : ℝ))

def discriminant_bound_counting (C : ℕ → ℕ) : Prop := ∀ g d : ℕ, d ≤ g → ∀ X : ℝ, 1 ≤ X →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X} (C g * X ^ (1 + 1 / (g + 1) : ℝ))

def index_restricted_counting (C : ℕ → ℕ) : Prop := ∀ g d a : ℕ, d ≤ g → 0 < a → ∀ X : ℝ, 1 ≤ X →
  bounded_finite_set {K | finrank ℚ K.1 = d ∧ |(discr K.1 : ℝ)| ≤ X ∧ ∀ σ, index K σ = 0 ∨ a ≤ index K σ}
    (C g * X ^ (1 / (a : ℝ) + 1 / (g + 1)))

def class_group_torsion_bound_number_field_counting_bounds_3 (C : ℕ → ℕ) : Prop := ∀ g l : ℕ, 0 < l → l ≤ g →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g →
    (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤ C g * |(discr K : ℝ)| ^ (1 / (g + 1) : ℝ)

def cubed_degree_constant (C : ℕ → ℕ) (g : ℕ) : ℕ := C ((g + 1) ^ 3)

def polynomial_degree_constant (C : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) ^ (g + 3) * C (g ^ 2)

end malle_conjecture_number_field_counting
