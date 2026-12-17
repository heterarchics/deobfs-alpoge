module
public import Proofs.cross_ratio_height_forms

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def number_field_bound : Prop :=
  ∀ δ : ℕ, 2 ≤ δ → ∃ C : ℝ, ∀ j : ℕ, 1 ≤ j → ∀ (F : Type) [Field F] [NumberField F] (f : coprime_homogeneous_pair F δ)
    (x : Fin (δ ^ j) → Fin 2 → F), pairwise_independent x → (∀ i, f.has_degenerate_orbit (x i)) →
      non_unit_prime_height_sum x ≤ C * ((δ ^ j : ℕ) : ℝ) * j * f.size

end bounded_height_framework_2.height_conjectures_and_cross_ratio
