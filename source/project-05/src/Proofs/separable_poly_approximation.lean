module
public import Proofs.height_approximation_conditions
public import Proofs.height_lower_bound_framework
public import Proofs.resultant_separability

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

def separable_polynomial_approximation_property (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (f : ℤ[X]) (H k A : ℕ), (f.map (Int.castRingHom ℚ)).Separable → 1 ≤ f.natDegree → (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    2 ≤ k → bounded_height_framework.height_bound_framework.height_lower_bound_property_height_bound_framework_4 1 (3 * f.natDegree + 1) (1 / 4) A → ∀ X : ℕ,
      |(count_kfree_evals f k X : ℝ) - dirichlet_series_root_count f k * X| ≤
        (C f.natDegree H k A : ℝ) * (X : ℝ) ^ (1 - epsilon_bound_squarefree_value_density_3 f.natDegree A / 2)

def composed_approximation_constant (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (r H k A : ℕ) : ℕ :=
  S r H k (8 * r * (A + 1)) (Cb r H A)

def epsilon_bound_algebraic_identity : Prop :=
  ∀ (Cb : ℕ → ℕ → ℕ → ℕ) (S : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ), height_bound_condition_computable_height_bound_parameters Cb → approximation_error_bound_condition S →
    separable_polynomial_approximation_property (composed_approximation_constant Cb S)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
