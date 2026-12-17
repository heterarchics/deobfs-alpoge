import Proofs.int_sieve_bilinear_axioms
import Proofs.minkowski_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField
open bounded_height_framework.E (chain_threshold_structure large_params_struct growth_param_conditions threshold_max_approximation_framework extended_threshold)

variable {A : masking_structure} {n : ℕ}
structure Over (S₀ : chain_threshold_structure A.d₀ n) (S : algebraic_cocycle_data A n) : Prop where
  mem : ∀ P ∈ S.W, P.1 ∈ S₀.W
  card : S₀.W.card - 3 * normalized_log_discriminant_algebraic_number_theory_minkowski A.F ≤ S.card
  eq : S.c₀ = 2000 ∧ S.pmin = S₀.pmin ∧ S.linear_poly_t = S₀.linear_poly_t ∧ S.lam = S₀.lam ∧ S.κ = S₀.κ' ∧ S.quadratic_fourier_condition = S₀.quadratic_fourier_condition ∧
      S.hensel_lift_main = S₀.hensel_lift_main ∧ S.η = S₀.η
  zeta : S.ζ = S₀.ζ'

def over_existence_statement : Prop := ∀ {A : masking_structure} {n : ℕ} (S₀ : chain_threshold_structure A.d₀ n)
    (ξ : ∀ P : Nat.Primes, morphism_family_type (p := P) (A.A₀.res P) n),
  entropy_admissibility A 2000 → 0 ≤ S₀.κ' → (∀ P ∈ S₀.W, full_conditions_bundle (S₀.ζ' P) (ξ P) S₀.κ' S₀.lam) → ∃ S : algebraic_cocycle_data A n,
      Over S₀ S

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms
