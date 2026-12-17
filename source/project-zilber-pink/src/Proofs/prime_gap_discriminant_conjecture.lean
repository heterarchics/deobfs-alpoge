import Proofs.iterated_power_tower
import Proofs.valuation_height_bounds_3
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (over_element_in_subring integral_closure_with_rationals kernel_sub val eval_ring_hom_transcendence_valuation_bounds_3 presentation_data_descent_data_frobenius_lifting good_element_structure_valuation_integral_closure_convergence truncation_cone_approximation lattice_reindexing_linear_maps integer_matrix_properties)
open matrix_quadratic_form_bounds.gaussian_sum_period_domain (vector_field_and_frame_conditions monotone_predicate_le bounded_growth_embeddings)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def bounded_prime_gap_conjecture : Prop := ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 0 R₀ ∧
  ∀ Y sc_reaches_class : ℕ, 2 ≤ Y → 0 < sc_reaches_class → sc_reaches_class ≤ 2 ^ Y → ∃ l : ℕ, l.Prime ∧ Y < l ∧ l ≤ Y ^ c ∧ ¬ l ∣ sc_reaches_class
def discriminant_log_bound_conjecture : Prop := ∀ R₀ : ℕ, approximation_growth_bounds.growth_param_conditions R₀ → ∃ c : ℕ, c ≤ approximation_growth_bounds.E 0 R₀ ∧
  ∀ (k : Type) [Field k] [NumberField k], Real.log |(NumberField.discr k : ℝ)| ≤
  (Module.finrank ℚ k : ℝ) ^ c * ∑ p ∈ (NumberField.discr k).natAbs.primeFactors, Real.log p

end matrix_quadratic_form_bounds.number_theoretic_transfer
