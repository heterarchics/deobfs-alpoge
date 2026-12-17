import Proofs.number_field_counting

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.number_field_counting_bounds malle_conjecture_number_field_counting

def prop_number_field_counting_bounds_2_2 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, valuation_radical_condition.galois_discriminant_divisibility.discr_divides_m_power → bounded_discriminant_counting C → ramification_counting
      (adjusted_genus_parameter C)

def prop_number_field_counting_bounds_2_3 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, ramification_counting C → fixed_discriminant_counting C

def prop_number_field_counting_bounds_2_4 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, fixed_discriminant_counting C → discriminant_bound_counting C

def prop_number_field_counting_bounds_2_5 : Prop :=
  ∀ C : ℕ → ℕ → ℕ, valuation_radical_condition.galois_discriminant_divisibility.discr_bound_via_index → ramification_counting C → index_restricted_counting
      C

def bounded_cardinality_from_ramified_prime_counting : Prop := ∀ C : ℕ → ℕ → ℕ, valuation_radical_condition.galois_discriminant_divisibility.derivative_minpoly_valuation →
    valuation_radical_condition.galois_discriminant_divisibility.root_ratio_bound →
  ramification_counting C → bounded_cardinality_property (derived_counting_constant C)

def prop_number_field_counting_bounds_2_6 : Prop :=
  ∀ C : ℕ → ℕ → ℕ → ℕ, bounded_cardinality_property C → class_group_torsion_bound_number_field_counting_bounds_3 C

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.number_field_counting_bounds_2
