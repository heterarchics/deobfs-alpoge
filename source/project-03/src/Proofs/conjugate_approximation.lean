import Proofs.linear_recurrence_asymptotics

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

def nonvanishing_determinant_condition : Prop :=
  ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Function.Injective β → (∀ i, β i ≠ 0) →
    (∀ m, weighted_polynomial_eval_sum β Q m = 0) → ∀ i, Q i = 0

def complex_approximation_with_conjugate_symmetry : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ multiplicative_independence_height_and_lattice_definitions β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def number_field_approximation_with_height_bound_exponential_and_computability_lemmas (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      ∀ r < double_factorial_bound_height_and_lattice_definitions k, ∃ (s : ℕ) (β : Fin s → K) (Q : Fin s → K[X]) (D : K), D ≠ 0 ∧
        bounded_integral_element_height_and_lattice_definitions (B k H) D ∧ (∀ i, bounded_integral_element_height_and_lattice_definitions (B k H) (β i)) ∧
        (∀ i j, bounded_integral_element_height_and_lattice_definitions (B k H) ((Q i).coeff j)) ∧
        linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r (fun i => σ (β i))
          (fun i => C (σ D)⁻¹ * (Q i).map σ)

def exists_computable_height_bound_function_exponential_and_computability_lemmas_2 : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ number_field_approximation_with_height_bound_exponential_and_computability_lemmas B

def complex_approximation_degree_and_conjugate_bound : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ multiplicative_independence_height_and_lattice_definitions β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def main_implication_chain_proposition_exponential_and_computability_lemmas : Prop :=
  nonvanishing_determinant_condition → complex_approximation_with_conjugate_symmetry → complex_approximation_degree_and_conjugate_bound

def existence_of_max_degree_index : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      0 < s → ¬some_negative_dominant β Q →
        ∃ i, β i = (max_abs_char_root β : ℂ) ∧ (Q i).natDegree = max_polynomial_degree β Q

def existence_of_nontrivial_max_degree_index : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      0 < s → ¬eventually_nonneg_dominant β Q → ¬some_negative_dominant β Q →
        1 ≤ max_polynomial_degree β Q ∧ ∃ j ∈ dominant_roots_indices β,
          β j ≠ (max_abs_char_root β : ℂ) ∧ (Q j).natDegree = max_polynomial_degree β Q

def second_implication_chain_degree_exclusion : Prop :=
  complex_approximation_degree_and_conjugate_bound → existence_of_max_degree_index → existence_of_nontrivial_max_degree_index → degree_exclusion

def exists_computable_eventual_nonnegativity_bound : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ eventual_nonnegativity N

def exists_computable_pair_bounded_negativity_witness : Prop :=
  ∃ N W : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ W ∧ bounded_negativity_witness N W

def bounded_search_property_exponential_and_computability_lemmas (N' : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), bounded_nonzero_poly_sequence k H a u → ∀ r < double_factorial_bound_height_and_lattice_definitions k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), linear_recurrence_representation u (double_factorial_bound_height_and_lattice_definitions k) r β Q →
      total_degree_plus_one β Q = 6 → ¬c_special_form 7 β Q → ¬eventually_nonneg_dominant β Q →
        ∃ m, N ≤ m ∧ m ≤ N' N k H ∧ u (double_factorial_bound_height_and_lattice_definitions k * m + r) < 0

def exists_computable_bound_function : Prop :=
  ∃ N' : ℕ × ℕ × ℕ → ℕ, Computable N' ∧ bounded_search_property_exponential_and_computability_lemmas fun N k H => N' (N, k, H)

def main_implication_computable_dichotomy : Prop :=
  degree_exclusion → exists_computable_eventual_nonnegativity_bound → exists_computable_pair_bounded_negativity_witness → exists_computable_bound_function →
    computable_dichotomy fun _ β Q => good_case β Q

def list_to_sequence_property : Prop :=
  ∀ a init : List ℤ, valid_initial_segment a init →
    bounded_nonzero_poly_sequence a.length (max_nat_abs_bound a init) (fun i => a.get i) (iterate_head_value a init)

def property_decomposition : Prop :=
  ∀ P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop, computable_dichotomy P →
    computable_global_nonnegativity_test P ∧ computable_eventual_nonnegativity_test P

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
