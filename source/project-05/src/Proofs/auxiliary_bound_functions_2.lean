import Proofs.monotone_asymptotic_growth
import Proofs.diophantine_degree_bounds
import Proofs.perturbation_height_bound
import Proofs.bounded_height_growth

namespace bounded_height_framework.height_bound_implications.bounded_model_framework
open bounded_height_framework.E.witt_approximation_core

def auxiliary_unary_composition_bound (ev_join_meet_defect : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ := ((apply_to_g iterate_next_n ∘ expanded_bound_g) ∘ size) ∘ ghost_bound_expression ev_join_meet_defect

def auxiliary_binary_bound_function (B : ℕ → ℕ) (ev_join_meet_defect : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  scaled_bound_bounded_model_framework_2 (ghost_bound_expression ev_join_meet_defect) (scaled_bound_bounded_model_framework_2 size (scaled_bound_bounded_model_framework_2 expanded_bound_g
    fun g m => (B (scaled_bound_bounded_model_framework_3 iterate_next_n g m) + 1) * scaled_bound_bounded_model_framework_3 iterate_next_n g m))

def combined_bound_function_bounded_model_framework (B : ℕ → ℕ) (ev_join_meet_defect : ℕ → ℕ → ℕ) (size : ℕ → ℕ) : ℕ → ℕ → ℕ :=
  parametric_nat_function_with_doubled_step (auxiliary_unary_composition_bound ev_join_meet_defect size) (auxiliary_binary_bound_function B ev_join_meet_defect size)

variable {B : ℕ → ℕ} {ev_join_meet_defect : ℕ → ℕ → ℕ} {size : ℕ → ℕ}

theorem minimal_structure_bound_holds_for_auxiliary (hB : finite_type_bound_property B) (hA : number_field_to_galois_transfer ev_join_meet_defect size) :
    minimal_structure_bound_holds (auxiliary_unary_composition_bound ev_join_meet_defect size) (auxiliary_binary_bound_function B ev_join_meet_defect size) :=
  iterated_size_composition hB asymptotic_growth_of_bound main_theorem_29 hA (ghost_bound_under_universal_prime_hypothesis bounded_height_framework.height_bound_implications.finite_field_main_approximation ev_join_meet_defect)

theorem height_bound_property_for_combined_function (hB : finite_type_bound_property B) (hA : number_field_to_galois_transfer ev_join_meet_defect size) (d n : ℕ) :
    diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (combined_bound_function_bounded_model_framework B ev_join_meet_defect size d n) :=
  height_bound_via_parametric_nat_function (minimal_structure_bound_holds_for_auxiliary hB hA) d n

theorem height_bound_property_for_specific_base_bound (hA : number_field_to_galois_transfer ev_join_meet_defect size) (d n : ℕ) :
    diophantine_approximation_height_bounds.height_bound_property_diophantine_approximation_height_bounds d (1 / (n + 1)) (combined_bound_function_bounded_model_framework bounded_height_framework.E.e_base_sequence ev_join_meet_defect size d n) :=
  height_bound_property_for_combined_function bounded_height_framework.finite_type_bound_property_for_base_sequence hA d n

end bounded_height_framework.height_bound_implications.bounded_model_framework
