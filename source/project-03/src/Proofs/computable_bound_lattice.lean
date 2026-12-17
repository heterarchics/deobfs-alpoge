import Proofs.bounding_function_properties
import Proofs.lattice_bound_properties

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

noncomputable def defined_natural_function_composite (N M : ℕ) : ℕ :=
  final_bound_acn (explicit_constant_formula_height_and_lattice_definitions (bound_A_shifted construction_b_abbrev) doubled_count_formula) two_times_cube N M

private theorem computability_of_triple_function :
    Computable fun q : ℕ × ℕ × ℕ => explicit_constant_formula_height_and_lattice_definitions (bound_A_shifted construction_b_abbrev) doubled_count_formula q.1 q.2.1 q.2.2 :=
  (witt_vector_computability_instance _ doubled_count_formula (computable_3ary_curried_variant_2 _ computable_seven_arg_composition_on_triple)
    doubled_count_formula_is_computable).of_eq fun _ => rfl

private theorem computable_pair_function_private : Computable fun q : ℕ × ℕ => two_times_cube q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [two_times_cube]; ring

theorem opaque_composition_applies_to_arguments :
    bounded_solution_existence_height_and_lattice_definitions double_factorial_bound_height_and_lattice_definitions
      (cumulative_bound_sum (explicit_constant_formula_height_and_lattice_definitions (bound_A_shifted construction_b_abbrev) doubled_count_formula) two_times_cube) :=
  property_of_A_C_height_and_lattice_definitions_2 _ _ monotone_composition_vanishing_bound relation_property_instance

theorem opaque_relation_holds_for_defined_function : bounded_hitting_time defined_natural_function_composite :=
  property_of_A_C_height_and_lattice_definitions_3 _ _ monotone_composition_vanishing_bound relation_property_instance

theorem defined_function_is_computable : Computable₂ defined_natural_function_composite :=
  (computability_of_key_bound_functions _ _ computability_of_triple_function computable_pair_function_private).2.2

theorem computable_bound_exists_height_and_lattice_definitions_3 : computable_bound_exists_height_and_lattice_definitions_2 :=
  ⟨defined_natural_function_composite, defined_function_is_computable, opaque_relation_holds_for_defined_function⟩

theorem list_recurrence_zero_decidable_height_and_lattice_definitions_3 : list_recurrence_zero_decidable_height_and_lattice_definitions_2 :=
  complexity_from_computability_result computability_of_recurrence_solver_height_and_lattice_definitions_2 _ defined_function_is_computable opaque_relation_holds_for_defined_function

theorem recurrence_zero_set_characterization_height_and_lattice_definitions_3 : recurrence_zero_set_characterization_height_and_lattice_definitions_2 := by
  have hc := computability_of_key_bound_functions _ _ computability_of_triple_function computable_pair_function_private
  exact computable_skolem_conjecture_restatement computability_of_recurrence_solver_height_and_lattice_definitions_2 _ _ hc.1 hc.2.1 opaque_composition_applies_to_arguments

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
