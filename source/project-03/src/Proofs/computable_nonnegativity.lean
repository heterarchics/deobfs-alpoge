import Proofs.bounding_function_properties
import Proofs.infinite_place_bound
import Proofs.bounded_negativity_decidability

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions

noncomputable def param_k_H_bound_via (k H : ℕ) : ℕ := sup_bound_A_C_k_H infinite_place_bound_threshold_term two_times_cube k H

noncomputable def param_k_H_bound_alt_via (k H : ℕ) : ℕ := sup_bound_A_C_k_H_with_extra infinite_place_bound_threshold_term two_times_cube k H

private theorem computability_of_opaque_fn : Computable fun q : ℕ × ℕ => two_times_cube q.1 q.2 :=
  (Primrec.nat_mul.to_comp.comp (Computable.const 2)
    (Primrec.nat_mul.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.snd Computable.snd)
      Computable.snd)).of_eq fun p => by simp only [two_times_cube]; ring

theorem property_holds_for_def1 : eventual_nonnegativity_property param_k_H_bound_via :=
  (theorem_height_and_lattice_definitions_2 _ _ infinite_place_bound_uniform_instance relation_property_instance).1

theorem property_holds_for_def2 : finite_nonnegativity_property param_k_H_bound_alt_via :=
  (theorem_height_and_lattice_definitions_2 _ _ infinite_place_bound_uniform_instance relation_property_instance).2

theorem exists_computable_pair_with_properties :
    ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ eventual_nonnegativity_property N ∧
      finite_nonnegativity_property N' :=
  computable_thresholds_existence_height_and_lattice_definitions_3 infinite_place_bound_computability _ computability_of_opaque_fn relation_property_instance

theorem exists_computable_nonnegativity_checker :
    ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, valid_polynomial_input a init →
      (f (a, init) = true ↔ ∀ m, 0 ≤ iterate_head_value a init m) :=
  decidability_with_computable_oracle_height_and_lattice_definitions_2 infinite_place_bound_computability _ computability_of_opaque_fn relation_property_instance

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
