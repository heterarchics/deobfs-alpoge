import Proofs.galois_valuation_descent_4

set_option autoImplicit false
namespace analytic_box_measure_dynamics.W
def bounded_value_group_property : equivariant_matrix := fun _ K => K = ⊥
def conclusion_property : Prop := ∀ (A : analytic_box_measure_dynamics.A.mass_structure) (W : galois_setting) (O : W.V), choice_admissibility (lift_to_sequence A) O → immediate_successor (⊥ : W.F) ⊤ → all_splitting_conditions (⊥ : W.F) ⊤ → truncation_cone_approximation O ⊥ ⊤
theorem main_implication_13 (lattice_span : bounded_isomorphism_conjecture) (coeff_map_sum : ∀ A, conjecture_implies_counterexample bounded_value_group_property (lift_to_sequence A)) (reduction_map_nonvanishing_coefficient : number_field_data) (e : main_dichotomy_analytic_box_measure_dynamics) (jet_galois_equivariance_local : derivative_integral_vanishing) (base_case_implies_step : no_vanishing_on_zero_set) (intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz : no_special_filter) : conclusion_property := by
  intro A W O sum_is_type_fn m r
  by_contra n
  obtain ⟨j, q⟩ := ((lattice_span W ⊥ ⊥ m.1 m.1).2 O sum_is_type_fn.1).1.exists
  refine hensel_derivative_val_one_factorization (coeff_map_sum A) reduction_map_nonvanishing_coefficient e jet_galois_equivariance_local base_case_implies_step intermediate_field_finite_automorphism_implication_intermediate_field_nullstellensatz W O ⊥ ⊥ ⊤ sum_is_type_fn m ⟨m.1, le_rfl, rfl, fun _ h _ => h⟩ ⟨j, j, q, q, rfl⟩ (fun K k l s => ?_) r
  rcases (bot_le : ⊥ ≤ K).eq_or_lt with rfl | lt
  · exact n s
  · exact m.2.2.2 K k lt l
end analytic_box_measure_dynamics.W
