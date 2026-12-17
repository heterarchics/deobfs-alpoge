import Proofs.germ_height_bound

noncomputable section
namespace bounded_height_framework.V.height_bound_roth_theorem
open NumberField Module TopologicalSpace bounded_height_framework.distance_completeness
open diophantine_approximation_height_bounds (sub_fin_succ)

def nested_power_index (G : ℕ → ℕ) (n β : ℕ) : ℕ := n + 2 ^ β * (1 + 2 ^ β * G (2 ^ β))

def tower_step_function_height_bound_roth_theorem (g j : ℕ) : ℕ := sub_fin_succ 3 (10 ^ 15 * (nested_power_index (four_distinct_indices.tower_growth_function_number_field_approximation_and_witt_vectors 0)^[9] g (exponent_parameter g j) + 1) ^ 5) +
  (sub_fin_succ 3 (threshold_power g 3) + sub_fin_succ 4 (threshold_power g 4) + 1)

def auxiliary_error_bound_expression : Prop := diophantine_approximation_bound_height_bound_roth_theorem (fun g j _ => tower_step_function_height_bound_roth_theorem g j) fun g j d L =>
  tower_step_function_height_bound_roth_theorem g j * (d * (1 + Real.log d) ^ tower_step_function_height_bound_roth_theorem g j + L)

def multi_point_approximation_bound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K A : V.divisor_data) (p : ℕ) (D : Fin p → V.divisor_data),
    K.weight_function_structure → A.adjoin_is_algebraic_valuation_implication_chain_2 → (∀ i, (D i).stalk_condition_at_closed_points) → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (def_index_map lambda_slope : V.real_valued_invariant) (discr_log_bound_height_bound_monomial_system : Fin p → V.real_valued_invariant),
    K.bounded_height_function def_index_map → A.bounded_height_function lambda_slope → (∀ i, (D i).bounded_height_function (discr_log_bound_height_bound_monomial_system i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ Z →
    ∀ (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (j : T → Fin p),
      def_index_map.log_height_with_one P + (∑ w : T, (discr_log_bound_height_bound_monomial_system (j w) F P w - w.1.cone_height)) / finrank k F ≤ ε * lambda_slope.log_height_with_one P +
        C * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)

def single_point_approximation_bound : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (K D A : V.divisor_data),
    K.weight_function_structure → D.stalk_condition_at_closed_points → A.adjoin_is_algebraic_valuation_implication_chain_2 → ∀ ε : ℝ, 0 < ε →
  ∃ (B : ℕ) (Z : Closeds V.X), Z ≠ ⊤ ∧ ∀ (S : Finset (valuation_subring_data_reduced_basis_valuation k)) (def_index_map discr_log_bound_height_bound_monomial_system lambda_slope : V.real_valued_invariant),
    K.bounded_height_function def_index_map → D.bounded_height_function discr_log_bound_height_bound_monomial_system → A.bounded_height_function lambda_slope →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ Z →
    def_index_map.log_height_with_one P + discr_log_bound_height_bound_monomial_system.log_height_with_one P ≤ discr_log_bound_height_bound_monomial_system.normalized_height_sum P S + ε * lambda_slope.log_height_with_one P +
      C * Real.log (2 * finrank ℚ F) ^ B * (1 + Real.log |(discr F : ℝ)| / finrank ℚ F)

end bounded_height_framework.V.height_bound_roth_theorem
