import Proofs.valuation_covering_conditions
import Proofs.inductive_bound_existence
set_option autoImplicit false

namespace transcendence_main_conjectures.inductive_bound_existence.W
open derivation_approximation_framework transcendence_main_conjectures.W Submodule
theorem main_result_inductive_bound_existence (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) (main_result_instance_submodule_growth_bound : derivation_approximation_framework.submodule_growth_bound_derivation_approximation_framework) (instance_filtered_submodule_leading_term_transcendence : derivation_approximation_framework.spectral_character_approximation) (ord : derivation_approximation_framework.order_growth_and_power_condition) (distance_p1X_2L : derivation_approximation_framework.order_to_intermediate_field) (power_series_ideal_generation_graded_ideal_power_series_valuation_closure : derivation_approximation_framework.power_series_ideal_generation_derivation_approximation_framework) (cn : derivation_approximation_framework.cardinality_inequality_powers) (sub : derivation_approximation_framework.height_transfer_through_algebraic_map_derivation_approximation_framework) (valuation_membership_combination : derivation_approximation_framework.box_closure_properties) (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def)
    (tow : derivation_approximation_framework.degree_growth_bound_property) : transcendence_main_conjectures.W.computable_bound_property_derivation_kernel_properties := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℕ, ∀ n, a n = 1 + 2 * (2 ^ n * (3 * n * (2 * transcendence_basis_module_bounds.bounding_sequence n))) := ⟨_, fun _ => rfl⟩
  refine ⟨fun n m => (2 * a n + 2 + ((2 * a n + 2) * m * n + 1 + a n)) ^ (n + 1), fun n m => ?_, ?_⟩
  · have k : bounded_by_m 7 10 (n + m) (n.factorial * (2 * 3 ^ n) * (2 * 2 ^ n * 3 + 1) ^ n) :=
      .mul (.mul (.factorial_2 .le_of_le_R) (.mul .le_of_le_default (.pow .le_of_le_default .le_of_le_R))) (.pow (.step_succ (.mul (.mul .le_of_le_default (.pow .le_of_le_default .le_of_le_R)) .le_of_le_default)) .le_of_le_R)
    have b : bounded_by_m 7 20 (n + m) (a n) := by
      rw [ha, transcendence_basis_module_bounds.bounding_sequence]
      exact .add .le_of_le_default (.mul .le_of_le_default (.mul (.pow .le_of_le_default .le_of_le_R) (.mul (.mul .le_of_le_default .le_of_le_R) (.mul .le_of_le_default k.mono))))
    exact bounded_by_m.mono (j := 30) (.pow (.add (.step_succ (.mul .le_of_le_default b.mono)) (.add (.step_succ (.mul (.mul (.step_succ (.mul .le_of_le_default b.mono)) .le_of_le_R) .le_of_le_R)) b.mono)) (.step_succ .le_of_le_R))
  intro n m m0 h k K _ _ _ _ fg σ _ _ z D f _ mod_p_ring_hom g gt cd μ mu_is_nonzero w b index_three l r
  obtain ⟨i, i0, ne, -⟩ := (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D f 0).2.2.2.2.2 gt
  exact iterated_bound_existence_inductive_bound_existence sub valuation_membership_combination main_result_assembly_valuation_subring_algebra_extension_invariance tow (bounded_function_finset lifted_char_poly_eval binomial_matrix_filtration_bounds_and_binomial_weights main_result_instance_submodule_growth_bound instance_filtered_submodule_leading_term_transcendence ord distance_p1X_2L power_series_ideal_generation_graded_ideal_power_series_valuation_closure cn n) (ha n) m0 h (n + 1) k k K σ z D mod_p_ring_hom f g gt g n n.lt_succ_self le_rfl
    (f.tb.cardinalMk_eq_trdeg.symm.trans ((Cardinal.mk_fintype σ).trans (congrArg _ cd))) μ mu_is_nonzero ⟨i, i0, i, i0, Nat.le_mul_of_pos_left _ mu_is_nonzero, (valuation_membership_combination k k K _ i).1 ne⟩
    ⟨w, b, index_three, l, by rwa [rank_in_subset, span_eq]⟩
end transcendence_main_conjectures.inductive_bound_existence.W
