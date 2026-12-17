import Proofs.valuation_submodule_constructions
import Proofs.transcendence_basis_module_bounds
import Proofs.valuation_subring_intermediate_field
set_option autoImplicit false

namespace transcendence_main_conjectures.intermediate_field_valuation.C
open IntermediateField derivation_approximation_framework derivation_approximation_framework.transcendence_basis_module_bounds
theorem existence_of_intermediate_field_with_box_intermediate_field_valuation_2 (idx_2 : transcendence_main_conjectures.C.rank_bound_implies_growth_bound) (lifted_char_poly_eval : derivation_approximation_framework.implies_full_data) (binomial_matrix_filtration_bounds_and_binomial_weights : derivation_approximation_framework.main_conjecture_derivation_approximation_framework) (main_result_instance_submodule_growth_bound : derivation_approximation_framework.submodule_growth_bound_derivation_approximation_framework) (instance_filtered_submodule_leading_term_transcendence : derivation_approximation_framework.spectral_character_approximation) (ord : derivation_approximation_framework.order_growth_and_power_condition) (distance_p1X_2L : derivation_approximation_framework.order_to_intermediate_field) (power_series_ideal_generation_graded_ideal_power_series_valuation_closure : derivation_approximation_framework.power_series_ideal_generation_derivation_approximation_framework) (cn : derivation_approximation_framework.cardinality_inequality_powers) : transcendence_main_conjectures.C.existence_of_intermediate_field_with_box_valuation_submodule_constructions := by
  intro k K _ _ _ _ f property_transfer_to_module n specialized_dimension n0 U fU prob_ind_bounds
  obtain ⟨n', t, ht, e⟩ := transcendence_basis_exists_transcendence_basis_module_bounds f
  obtain rfl : n' = n := Nat.cast_injective (e.symm.trans specialized_dimension)
  obtain ⟨D, hD, -⟩ := (lifted_char_poly_eval k K f _ t ht).1
  obtain ⟨τ, ty⟩ := (binomial_matrix_filtration_bounds_and_binomial_weights.1 k K f _ t D hD).1
  have hb := pair_satisfies fU prob_ind_bounds fun a => (ht.isEmpty_iff_isAlgebraic.2 a).false ⟨0, n0⟩
  have base_u_squared : U ≠ ⊥ := fun z => by
    rw [z, _root_.finrank_bot] at hb
    exact Nat.not_lt_zero _ hb
  obtain ⟨j, ring_int_embedding, a, ha, cp, hs⟩ := (ord k K property_transfer_to_module _ t D τ _ ty fU).2.2 1 one_pos (2 ^ n') (by positivity) ((ord k K property_transfer_to_module _ t D τ U ty fU).1 1 ((one_pow _).trans_lt hb))
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos one_pos ring_int_embedding).trans_le ha)
  obtain ⟨F, h_finite_place_log, monomial_basis_function, hF⟩ := distance_p1X_2L k K property_transfer_to_module _ t D τ _ ty (fU.pow j) a a0 hs
  have main_upper_bound_expression : field_extension_finitely_generated k F := fg_top_iff.2 (essFiniteType_iff.2 (GT.algebraic_independence_finite_generation.fg_subfield_inheritance le_top f))
  obtain ⟨q, t', ht', e'⟩ := transcendence_basis_exists_transcendence_basis_module_bounds main_upper_bound_expression
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := q) (by
    rintro rfl
    exact h_finite_place_log (bot_unique fun x m => property_transfer_to_module x ((ht'.isEmpty_iff_isAlgebraic.1 inferInstance).isAlgebraic (⟨x, m⟩ : F)).algebraMap))
  obtain ⟨D', hD', -⟩ := (lifted_char_poly_eval k F main_upper_bound_expression _ t' ht').1
  obtain ⟨τ', ty'⟩ := (binomial_matrix_filtration_bounds_and_binomial_weights.1 k F main_upper_bound_expression _ t' D' hD').1
  have ad : Algebra.trdeg k F + Algebra.trdeg F K ≤ n' := ((trdeg_add_eq k F).trans specialized_dimension).le
  obtain ⟨j', p', N, bounded_function_finset, l⟩ := low main_result_instance_submodule_growth_bound instance_filtered_submodule_leading_term_transcendence power_series_ideal_generation_graded_ideal_power_series_valuation_closure cn f property_transfer_to_module ty' le_rfl (Nat.cast_le.1 (e'.ge.trans (le_self_add.trans ad))) (le_add_self.trans ad) (fU.pow j) (pow_ne_zero j base_u_squared)
    (valuation_power_mul_transcendence_basis_module_bounds base_u_squared prob_ind_bounds ring_int_embedding) a0 (hF _ t' D' τ' ty').1 ((hF _ t' D' τ' ty').2 _ cp)
  refine ⟨F, h_finite_place_log, monomial_basis_function, j, ring_int_embedding, 2 * 2 ^ n' * a, by positivity, j', p', N, idx_2 k K property_transfer_to_module _ t D τ _ ty (fU.pow j) _ cp, by rwa [pow_mul], ?_⟩
  exact (mul_assoc _ _ _).trans_le ((Nat.mul_le_mul_left _ l).trans ((mul_assoc _ _ _).ge.trans (Nat.mul_le_mul_right _ (le_of_le_default n'))))
end transcendence_main_conjectures.intermediate_field_valuation.C
