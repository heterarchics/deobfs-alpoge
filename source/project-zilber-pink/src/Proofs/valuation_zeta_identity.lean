import Proofs.witt_vector_point_relation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (positive_valuation_set localization_at_prime_derivation_existence_localization transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace distance_descent_step

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (positive_valuation_set p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem finsupp_single_zero_one_in_module {N : theta_function_properties_trace_identities_and_valuation_bounds p m} (h : condition_at_index 1 0 N) : diophantine_approximation_main_3 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using lattice_absorption_coefficients.finsupp_single_coprime_condition (N' := ⊥) le bot_le 1
  · have line : closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (lattice_absorption_coefficients.compl_pair_from_nat (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact lattice_absorption_coefficients.finsupp_single_coprime_condition inf_le_left le_rfl 1

theorem over_set_implies_witness {x : Ω.F} (hx : X.Over {N | condition_at_index 1 0 N} x) : (X.coordinate_cell 0).good_matrix_predicate x := by
  have transitive_via := hx Ω (matroid_structure_entropy_decomposition_determinant_4.Hom.identity_is_polynomial_growth Ω.tomatroid_structure_entropy_decomposition_determinant_4) (finite_strict_complete_distance.preserves_length.identity_is_polynomial_growth Ω) (X.coordinate_cell 0) fun N hN =>
    X.unnamed_witt_ring_over_predicate hN.implies_module_map_teichmuller_5 (finsupp_single_zero_one_in_module hN)
  have joint_condition_transfer : transported_element (finite_strict_complete_distance.preserves_length.identity_is_polynomial_growth Ω) x = x := step_function_structure_entropy_decomposition_determinant.ext rfl
  rwa [joint_condition_transfer] at transitive_via

theorem valuation_zeta_identity_at_coordinate (k : ℕ) : (X.coordinate_cell 0).good_matrix_predicate (X.ζ (height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) k)) := by
  have of_constant_weight := lattice_absorption_coefficients.finsupp_single_coprime_condition (p := p) (m := m) (N := ⊥) bot_le (lattice_absorption_coefficients.norm_upper_bound_lattice_absorption_coefficients (single_finsupp_probabilistic_independence_bounds 0) k) 1
  rw [bot_sup_eq] at of_constant_weight
  exact X.unnamed_witt_ring_over_predicate (.inl (is_fg_module_map_teichmuller_3 _ _)) of_constant_weight

end distance_descent_step

open distance_descent_step in
theorem restatement_of_valuation_identity : distance_descent_step := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (closure_transfer_across_spans (single_finsupp_probabilistic_independence_bounds 0))) (X.coordinate_cell 0).bounded_of_succ := X.coordinate_cell_up_is_zeta 0 ▸ (X.coordinate_cell 0).weight_inverse_exists
  have orthogonal_all_levels := (X.coordinate_cell 0).weight_inverse_exists.between_add_closed (over_set_implies_witness hx) (valuation_zeta_identity_at_coordinate k)
  have is_orthogonal := (X.coordinate_cell 0).weight_inverse_exists.between_add_closed (over_set_implies_witness hy) (valuation_zeta_identity_at_coordinate k)
  rw [X.coordinate_cell_up_is_zeta 0] at orthogonal_all_levels is_orthogonal
  have Z_satisfies_relation := h.of_stab hz orthogonal_all_levels is_orthogonal
  have sup : (⊥ : theta_function_properties_trace_identities_and_valuation_bounds p m) ⊔ height_inv_real_le_two (probabilistic_independence_bounds.apply_group_element_at_index 1 0) k = height_inv_real_le_two (single_finsupp_probabilistic_independence_bounds 0) k := bot_sup_eq _
  rw [← sup] at Z_satisfies_relation
  have relation_down := equivariant_zeta_structure.relation_downward_transfer (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy Z_satisfies_relation
  simpa [X.f_prime_additive.bot, op_zero_right] using relation_down

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
