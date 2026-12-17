import Proofs.witt_vector_point_relation

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace distance_descent_step

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem finsupp_single_zero_one_in_module {N : bounded_val_structure p m} (h : condition_at_index 1 0 N) : diophantine_approximation_main_4 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using lattice_absorption_coefficients.finsupp_single_bound (N' := ⊥) le bot_le 1
  · have line : span_scaled_image (single_finsupp_probabilistic_independence_bounds 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ span_scaled_image (single_finsupp_probabilistic_independence_bounds 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (lattice_absorption_coefficients.compl_pair_from_nat (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact lattice_absorption_coefficients.finsupp_single_bound inf_le_left le_rfl 1

theorem over_set_implies_witness {x : Ω.F} (hx : X.Over {N | condition_at_index 1 0 N} x) : (X.coordinate_cell 0).is_fixed_by_group_element x := by
  have step_bound_transfer := hx Ω (matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance Ω.tomatroid_structure_entropy_decomposition_determinant_2) (finite_strict_complete_distance.preserves_length.to_nnreal_instance Ω) (X.coordinate_cell 0) fun N hN =>
    X.single_index_compatible_with_zeta hN.implies_module_map_teichmuller_3 (finsupp_single_zero_one_in_module hN)
  have T_r_determine_point : map_field_element (finite_strict_complete_distance.preserves_length.to_nnreal_instance Ω) x = x := step_function_structure_entropy_decomposition_determinant.ext rfl
  rwa [T_r_determine_point] at step_bound_transfer

theorem valuation_zeta_identity_at_coordinate (k : ℕ) : (X.coordinate_cell 0).is_fixed_by_group_element (X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k)) := by
  have double_variable_polynomial_map := lattice_absorption_coefficients.finsupp_single_bound (p := p) (m := m) (N := ⊥) bot_le (lattice_absorption_coefficients.coeff_bounded_by_max (single_finsupp_probabilistic_independence_bounds 0) k) 1
  rw [bot_sup_eq] at double_variable_polynomial_map
  exact X.single_index_compatible_with_zeta (.inl (component_is_fg _ _)) double_variable_polynomial_map

end distance_descent_step

open distance_descent_step in
theorem restatement_of_valuation_identity : distance_descent_step := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (span_scaled_image (single_finsupp_probabilistic_independence_bounds 0))) (X.coordinate_cell 0).eval_composed_with_w_nonzero := X.coordinate_cell_up_is_zeta 0 ▸ (X.coordinate_cell 0).H_dominates_image
  have orthogonal_all_levels := (X.coordinate_cell 0).H_dominates_image.mirror_add (over_set_implies_witness hx) (valuation_zeta_identity_at_coordinate k)
  have is_orthogonal := (X.coordinate_cell 0).H_dominates_image.mirror_add (over_set_implies_witness hy) (valuation_zeta_identity_at_coordinate k)
  rw [X.coordinate_cell_up_is_zeta 0] at orthogonal_all_levels is_orthogonal
  have of_target := h.relation_descend hz orthogonal_all_levels is_orthogonal
  have sup : (⊥ : bounded_val_structure p m) ⊔ span_scaled_element (probabilistic_independence_bounds.step_update 1 0) k = span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k := bot_sup_eq _
  rw [← sup] at of_target
  have relation_down := equivariant_zeta_structure.relation_downgrade (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy of_target
  simpa [X.f_is_additive.bot, infop_zero_right] using relation_down

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.main_theorems_and_valuation_conditions
