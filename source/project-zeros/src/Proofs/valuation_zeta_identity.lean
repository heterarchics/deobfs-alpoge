module

public import Proofs.witt_vector_decomposition
public import Proofs.lattice_norm_spans
public import Proofs.normed_lattice_inner_product
public import Proofs.cotorsion_add_identities
public import Proofs.asymptotic_relation_properties
public import Proofs.submodule_lattice_operations_2
public import Proofs.matroid_filtration_valuation
public import Proofs.complete_metric_smul_module
public import Proofs.zmod_embedding_constructions
public import Proofs.over_predicate_witt_ring
public import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 finsupp_zmod_p_pow transfer_structure_congruence single_finsupp_probabilistic_independence_bounds)

namespace distance_descent_step

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : finite_strict_complete_distance.{0} (algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p)} {κ : ℝ} {X : equivariant_zeta_structure m Ω κ}

theorem finsupp_single_zero_one_in_module {N : cost_structure p m} (h : condition_at_index 1 0 N) : diophantine_approximation_main_4 (Finsupp.single 0 1) N := by
  rcases h with ⟨-, le⟩ | ⟨-, mem⟩
  · simpa using lattice_absorption_coefficients.finsupp_single_coprime_condition (N' := ⊥) le bot_le 1
  · have line : q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0) ≤ N := (Submodule.span_singleton_le_iff_mem _ _).2 mem
    have split : N = hyp 1 0 ⊓ N ⊔ q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0) := by
      rw [sup_comm, ← sup_inf_assoc_of_le _ line, (lattice_absorption_coefficients.compl_pair_from_nat (p := p) (m := m) 0).sup_eq_top,
        top_inf_eq]
    rw [split]
    exact lattice_absorption_coefficients.finsupp_single_coprime_condition inf_le_left le_rfl 1

theorem over_set_implies_witness {x : Ω.F} (hx : X.Over {N | condition_at_index 1 0 N} x) : (X.coordinate_cell 0).good_matrix_predicate x := by
  have transitive_via := hx Ω (matroid_structure_entropy_decomposition_determinant_4.Hom.pred_dom_toNNReal Ω.tomatroid_structure_entropy_decomposition_determinant_4) (finite_strict_complete_distance.preserves_length.pred_dom_toNNReal Ω) (X.coordinate_cell 0) fun N hN =>
    X.unnamed_witt_ring_over_predicate hN.implies_module_map_teichmuller_5 (finsupp_single_zero_one_in_module hN)
  have T_r_injective : transported_element (finite_strict_complete_distance.preserves_length.pred_dom_toNNReal Ω) x = x := step_function_structure_entropy_decomposition_determinant.ext rfl
  rwa [T_r_injective] at transitive_via

theorem valuation_zeta_identity_at_coordinate (k : ℕ) : (X.coordinate_cell 0).good_matrix_predicate (X.ζ (span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k)) := by
  have of_constant_weight := lattice_absorption_coefficients.finsupp_single_coprime_condition (p := p) (m := m) (N := ⊥) bot_le (lattice_absorption_coefficients.norm_upper_bound_lattice_absorption_coefficients (single_finsupp_probabilistic_independence_bounds 0) k) 1
  rw [bot_sup_eq] at of_constant_weight
  exact X.unnamed_witt_ring_over_predicate (.inl (is_fg_module_map_teichmuller_3 _ _)) of_constant_weight

end distance_descent_step

open distance_descent_step in
theorem restatement_of_valuation_identity : distance_descent_step := by
  intro p _ m Ω κ X x y k c hk hx hy h
  have hz : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (X.ζ (q0_pow_2b_minus_1 (single_finsupp_probabilistic_independence_bounds 0))) (X.coordinate_cell 0).eval_composed_with_w_nonzero := X.coordinate_cell_up_is_zeta 0 ▸ (X.coordinate_cell 0).top_relation
  have orthogonal_all_levels_2 := (X.coordinate_cell 0).top_relation.between_add_closed (over_set_implies_witness hx) (valuation_zeta_identity_at_coordinate k)
  have is_orthogonal_2 := (X.coordinate_cell 0).top_relation.between_add_closed (over_set_implies_witness hy) (valuation_zeta_identity_at_coordinate k)
  rw [X.coordinate_cell_up_is_zeta 0] at orthogonal_all_levels_2 is_orthogonal_2
  have Z_satisfies_relation := h.of_stab hz orthogonal_all_levels_2 is_orthogonal_2
  have sup : (⊥ : cost_structure p m) ⊔ span_scaled_element (probabilistic_independence_bounds.no_bad_pair_up_to_r 1 0) k = span_scaled_element (single_finsupp_probabilistic_independence_bounds 0) k := bot_sup_eq _
  rw [← sup] at Z_satisfies_relation
  have relation_down := equivariant_zeta_structure.relation_downward_transfer (g := 1) (l := 0) hk Submodule.fg_bot bot_le hx hy Z_satisfies_relation
  simpa [X.f_prime_additive.bot, op_zero_right] using relation_down

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
