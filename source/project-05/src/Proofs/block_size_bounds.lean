import Proofs.height_bound_conjecture_2
import Proofs.wronskian_diophantine_bound
import Proofs.computable_nat_funcs
import Proofs.oracle_degree_bound_2

namespace bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework

namespace block_size_bounds

private lemma block_size_quadratic_lower_bound (k : ℕ) : 32 * (k + 1) ^ 2 ≤ block_size_eq k := by
  unfold block_size_eq
  have h : 0 < primitive_element_constant_eq k := by unfold primitive_element_constant_eq; positivity
  calc 32 * (k + 1) ^ 2 = 32 * (k + 1) ^ 2 * 1 := (mul_one _).symm
    _ ≤ 32 * (k + 1) ^ 2 * (mixed_degree_bound_bounded_height_framework k k + norm_form_constant_eq k + primitive_element_constant_eq k) := Nat.mul_le_mul_left _ (by omega)

private lemma linear_upper_bound_block_size_bounds {c d m k : ℕ} (hc : c ≤ k) (hd : d + 1 ≤ k) (hm : m + 1 ≤ k) :
    c * (d + 1) + m + 1 ≤ block_size_eq k := by
  have h1 : c * (d + 1) ≤ k * k := Nat.mul_le_mul hc hd
  have h2 := block_size_quadratic_lower_bound k
  nlinarith

end block_size_bounds

open block_size_bounds in
theorem quadratic_bound_bundle : block_size_bounds := by
  intro B hB d q t hq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact base_case_height_bound_framework_4 _ _ _
  obtain ⟨-, h2, -, h4, h5, -, -, -, -⟩ :=
    parameter_size_constraints_hold (witt_approximation_core.shifted_composite_expr q) (iterated_function_qt q t) (helper_composition_qt q t) d q t hd hq
  have hcard : Fintype.card (height_bound_framework.move_type (q_t_bound q t)) = q_t_bound q t ^ 2 + 10 := by simp; ring
  change Fintype.card (height_bound_framework.move_type (q_t_bound q t)) ≤ helper_triple_composition d q t at h2
  change d + 1 ≤ helper_triple_composition d q t at h4
  change iterated_function_qt q t + 1 ≤ helper_triple_composition d q t at h5
  have ha : pairing_index_formula d q t ≤ block_size_eq (helper_triple_composition d q t) := linear_upper_bound_block_size_bounds (hcard ▸ h2) h4 h5
  have hda : ∀ c : ℕ, c ≤ q_t_bound q t ^ 2 + 10 → c * d ≤ pairing_index_formula d q t := fun c hc => by
    unfold pairing_index_formula; nlinarith
  refine piSum_of_families combined_degree_bound_root_height_bounds_3 height_lower_bound_instance polynomial_data_structure.final_result_instance homogeneous_witt_poly_factorization (witt_approximation_core.shifted_composite_expr q) (iterated_function_qt q t) (helper_composition_qt q t) d q t
    _ _ hd hq (witt_approximation_core.opaque_nat_function_identity q _) ?_
  change number_field_smoothness d (height_bound_framework.move_type (q_t_bound q t)) (Fin 5) (iterated_function_qt q t + 1) (d + 1) (helper_triple_composition d q t)
    (B (pairing_index_formula d q t) (block_size_eq (helper_triple_composition d q t)))
    ((B (pairing_index_formula d q t) (block_size_eq (helper_triple_composition d q t)) + 1) * block_size_eq (helper_triple_composition d q t))
  exact oracle_property_combined_degree_bound_relation.2 d _ _ _ _ _ _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact hda _ le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hda 5 (by omega))
      (by rw [Fintype.card_unit]; unfold pairing_index_formula; omega) (Nat.succ_pos _)
      (by unfold pairing_index_formula; omega) (by unfold pairing_index_formula; nlinarith) ha)

end bounded_height_framework.diophantine_approximation_bounds.equal_sums_powers_main.height_bound_chain.monic_homogeneous_degree_condition
