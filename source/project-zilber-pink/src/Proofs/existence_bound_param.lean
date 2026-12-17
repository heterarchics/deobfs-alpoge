import Proofs.block_matrix_quadratic_form
import Proofs.ackermann_growth_bounds
import Proofs.growth_bound_predicates_2
import Proofs.schwarz_lemma_root_of_unity

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.valuation_growth_bounds_2
theorem E_le_A (k R : ℕ) : approximation_growth_bounds.E k R ≤ fast_growing_bounds_algebraic.A k R := by
  have t : ∀ x j, approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [approximation_growth_bounds.tower_succ_recurrence, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [approximation_growth_bounds.E_succ_eq, fast_growing_bounds_algebraic.gl_scaling_invariance.tower_law_A]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (approximation_growth_bounds.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
variable [Sc] {c x : ℝ} {k R : ℕ}
omit [Sc] in
theorem lo (h : 0 < x) (l : x⁻¹ ≤ approximation_growth_bounds.E k R) : (covering_condition_weight_decomposition_proximity x).p (A k R) := (abs_of_pos (inv_pos.2 h)).trans_le (l.trans (Nat.cast_le.2 (E_le_A k R)))
theorem existence_bound_nat_param (o : matrix_quadratic_form_bounds.group_element_matrix_bound) (g : ℕ) (h : 0 < c) : root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (covering_condition_weight_decomposition_proximity c)) 4 covering_condition_weight_decomposition_proximity (extract_witness_from_existential_bounded_field_degree_framework fun _ : True => o g c h) :=
  .search_step_with_A (j := 2) (o g c h) fun R b s => (matrix_quadratic_form_bounds.transform_inverse_bound_unconditional g c h R b s.1 ((le_abs_self _).trans s.2)).imp fun _ t => ⟨lo t.2.1 t.1, t.2⟩
theorem Q_a_le_J (o : matrix_quadratic_form_bounds.zero_block_matrix) (g : ℕ) (h : 0 < c) : root_system_parameters ((theta_function_properties_trace_identities_and_valuation_bounds (g + g)).tower_le_prod (covering_condition_weight_decomposition_proximity c)) 3 covering_condition_weight_decomposition_proximity (extract_witness_from_existential_bounded_field_degree_framework fun _ : True => o (matrix_quadratic_form_bounds.fin_g_coproduct g) c h) :=
  .search_step_with_A (j := 1) (o _ c h) fun R b s => (matrix_quadratic_form_bounds.posdef_inverse_bound_matrix_quadratic_form_bounds_2 (matrix_quadratic_form_bounds.fin_g_coproduct g) c h R b (le_trans (by simp) s.1) ((le_abs_self _).trans s.2)).imp
    fun _ t => ⟨lo t.2.1 t.1, t.2⟩
end fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.valuation_growth_bounds_2
