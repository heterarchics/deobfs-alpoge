import Proofs.transcendence_bounded_freeness_6
import Proofs.height_composite_result
import Proofs.effective_nullstellensatz_9
import Proofs.homogeneous_approximation_bounds
import Proofs.integral_dependence_property
import Proofs.aeval_bound_chain
import Proofs.irreducible_mod_p_bound
set_option autoImplicit false

namespace effective_nullstellensatz_2.Z
open parametrization_bound_main_framework parametrization_bound_main_framework.Z hilbert_function_degree_bounds hilbert_function_degree_bounds.C Function Matrix
attribute [local irreducible] iterated_power_tower_bounded_height_finiteness
theorem subfield_bounded_by_D_w {k b c d w m G ω : ℝ} (nat_index_eq : 1 ≤ k) (x0 : 0 ≤ b * c) (d1 : 1 ≤ d) (m1 : 1 ≤ m) (kronecker_delta_index : 0 ≤ w) (omega_ne_zero_x : 0 ≤ ω) (c1 : 4 * (k * k * (b * c) * d) ≤ m)
    (c2 : m * (w + 1) ≤ G) : b * (c * ((d * (k * (G * ω)) + w * ω) / m + ω)) ≤ G * ω / k := by
  have m0 := one_pos.trans_le m1
  have var_index_eq := one_pos.trans_le nat_index_eq
  have germ_at_zero : 0 ≤ G := le_trans (by positivity) c2
  have a0 := mul_nonneg var_index_eq.le x0
  have a1 : k * (b * c) ≤ k * (b * c) * (k * d) := le_mul_of_one_le_right a0 (one_le_mul_of_one_le_of_one_le nat_index_eq d1)
  have a2 : w + m ≤ G := le_trans (by linarith [le_mul_of_one_le_left kronecker_delta_index m1]) c2
  have a3 : k * (b * c) * (d * (k * G) + w + m) ≤ G * m := by
    linarith [mul_le_mul_of_nonneg_right c1 germ_at_zero, mul_le_mul a1 a2 (add_nonneg kronecker_delta_index m0.le) (a0.trans a1), mul_nonneg germ_at_zero m0.le]
  rw [le_div_iff₀ var_index_eq, div_add' _ _ _ m0.ne', ← mul_div_assoc, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ m0]
  linarith [mul_le_mul_of_nonneg_right a3 omega_ne_zero_x]
theorem iterate_three_unfold (f : ℕ → ℕ) (x : ℕ) : f^[3] x = f (f (f x)) := rfl
theorem iterate_four_unfold (f : ℕ → ℕ) (x : ℕ) : f^[4] x = f (f (f (f x))) := rfl
theorem det_nonzero_existence [height_bound_class] (base_iteration_existence_corollary : base_iteration_existence) (main_composite_result_height_bounds : matrix_bound_from_data) (cr : compatible_complex_real_algebra_structure) (en : emptiness_of_extension) {M κ δ k G : ℕ} {D : diagonal_structure M κ δ} (o : D.density_condition_good_points_density k G) (max_valuation : D.matrix_weighted_bound_property) (a : W (tag_of k) ≤ G)
    (lo : D.main_arithmetic_geometry_results 1 (k * (G * height_bound_class.ω))) : ∃ g, g.det ≠ 0 ∧ D.main_arithmetic_geometry_results g (G * height_bound_class.ω / k) := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ : ∃ x, x = W^[3 * T 42 k] k := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = W (W (W (W J))) := ⟨_, rfl⟩
  have a2 : k ≤ J := left_kernel_of_one_minus_eps ▸ iterate_W_monotone (Nat.zero_le _) le_rfl
  have a3 : J ≤ u := ((W_ge_identity J).trans ((W_ge_identity _).trans ((W_ge_identity _).trans (W_ge_identity _)))).trans_eq hu.symm
  have a_le_t_minus_invR_times_J_with_Q := W_ge_identity u
  have a0 : u ≤ tag_of k := by
    rw [hu, left_kernel_of_one_minus_eps]
    exact ((iterate_add_apply W 4 (3 * T 42 k) k).trans (iterate_four_unfold W _)).ge.trans (iterate_W_monotone (T_inequality_via_sum_indices 2 42 (Le.add Le.le_of_le_default (Le.mul Le.le_of_le_default (Le.le_of_le_R le_rfl)))) le_rfl)
  have iterated_double_bound_ackermann_five := (W_monotone a0).trans a
  have period_matrix_col0 := height_bound_class.one
  have kronecker_delta_index := one_pos.trans_le period_matrix_col0
  have pair_two_eq_add : 1 ≤ k := by have := o.le; have := D.two; omega
  have nat_index_eq : (1 : ℝ) ≤ k := Nat.one_le_cast.2 pair_two_eq_add
  have subfield_containment_prop : (1 : ℝ) ≤ k * (G * height_bound_class.ω) := one_le_mul_of_one_le_of_one_le nat_index_eq (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 (by omega)) period_matrix_col0)
  obtain ⟨j, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay, ⟨term_mul⟩⟩ := base_iteration_existence_corollary _ _ _ D _ _ o ((growth_bounds_and_global_properties 40 (a2.trans a3)).trans iterated_double_bound_ackermann_five) _ (fun x => W (W (T 95 x))) subfield_containment_prop lo
    (fun _ _ h => W_monotone (W_monotone (shifted_iterate_monotone le_rfl h))) fun x => (shifted_iterate_monotone (by omega) le_rfl).trans ((W_ge_identity _).trans (W_ge_identity _))
  replace j_cusp_form_discriminant_decay := (j_cusp_form_discriminant_decay.trans (tower_exp_iterate_le_ack4 (c := 3) W_monotone (fun x => (W_monotone (W_monotone (growth_bounds_and_global_properties 95 (le_refl x)))).trans_eq (iterate_three_unfold W x).symm) _ _)).trans left_kernel_of_one_minus_eps.ge
  have box_power : W (W (W (T 95 j))) ≤ u := hu ▸ W_monotone (W_monotone (W_monotone (growth_bounds_and_global_properties 95 j_cusp_form_discriminant_decay)))
  have box_scalar_multiple := (W_ge_identity _).trans (W_ge_identity (W (T 95 j)))
  have card_le_two_pow_threshold := W_ge_identity (W (W (T 95 j)))
  have complex_expression_le_bound : T 50 j ≤ T 95 j := shifted_iterate_monotone (by omega) le_rfl
  have bound_le_two_pow_threshold := shifted_iterate_le_self 40 k
  have poly_struct_invariance := shifted_iterate_le_self 50 j
  have p_adic_quotient_comp : 65536 ≤ T 95 j := shifted_iterate_satisfies_predicate _ _
  obtain ⟨conditional_select⟩ := main_composite_result_height_bounds _ _ _ D _ _ o _ j _ _ _ bound_le_two_pow_threshold aeval_ring_hom_transcendence_composite_result complex_expression_le_bound le_rfl (by omega) subfield_containment_prop lo term_mul
  have c1 : 4 * (k * k * (T 40 (T 50 j) * T 20 (T 50 j)) * T 7 (T 40 k)) ≤ T 95 j := T_inequality_via_sum_indices 4 91 (Le.mul Le.le_of_le_default
    ((((Le.le_of_le_R (T_lower_bound_via_x 91 (bound_le_two_pow_threshold.trans aeval_ring_hom_transcendence_composite_result))).mul (Le.le_of_le_R (T_lower_bound_via_x 91 (bound_le_two_pow_threshold.trans aeval_ring_hom_transcendence_composite_result)))).mul ((Le.le_of_le_R (tower_monotone_upper 91 le_rfl)).mul (Le.le_of_le_R (tower_monotone_upper 91 le_rfl)))).mul
      (Le.le_of_le_R (shifted_iterate_monotone (by omega) aeval_ring_hom_transcendence_composite_result))))
  have c2 : T 95 j * (W (W (T 95 j)) + 1) ≤ G :=
    (((T_inequality_via_sum_indices 2 0 ((Le.le_of_le_R (T_lower_bound_via_x 0 box_scalar_multiple)).mul ((Le.le_of_le_R (shifted_iterate_le_self 0 _)).add Le.le_of_le_default)) le_rfl).trans (growth_bounds_and_global_properties _ le_rfl)).trans box_power).trans (a_le_t_minus_invR_times_J_with_Q.trans iterated_double_bound_ackermann_five)
  obtain ⟨A, B, Y, parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term, h_self_of_nhds_2⟩ := cr _ _ _ D _ _ o _ _ _ _ (by omega) (by omega) ((tower_monotone_upper 33 (T_inequality_via_sum_indices 2 0 (((Le.le_of_le_R (T_lower_bound_via_x (x := u) 0)).add
    (Le.le_of_le_R (T_lower_bound_via_x 0))).add (Le.le_of_le_R (T_lower_bound_via_x 0 box_power))) le_rfl)).trans ((growth_bounds_and_global_properties 33 le_rfl).trans iterated_double_bound_ackermann_five)) (by positivity) conditional_select
  have p : ∀ a x, (1 : ℝ) ≤ (T a x : ℕ) := fun a x => Nat.one_le_cast.2 (le_trans (by norm_num) (shifted_iterate_satisfies_predicate a x))
  replace c1 := (Nat.cast_le (α := ℝ)).2 c1
  replace c2 := (Nat.cast_le (α := ℝ)).2 c2
  push_cast at c1 c2
  obtain ⟨g, g1, g2⟩ := en _ _ _ D _ _ o (T 50 j) _ (by omega) ((le_add_of_nonneg_left (by positivity)).trans
    (le_mul_of_one_le_left (by positivity) (p 20 (T 50 j)))) max_valuation ⟨A, B, Y, parameter_y_at_least_one, y2, h_zero_set_cover, def_delta_weighted_term, fun x h => ⟨(h_self_of_nhds_2 x h).1, fun a z t =>
      ((h_self_of_nhds_2 x h).2 a z t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl period_matrix_col0) (Nat.cast_nonneg _))⟩⟩
  exact ⟨g, g1, fun z hz => (g2 z hz).trans (subfield_bounded_by_D_w nat_index_eq (by positivity) (p _ _) (p _ _) (Nat.cast_nonneg _) kronecker_delta_index.le c1 c2)⟩
end effective_nullstellensatz_2.Z
