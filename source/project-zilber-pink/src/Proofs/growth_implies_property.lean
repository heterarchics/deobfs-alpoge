import Proofs.exponential_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.linear_dependence_coefficient_bound
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix Complex Metric K Function
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open H (map_submodule_by_linear)
variable {F : ℕ → ℕ} {S : zeta_measure_structure} (property_N : N.structural_axioms) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (block_embed : matrix_entrywise_analytic_complex_structure_analytic_matrices.assignment_family) (g : fast_growing_structure F)

include property_N cn block_embed g

theorem grow_function (wronskian_growth_bound : automorphic_form_factorization F) (cN : galois_descent_framework F) (co : image_density_property F) : step_two_norm_bound (iterate_99 F) := fun D R b s l k f σ h m y hy => by
  obtain ⟨γ, i, a, action_preserves_C, q⟩ := wronskian_growth_bound.at g s 0 1 (by omega) y hy
  have n := cN.at g s 1 2 (by omega) a action_preserves_C
  have u := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition i
  have one_le_y_x := (n.sys y hy γ u q).trans (tower_lower_bound_linear (q_nonneg g s 2))
  obtain ⟨t, t0, x, hx, tr⟩ := q
  have im : ∀ j, 0 ≤ (I * t j).im := fun j => by simpa using t0 j
  obtain ⟨Θ, -, extract_witness_from_existential_bounded_field_degree_framework, e⟩ := single_element_monomial property_N cn block_embed n (q_nonneg g s 2) (q_nonneg g s 6) hx h fun y u => m y (set_monotone_in_bound (iterate_bound_by_threshold g l) u)
  have delta_x_expansion_sum := (eval2_hom_from_subring n hx im).1.trans (tower_nested_bound ((norm_I_mul_real_le_norm t).trans (((n.ht x hx t t0 _ tr).2.trans (tower_lower_bound_linear (q_nonneg g s 2))).trans
    (tower_nested_bound one_le_y_x (q_nonneg g s 6)))) (q_nonneg g s 10))
  replace extract_witness_from_existential_bounded_field_degree_framework := (extract_witness_from_existential_bounded_field_degree_framework _ (scaled_exponential_in_closed_ball im)).1
  replace e := e _ _ im tr
  obtain ⟨_, _, c0, -⟩ := (cn D).2.2.2.2
  have delta_eq_difference : inner_product_of_Z_up D y ≤ ‖D.twisted_determinant (integer_cast_bound_at_level D γ) y‖ := (abs_le_of_sq_le_sq' (by
    nlinarith [sq_nonneg ‖D.twisted_determinant (integer_cast_bound_at_level D γ) y‖, (c0 y hy).1, (c0 y hy).2.1, (c0 _ tr.1).2.1, (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn u hy).2.2]) (norm_nonneg _)).2
  have c1 : (1 : ℝ) ≤ (F^[6] R : ℕ) := Nat.one_le_cast.2 (q_nonneg g s 6)
  have h_prime_order : 0 ≤ σ := (mul_nonneg_iff_of_pos_right (by positivity)).1 ((norm_nonneg _).trans extract_witness_from_existential_bounded_field_degree_framework)
  have p := @tower_positive_diophantine_approximation_and_covering (F^[2] R) _ _ y
  have p' := @tower_positive_diophantine_approximation_and_covering (F^[10] R) _ _ y
  rw [h.2 γ i y hy, norm_mul, norm_pow, mul_comm] at e
  calc _ ≤ _ := infl_bound_via (k := k) (((co.at g s 0 2).1 y hy).2.1.trans (mul_le_mul_of_nonneg_left delta_eq_difference p.le)) (norm_nonneg (f y))
    _ ≤ σ * (F^[6] R : ℕ) ^ k * filter_add_step (F^[10] R) y ^ k * filter_add_step (F^[2] R) y ^ k := by rw [integer_cast_bound_at_level, e]; gcongr
    _ = σ * ((F^[6] R : ℕ) * filter_add_step (F^[10] R) y * filter_add_step (F^[2] R) y) ^ k := by ring
    _ ≤ σ * filter_add_step b y ^ k := by
      gcongr
      exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (tower_lower_bound_base (q_nonneg g s 6)) p'.le).trans (tower_mul_le_tower (q_nonneg g s 11))) p.le).trans
        (tower_mul_le_tower ((q_nonneg g s 12).trans (iterate_bound_by_threshold g l)))
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ opaque_function_lower_bound_diophantine_approximation_and_covering k.le_succ) h_prime_order

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.linear_dependence_coefficient_bound
