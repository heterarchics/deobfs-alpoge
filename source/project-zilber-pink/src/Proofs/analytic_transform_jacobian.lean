import Proofs.galois_span_factorization
import Proofs.bounded_function_subalgebra
import Proofs.bordered_matrix_killing_form

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open Matrix Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level image_density_property fiber_set_bounded_dependence_structure inner_product_of_Z_up)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {D : data_bundle_almost_complex_lattice_automorphic} {u u' g : vec_2 D.n ℝ → ℂ} {k : ℕ} {y : vec_2 D.n ℝ} {γ δ : gl_int D.n}

theorem analytic_on_nhd_composition (c : chart_data_structure D) (h : D.smooth_decay_condition u) : AnalyticOnNhd ℂ (fun v => u (c.pt v)) c.Ω := fun v boolean_component_weight =>
  matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.analytic_composition_real_to_complex h ((c.op.1.eventually_mem boolean_component_weight).mono fun w m => (c.bij.1 w m).1)
    ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations c.B.mulVecLin v).congr ((c.op.1.eventually_mem boolean_component_weight).mono fun w m => (group_action_analytic_solution.bilinear_symplectic_bounds.co_composition_eq_B_mul c m).symm))
theorem minimal_primes_degree_bound (c : chart_data_structure D) (h : D.smooth_decay_condition u) (h' : D.smooth_decay_condition u') (hg : D.smooth_decay_condition g) (e : ∀ y ∈ D.X, u y * g y = u' y * g y)
    (n : ∃ y ∈ D.X, g y ≠ 0) : ∀ y ∈ D.X, u y = u' y := fun y hy => by
  obtain ⟨x, hx, n⟩ := n
  obtain ⟨m, p, -⟩ := c.bij.2 x hx
  have := (analytic_on_nhd_composition c h).eqOn_of_preconnected_of_eventuallyEq (analytic_on_nhd_composition c h') c.op.2.1.isPreconnected m
    ((((analytic_on_nhd_composition c hg _ m).continuousAt.eventually_ne (by rwa [p])).and (c.op.1.eventually_mem m)).mono fun w a =>
      mul_right_cancel₀ a.1 (e _ (c.bij.1 w a.2).1)) (c.bij.2 y hy).1
  simpa only [(c.bij.2 y hy).2.1] using this
variable (cn : image_density_property)
include cn
theorem transform_preserves_class (c : chart_data_structure D) (a : preserves_structure D.L D.y₀ γ) (h : D.smooth_decay_condition u) : D.smooth_decay_condition (fiber_set_bounded_dependence_structure D γ k u) :=
  division_preserves_membership (f := fun y => u (multiplicative_action_instance γ y)) ((analytic_on_chart_iff c).2 ((((analytic_on_chart_iff c).1 h).comp (c.jet_implies γ a).differentiableOn fun v m =>
    (c.bij.2 _ (group_action_preserves_subset a (c.bij.1 v m).1)).1).congr fun v m => congrArg u (c.bij.2 _ (group_action_preserves_subset a (c.bij.1 v m).1)).2.1.symm))
      (evaluation_map_well_defined cn _).1 (fun _ hy => (vector_x cn a hy).1) k
theorem update_eval_commute (a : preserves_structure D.L D.y₀ γ) (hy : y ∈ D.X) : fiber_set_bounded_dependence_structure D δ k u (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * fiber_set_bounded_dependence_structure D (δ * γ) k u y := by
  rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, action_composition_group_action_height_bounds_2, int_matrix_mul_compat_complex, (vector_x cn a hy).2.1, mul_pow, ← div_div, mul_div_cancel₀ _ (pow_ne_zero _ (vector_x cn a hy).1)]
theorem so3_basis (a : preserves_structure D.L D.y₀ γ) (b : preserves_structure D.L D.y₀ δ) (l : ∀ y ∈ D.X, u (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * u y) (hy : y ∈ D.X) :
    fiber_set_bounded_dependence_structure D (γ * δ) k u y = fiber_set_bounded_dependence_structure D δ k u y := by
  rw [fiber_set_bounded_dependence_structure, fiber_set_bounded_dependence_structure, action_composition_group_action_height_bounds_2, int_matrix_mul_compat_complex, (vector_x cn b hy).2.1, mul_pow, l _ (group_action_preserves_subset b hy),
    mul_div_mul_left _ _ (pow_ne_zero _ (vector_x cn a (group_action_preserves_subset b hy)).1)]
theorem transform_fixed_point_equivalence (a : preserves_structure D.L D.y₀ γ) (hy : y ∈ D.X) : fiber_set_bounded_dependence_structure D γ k u y = u y ↔ u (multiplicative_action_instance γ y) = D.twisted_determinant (integer_cast_bound_at_level D γ) y ^ k * u y := by
  rw [fiber_set_bounded_dependence_structure, div_eq_iff (pow_ne_zero _ (vector_x cn a hy).1), mul_comm]
theorem jacobian_polynomial_lower_bound : ∃ (C : ℝ) (c : ℕ), 0 ≤ C ∧ ∀ γ, preserves_structure D.L D.y₀ γ → ∀ y ∈ D.X, 1 ≤ C * (1 + ‖y‖) ^ c * ‖D.twisted_determinant (integer_cast_bound_at_level D γ) y‖ := by
  obtain ⟨C, c, h, -⟩ := (cn D).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (h _ zero_mem_V).2.2.2.2
  refine ⟨C, c, C0, fun γ a y hy => ?_⟩
  obtain ⟨-, c0_prime_bound, -, n0_times_c0_cubed_bound, -⟩ := h y hy
  have spec_condition_a : 0 ≤ C * (1 + ‖y‖) ^ c := by positivity
  have T1 := n0_times_c0_cubed_bound.trans (mul_le_of_le_one_right spec_condition_a c0_prime_bound)
  rw [← (vector_x cn a hy).2.2] at n0_times_c0_cubed_bound
  have delta_le_v0_times_two_pow_T := n0_times_c0_cubed_bound.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) (h _ (group_action_preserves_subset a hy)).2.1) spec_condition_a)
  refine (one_le_sq_iff₀ (by positivity)).1 (delta_le_v0_times_two_pow_T.trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ T1 two_ne_zero) (sq_nonneg _)

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
