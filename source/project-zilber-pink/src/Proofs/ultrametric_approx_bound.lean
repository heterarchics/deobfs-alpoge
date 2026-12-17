import Proofs.ultrametric_transfer_bounds
import Proofs.free_lattice_comm_instances
import Proofs.growth_bound_predicates_2
import Proofs.covering_diophantine_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.V
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open W (over_morphism_component_properties integrality_conditions_main irreducibility_and_nonzero theta_functoriality denominators_bounded_by section_data multiplicative_submultiplicative symplectic_structure p_adic_norm_formula height_growth_structure compatible_subring_structure lipschitz_bound_statement convergence_rate_prop)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (integer_cast_bound_at_level inner_product_of_Z_up image_density_property uniformly_expressible_family)
def v_functional_inequality : Prop := bounded_existence_property_matrix_determinant_diophantine_approximation (term_lkhxgh := (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 16)) (Sₜ := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bound_predicate.top) fun c D => ∀ t z y k f (r ε : ℝ) (m : ℕ), matrix_determinant_diophantine_approximation.structure_involution_properties D t z → y ∈ symplectic_structure D t → D.smooth_decay_condition f → (∀ x ∈ symplectic_structure D t, p_adic_norm_formula D k f x ≤ 1) →
  c * coercion_difference D z y ≤ 1 → 0 < r → r ≤ 1 → (∀ x ∈ symplectic_structure D t, compatible_subring_structure D r x z → p_adic_norm_formula D k f x ≤ ε) →
    p_adic_norm_formula D k f y ≤ 2 * (2 ^ (c * k) * ε) / r ^ m + 2 ^ (c * k) / 2 ^ m
theorem v_functional_inequality.exists_witness_bounded_search_witness : v_functional_inequality  → carlson_prop  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters.search_elimination fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance v_functional_inequality.coe : Coe (v_functional_inequality ) (carlson_prop ) := ⟨v_functional_inequality.exists_witness_bounded_search_witness⟩
theorem v_holds_under_hypotheses (proj_second_component : domain_regular_axiom) (nm : metric_dominations_property) (chart_existence_from_domain_regular : decomposition_property_matrix_determinant_diophantine_approximation) (three_way_shifted_sum : complex_function_norm_bound_descent_approximation_framework) : v_functional_inequality := fun n => by
  obtain ⟨⟨c₀, -, h0⟩, c₁, c1, h1⟩ := nm n, chart_existence_from_domain_regular n
  refine ⟨16 * c₁ + c₀, by omega, fun D hn t z y k f r ε m inv_apply_2 hy hf b hc height_zero_real r1 hε => ?_⟩
  obtain ⟨d, -, -, β, χ, ch⟩ := h1 D hn t z inv_apply_2
  have integer_matrix_one := inv_apply_2.2.2.2
  have d0 : 0 ≤ coercion_difference D z y := nonneg_centralizer_extension integer_matrix_one _
  have d1 : c₁ * coercion_difference D z y ≤ (1 / 4) ^ 2 := by push_cast at hc; nlinarith [mul_nonneg c₀.cast_nonneg d0]
  obtain ⟨a, a1, rfl⟩ := ch.surj_onto_image.2 y hy (by linarith)
  have p0 := (ch.pt 0 (Metric.mem_ball_self one_pos)).2.2
  simp only [ch.surj_onto_image.1, zero_sub, norm_neg] at p0
  have a2 : ‖a‖ ≤ 1 / 4 := (le_abs_self _).trans (abs_le_of_sq_le_sq ((p0 a a1).1.trans d1) (by norm_num))
  have s1 : ∀ s : ℂ, ‖(4 * s) • a‖ ≤ ‖s‖ := fun s => by
    rw [norm_smul, norm_mul, Complex.norm_ofNat]; nlinarith [norm_nonneg s]
  have s2 : ∀ s ∈ Metric.ball (0 : ℂ) 1, (4 * s) • a ∈ Metric.ball (0 : Fin d → ℂ) 1 := fun s h =>
    mem_ball_zero_iff.2 ((s1 s).trans_lt (mem_ball_zero_iff.1 h))
  have cancellation_mod_three : ∀ ρ ≤ 1, ∀ s ∈ Metric.ball (0 : ℂ) ρ, coercion_difference D z (χ ((4 * s) • a)) ≤ ρ ^ 2 := fun ρ h s o =>
    (p0 _ (s2 s (Metric.ball_subset_ball h o))).2.trans (pow_le_pow_left₀ (norm_nonneg _) ((s1 s).trans (mem_ball_zero_iff.1 o).le) 2)
  have jet_implies : ∀ g, D.smooth_decay_condition g → DifferentiableOn ℂ (fun s : ℂ => g (χ ((4 * s) • a))) (Metric.ball 0 1) := fun g h => by
    obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := ((proj_second_component D z integer_matrix_one).1 g).1 h
    exact (eval_alg_hom.comp (f := fun s : ℂ => β ((4 * s) • a)) (by fun_prop) fun s o => ⟨_, (ch.pt _ (s2 s o)).1.1, (ch.pt _ (s2 s o)).2.1⟩).congr
      fun s o => (alg_hom_def _ (ch.pt _ (s2 s o)).1.1).trans (congrArg φ (ch.pt _ (s2 s o)).2.1)
  have q : ∀ s ∈ Metric.ball (0 : ℂ) 1, p_adic_norm_formula D k f (χ ((4 * s) • a)) ≤ ‖matrix_map_subtype D k f z (χ ((4 * s) • a))‖ ∧
      ‖matrix_map_subtype D k f z (χ ((4 * s) • a))‖ ≤ 2 ^ ((16 * c₁ + c₀) * k) * p_adic_norm_formula D k f (χ ((4 * s) • a)) := fun s o => by
    have x1 := (ch.pt _ (s2 s o)).1.1
    have c0_prime_bound := cancellation_mod_three 1 le_rfl s o
    generalize χ ((4 * s) • a) = x at *
    have n0_times_c0_cubed_bound : 0 ≤ coercion_difference D z x := nonneg_centralizer_extension integer_matrix_one _
    obtain ⟨n1, shift_two, degree_triple, -⟩ := h0 D hn x x1 z integer_matrix_one
    have square_cubic_bound : t_pow_r_eq D x z ^ k ≤ 1 := pow_le_one₀ n1.le ((le_mul_of_one_le_right n1.le (le_add_of_nonneg_right (by positivity))).trans shift_two)
    have triple_product_cubic_bound : 1 ≤ 2 ^ (16 * c₁ + c₀) * t_pow_r_eq D x z := degree_triple.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ one_le_two (by omega))) n1.le))
    have product_bound_cubic_analytic_iteration_bounds := one_le_pow₀ (n := k) triple_product_cubic_bound
    have main_hypotheses_chain_one_2 : t_pow_r_eq D x z ^ k ≤ √(t_pow_r_eq D x z ^ k) := (Real.le_sqrt' (pow_pos n1 k)).2 (by nlinarith [pow_pos n1 k])
    rw [mul_pow, ← pow_mul] at product_bound_cubic_analytic_iteration_bounds
    rw [kernel_power_identity D k f x z ((proj_second_component D z integer_matrix_one).2.2.1 x x1).2.1 (norm_pos_iff.2 ((proj_second_component D z integer_matrix_one).2.2.1 z integer_matrix_one).2.1), mul_left_comm]
    exact ⟨mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.2 square_cubic_bound), le_mul_of_one_le_right (norm_nonneg _) (product_bound_cubic_analytic_iteration_bounds.trans (by gcongr))⟩
  have := (q (1 / 4) (by norm_num)).1.trans (three_way_shifted_sum m (fun s => matrix_map_subtype D k f z (χ ((4 * s) • a))) r _ _
    (((jet_implies f hf).mul ((jet_implies _ (of_map_2 D (matrix_entrywise_analytic_complex_structure_analytic_matrices.proj_second_component D z))).pow k)).div_const _) height_zero_real r1
    (fun s o => (q s o).2.trans (mul_le_of_le_one_right (by positivity) (b _ (ch.pt _ (s2 s o)).1)))
    (fun s o => (q s (Metric.ball_subset_ball r1 o)).2.trans (mul_le_mul_of_nonneg_left (hε _ (ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1
      ⟨(ch.pt _ (s2 s (Metric.ball_subset_ball r1 o))).1.1, cancellation_mod_three r r1 s o⟩) (by positivity))) (1 / 4) (by norm_num))
  rwa [mul_one_div_cancel (by norm_num : (4 : ℂ) ≠ 0), one_smul] at this
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1000000 in
theorem main_result_covering_diophantine_approximation (cn : image_density_property) (proj_second_component : domain_regular_axiom) (nm : metric_dominations_property) (chart_existence_from_domain_regular : decomposition_property_matrix_determinant_diophantine_approximation) (three_way_shifted_sum : complex_function_norm_bound_descent_approximation_framework) (decomposition_implies_height_bound : hypothesis_c_matrix_determinant_diophantine_approximation) (finsupp_of_tuple : hypothesis_finite_set_eigenvalue_approximation) (dec : hypothesis_involution_fourier_decay) (minimizer_stability : convergence_rate_prop) (conditional_select : hypothesis_complex_holomorphic_approximation)
    (growth_bound_property_result : hypothesis_c_descent_approximation_framework) (involution_irreducible_submodule_result : def_descent_approximation_framework_2) : growth_bound_condition_descent_approximation_framework := fun D₀ y₀ t₀ C₀ n => by
  classical
  obtain ⟨⟨inverse_jacobian_column, _, -, hB⟩, ⟨cN, _, -, hN⟩, ⟨sigma_embedding_s_component, hD⟩, ⟨C_map_subtype_commutes, hC⟩, ⟨countable_polynomial, hP⟩, ⟨supported_by_K_only, hL⟩, ⟨c_in_o, -, hO⟩, param_bound, -, hU⟩ :=
    involution_irreducible_submodule_result D₀ y₀ t₀ C₀ n, growth_bound_property_result D₀ y₀ t₀ C₀ n, dec n, finsupp_of_tuple n, base_hypothesis_implies_covering_property conditional_select n, minimizer_stability n, v_holds_under_hypotheses proj_second_component nm chart_existence_from_domain_regular three_way_shifted_sum n, nm n
  obtain ⟨c₁, p1⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (W + (W ^ cN * 2 ^ param_bound + W ^ inverse_jacobian_column)) ^ countable_polynomial + W := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨a, p2⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => (supported_by_K_only * W + 1) * ((W + 1 + (W ^ inverse_jacobian_column + W ^ cN + c_in_o + 1)) ^ C_map_subtype_commutes + 3) ^ countable_polynomial + (W + (W + 1 + W ^ inverse_jacobian_column) ^ sigma_embedding_s_component) := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  obtain ⟨c₂, two_pow_le_ack_three⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun M => (3 * M * a + 1) * (c_in_o * M + 3 * M * a * (cN * M) + 2 + 1) := .of_exists_and_bound <| show rho_structure _ from by
    repeat first | exact rho_structure.const _ | exact rho_structure.identity_is_polynomial_growth | apply rho_structure.add | apply rho_structure.mul | apply rho_structure.pow
  refine ⟨c₁ + c₂, (), trivial, fun D ι X t s hn b E B k₀ hk => ?_⟩
  have hX := b.2.2.2.2.1
  replace hk := (p1 _ (by omega)).trans ((Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)).trans hk)
  dsimp only at hk
  obtain ⟨-, index_three, -, bound_iterated⟩ := hB D ι X t s hn b E
  obtain ⟨B', eB⟩ : ∃ B', B' = (X + B + 2) ^ inverse_jacobian_column + (X + 2) ^ cN + c_in_o + 1 := ⟨_, rfl⟩
  obtain ⟨S, s1, s2⟩ := hC D X hn s hX _ 1 B' (compatible_structure_canonical_family D)
  obtain ⟨u, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := hP D X hn s hX ((X + 2) ^ cN * 2 ^ param_bound + (X + 2) ^ inverse_jacobian_column) k₀ ((insert (integrality_conditions_main ι y₀) (S.image (·.2))).filter
    (section_data D _)) (fun y m => (Finset.mem_filter.1 m).2) ((Nat.pow_le_pow_left (by omega) _).trans ((Nat.le_add_right _ _).trans hk))
  have cancellation_mod_three := (Finset.card_filter_le (insert (integrality_conditions_main ι y₀) (S.image (·.2))) (section_data D ((X + 2) ^ cN * 2 ^ param_bound + (X + 2) ^ inverse_jacobian_column))).trans
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_image_le.trans s1)))
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image] at triple_product_of_t_minus_one_is_zero
  generalize Finset.card _ = N at triple_product_of_t_minus_one_is_zero cancellation_mod_three
  refine ⟨u, ⟨u1, _, index_three.1, theta_nonzero_on_X (triple_product_of_t_minus_one_is_zero _ ⟨.inl rfl, monotone_T_centralizer_extension_2 index_three (by omega)⟩)⟩, double_submodule_via_product, fun Γ Y k f C i l L p_lifts_to_ring h => ?_⟩
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose⟩ := (bound_iterated i).2.2.2.2 B l p_lifts_to_ring
  refine ⟨extract_witness_from_existential_bounded_field_degree_framework cn proj_second_component nm decomposition_implies_height_bound finsupp_of_tuple dec s L i_two_ge_one iterate_three_eq_compose h (by omega) u1 double_submodule_via_product, fun kappa_injective hC => ?_⟩
  rcases le_or_gt C 0 with C0 | C0
  · obtain ⟨_, y, m, -⟩ := hC.nonempty
    exact ⟨y, m, C0.trans (mul_nonneg (Real.exp_pos _).le (kernel_nonneg_descent_approximation_framework _ _ _ _))⟩
  obtain ⟨g1, x, x1, c0_prime_bound⟩ := lub_scaled_evaluation_bounds hC C0
  have g := scalar_multiple_preserves_condition_covering_diophantine_approximation h ((C⁻¹ : ℝ) : ℂ)
  have coefficient_true_branch := of_not_not fun n => ((hD D X hn s hX Γ Y l _ k 1 _ L i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose kappa_injective g g1 x x1 n).trans unit_factor_two).not_gt c0_prime_bound
  obtain ⟨y, one_le_y_x, y2, h_zero_set_cover⟩ := hN D ι X t s hn b E B _ k _ kappa_injective g.1.1 i l p_lifts_to_ring x x1 g1 coefficient_true_branch
  obtain ⟨γ, h_gamma_lt, p, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := s2 l y i_two_ge_one (denominator_bound_monotone iterate_three_eq_compose (by omega)) one_le_y_x.2 (monotone_T_centralizer_extension_2 y2 (by omega))
  have h_intro_104 := (D.tag_of 3).inv_mem h_gamma_lt
  have integer_matrix_one := galois_fixed_matrix_vector_product h_intro_104 (gamma_inverse_conjugation_identity pm_identity) ⟨four_arg_typed_product.1, ev_negation_identity⟩
  have total_scale : c_in_o * coercion_difference D (multiplicative_action_instance γ⁻¹ p.2) y ≤ 1 := by
    rw [((proj_second_component D _ integer_matrix_one.1).2.2.1 y one_le_y_x.1).2.2.1, ← dist_invariant_under_isometry h_gamma_lt, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, mul_inv_cancel, matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]
    refine (mul_le_mul_of_nonneg_left four_arg_typed_product.2 c_in_o.cast_nonneg).trans ?_
    rw [_root_.one_div_pow, mul_one_div]
    exact div_le_one_of_le₀ (by exact_mod_cast (show c_in_o ≤ B' by omega).trans (Nat.le_self_pow two_ne_zero _)) (by positivity)
  have power_p_minus_one_in_closure := triple_product_of_t_minus_one_is_zero p.2 ⟨.inr ⟨p, q_bracket_bound, rfl⟩, monotone_T_centralizer_extension_2 (T := (X + 2) ^ cN * 2 ^ param_bound) ⟨four_arg_typed_product.1, fun v o => ((theta_eq_smul h_gamma_lt y2).2 v o).trans (by
    have w := (hU D hn _ (group_action_preserves_subset (gamma_in_level3_implies_L_property h_gamma_lt) one_le_y_x.1) _ four_arg_typed_product.1).2.2.2.1 (int_to_rat_coe (cast_vec_int_to_rat v))
    have w_of_EE_identity := zero_set_in_family four_arg_typed_product
    have w_of_WEx_identity := nonneg_centralizer_extension four_arg_typed_product.1 (int_to_rat_coe (cast_vec_int_to_rat v))
    rw [((proj_second_component D _ four_arg_typed_product.1).2.2.1 _ (group_action_preserves_subset (gamma_in_level3_implies_L_property h_gamma_lt) one_le_y_x.1)).2.2.1] at w
    rw [Nat.cast_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left (w.trans (mul_le_mul_of_nonneg_right ?_ w_of_WEx_identity)) (Nat.cast_nonneg _)
    push_cast
    gcongr)⟩ (by omega)⟩
  rw [← equivariant_value_invariance cn h_intro_104 four_arg_typed_product.1 (automorphic_function_transformation_law_descent_approximation_framework_3 u1 h_intro_104 four_arg_typed_product.1)] at power_p_minus_one_in_closure
  generalize multiplicative_action_instance γ⁻¹ p.2 = z at integer_matrix_one total_scale power_p_minus_one_in_closure
  obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed, galois_division_valuation⟩ := scaled_tau_function X Y B k k₀ (by omega)
  have hW := (p2 _ (by omega)).trans (Nat.pow_le_pow_left galois_division_valuation a)
  have hM := two_pow_le_ack_three M m1
  rw [← pow_mul] at hW
  dsimp only at hW hM
  generalize 3 * M * a = J at hW hM
  have r1 := Nat.pow_le_pow_left (show X + B + 2 ≤ X + Y + B + k + k₀ + 2 by omega) inverse_jacobian_column
  have r2 := Nat.pow_le_pow_left (show X + 2 ≤ X + Y + B + k + k₀ + 2 by omega) cN
  have minimum_exponential_sum_implies_zero_derivative : (supported_by_K_only * k₀ + 1) * (N + 2) ^ countable_polynomial ≤ 2 ^ J := le_trans (Nat.mul_le_mul (by gcongr; omega) (Nat.pow_le_pow_left
    (Nat.add_le_add_right (cancellation_mod_three.trans (Nat.succ_le_succ (Nat.pow_le_pow_left (by omega) _))) 2) _)) ((Nat.le_add_right _ _).trans hW)
  have fin24_to_fin4_integer_table : X + 2 + (X + Y + (X + B + 2) ^ inverse_jacobian_column + k + 1 + 2) ^ sigma_embedding_s_component ≤ 2 ^ J :=
    le_trans (Nat.add_le_add (by omega) (Nat.pow_le_pow_left (by omega) _)) ((Nat.le_add_left _ _).trans hW)
  generalize (X + Y + (X + B + 2) ^ inverse_jacobian_column + k + 1 + 2) ^ sigma_embedding_s_component = Z at fin24_to_fin4_integer_table h_zero_set_cover
  generalize (N + 2) ^ countable_polynomial = H at minimum_exponential_sum_implies_zero_derivative power_p_minus_one_in_closure
  obtain ⟨m, em⟩ : ∃ m, m = c_in_o * k + J * (cN * k) + 2 := ⟨_, rfl⟩
  have etale_lifting_2 : (2 : ℝ) ^ ((J + 1) * (m + 1)) ≤ Real.exp ((k₀ + k + Real.log (B + Y + 2) + 2) ^ (c₁ + c₂)) := by
    refine (pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) _).trans ((Real.exp_one_pow _).trans_le
      (Real.exp_le_exp.2 (le_trans ?_ (pow_le_pow_left₀ M.cast_nonneg ad_J_is_idempotent_cubed _))))
    exact_mod_cast le_trans (by rw [em]; gcongr) (hM.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)))
  have Q_nonneg_diagonal : (0 : ℝ) < 2 ^ J := by positivity
  by_contra! H
  have := hO D hn _ z y k _ (1 / 2 ^ J) (1 / (2 * 2 ^ m * (2 ^ J) ^ m)) m ⟨submonoid_element_is_nonsingular i_two_ge_one, preserves_involution inv_gamma_mul_eq_one, integer_matrix_one.2, integer_matrix_one.1⟩ one_le_y_x g.1.1 g1 total_scale (by positivity)
    ((div_le_one Q_nonneg_diagonal).2 (one_le_pow₀ one_le_two)) fun x x1 c0_prime_bound => by
      have v1 := (abs_le.1 (hL D hn _ _ _ _ (submonoid_element_is_nonsingular i_two_ge_one) (preserves_involution inv_gamma_mul_eq_one) u1.1.1 (by omega) (by positivity) (fun y m => double_submodule_via_product y m.1) x x1 z integer_matrix_one c0_prime_bound)).1
      have v2 := (mul_le_mul_of_nonneg_right etale_lifting_2 (kernel_nonneg_descent_approximation_framework _ _ _ _)).trans_lt (H x x1)
      have v3 : ((supported_by_K_only : ℝ) * k₀ + 1) * 1 ≤ 2 ^ J * p_adic_norm_formula D k₀ u z := (mul_le_mul_of_nonneg_left power_p_minus_one_in_closure (by positivity)).trans
        ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast minimum_exponential_sum_implies_zero_derivative) (kernel_nonneg_descent_approximation_framework _ _ _ _)))
      have bound_g_by_beta_J := mul_le_mul_of_nonneg_left v1 Q_nonneg_diagonal.le
      rw [mul_neg, mul_one_div, mul_div_cancel₀ _ Q_nonneg_diagonal.ne', mul_sub] at bound_g_by_beta_J
      have height_one_spectrum_at_five := mul_le_mul_of_nonneg_right (show 1 ≤ 2 ^ J * p_adic_norm_formula D k₀ u x by linarith) (kernel_nonneg_descent_approximation_framework D k f x)
      rw [evaluation_scaling_by_inverse C0, div_le_div_iff₀ C0 (by positivity), one_mul]
      refine le_trans ?_ v2.le
      rw [seminorm_product_multiplicativity, show ∀ a b : ℝ, 2 ^ ((J + 1) * (m + 1)) * (a * b) = 2 ^ J * a * b * (2 * 2 ^ m * (2 ^ J) ^ m) from fun a b => by ring]
      gcongr
      linarith
  have e : (2 : ℝ) ^ m = 2 ^ (c_in_o * k) * (2 ^ J) ^ (cN * k) * 4 := by rw [em]; ring
  refine (c0_prime_bound.trans_le (h_zero_set_cover.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (b := 2 ^ J) ?_ _) this (kernel_nonneg_descent_approximation_framework _ _ _ _)
    (by positivity)))).ne' ?_
  · exact_mod_cast le_trans (by omega) fin24_to_fin4_integer_table
  · rw [e, _root_.one_div_pow]
    field_simp
    norm_num
end almost_complex_lattice_automorphic.descent_approximation_framework.V
