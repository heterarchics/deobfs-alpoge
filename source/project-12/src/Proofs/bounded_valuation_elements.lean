import Proofs.padic_approximation_core

noncomputable section
namespace bounded_height_framework.valuation_derivation_core.poly_degree_bound_structure
open bounded_height_framework.derivation_valuation_complex

variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [approximation_class_valuation_derivation_core K t]
local notation "T" => twentieth_root_of_J K t
variable {C : descent_data_structure_valuation_derivation_core_2 K t} {μ π a δ s w b c r n Q : unit_ball_subring_valuation_derivation_core K t} (N : poly_degree_bound_structure C μ π a δ s w b c r n Q)
include N

theorem main_result_special_solution {j₀ : unit_ball_subring_valuation_derivation_core K t} (c₀ : element_in_image_of_embedding j₀) (h₀ : cross_pair_norm (C.p - j₀ * C.x * C.z) ≤ cross_pair_norm (μ ^ 2)) : ∃ e k l g L : unit_ball_subring_valuation_derivation_core K t,
    element_in_image_of_embedding e ∧ element_in_image_of_embedding k ∧ element_in_image_of_embedding l ∧
    s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g ∧ cross_pair_norm L ≤ max (cross_pair_norm (μ ^ 2)) (cross_pair_norm ((π ^ 2) ^ 2 * μ)) ∧
    cross_pair_norm (g ^ 2) ≤ cross_pair_norm L ∧ cross_pair_norm (e ^ 2 + μ) ≤ cross_pair_norm L ∧ cross_pair_norm (μ * π ^ 2 + e ^ 3) ≤ cross_pair_norm L := by
  have := N.log2_color_count; have := N.full_step_window_sub; have := N.dynamical_system; have := N.option_indexed_sequence; have := N.cc; have := N.tuple_x; have := N.h_homogeneous_dynamics; have q_is_unit := N.q_is_unit
  have := N.ga; have := N.exists_renaming_subgroup_2; have := C.nested_aeval_evaluation_map; have := C.degree_shifted_map; have := C.gp
  have hμ := N.hμ
  have hE : cross_pair_norm (s ^ 2 + T + π ^ 2 * s) < 1 := (congrArg cross_pair_norm (by ring)).trans_lt (valuation_add_lt_max (valuation_add_lt_max N.hs
    ((valuation_mul_le_left 2 T).trans_lt (by rw [C.norm_of_two_eq_half]; norm_num))) ((valuation_mul_le_left π (π * s)).trans_lt N.hπ))
  obtain ⟨e, k, l, ce, pair_eliminate, cl, ne, noetherian_implies_factorization_opaque, coordinate_cell, ho⟩ := C.three_function_approximation (k := 2) (f' := T ^ 2) (f'' := 1) (g := s ^ 2 + T + π ^ 2 * s) q_is_unit
    (by gg) (by gg) (fun R v x hx y hy z hz h => by
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at h
      obtain ⟨h1, h2, h3⟩ := valuation_structure_valuation_derivation_core.G_C_linear_independence (R.theta_diff_in_valuation_subring v) (N.int_to_zmod_reduction R v) (pow_mem hx 2) (pow_mem hy 2) (pow_mem hz 2) (by
        c2 (R.G v).two, (x * R.ρ v Q + y * R.T v ^ 2 + z) * h + x ^ 2 * N.rho_Q_squared_formula R v)
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩) (by gg)
  replace ne := ne.trans_lt hE
  replace noetherian_implies_factorization_opaque := noetherian_implies_factorization_opaque.trans_lt hE
  replace coordinate_cell := coordinate_cell.trans_lt hE
  obtain ⟨g, hg⟩ : ∃ g, s ^ 2 + T + π ^ 2 * s - (e * Q + k * T ^ 2 + l * 1) = g := ⟨_, rfl⟩
  have energy_function_graded_submodule_complex_bounds : mem_gauss_valuation_set 2 g := by rw [← hg]; gg
  have term_neg_x : cross_pair_norm g < 1 := hg ▸ valuation_sub_lt_max hE (valuation_add_lt_max (valuation_add_lt_max ((valuation_mul_le_left _ _).trans_lt ne) ((valuation_mul_le_left _ _).trans_lt noetherian_implies_factorization_opaque))
    ((valuation_mul_le_left _ _).trans_lt coordinate_cell))
  have sp : ∀ {x : unit_ball_subring_valuation_derivation_core K t} (m : ℕ), cross_pair_norm x < 1 → cross_pair_norm (x ^ (m + 1)) < 1 := fun m h =>
    (congrArg cross_pair_norm (pow_succ _ m)).trans_lt ((valuation_mul_le_right_valuation_derivation_core _ _).trans_lt h)
  obtain ⟨L1, -, e1⟩ := exists_unit_with_max_valuation (g ^ 2) (e ^ 2 + μ)
  obtain ⟨L2, -, e2⟩ := exists_unit_with_max_valuation (k ^ 2 + l ^ 2 + (w + c) ^ 4 + μ * (k + l)) (μ * π ^ 2 + e ^ 3)
  obtain ⟨L, supported_by_K_only, eL⟩ := exists_unit_with_max_valuation L1 L2
  rw [e1, e2] at eL
  have g23_has_valuation_one := ((le_max_left _ _).trans (le_max_left _ _)).trans eL.ge
  have product_le_exponential := ((le_max_right _ _).trans (le_max_left _ _)).trans eL.ge
  have card_le_two_pow_threshold := ((le_max_left _ _).trans (le_max_right _ _)).trans eL.ge
  have complex_expression_le_bound := ((le_max_right _ _).trans (le_max_right _ _)).trans eL.ge
  refine ⟨e, k, l, g, L, ce, pair_eliminate, cl, hg, le_of_not_gt fun hL => ?_, g23_has_valuation_one, product_le_exponential, complex_expression_le_bound⟩
  have place_ideal : cross_pair_norm L < 1 := eL.trans_lt (max_lt (max_lt (sp 1 term_neg_x) (valuation_add_lt_max (sp 1 ne) hμ)) (max_lt
    (valuation_add_lt_max (valuation_add_lt_max (valuation_add_lt_max (sp 1 noetherian_implies_factorization_opaque) (sp 1 coordinate_cell)) (sp 3 N.small)) ((valuation_mul_le_left _ _).trans_lt hμ))
    (valuation_add_lt_max ((valuation_mul_le_left _ _).trans_lt hμ) (sp 2 ne))))
  obtain ⟨y, cayley_transform_cayley_transform_exponential, rfl⟩ := supported_by_K_only.H_sq_root two_pos
  have hn := N.hn.trans_lt hL
  obtain ⟨m1, max_val_second_pair⟩ := max_lt_iff.1 hL
  have p0 := (norm_nonneg_valuation_derivation_core _).trans_lt m1
  have residual_vector := ne_zero_of_norm_pos p0
  have ny : cross_pair_norm y < 1 := (square_order_strict_monotone (g := 1) (by rwa [one_pow, norm_of_one])).trans_eq norm_of_one
  obtain ⟨G, rfl, -, h_remainder_4⟩ := cayley_transform_cayley_transform_exponential.factor_unit_valuation_le (norm_le_of_pow_norm_le two_ne_zero g23_has_valuation_one)
  replace energy_function_graded_submodule_complex_bounds := h_remainder_4 2 energy_function_graded_submodule_complex_bounds
  obtain ⟨i, h4, ci, -⟩ := supported_by_K_only.factor_unit_valuation_le product_le_exponential
  obtain ⟨j, h5, multilinear_expansion_multilinear_expansion_and_weighted_bounds_2, -⟩ := supported_by_K_only.factor_unit_valuation_le card_le_two_pow_threshold
  obtain ⟨x, hx, complex_structure_from_tree, -⟩ := supported_by_K_only.factor_unit_valuation_le complex_expression_le_bound
  replace ci := ci (by cn)
  replace multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 := multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 (by cn)
  replace complex_structure_from_tree := complex_structure_from_tree (by cn)
  obtain ⟨S, hS⟩ : ∃ S, S = i * T ^ 4 * (1 + T) ^ 2 + j * T ^ 5 + x * s * T ^ 3 * (1 + T) ^ 3 + (1 + T) ^ 4 * G ^ 2 * T :=
    ⟨_, rfl⟩
  obtain ⟨y₀, y₁, g₀, g₁, hW, he⟩ : ∃ y₀ y₁, mem_gauss_valuation_set 3 y₀ ∧ mem_gauss_valuation_set 3 y₁ ∧
      cross_pair_norm (Q ^ 4 * C.p - y ^ 2 * (j₀ * S) - T ^ 7 * y₀ - y₁) < cross_pair_norm (y ^ 2) ∧ cross_pair_norm (e ^ 4) < cross_pair_norm (y ^ 2) := by
    obtain ⟨B, _, ψ, hψ⟩ := ramsey_all_set_countable (K := K) (t := t) p0
    have f := fun {z : unit_ball_subring_valuation_derivation_core K t} (h : cross_pair_norm z < 1) => (hψ _).2 (supported_by_K_only.lower_tail_sup residual_vector h)
    have g1 := f N.hπ
    have g2 := f ne
    have unit_valuation_of_u3 := f noetherian_implies_factorization_opaque
    have analytic_zeta_polynomial_dependence_result := f coordinate_cell
    have integer_null_vector_existence_result := f N.small
    have auxiliary_lie_divisor_coefficient_bound := f ny
    have main_hypotheses_implication_lie_lattice_entry_bounds := (hψ _).2 (norm_mul_lt_sq_of_lt_le (square_order_strict_monotone m1) le_rfl)
    have secondary_hypotheses_implication := (hψ _).2 m1
    have esymm_small_valuation_identity_gaussian_sum_period_domain := (hψ _).2 (norm_mul_lt_sq_of_lt_le (square_order_strict_monotone m1) (square_order_strict_monotone hn).le)
    have g_ge_ten := (hψ _).2 hn
    have ad_level_one_maps_to_level_two := (hψ _).2 max_val_second_pair
    have h_renaming_exists_3 := (hψ _).2 (h₀.trans_lt m1)
    have a0 := congrArg ψ N.two
    have a1 := congrArg ψ N.hQ
    have a2 := congrArg ψ hg
    have a3 := congrArg ψ N.hr
    have a_le_t_minus_invR_times_J_with_Q := congrArg ψ h4
    have ackermann_bound_by_A := congrArg ψ h5
    have iterate_ack_four_le_ack_six := congrArg ψ hx
    have a7 := congrArg ψ N.ha
    have iterated_ackermann_bound_galois_descent_iterated_bounds := congrArg ψ N.hd
    have a_9_le_g_r := congrArg ψ (congrArg₂ (· * ·) N.hx N.hz)
    refine ⟨j₀ * (1 + π ^ 4 * (s ^ 2 + π ^ 2 * r ^ 2 + (w + c) ^ 2) + k ^ 2 * T * (C.x * C.z) +
      e ^ 2 * ((w + c) ^ 2 + s ^ 2) + μ * π ^ 2 * Q + μ * k + μ * a + μ + μ * π ^ 2 * b),
      j₀ * (T ^ 3 + π ^ 4 * T * s ^ 2 + l ^ 2 * (C.x * C.z) + e ^ 2 * ((w + c) ^ 2 * T ^ 3 + T * s ^ 2) + μ * l * T ^ 3 +
      T ^ 2 * μ * (a + π ^ 2 * δ) + μ * (1 + π ^ 2 * w) * T ^ 3), by gg, by gg, ?_⟩
    rw [← hψ, ← hψ, hS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 unit_valuation_of_u3 analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result auxiliary_lie_divisor_coefficient_bound main_hypotheses_implication_lie_lattice_entry_bounds secondary_hypotheses_implication esymm_small_valuation_identity_gaussian_sum_period_domain g_ge_ten ad_level_one_maps_to_level_two h_renaming_exists_3 a0 a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds a_9_le_g_r ⊢
    have two : (2 : B) = 0 := by linear_combination a0 + ψ μ ^ 2 * ψ π ^ 16 * secondary_hypotheses_implication
    refine ⟨?_, by linear_combination (ψ e ^ 2 - ψ μ) * a_le_t_minus_invR_times_J_with_Q + ψ e * ψ i * g2 - ψ y * ψ i * main_hypotheses_implication_lie_lattice_entry_bounds + secondary_hypotheses_implication⟩
    linear_combination ψ j₀ * char_two_polynomial_identity_Q4N two a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six a7 iterated_ackermann_bound_galois_descent_iterated_bounds rfl a_9_le_g_r g1 unit_valuation_of_u3 analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result auxiliary_lie_divisor_coefficient_bound main_hypotheses_implication_lie_lattice_entry_bounds secondary_hypotheses_implication esymm_small_valuation_identity_gaussian_sum_period_domain g_ge_ten ad_level_one_maps_to_level_two + ψ Q ^ 4 * h_renaming_exists_3
  obtain ⟨u, u', unit_determinant_in_group, h_int_div_coe_div, e2⟩ := N.exists_pair_decomposition (S := G ^ 4 * C.p) (y := k ^ 4 * T * C.p + e ^ 4 * y₀)
    (y' := l ^ 4 * C.p + e ^ 4 * y₁) supported_by_K_only m1 max_val_second_pair (by gg) (by gg) (by
      obtain ⟨B, _, ψ, hψ⟩ := ramsey_all_set_countable (K := K) (t := t) (norm_pos_of_ne_zero_valuation_derivation_core (pow_ne_zero 2 residual_vector))
      have g1 := (hψ _).2 (norm_mul_lt_sq_of_lt_le he (valuation_add_le_max_valuation_derivation_core_2 hW.le (valuation_mul_le_left (y ^ 2) (j₀ * S))))
      have g2 := (hψ _).2 (norm_mul_lt_sq_of_lt_le m1 m1.le)
      have a0 := congrArg ψ N.two
      rw [← hψ, show s ^ 2 + T + π ^ 2 * s = e * Q + k * T ^ 2 + l + y * G by linear_combination hg]
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at g1 g2 a0 ⊢
      have two : (2 : B) = 0 := by linear_combination a0 + ψ π ^ 16 * g2
      c2 two, g1)
  obtain ⟨R, ⟨o, main_composite_vanishing_transfer, hs, hG, hu, hu'⟩, z, z', hz, hz', e1⟩ := N.exists_lift_with_decomposition [(1, s), (2, G), (3, u), (3, u')]
    ⟨N.log2_color_count, energy_function_graded_submodule_complex_bounds, unit_determinant_in_group, h_int_div_coe_div⟩ supported_by_K_only m1 g₀ g₁ hW
  choose d hd ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication using fun v => valuation_structure_valuation_derivation_core.finset_inr_embedding (R.theta_diff_in_valuation_subring v) (N.int_to_zmod_reduction R v) (data_struct.case_analysis_map ci v) (data_struct.case_analysis_map multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 v) (data_struct.case_analysis_map complex_structure_from_tree v) (hs.1 v)
    (hG.1 v) (hz.1 v) (hz'.1 v) (hu.1 v) (hu'.1 v) (by
      have a1 := R.z (h₀.trans_lt (sp 1 hμ)) v
      have a2 := e1 v
      rw [hS] at a2
      simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2
      rw [N.rho_p_equals_T, N.rho_x_equals_T, N.rho_z_equals_one] at a1
      rwa [mul_right_cancel₀ (valuation_structure_valuation_derivation_core.t_ne_zero_lemma (R.theta_diff_in_valuation_subring v)) (show R.ρ v j₀ * R.T v = 1 * R.T v by linear_combination -a1),
        one_mul] at a2) (by
      have := e2 R v
      rwa [map_mul, map_pow, N.rho_p_equals_T] at this)
  have hG' : R.valuation_structure_valuation_core_properties 2 fun v => R.ρ v G := hG
  have hu1 : R.valuation_structure_valuation_core_properties 3 fun v => R.ρ v u := hu
  have h_good_func_transfer : R.valuation_structure_valuation_core_properties 1 fun v => R.T v := main_composite_vanishing_transfer
  have o' : R.valuation_structure_valuation_core_properties 0 fun _ => 1 := (data_struct.valuation_structure_valuation_core_properties.count_ones element_in_image_of_embedding.one_2).congr fun v => (map_one _).symm
  obtain ⟨d', cd, hd'⟩ := data_struct.existence_from_shifted_elements (j := 3) (k := 4) (y := fun v => R.T v ^ 2) o main_composite_vanishing_transfer hd 1 0 (by kernel_induced_distance o)
    (fun v d b => valuation_structure_valuation_derivation_core.valuation_t_squared_equals_one d b)
    (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => R.ρ v u + R.ρ v i ^ 2) (by kernel_induced_distance o) fun v => by c2 (R.G v).two, bounded_height_and_index_main_implication v)
    (data_struct.valuation_structure_valuation_core_properties.congr (y := fun v => R.ρ v G ^ 2 + R.ρ v i * (R.T v * (1 + R.T v) ^ 2) + R.ρ v j) (by kernel_induced_distance o)
      fun v => by c2 (R.G v).two, bounded_rational_projection_from_linear_map v)
  obtain ⟨d1, c1, f1⟩ := ci.H_sq_root two_pos
  obtain ⟨d2, s2_computable, f2⟩ := cd.H_sq_root two_pos
  obtain ⟨d3, matrix_divisibility_implies_subspace_preservation, parametric_hypotheses_imply_cardinality_bound⟩ := (cd.add multilinear_expansion_multilinear_expansion_and_weighted_bounds_2).H_sq_root two_pos
  have norm_squared_bound := ho y G d1 d2 d3 cayley_transform_cayley_transform_exponential (left_ne_zero_of_mul (pow_two y ▸ residual_vector)) hg c1 s2_computable matrix_divisibility_implies_subspace_preservation ((R.ker _).2 fun v => by
    have a1 := congrArg (R.ρ v) f1
    have a2 := congrArg (R.ρ v) f2
    have a3 := congrArg (R.ρ v) parametric_hypotheses_imply_cardinality_bound
    have a_le_t_minus_invR_times_J_with_Q := bounded_rational_projection_from_linear_map v
    rw [hd' v] at a_le_t_minus_invR_times_J_with_Q
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ⊢
    exact sub_eq_zero.2 ((R.G v).sq_eq_sq_implies_eq_quartic_decomposition_identities (by
      c2 (R.G v).two, a_le_t_minus_invR_times_J_with_Q + R.ρ v Q ^ 2 * a1 + R.T v ^ 4 * a2 + a3 + R.ρ v i * N.rho_Q_squared_formula R v)))
  have a_le_t_minus_invR_times_J_with_Q : R.ρ R.root G ^ 2 = _ := bounded_rational_projection_from_linear_map R.root
  rw [R.z norm_squared_bound, zero_pow two_ne_zero] at a_le_t_minus_invR_times_J_with_Q
  obtain ⟨derivation_pair_in_closure, total_scale, logHeight_ratio_bound_triple⟩ := valuation_structure_valuation_derivation_core.G_C_linear_independence (R.theta_diff_in_valuation_subring _) (N.int_to_zmod_reduction R _) (data_struct.case_analysis_map ci _) (hd _) (add_mem (hd _) (data_struct.case_analysis_map multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 _)) a_le_t_minus_invR_times_J_with_Q.symm
  rw [total_scale, zero_add] at logHeight_ratio_bound_triple
  refine (max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)).ne eL.symm
  · rw [mul_pow]; exact supported_by_K_only.lower_tail_sup residual_vector (sp 1 norm_squared_bound)
  · rw [h4]; exact supported_by_K_only.lower_tail_sup residual_vector (R.scale_selection_lt_one _ ci _ derivation_pair_in_closure)
  · rw [h5]; exact supported_by_K_only.lower_tail_sup residual_vector (R.scale_selection_lt_one _ multilinear_expansion_multilinear_expansion_and_weighted_bounds_2 _ logHeight_ratio_bound_triple)
  · rw [hx]; exact supported_by_K_only.lower_tail_sup residual_vector (R.scale_selection_lt_one _ complex_structure_from_tree _ (ratio_bilinear_derivation_difference R.root))

end bounded_height_framework.valuation_derivation_core.poly_degree_bound_structure
