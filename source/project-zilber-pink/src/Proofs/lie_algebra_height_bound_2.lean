import Proofs.bounded_growth_conditions
import Proofs.lie_subalgebra_bounds_2
import Proofs.weighted_valuation_heights
import Proofs.lie_algebra_height_bound
set_option autoImplicit false
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option pp.maxSteps 60
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x equivariance_condition_height_bounds_and_theta_series_approximation)
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem main_result_1_lie_algebra_height_and_submodule (lam_eq : approximation_growth_bounds.lie_algebra_divisibility_approximation_growth_bounds_2) : bilinear_form_shift_operator.lie_subalgebra_diophantine_bound_bilinear_form_shift_operator_2 :=
  have h := recursive_finset
  have c2 := h.edge_to_component h.hA1
  bilinear_form_shift_operator.lie_subalgebra_diophantine_bound_bilinear_form_shift_operator_3 h.valuation_compat_2 bilinear_form_shift_operator.Z.submodule_diophantine_bound_matrix_diophantine_approximation submodule_operations_diophantine_bound_gaussian_sum_period_domain lam_eq (h.implies_euclidean_plane h.symmetric_von_mangoldt h.hR1) (bilinear_form_shift_operator.trace_integrality_from_structure_preservation (bilinear_form_shift_operator.main_implication_chain_result_bilinear_form_shift_operator h.hA1 (h.implication_chain_4 h.hA1 (h.coeff_map_3 h.hA2)
    (h.chain_link h.hB1 h.etale_lifting_3 h.p_adic_instances h.integrality_adjoint_kernel) h.spectrum_map_comp_3 c2 (h.monotone_growth_cond h.valuation_compat_2 c2) h.lattice_domain_bound) (h.nonarch_absval_prop h.hA1 (h.ideal_to_etale h.homogeneous_ideal_mem)) (h.denom_clearing h.hA1)) h.symmetric_von_mangoldt)
    (bilinear_form_shift_operator.self_adjoint_projection_bound_bilinear_form_shift_operator_3 h.symmetric_von_mangoldt h.hR1)
theorem frame_result_1 (f : Frame) (lam_eq : approximation_growth_bounds.lie_algebra_divisibility_approximation_growth_bounds_2) : periodic_matrix_and_lattice_bound := by
  intro g M R₀ G
  have le_H_plus_one_times_pi := f.gram_det
  have field_descent_valuation_3 := f.field_descent_valuation_4
  have period_domain_gaussian_sum_triple_product := frame_implies_standard_rational_evaluation f
  have d0 := bilinear_form_shift_operator.zero_linear_map
  have d3 := bilinear_form_shift_operator.D.option_indexed_height_bound
  have g2 := pair_with_shift f.complexification_tensor_lift_2 f.symplectic_inverse bilinear_form_shift_operator.f_i_nonzero
  have eta2_over_eta3_cubed := eta2_over_eta3_cubed field_descent_valuation_3 f.lie_lattice_transfer period_domain_gaussian_sum_triple_product
  have main_hypotheses_implication_lie_lattice_entry_bounds := frame_implies_comprehensive_lie_solution f
  obtain ⟨hB₀, β⟩ := approximation_growth_bounds.graph_properties G
  obtain ⟨c, -, -, e_map_i_idempotent, c0, c_positive, B, -⟩ := approximation_growth_bounds.graph_spectral_bound G
  have hM := G.compatible_structure_canonical_family.1
  have g1 := conjugate_root_of_unity_exists f.aut_trans_group_action period_domain_gaussian_sum_triple_product (bilinear_form_shift_operator.connected_component_from_hypothesis_group_action_analytic_solution bilinear_form_shift_operator.index_type_main_holds) hM G.compatible_structure_canonical_family.2.1 B G.p_adic_main_theorem
  have integer_null_vector_existence_result := symplectic_matrix_entry_coefficient_bound g M R₀ G
  rw [← e_map_i_idempotent] at integer_null_vector_existence_result ⊢
  clear B
  obtain ⟨m, rfl⟩ := G.compatible_structure_canonical_family.2.1
  obtain ⟨κ, h_beta_le_iterate, existence_bound_lie_auxiliary⟩ := lie_algebra_growth_bound_from_invariant_and_analytic le_H_plus_one_times_pi (analytic_bound_hypothesis_convergence f.complexification_tensor_lift_2 le_H_plus_one_times_pi) g c c0 R₀ hB₀ β c_positive
  obtain ⟨a, beta_plus_one_le_iter, bounded_height_and_index_main_implication⟩ := main_result_1_lie_algebra_height_and_submodule lam_eq (fin_g_coproduct g) _ (hB₀.E 1) (approximation_growth_bounds.card_sigma_le_bound hB₀ β)
  rw [approximation_growth_bounds.E_add_cancel] at beta_plus_one_le_iter
  obtain ⟨c', eval_rename_sum_exists, c1, existence_bound_nat_param⟩ := transform_inverse_bound_unconditional g c c0 R₀ hB₀ β c_positive
  obtain ⟨C, inverse_twelve_k_sq⟩ : ∃ C : ℝ, C = approximation_growth_bounds.E 4 R₀ := ⟨_, rfl⟩
  obtain ⟨n, h_a_le_t, hn⟩ : ∃ n : ℕ, n ≤ approximation_growth_bounds.E 5 R₀ ∧ |C| + 1 / c' ≤ n := ⟨approximation_growth_bounds.E 4 R₀ + approximation_growth_bounds.E 2 R₀,
    approximation_growth_bounds.approximate_function (k := 4) hB₀ ((approximation_growth_bounds.Le.le_of_le_R le_rfl).add (approximation_growth_bounds.Le.le_transitive_in_level le_rfl (by decide))), by
      rw [inverse_twelve_k_sq, Nat.abs_cast, one_div, Nat.cast_add]; exact add_le_add le_rfl eval_rename_sum_exists⟩
  rw [← inverse_twelve_k_sq] at integer_null_vector_existence_result
  obtain ⟨e, k_le_bound, he⟩ := prime_property_type.exp_action_on_X (k := 13) hB₀ (f := fun x => n * x ^ 2 + g * (n + n * x ^ 2) + (x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2) ^ a +
    ((x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ) (by repeat' first | (with_reducible first | exact theta_series_lie_algebra.prime_property_type.identity_is_polynomial_growth | apply theta_series_lie_algebra.prime_property_type.const | apply theta_series_lie_algebra.prime_property_type.add | apply theta_series_lie_algebra.prime_property_type.mul | apply theta_series_lie_algebra.prime_property_type.pow) | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))
  refine ⟨2 * e, (approximation_growth_bounds.approximate_function (k := 14) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), ?_⟩
  clear β c_positive h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists h_a_le_t k_le_bound hB₀ inverse_twelve_k_sq e_map_i_idempotent G
  intro τ k η hr hk hh
  have left_kernel_of_one_minus_eps := integer_null_vector_existence_result τ k η hr hk hh
  obtain ⟨eta_pos, s, s0, hs⟩ := hh
  obtain ⟨𝔩, hl⟩ := (main_hypotheses_implication_lie_lattice_entry_bounds g τ hk.1).2.2.1
  obtain ⟨q, hq⟩ := (le_H_plus_one_times_pi g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨T, val⟩ := (period_domain_gaussian_sum_triple_product g).2 τ hk.1
  have := hk.2.1
  have m0 : 0 < m := by omega
  have hI : I ∈ k := exp_power_rule m0 ▸ pow_mem hk.2.2.1 _
  have D := d3 _ _ _ _ g k η ((d0 _ _ _ _ s s0).1 T) ((d0 _ _ (-cast_to_complex τ) _ s s0).2.1 g (two_pow_d_le_D g τ hk.1)) hI eta_pos (fun c => by
    have : (s • gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) (bilinear_form_shift_operator.unit_factor_two c) = s * rational_theta_series (4 * m) τ fun i => ⟨c i * (2 * m), by
        have := (c i).2
        nlinarith⟩ := by
      rw [rational_theta_series, ← val, Pi.smul_apply, smul_eq_mul]
      congr 2
      ext i
      have : (m : ℝ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [bilinear_form_shift_operator.unit_factor_two]
      push_cast
      field_simp
      ring
    rw [this]
    exact hs _)
  have t0 : (2 : ℂ) ^ g ≠ 0 := pow_ne_zero _ two_ne_zero
  have h_finrank_nonneg_2 : (0 : ℝ) ≤ Module.finrank ℚ k := Nat.cast_nonneg _
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η + 1 := by positivity
  obtain ⟨S, N, hN, bN⟩ := bounded_height_and_index_main_implication _ _ _ k _ (|C| * ((Module.finrank ℚ k + 1) * η + 1)) 𝔩 q
    ((d0 _ _ _ _ _ t0).1 ((d0 _ _ _ _ s s0).1 T)) D (period_domain_gaussian_sum_triple_product g).1 (by positivity)
    (fun i j => by
      rw [Matrix.neg_apply, abs_neg]
      exact (left_kernel_of_one_minus_eps i j).trans (mul_le_mul_of_nonneg_right (le_abs_self C) x0))
    (fun A hA => ((field_descent_valuation_3 g 𝔩 τ).2 hl.1).2.1 A hA)
    (fun x hx 𝔪 h => sInf_le (s := {𝔥 : Lie g | cast_to_complex τ ∈ real_span_lie 𝔥}) (neg_mem_iff.1 h) (hl.2.1 hx)) hq
    ((d0 _ _ (-cast_to_complex τ) _ _ t0).2.2 _ _ ((d0 _ _ (-cast_to_complex τ) _ s s0).2.2 _ _ fun σ hσ N triangular_action_conditions => by
      obtain ⟨u, mk, h4⟩ := g1 τ k σ hk hσ
      have dvd_map : (N : ℤ) ∣ ((2 * N ^ 2 : ℕ) : ℤ) := ⟨2 * N, by push_cast; ring⟩
      refine ⟨_, (eta2_over_eta3_cubed g σ τ u N mk triangular_action_conditions).1, fun ψ h i j => dvd_map.trans (g2 g σ τ u mk h4 _ (by positivity) ψ h i j),
        fun x hx => ?_⟩
      exact ((eta2_over_eta3_cubed g σ τ u _ mk (by positivity)).2 𝔩 hl x hx).imp fun y h => ⟨h.1, fun i j => dvd_map.trans (h.2 i j)⟩))
  replace he := (he (Module.finrank ℚ k + η + 1) (by positivity)).trans (pow_le_pow_of_le_pow (by positivity)
    (show _ ≤ (Module.finrank ℚ k + η + 2) ^ 2 by nlinarith) e)
  have combined_left_adjustment := Nat.le_ceil (Module.finrank ℚ k + η + 1)
  push_cast at he
  generalize (⌈Module.finrank ℚ k + η + 1⌉₊ : ℝ) = x at he combined_left_adjustment
  have x1 : 0 ≤ x := by linarith
  have i0 : 0 < 1 / c' := by positivity
  have bound_iterated : |C| * ((Module.finrank ℚ k + 1) * η + 1) ≤ n * x ^ 2 :=
    mul_le_mul (by linarith) (by nlinarith) x0 (Nat.cast_nonneg _)
  have k_leq_R_bound := pow_le_pow_left₀ (by positivity) (show Module.finrank ℚ k + (η + g + Fintype.card (fin_g_coproduct g)) +
    |C| * ((Module.finrank ℚ k + 1) * η + 1) + 2 ≤ x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2 by linarith) a
  have card_le_two_pow_T := pow_le_pow_left₀ (by positivity) (add_le_add_left (bN.trans k_leq_R_bound) 2) κ
  replace left_kernel_of_one_minus_eps := fun i j => (left_kernel_of_one_minus_eps i j).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) x0).trans bound_iterated)
  have block_matrix_assembly : sum_of_diagonal_imaginary_parts τ ≤ g * (n + n * x ^ 2) := (Finset.sum_le_card_nsmul _ _ (n + n * x ^ 2) fun i _ => by
    have h : |cast_to_complex τ (.inl i) (.inr i) + (τ i i).im| ≤ 1 / c' := (le_div_iff₀' c1).2 ((existence_bound_nat_param τ hr).2 (.inl i) (.inr i))
    linarith [(abs_le.1 h).2, (abs_le.1 (left_kernel_of_one_minus_eps (.inl i) (.inr i))).1, abs_nonneg C]).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have p1 : 0 ≤ n * x ^ 2 := by positivity
  have p2 : 0 ≤ g * (n + n * x ^ 2) := by positivity
  have two_pow_le_ack_three : 0 ≤ (x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2) ^ a := by positivity
  have pow_four_le_two_pow : 0 ≤ ((x + (g + Fintype.card (fin_g_coproduct g)) + n * x ^ 2 + 2) ^ a + 2) ^ κ := by positivity
  exact ⟨fun i j => by linarith [left_kernel_of_one_minus_eps i j], by linarith, monotone_in_Y_bound S (by linarith), 𝔩, hl,
    monotone_in_Y_bound ((existence_bound_lie_auxiliary 𝔩 τ hl.1.1).1 N hr hN) (by linarith)⟩
theorem existence_of_special_element_lie_algebra_height_and_submodule (a_le_t_minus_invR_times_J_with_Q : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (choice_q_H_pi_bound : symplectic_action_axiom) (d : standard_and_rational_evaluation) {g M : ℕ} (h_mu_property : derivation_eval_structure.hypothesis_structure_nonzero_weights g M) : ∀ (τ : triplet_structure g) k σ, monotone_predicate_le M k τ →
    symplectic_structure k σ → ∃ u, is_Galois_equivariant_pair σ τ τ u ∧ approx_mod_integer (2 * M) (u (2 * M)) 1 := by
  have c2 := bilinear_form_shift_operator.connected_component_from_hypothesis_group_action_analytic_solution bilinear_form_shift_operator.index_type_main_holds
  obtain ⟨_, 𝒯, ⟨hM, galois_division_valuation, -⟩, -, B, -, a1⟩ := h_mu_property
  intro τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast primitive_root_exp_one_over_n (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (root_of_unity_in_k hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), ex_power_rule_gaussian_sum_period_domain] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : matrix_quadratic_form_bounds.approx_mod_integer (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, kappa_witness, h⟩ := mk.val
  replace h : ∀ c, σ (rational_theta_series M τ c) = κ * rational_theta_series M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [one_zero_id] at p
    rw [gauss_sum_nat_to_lattice_scaling d hk.1, gauss_sum_nat_to_lattice_scaling d mk.tgt, ← gauss_sum_rational_to_lattice_scaling d hk.1, h M _ (by positivity) dvd_rfl, gauss_sum_rational_to_lattice_scaling d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := bilinear_form_shift_operator.equiv_mod_iff_map_eq.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, bilinear_form_shift_operator.truncated_composition_in_kernel, bilinear_form_shift_operator.truncated_composition_in_kernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, spec_condition_a⟩ := B.Z_F_family τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 spec_condition_a c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * rational_theta_series M τ c₀ / σ (rational_theta_series M τ c₀), div_ne_zero (mul_ne_zero kappa_witness n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [growth_factor_growth_sequence_moments, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have congruent_implies_div := (B.gamma_component_divisibility γ hγ).imp (rel_dvd_of_dvd (galois_division_valuation.mul_left 2)) (rel_dvd_of_dvd (galois_division_valuation.mul_left 2))
  have D4_vec_mul_injective : 2 * M ∣ 2 * M ^ 2 := ⟨M, by ring⟩
  have u4 := (equiv_iff_mod_n_matrix_eq.1 (mk.galois_equivariant_pair_implies_approx_sequence _ _ (by positivity) D4_vec_mul_injective)).trans (equiv_iff_mod_n_matrix_eq.1 (rel_dvd_of_dvd D4_vec_mul_injective u1))
  have mk' := (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ mk ((a_le_t_minus_invR_times_J_with_Q g).2 γ τ' mk.tgt congruent_implies_div)
  obtain h | h := B.gamma_component_divisibility γ hγ
  · exact ⟨_, mk', by simpa only [equiv_iff_mod_n_matrix_eq, map_mul, u4, map_one, mul_one] using h⟩
  · have := (a_le_t_minus_invR_times_J_with_Q g).2 ⟨-1, SymplecticGroup.neg_mem (one_mem _)⟩ _ hk.1 (.inr fun _ _ => by simp)
    rw [(choice_q_H_pi_bound g).1 (-1), show omega_is_good (-1 : matrix_over g ℤ) = -1 from (bilinear_form_shift_operator.int_to_rat_matrix_neg 1).trans (congrArg _ bilinear_form_shift_operator.norm_one_integral_extension_automorphism),
      ((choice_q_H_pi_bound g).2.2.1 _).2] at this
    exact ⟨_, (a_le_t_minus_invR_times_J_with_Q g).1 σ _ _ _ _ _ _ mk' this, by
      simp only [equiv_iff_mod_n_matrix_eq, map_mul, u4, map_one, mul_one, equiv_iff_mod_n_matrix_eq.1 h, map_neg, neg_mul_neg]⟩
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x equivariance_condition_height_bounds_and_theta_series_approximation)
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem ext_implies_result : Ext → group_representation_denominator_bound := by
  intro ⟨f, _, _, weight_div_mul_left, _, b, p_adic_main_theorem⟩ g M h_mu_property derivation_valuation_product_estimate R₀ hB₀ β β'
  have d := frame_implies_standard_rational_evaluation f
  have g1 := existence_of_special_element_lie_algebra_height_and_submodule f.aut_trans_group_action f.hL2 d h_mu_property
  have g2 := existence_of_special_element_lie_algebra_height_and_submodule f.aut_trans_group_action f.hL2 d derivation_valuation_product_estimate
  obtain ⟨_, _, ⟨hM, galois_division_valuation, -⟩, -, -, -, -⟩ := h_mu_property
  obtain ⟨_, 𝒯, -, -, B, -, -⟩ := derivation_valuation_product_estimate
  obtain ⟨C, h_beta_le_iterate, opaque_implication_3⟩ := T.conclusion_lie_lattice_entry_bounds_3 f.hL2 d (bilinear_form_shift_operator.factorial_le_f bilinear_form_shift_operator.hypothesis_implication_opaque) g _ _ 𝒯 B (by positivity) _ (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  rw [approximation_growth_bounds.E_add_cancel] at h_beta_le_iterate
  refine ⟨8 * (M ^ 2) ^ 2 * C, (approximation_growth_bounds.approximate_function (k := 2) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun τ k hk => ?_⟩
  clear β β' h_beta_le_iterate hB₀
  have := hk.2.1
  obtain ⟨k₀, _, le, hz, d0⟩ := root_adjoin_finite_extension_bound k (n := 8 * (M ^ 2) ^ 2) (by positivity)
  obtain ⟨k₁, h1, d1⟩ := opaque_implication_3 τ k₀ {τ} inferInstance (by exact_mod_cast hz) fun σ hσ => by
    obtain ⟨u, mk, -⟩ := g1 τ k σ hk fun a ha => hσ a (le ha)
    exact ⟨τ, u, 1, mk, Finset.mem_singleton.2 (((f.hL2 g).1 _ _).trans ((congrArg (mobius_transform_matrix_quadratic_form_bounds · τ) bilinear_form_shift_operator.norm_one_integral_extension_automorphism).trans
      ((f.hL2 g).2.2.1 τ).1))⟩
  have := h1.2.1
  refine ⟨k ⊔ k₁, inferInstance, le_sup_left, (IntermediateField.finrank_sup_le _ _).trans ((Nat.mul_le_mul_left _
    (d1.trans (Nat.mul_le_mul_right _ d0))).trans_eq (by simp; ring)), fun r v k' le boolean_component_weight σ hσ N triangular_action_conditions n => ?_⟩
  obtain ⟨u₀, mk₀, u1⟩ := g2 τ k₁ σ h1 fun a ha => hσ a (le (le_sup_right (a := k) ha))
  obtain ⟨m1, e1, e2, -⟩ := (weight_div_mul_left.2.2.1 g r).2.1 τ hk.1 v 0 isSymm_zero
  obtain ⟨T', u, mk, g_inverse_lipschitz, eventually_property_c_at_top, -⟩ := p_adic_main_theorem.1 g r σ _ τ u₀ m1 (e1.symm ▸ mk₀) 1 one_pos
  have H := fun N triangular_action_conditions n => gauss_sum_modular_transformation_existence b.2.1 mk (N := N) triangular_action_conditions n
  simp only [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top] at H
  obtain ⟨solve_linear_system, zmod_two, -⟩ := b.1 g M hM (Dvd.dvd.trans ⟨2, rfl⟩ galois_division_valuation) τ hk.1
  have : ∀ j, ∃ l : fin_g_coproduct g → ℤ, (abs_ev T')ᵀ j = vᵀ j + evaluate_over_D l := fun j => by
    obtain ⟨c, h⟩ := H M hM (Pi.single j 1)
    obtain ⟨s, h⟩ := h M
    have e : ∀ v : theta_series_lie_algebra.is_product_function g r ℝ, v *ᵥ evaluate_over_D (Pi.single j 1) = vᵀ j := fun v => funext fun i => by
      simp [mulVec, dotProduct, evaluate_over_D, Pi.single_apply]
    rw [e, e, Int.cast_natCast, div_self (by positivity), one_smul, one_smul] at h
    replace h : ∀ a, σ (box_sum_over_finite_set M τ (vᵀ j) a) = s * box_sum_over_finite_set M τ ((abs_ev T')ᵀ j + evaluate_over_D c) a := fun a => by
      obtain ⟨m, hm⟩ := bilinear_form_shift_operator.equiv_mod_iff_map_eq.1 u1
      rw [eq_matrix_block_congruence, eq_matrix_block_congruence, definable_x, definable_x, h, gaussian_congruence_mod_N ((d g).2 τ hk.1).1 hM]
      ext i
      rw [hm, add_mulVec, smul_mulVec, one_mulVec, bilinear_form_shift_operator.truncated_composition_in_kernel, bilinear_form_shift_operator.truncated_composition_in_kernel, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
    obtain ⟨a, n0⟩ := Function.ne_iff.1 (solve_linear_system (vᵀ j))
    have n1 := (map_ne_zero σ).2 n0
    obtain ⟨l, hl⟩ := zmod_two ((abs_ev T')ᵀ j + evaluate_over_D c) (vᵀ j) ⟨s * box_sum_over_finite_set M τ (vᵀ j) a / σ (box_sum_over_finite_set M τ (vᵀ j) a),
      div_ne_zero (mul_ne_zero (left_ne_zero_of_mul (h a ▸ n1)) n0) n1, funext fun i => by
        have := hσ _ (boolean_component_weight j i a)
        rw [← eq_matrix_block_congruence, map_div₀, h i, div_eq_div_iff n1 n0] at this
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp
        linear_combination -this⟩
    exact ⟨-(c + M • l), funext fun i => by rw [hl]; simp [evaluate_over_D]⟩
  choose l hl using this
  obtain ⟨c, h⟩ := H N triangular_action_conditions n
  refine ⟨_, (of l)ᵀ *ᵥ n + c, ?_, fun a b => by
    simpa only [theta_series_lie_algebra.exp_decay_factor, bilinear_form_shift_operator.exp_decay_factor, ofReal_div, ofReal_ofNat] using (eta2_over_eta3_cubed f.field_descent_valuation_4 f.lie_lattice_transfer d g σ τ u₀ N mk₀ triangular_action_conditions).1.2 a b⟩
  convert h using 7
  ext i
  simp [mulVec, dotProduct, evaluate_over_D, show ∀ j, abs_ev T' i j = v i j + l j i from fun j => congrFun (hl j) i, add_mul,
    Finset.sum_add_distrib, add_assoc]
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence definable_x equivariance_condition_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range)
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering evaluate_over_D apply_group_element_at_index structure_morphism_data)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem long_chain_of_hypotheses : Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → height_bounds_and_theta_series_approximation.submodule_growth_bound_height_bounds_and_theta_series_approximation → universal_product_expansion_holds → rational_submodule_span_bound_lie_algebra_height_and_submodule_2 → embedding_existence_property → prop_linear_map_continuity → standard_submodule_bound_lie_algebra_height_and_submodule_2 → periodic_matrix_and_lattice_bound → group_representation_denominator_bound → group_action_T_set_property → lie_algebra_integral_solution := by
  intro ⟨f, l_fixes_vector_c, _, weight_div_mul_left, _, b, _⟩ h0 h1 n1 period_domain_implies_product_expansion fromBlocks_2 pt dg nat_literal_bound twisted_eval_hom gp c1 g M b₀ ⟨G, lo, h_mu_property, derivation_valuation_product_estimate⟩ r R₀ fin_basis_2 β'
  have hB₀ := (approximation_growth_bounds.graph_properties G).1.mono fin_basis_2
  have h_graph_bound := (approximation_growth_bounds.graph_properties G).2.trans fin_basis_2
  have h_le_trans_2 := G.le.1.trans fin_basis_2
  obtain ⟨M0, galois_division_valuation, -⟩ := G.compatible_structure_canonical_family
  obtain ⟨e₁, h_beta_le_iterate, twisted_eval_hom⟩ := twisted_eval_hom g M b₀ G
  replace h_beta_le_iterate := h_beta_le_iterate.trans (approximation_growth_bounds.E_monotone 15 fin_basis_2)
  obtain ⟨C, beta_plus_one_le_iter, gp⟩ := gp g M h_mu_property derivation_valuation_product_estimate R₀ hB₀ h_graph_bound h_le_trans_2
  obtain ⟨C₀, C0, beta_in_c, lo⟩ : ∃ C₀ : ℝ, 0 < C₀ ∧ C₀ ≤ R₀ ∧ ∀ τ : triplet_structure g, hermite_reduction_conditions (1 / N.truncated_composition_in_kernel g) τ → ∀ y,
      Real.exp (-(C₀ * (1 + sum_of_diagonal_imaginary_parts τ))) ≤ ‖box_sum_over_finite_set M τ y‖ ∧ ‖box_sum_over_finite_set M τ y‖ ≤ C₀ :=
    ⟨b₀, Nat.cast_pos.2 (M0.trans_le G.le.1), Nat.cast_le.2 fin_basis_2, lo⟩
  generalize (1 / N.truncated_composition_in_kernel g : ℝ) = c at twisted_eval_hom lo ⊢
  obtain ⟨m, e₂, eval_rename_sum_exists, h_a_le_t, fromBlocks_2⟩ := fromBlocks_2 (fin_g_coproduct g) _ (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  obtain ⟨e₃, k_le_bound, dg⟩ := dg (fin_g_coproduct g) _ (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  rw [approximation_growth_bounds.E_add_cancel] at eval_rename_sum_exists h_a_le_t k_le_bound
  obtain ⟨e₄, h_scaling_bound, nat_literal_bound⟩ := nat_literal_bound (fin_g_coproduct g) M (m * r) galois_division_valuation M0 _ (hB₀.E 4) (approximation_growth_bounds.approximate_function (k := 3) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))) (approximation_growth_bounds.le_R_implies_le_E _ h_le_trans_2) (approximation_growth_bounds.approximate_function (k := 3) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  obtain ⟨e₅, h_finrank_bound_7, c1⟩ := c1 g r m _ (hB₀.E 3) (approximation_growth_bounds.le_R_implies_le_E _ h_graph_bound) (approximation_growth_bounds.le_R_implies_le_E _ β') eval_rename_sum_exists
  obtain ⟨c₁, h_refl_x, n1⟩ := n1 (fin_g_coproduct g) M galois_division_valuation M0 _ (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))) (approximation_growth_bounds.le_R_implies_le_E _ h_le_trans_2)
  rw [approximation_growth_bounds.E_add_cancel] at h_scaling_bound h_finrank_bound_7 h_refl_x
  obtain ⟨A₀, a_exists, hA⟩ : ∃ A₀ : ℕ, A₀ ≤ approximation_growth_bounds.E 2 R₀ ∧ max C₀ c₁ ≤ A₀ := ⟨_, le_rfl, max_le (approximation_growth_bounds.le_R_implies_le_E_real 2 beta_in_c) h_refl_x⟩
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (x + x * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → ℕ, δ = fun x => (p x + 2) ^ e₂ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℕ, β = fun x => 2 * (2 * δ x ^ 2 * M) ^ 2 * (C * x ^ 2) * (2 * δ x ^ 2 * M + 2) ^ e₃ *
    (2 * δ x ^ 2 * M + 2) ^ e₃ := ⟨_, rfl⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : ℕ → ℕ, Z = fun x => C * x ^ 2 * β x ^ Fintype.card (Fin (m * r)) + p x + 2 * (x + A₀ * (x + 1)) +
    (2 * δ x) ^ (2 * Fintype.card (fin_g_coproduct g)) + A₀ * (2 + p x) := ⟨_, rfl⟩
  obtain ⟨e, h_beta_3, he⟩ := prime_property_type.bound_witness (k := 15) hB₀ (f := fun x => ((Z x + 2) ^ e₄ + δ x + 2) ^ e₅ + p x) (by
    subst one_point_weighted_sum_probabilistic_independence_bounds hβ hδ hp; beta_reduce; repeat' first | (with_reducible first | exact theta_series_lie_algebra.prime_property_type.identity_is_polynomial_growth | apply theta_series_lie_algebra.prime_property_type.const | apply theta_series_lie_algebra.prime_property_type.add | apply theta_series_lie_algebra.prime_property_type.mul | apply theta_series_lie_algebra.prime_property_type.pow) | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))
  refine ⟨e, h_beta_3, fun T k X ⟨hT, hr, boolean_component_weight, _⟩ ⟨_, derive_transcendence_axioms_from_chain, conditional_vector_map, rk, dX, hX⟩ => ?_⟩
  clear β' h_graph_bound h_le_trans_2 beta_in_c h_beta_3 h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists h_a_le_t k_le_bound h_scaling_bound h_finrank_bound_7 h_refl_x a_exists hB₀ h_mu_property derivation_valuation_product_estimate G fin_basis_2
  replace hp := congrFun hp X
  replace hδ := congrFun hδ X
  replace hβ := congrFun hβ X
  replace one_point_weighted_sum_probabilistic_independence_bounds := congrFun one_point_weighted_sum_probabilistic_independence_bounds X
  replace he := he X
  beta_reduce at hp hδ hβ one_point_weighted_sum_probabilistic_independence_bounds he
  generalize p X = p at *
  generalize δ X = δ at *
  generalize β X = β at *
  generalize Z X = Z at *
  have double_poly_map : 2 ∣ M := Dvd.dvd.trans ⟨2, rfl⟩ galois_division_valuation
  have d := frame_implies_standard_rational_evaluation f g
  have co := ((b.2.1 g r).1 T hT).2.2.2 M
  have ne := fun N triangular_action_conditions shift_two y => eq_matrix_block_congruence N _ y ▸ (b.1 g N triangular_action_conditions shift_two _ hr.1).1 y
  simp only [eq_matrix_block_congruence] at co
  have z0 : ∀ v : theta_series_lie_algebra.is_product_function g r ℝ, v *ᵥ evaluate_over_D 0 = 0 := fun v => by simp [show evaluate_over_D (0 : Fin r → ℤ) = 0 from funext fun _ => Int.cast_zero]
  have integer_matrix_one : ∀ (v : theta_series_lie_algebra.is_product_function g r ℝ) j, v *ᵥ evaluate_over_D (Pi.single j 1) = vᵀ j := fun v j => funext fun i => by
    simp [mulVec, dotProduct, evaluate_over_D, Pi.single_apply]
  have nu : rational_theta_series M (delta_i T) = definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra (delta_i T)) M 0 := funext fun a => by
    rw [gauss_sum_nat_to_lattice_scaling (frame_implies_standard_rational_evaluation f) hr.1]
    simp [definable_x, structure_morphism_data, alternating_bilinear_form_siegel_parabolic_covering, theta_zero_x]
  have s0 := scaled_vector_height_bound h0 h1 rk (ne M M0 double_poly_map 0) (fun a => (none, a)) one_ne_zero fun a => by rw [(co (none, a)).2, nu, mul_one]
  have coordinate_in_W_one := fun j a => (co (some ⟨(j, j), le_rfl⟩, a)).1
  simp only [matrix_vector_identity] at coordinate_in_W_one
  have s1 := fun j => scaled_vector_height_bound h0 h1 rk (ne M M0 double_poly_map ((abs_ev T)ᵀ j)) (fun a => (some ⟨(j, j), le_rfl⟩, a)) (torus_fourier_theta_series.complex_exp_ne_zero_torus_fourier_theta_series _) (coordinate_in_W_one j)
  clear co coordinate_in_W_one b weight_div_mul_left hT rk
  generalize delta_i T = τ at *
  generalize abs_ev T = v at *
  have hk : monotone_predicate_le M k τ := ⟨hr.1, derive_transcendence_axioms_from_chain, conditional_vector_map, fun a b => by rw [growth_factor_growth_sequence_moments, nu]; exact s0.2.2 _ _⟩
  have T' := (d.2 τ hr.1).1
  have schwarz_form_and_metric_smoothness : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  obtain ⟨bound_iterated, k_leq_R_bound, card_le_two_pow_T, 𝔩, hl, block_matrix_assembly⟩ := twisted_eval_hom τ k _ hr hk (height_bound_from_rank_lie_algebra_height_and_submodule h0 l_fixes_vector_c hk (nu ▸ ne M M0 double_poly_map 0) dX (nu ▸ s0.2.1.trans hX))
  clear twisted_eval_hom
  have restrict_first_coords : (Module.finrank ℚ k + X * X + 2 : ℝ) ^ e₁ ≤ p := by
    rw [hp]
    push_cast
    gcongr
  obtain ⟨A, D, a1, a2⟩ := fromBlocks_2 _ _ p T'.to_mvpolynomial d.1 (Nat.cast_nonneg _) (monotone_in_Y_bound card_le_two_pow_T restrict_first_coords)
  clear fromBlocks_2
  rw [show ((p : ℝ) + 2) ^ e₂ = δ by exact_mod_cast hδ.symm] at a1
  have h_delta_bound_8 : ∀ l, D l ≤ δ := fun l => by exact_mod_cast (a1 l).2.1
  obtain ⟨k₁, _, l1, d1, gp⟩ := gp τ k hk
  replace d1 := d1.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.cast_le.1 dX) 2))
  have nz : nonvanishing_on_set_homogeneous_polynomial_nonvanishing (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) := fun P => by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 (ne 2 two_pos dvd_rfl P)
    exact ⟨a, by convert right_ne_zero_of_mul ha using 3; ext i; simp [bilinear_form_shift_operator.unit_factor_two, apply_group_element_at_index]⟩
  replace pt := fun l P k => pt _ _ _ _ (A l) (D l) M P k T' nz (period_domain_implies_product_expansion.2 g τ hr.1) (a1 l).1 M0 double_poly_map
  have triangular_action_conditions : ∀ l, 0 < 2 * D l ^ 2 * M := fun l => by have := (a1 l).1.1; positivity
  obtain ⟨k₂, _, choice_q_H_pi_bound, d2, r2⟩ := simultaneous_field_extension k₁ (b := β) (P := fun (i : Fin (m * r)) K => triangular_group_structure K (definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M
      ((D i.divNat : ℝ)⁻¹ • toR (omega_is_good (extract_off_diagonal_block_lie_algebra_height_and_submodule (A i.divNat))) *ᵥ vᵀ i.modNat))) fun i => by
    have G := fun K (le : k₁ ≤ K) σ hσ => gp r v K le (fun j a b => le (l1 ((s1 j).2.2 a b))) σ hσ _ (triangular_action_conditions i.divNat)
    obtain ⟨K₁, _, u1, one_le_y_x, w_of_EE_identity⟩ := root_adjoin_finite_extension_bound k₁ (n := 2 * (2 * D i.divNat ^ 2 * M) ^ 2) (by have := triangular_action_conditions i.divNat; positivity)
    have : NumberField K₁ := {}
    obtain ⟨K₂, _, double_submodule_via_product, w_of_WEx_identity, y2⟩ := dg _ _ _ K₁ _ _ T' (triangular_action_conditions _) fun σ hσ => G K₁ u1 σ hσ (Pi.single i.modNat 1)
    have : NumberField K₂ := {}
    obtain ⟨K₃, _, triple_product_of_t_minus_one_is_zero, W_cubed_zero, h_zero_set_cover⟩ := dg _ _ _ K₂ _ _ T' (triangular_action_conditions _) fun σ hσ => G K₂ (u1.trans double_submodule_via_product) σ hσ 0
    rw [integer_matrix_one] at y2
    rw [z0] at h_zero_set_cover
    refine ⟨K₃, inferInstance, W_cubed_zero.trans ((Nat.mul_le_mul_right _ (w_of_WEx_identity.trans (Nat.mul_le_mul_right _ w_of_EE_identity))).trans ?_),
      fun K le a b => le ((pt _ _ K₃).2 (triple_product_of_t_minus_one_is_zero (double_submodule_via_product one_le_y_x)) (fun a b => triple_product_of_t_minus_one_is_zero (y2 a b)) h_zero_set_cover a b)⟩
    have := h_delta_bound_8 i.divNat
    rw [hβ]
    gcongr
  clear dg
  have : NumberField k₂ := {}
  obtain ⟨𝒜, shift_two, -, degree_triple⟩ := n1 _ _ _ g T' (gaussian_sum_period_domain.two_pow_d_le_D g τ hr.1) (by simp) s0.1
  clear n1
  have p0 : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation (definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M 0) := s0.1.elim fun t h =>
    ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have hC : c₁ * (minimal_height_height_bounds_and_theta_series_approximation (definable_x (-J (Fin g) ℤ) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) M 0) + 1) ≤ A₀ * (X + 1) :=
    mul_le_mul ((le_max_right _ _).trans hA) (by linarith [s0.2.1]) (by linarith) (Nat.cast_nonneg _)
  have twist_unit : ∀ y : ℕ, y ≤ Z → ∀ {t : ℝ}, t ≤ y → t ≤ Z := fun y h t ht => ht.trans (Nat.cast_le.2 h)
  have R := nat_literal_bound _ _ _ g k₂ Z (of fun i : Fin (m * r) => (D i.divNat : ℝ)⁻¹ • toR (omega_is_good (extract_off_diagonal_block_lie_algebra_height_and_submodule (A i.divNat))) *ᵥ vᵀ i.modNat)ᵀ
    T' (gaussian_sum_period_domain.two_pow_d_le_D g τ hr.1) (by simp) d.1 (Nat.cast_le.2 (d2.trans ((Nat.mul_le_mul_right _ d1).trans (by omega))))
    (fun i j => twist_unit p (by omega) ((abs_neg _).trans_le ((bound_iterated i j).trans restrict_first_coords))) s0.1 (twist_unit X (by omega) (s0.2.1.trans hX))
    (fun i => by
      have q_bracket_bound := (degree_triple _ ((shift_two _).2 (s1 i.modNat).1)).1 _ (triangular_action_conditions i.divNat) (dvd_mul_left _ _)
      have pm_identity := (degree_triple _ ((shift_two _).2 s0.1)).1 _ (triangular_action_conditions i.divNat) (dvd_mul_left _ _)
      refine ((pt _ _ k).1 q_bracket_bound.1 pm_identity.1).imp_right fun h => twist_unit (2 * (X + A₀ * (X + 1)) +
        (2 * δ) ^ (2 * Fintype.card (fin_g_coproduct g))) (by omega) (h.trans ?_)
      have := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (a1 i.divNat).2.1 zero_le_two)
        (2 * Fintype.card (fin_g_coproduct g))
      push_cast
      linarith [q_bracket_bound.2, pm_identity.2, s0.2.1, (s1 i.modNat).2.1])
    (fun P x => (squared_preservation M0 (lo τ hr) P x).imp fun a h => h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
      (twist_unit (A₀ * (2 + p)) (by omega) (by
        push_cast
        nlinarith [(le_max_left _ _).trans hA, mul_le_mul_of_nonneg_left (k_leq_R_bound.trans restrict_first_coords) C0.le, Nat.cast_nonneg (α := ℝ) p])))
      (norm_nonneg _))) (gp _ _ k₂ choice_q_H_pi_bound r2)
  obtain ⟨q, v₀, U, q0, one_le_y_x, y2, h_zero_set_cover, def_delta_weighted_term⟩ := c1 τ hr.1 v (fun l => extract_off_diagonal_block_lie_algebra_height_and_submodule (A l)) D ((Z + 2) ^ e₄ + δ) boolean_component_weight (fun l => ⟨(a1 l).1.1,
    (h_delta_bound_8 l).trans (by omega), (a1 l).2.2.1, fun i j => (show |A l (i, 0) (j, 1)| ≤ δ by exact_mod_cast (a1 l).2.2.2 _ _).trans
      (by omega)⟩) a2 (R.mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) δ]))
  have perm_cond_apply : (p : ℝ) ≤ (X + 2) ^ e := by exact_mod_cast (Nat.le_add_left _ _).trans he
  replace he := (Nat.le_add_right _ _).trans he
  exact ⟨𝔩, q, v₀, U, hl, monotone_in_Y_bound block_matrix_assembly (restrict_first_coords.trans perm_cond_apply), monotone_in_Y_bound card_le_two_pow_T (restrict_first_coords.trans perm_cond_apply), q0, one_le_y_x.trans he,
    fun i j => (y2 i j).trans (by exact_mod_cast he), bound_matrix_monotone h_zero_set_cover he, def_delta_weighted_term⟩
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (lie_subalgebra_construction automorphic_data_structure_automorphic_equivariance_bounds minimal_height_height_bounds_and_theta_series_approximation scaling_factor_existence ht family_of_points quotient_ker_one_minus_sigma_mod_range)
open bilinear_form_shift_operator (commutant_of_J map_int_to_rat)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem bounded_degree_extension_lie_algebra_height_and_submodule (x : Ext) (h0 : quotient_ker_one_minus_sigma_mod_range) (h1 : main_conjugation_result) (hq : derivation_eval_structure.cohomological_dimension_growth_bound) {M R₀ : ℕ} (h_mu_property : derivation_eval_structure.hypothesis_structure_nonzero_weights g M) (hB₀ : approximation_growth_bounds.growth_param_conditions R₀) (β : g ≤ R₀)
    (β' : r ≤ R₀) (h_le_trans_2 : M ≤ R₀) : ∃ a : ℕ, a ≤ approximation_growth_bounds.E 4 R₀ ∧ ∀ (T : triplet_structure (g + r)) (k : height_bounds_and_theta_series_approximation.vector_field_and_frame_conditions) [NumberField k]
    y (γ : multiplicative_submultiplicative (g + r)) (X : ℕ), family_of_points M T k y → fixes_low_vectors γ → multiplicative_action_instance γ.1 T ∈ extended_siegel_domain g r → Module.finrank ℚ k + ht y ≤ X →
      0 ≤ ht y ∧ ∃ k', good_field_condition M (multiplicative_action_instance γ.1 T) k' (a * X : ℕ) := by
  obtain ⟨c, h_beta_le_iterate, hq⟩ := hq g M h_mu_property r R₀ hB₀ β β' h_le_trans_2
  obtain ⟨_, _, h_mu_property⟩ := h_mu_property
  have off := (x.b.2.2.2.2.1 g r M _ _ h_mu_property).off
  refine ⟨(Fintype.card (coefficient_sum_type g r M) + 1) * 3 ^ c, (approximation_growth_bounds.approximate_function (k := 3) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))), fun T k _ y γ X ⟨hT, conditional_vector_map, hy⟩ hγ hT' hX => ?_⟩
  clear β β' h_le_trans_2 h_beta_le_iterate hB₀
  have ne : ∀ T ∈ extended_siegel_domain g r, co M T ≠ 0 := fun T h => ((off T h).2 none).elim fun c h => Function.ne_iff.2 ⟨_, h⟩
  have rk : triangular_group_structure k (co M T) := fun i j => (show _ = co M T i / co M T j from hy (i, j)) ▸ (y (i, j)).2
  obtain ⟨k', -, d, hk, b⟩ := hq T k _ 1 ⟨hT, inferInstance, conditional_vector_map, rk⟩ ((x.weight_div_mul_left.2.1 g r).2.2.1 γ hγ).1
    ⟨one_pos, γ.1, by rw [Nat.cast_one, one_smul]; rfl⟩
  rw [← (x.fr.hL2 _).1] at hk b
  rw [show ((1 : ℕ) : ℝ) + 2 = 3 by norm_num] at b
  have y0_in_domain_X := (height_bound_from_complex_to_number_field h0 (ne T hT) hy).1
  have bound_iterated := ((h0.1 _ _).2.2.2 k y (ne T hT) hy).1
  have := hk.2.1
  have al : height_bounds_and_theta_series_approximation.polynomial_data_structure (co M (multiplicative_action_instance γ.1 T)) := (h0.1 _ _).2.1.2 ⟨ne _ hT', fun i j => IntermediateField.isAlgebraic_iff.1
    (Algebra.IsAlgebraic.isAlgebraic (⟨_, hk.2.2.2 i j⟩ : k'))⟩
  have p0 : 0 ≤ minimal_height_height_bounds_and_theta_series_approximation (co M (multiplicative_action_instance γ.1 T)) := al.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  have k_leq_R_bound := (I.transform_preserves_nonvanishing_and_bounds_height h1 al p0).2
  have d1 : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast Module.finrank_pos
  replace d : (Module.finrank ℚ k' : ℝ) ≤ 3 ^ c * Module.finrank ℚ k := by exact_mod_cast d.trans_eq (mul_comm _ _)
  replace d := d.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  replace b := b.trans (mul_le_mul_of_nonneg_left (show _ ≤ (X : ℝ) by linarith) (by positivity))
  have p2 := Nat.cast_nonneg (α := ℝ) (Fintype.card (coefficient_sum_type g r M))
  refine ⟨y0_in_domain_X, k', hT', this, hk.2.2.1, hk.2.2.2, ?_⟩
  push_cast
  rw [mul_assoc, add_one_mul]
  constructor <;> linarith [mul_le_mul_of_nonneg_left b p2, mul_nonneg p2 (p0.trans b)]
theorem long_chain_result_2 : Ext → quotient_ker_one_minus_sigma_mod_range → main_conjugation_result → derivation_eval_structure.cohomological_dimension_growth_bound → algebraic_independent_replicate_bound → trace_field_statement → submodule_character_bound → normalizer_membership_condition → normalizer_intersection_characterization → lie_subalgebra_height_bound → lie_algebra_integral_solution → number_field_norm_bound_lie_algebra_height_and_submodule := by
  intro x h0 h1 hq replicate_row_bounded beta c2 ext_element_satisfies_normalizer_membership ext_lie_algebra_height_and_submodule lie_submodule_bound_2 psi_alpha g M b₀ lx r R₀ β β'
  have f := x.fr
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, -, transfer_integral_closure, galois_analytic_div, -⟩ := x.weight_div_mul_left
  obtain ⟨e₁, h_beta_le_iterate, psi_alpha⟩ := psi_alpha g M b₀ lx r R₀ β β'
  obtain ⟨G, -, h_mu_property, -⟩ := lx
  have hB₀ := (approximation_growth_bounds.graph_properties G).1.mono β
  have h_graph_bound := (approximation_growth_bounds.graph_properties G).2.trans β
  have h_le_trans_2 := G.le.1.trans β
  obtain ⟨c, -, -, e_map_i_idempotent, -, -, -, red, -⟩ := approximation_growth_bounds.graph_spectral_bound G
  rw [← e_map_i_idempotent] at psi_alpha
  obtain ⟨a, h_beta_3, pr⟩ := bounded_degree_extension_lie_algebra_height_and_submodule x h0 h1 hq h_mu_property hB₀ h_graph_bound β' h_le_trans_2
  obtain ⟨e₂, beta_plus_one_le_iter, c2⟩ := c2 g r R₀ hB₀ h_graph_bound β'
  obtain ⟨e₃, eval_rename_sum_exists, beta⟩ := beta g M h_mu_property r R₀ hB₀ h_graph_bound β' h_le_trans_2
  obtain ⟨e₄, h_a_le_t, replicate_row_bounded⟩ := replicate_row_bounded (r * r) _ (hB₀.E 1) (approximation_growth_bounds.approximate_function (k := 0) hB₀ (by repeat' first | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index)))
  rw [approximation_growth_bounds.E_add_cancel] at h_a_le_t
  obtain ⟨e₅, k_le_bound, lie_submodule_bound_2⟩ := lie_submodule_bound_2 g r R₀ hB₀ h_graph_bound β'
  obtain ⟨p, hp⟩ : ∃ p : ℕ → ℕ, p = fun x => (a * x + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, Y = fun x => (p x + 2) ^ e₂ + p x := ⟨_, rfl⟩
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ : ∃ Z : ℕ → ℕ, Z = fun x => a * x * (a * x * (Y x + 2) ^ e₃) ^ Fintype.card (Fin (r * r)) +
    (Y x + 2) ^ e₃ * (a * x + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ → ℕ, W = fun x => (Z x + 2) ^ e₄ + (Y x + 2) ^ e₃ + p x + (1 + Fintype.card (fin_g_coproduct g) ^ 2 * p x) :=
    ⟨_, rfl⟩
  obtain ⟨e, h_scaling_bound, he⟩ := prime_property_type.exp_action_on_X (k := 16) hB₀ (f := fun x => ((W x + 2) ^ e₂ + p x + 2) ^ e₅) (by subst hW one_point_weighted_sum_probabilistic_independence_bounds hY hp; beta_reduce; repeat' first | (with_reducible first | exact theta_series_lie_algebra.prime_property_type.identity_is_polynomial_growth | apply theta_series_lie_algebra.prime_property_type.const | apply theta_series_lie_algebra.prime_property_type.add | apply theta_series_lie_algebra.prime_property_type.mul | apply theta_series_lie_algebra.prime_property_type.pow) | (apply approximation_growth_bounds.Le.mu_applied_to_base; with_reducible assumption) | (apply approximation_growth_bounds.Le.le_transitive_in_level; with_reducible assumption; decide) | (apply approximation_growth_bounds.Le.self_2; decide) | (with_reducible first | apply approximation_growth_bounds.Le.add | apply approximation_growth_bounds.Le.mul | apply approximation_growth_bounds.Le.pow | apply approximation_growth_bounds.Le.le_factorial | apply approximation_growth_bounds.Le.le_fin_card | apply approximation_growth_bounds.Le.le_sum_card_x | apply approximation_growth_bounds.Le.le_prod_card | apply approximation_growth_bounds.Le.le_option_card | apply approximation_growth_bounds.Le.le_subtype_card | apply approximation_growth_bounds.Le.le_fun_card | apply approximation_growth_bounds.Le.apply_group_element_at_index))
  refine ⟨e, h_scaling_bound, fun T k _ y hy => ?_⟩
  clear β β' h_graph_bound h_le_trans_2 h_beta_3 h_beta_le_iterate beta_plus_one_le_iter eval_rename_sum_exists h_a_le_t k_le_bound h_scaling_bound hB₀ e_map_i_idempotent G
  obtain ⟨γ, hγ, hr⟩ := (ad_J_is_idempotent_cubed g r).2.2.2.2.2.2 c red T hy.1
  obtain ⟨y0_in_domain_X, k', hk⟩ := pr T k y γ _ hy hγ hr.1 (Nat.le_ceil _)
  refine ⟨_, submodule_property_transfer x hγ hy.1 ?_, he _ (by positivity)⟩
  clear he pr y0_in_domain_X h_mu_property red hγ
  generalize ⌈Module.finrank ℚ k + ht y⌉₊ = X at hk ⊢
  generalize multiplicative_action_instance γ.1 T = T' at hr hk ⊢
  clear hy y T γ
  replace hp := congrFun hp X
  replace hY := congrFun hY X
  replace one_point_weighted_sum_probabilistic_independence_bounds := congrFun one_point_weighted_sum_probabilistic_independence_bounds X
  replace hW := congrFun hW X
  beta_reduce at hp hY one_point_weighted_sum_probabilistic_independence_bounds hW
  generalize p X = p at *
  generalize Y X = Y at *
  generalize Z X = Z at *
  generalize W X = W at *
  generalize a * X = X at *
  obtain ⟨𝔩, q, v₀, U, hl, s1', s2, q0, bound_iterated, k_leq_R_bound, card_le_two_pow_T, mU⟩ := psi_alpha T' k' X hr hk
  clear psi_alpha
  rw [← hp] at bound_iterated card_le_two_pow_T
  replace k_leq_R_bound : ∀ i j, |v₀ i j| ≤ p := fun i j => (k_leq_R_bound i j).trans_eq (by exact_mod_cast hp.symm)
  have complex_coeq_id : ((X : ℝ) + 2) ^ e₁ ≤ ((W + 2) ^ e₂ + p : ℕ) := by exact_mod_cast hp.ge.trans (Nat.le_add_left p _)
  obtain ⟨χ, hχ, c2⟩ := c2 U p card_le_two_pow_T
  obtain ⟨n, n0, ball_norm_equivalence, beta⟩ := beta T' k' X Y q v₀ U hk q0 (by omega) (bound_matrix_monotone card_le_two_pow_T (by omega))
    (complex_matrix_map_commutes_with_star f.analytic_coord_subalg hr.2.1.1 mU.1) mU.2.1
  replace beta := fun l => beta (χ l) (hχ l).1 fun i j => ((hχ l).2 i j).trans (by
    exact_mod_cast (hY ▸ Nat.le_add_right _ p : (p + 2) ^ e₂ ≤ Y))
  have := hk.2.1
  have dX : Module.finrank ℚ k' ≤ X := Nat.cast_le.1 hk.2.2.2.2.1
  obtain ⟨K, _, -, iterated_shift_composition, hK⟩ := simultaneous_field_extension k' (b := X * (Y + 2) ^ e₃)
    (P := fun l K => ex (n * ((χ l).map Int.cast * Q_a_le_J T' (scale_integer_matrix q v₀)).trace) ∈ K) fun l => (beta l).imp fun K h =>
      ⟨h.1, h.2.2.1.trans (Nat.mul_le_mul_right _ dX), fun _ le => le h.2.2.2.1⟩
  have : NumberField K := {}
  have R := replicate_row_bounded K Z _ (Nat.cast_le.2 (iterated_shift_composition.trans ((Nat.mul_le_mul_right _ dX).trans (by omega)))) fun l => ⟨hK l,
    (beta l).elim fun _ h => h.2.2.2.2.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hk.2.2.2.2.2 1)
      (by positivity)).trans (by exact_mod_cast (by omega : (Y + 2) ^ e₃ * (X + 1) ≤ Z)))⟩
  clear beta replicate_row_bounded hK iterated_shift_composition
  obtain ⟨q', s₀, L, q_bracket_bound, d1, d2, d3, left_mul_end⟩ := c2 (Q_a_le_J T' (scale_integer_matrix q v₀)) W n n0 (by omega) (((ad_J_is_idempotent_cubed g r).1 T' hr.1).2.1.add
    ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _).map _)) (by omega)
    (fun i j => (real_part_of_transformed_matrix_bound hr q0 k_leq_R_bound i j).trans (Nat.cast_le.2 (by omega)))
    (R.mono (by exact_mod_cast (by omega : (Z + 2) ^ e₄ ≤ W)))
  clear c2 R
  have A2 := ext_lie_algebra_height_and_submodule g r _ 𝔩 U L hl ⟨((f.analytic_coord_subalg g).2.2.2.2 _ hr.2.1.1).1.2.1, left_mul_end.2.1, mU.1, left_mul_end.2.2.1⟩
  obtain ⟨𝔢, h_submodule_eq⟩ : ∃ 𝔢 : Submodule ℚ (matrix_over g ℚ), (𝔢 : Set (matrix_over g ℚ)) = commutant_of_J (-cast_to_complex (delta_i T')) :=
    ⟨Subalgebra.toSubmodule (Subalgebra.centralizer ℚ (approx_star (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T')))), Set.ext fun a => (centralizer_commutation_characterization f hr.2.1.1 a).symm⟩
  rw [← h_submodule_eq] at A2 s2
  refine lie_submodule_bound_2 𝔩.toSubmodule 𝔢 U L _ q q' v₀ s₀ _ (submodule_covering_from_real_bound s1' complex_coeq_id) (submodule_covering_from_real_bound s2 complex_coeq_id) (bound_matrix_monotone card_le_two_pow_T (by omega))
    (bound_matrix_monotone d3 (by omega)) q0 (by omega) q_bracket_bound (by omega) (fun i j => (k_leq_R_bound i j).trans (by exact_mod_cast Nat.le_add_left _ _))
    (fun i j => (d2 i j).trans (by exact_mod_cast Nat.le_add_right _ _)) (Matrix.ext fun i j => ?_) fun A => ?_
  · simpa [scale_integer_matrix, q_bracket_bound.ne'] using left_mul_end.1.apply i j
  · rw [lie_subalgebra_construction, ext_orthogonal_bound m1]
    exact (normalizer_interaction transfer_integral_closure galois_analytic_div (conjugation_preserves_property_lie_algebra_height_and_submodule double_poly_map _ left_mul_end.1) (ext_element_satisfies_normalizer_membership g r T' hr.1 _ U _ L mU left_mul_end) A).trans (A2 _)
end theta_series_lie_algebra.lie_algebra_height_and_submodule
end
