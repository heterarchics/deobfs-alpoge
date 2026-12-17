module
public import Proofs.extension_data_structure
public import Proofs.galois_field_decomposition
public import Proofs.zmod_approximation_lift
public import Proofs.sum_distance_bounds_2
public import Proofs.reduction_distance_bounds
public import Proofs.operator_norm_and_concentration
public import Proofs.perturbation_inner_product_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem subadditivity_of_weight {E : main_structure_spectral_character_approximation L} {κ : Type} (s : Finset κ) (u : κ → E.w.W.M.F) :
    norm_from_origin (span_of_finset_pairwise s u) ≤ ∑ i ∈ s, norm_from_origin (u i) := by
  unfold span_of_finset_pairwise
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.subadditivity_of_seminorm _ _).trans (add_le_add le_rfl ih)

theorem sq_le_implies_le_approximation_perturbation_bounds {x t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (h : x ^ 2 ≤ 4 * t ^ 2) : x ≤ 2 * t := by
  nlinarith [sq_nonneg (x - 2 * t), sq_nonneg (x + 2 * t)]

theorem main_approximation_bound_approximation_perturbation_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r F → ∀ h_filtration_3 : ℕ, cF ≤ h_filtration_3 → ∀ (K : extension_data_structure E m r F h_filtration_3) (j : Fin 2),
      ∀ (A : product_finite_type → vec_mod_q E.w.D E.top), uniform_random_variable A →
      probability_x (fun ω => E.w.twisted_module_map 1 A ω ≠
        E.w.twisted_module_map 1 (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) ω) ≤ E.sc.τ / 4 →
      inner_product_form (E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) (K.g j • (E.eval_S (E.mk_word (F r)) (K.G.M 0) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)))) - (E.Z ^ k)⁻¹ / 3 ≤
        inner_product_form (E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) (E.eval_S (E.mk_word (F r)) E.top A) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm witt_map_eq hmn hr h_lin_indep_3 hF h_filtration_3 _ K j A hA hpr
  have analytic_approx : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < E.sc.T := by linarith
  have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
  have hcR : k + 8 ≤ E.nat_matrix_to_real := hE.1
  have hc1 : 1 ≤ E.nat_matrix_to_real := by omega
  have norm_inv_two_complex_le_one : 2 ≤ E.nat_matrix_to_real := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have z_le_sc_t : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ jac_det_field (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.beta_T_bounds.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx hE.1))
  have hn : K.G.n = r := K.n_eq
  have quadratic_form_real_part_nonnegativity : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.mk_word (F r)) := by
    rw [← K.step_value_eq_word r hrn]; exact K.to_witness r hrn
  have q_in_span : is_admissible_packing E.w E.sc m (K.G.M 0) := (K.adm 0 quadratic_form_real_part_nonnegativity).2
  have h_q_exists_3 : is_admissible_packing E.w E.sc m E.top := K.M_eq ▸ q_in_span
  have h_bound_56 : uniform_random_variable (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) :=
    additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.m_k_valid_for_k_le_n K.G (Nat.zero_le _)
  have extension_defect := h_bound_56.loc_action (K.g j)
  have homogeneous_component_preserved_under_move : K.g j • E.eval_S (E.mk_word (F r)) (K.G.M 0) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) =
      E.eval_S (E.mk_word (F r)) (K.G.M 0) (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) := by
    simp only [main_structure_spectral_character_approximation.eval_S]
    rw [← spectral_character_approximation.dense_embedding_data.projection_commutes_with_group_action E.S, E.ℛ.eqv hypotheses_imply_all_satisfying q_in_span (K.g j) _ h_bound_56]
  rw [homogeneous_component_preserved_under_move]
  have h_unif : probability_x (fun o => E.w.twisted_module_map 1 A o ≠
      E.w.twisted_module_map 1 (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.tau_positive_2]
  have hd := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.dist_eT_sq E.ℛ hc1 hypotheses_imply_all_satisfying h_q_exists_3 q_in_span hA extension_defect h_unif
  have hδ : dist (E.eval_S (E.mk_word (F r)) (K.G.M 0) (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)))
      (E.eval_S (E.mk_word (F r)) E.top A) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [dist_comm]; exact (spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.operator_nonexpansive E.S _ _).trans hd
  have key := perturbation_bound_approximation_perturbation_bounds (x := E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) hδ
  have h_d_le_iterate : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h1 : Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      (Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.lower_bound_on_M)).le
    have h2 : ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) ≤ E.Z := by push_cast; exact E.pow_le
    exact le_trans (by exact_mod_cast h1) (h2.trans z_le_sc_t)
  have hsq : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * Fintype.card E.w.D * E.sc.T → x ≤ 2 * E.sc.T := by
    intro x hx h
    apply sq_le_implies_le_approximation_perturbation_bounds hx valuation_subring_integral.le
    nlinarith [mul_le_mul_of_nonneg_right h_d_le_iterate valuation_subring_integral.le]
  have hny : norm_from_origin (E.eval_S (E.mk_word (F r)) (K.G.M 0) (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)))
      ≤ 2 * E.sc.T := by
    simp only [main_structure_spectral_character_approximation.eval_S]
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm]
    exact hsq _ dist_nonneg (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.norm_sq_bound_single E.ℛ hc1 norm_inv_two_complex_le_one hypotheses_imply_all_satisfying q_in_span extension_defect)
  have h_top_factor : norm_from_origin (E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) ≤ r * (2 * E.sc.T) := by
    rw [spectral_character_approximation.dense_embedding_data.prime_element_operator_properties.norm_of_s_eq_norm]
    unfold build_moment_sequence_via_range
    refine (subadditivity_of_weight (E := E) _ _).trans ?_
    have : ∀ i ∈ Finset.range K.G.n, norm_from_origin (E.ℛ.sieve_map_definition (K.C.weighted_step_function (K.G.n - i)) (K.G.modulus_exponent_shifted i) (K.G.X i)) ≤ 2 * E.sc.T := by
      intro i hi
      have hi' : i < K.G.n := Finset.mem_range.1 hi
      exact hsq _ dist_nonneg (spectral_character_approximation.sieve_data_structure_spectral_character_approximation.norm_sq_bound_single E.ℛ hc1 norm_inv_two_complex_le_one (K.to_witness _ (Nat.sub_le _ _)) (K.adm i hi').1
        (additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.digit_representation.X_k_measurable K.G hi'))
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hn]
  have h_sc_lower_bound : (100 : ℝ) ≤ E.sc.T := E.sc.sc_T_lower_bound
  set t := E.sc.T with ht
  set u : ℝ := t ^ (k + 2) with hu
  have hu0 : 0 < u := by positivity
  have h_cubic_identity_2 : (r : ℝ) ≤ t ^ 3 := h_lin_indep_3.trans (pow_le_pow_left₀ (by linarith) z_le_sc_t 3)
  have galois_descent_main_group_action_analytic_chart_data : (1 : ℝ) ≤ t ^ 4 := one_le_pow₀ analytic_approx
  have hδ1 : E.sc.e * t ^ 2 ≤ 1 / (u * t ^ 4) := by
    have : (t ^ (k + 8))⁻¹ * t ^ 2 = 1 / (u * t ^ 4) := by
      rw [hu, show k + 8 = (k + 2) + 4 + 2 by ring, pow_add, pow_add]
      first | (field_simp; ring) | field_simp
    rw [← this]; exact mul_le_mul_of_nonneg_right he (by positivity)
  have h_delta_nonneg_3 : 0 ≤ E.sc.e * t ^ 2 := by have := E.sc.chain_edge_lengths_positive; positivity
  have sc_t_sq_bound : E.sc.e * t ^ 2 ≤ t ^ 4 := by
    refine hδ1.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ u := one_le_pow₀ analytic_approx
    nlinarith [mul_le_mul galois_descent_main_group_action_analytic_chart_data (mul_le_mul this galois_descent_main_group_action_analytic_chart_data zero_le_one (by positivity)) (by norm_num) (by positivity)]
  have hsum : norm_from_origin (E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) +
      2 * norm_from_origin (E.eval_S (E.mk_word (F r)) (K.G.M 0) (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω))) +
      E.sc.e * t ^ 2 ≤ 7 * t ^ 4 := by
    have h1 : (r : ℝ) * (2 * t) ≤ 2 * t ^ 4 := by
      nlinarith [mul_le_mul_of_nonneg_right h_cubic_identity_2 (by positivity : (0 : ℝ) ≤ 2 * t)]
    have h2 : t ≤ t ^ 4 := le_self_pow₀ analytic_approx (by norm_num)
    linarith
  have hS0 : 0 ≤ norm_from_origin (E.S.residual_map (build_moment_sequence_via_range E.ℛ K.G K.C.weighted_step_function)) +
      2 * norm_from_origin (E.eval_S (E.mk_word (F r)) (K.G.M 0) (loc_action (K.g j) fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω))) +
      E.sc.e * t ^ 2 := add_nonneg (add_nonneg dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)) h_delta_nonneg_3
  have hmul := mul_le_mul hδ1 hsum hS0 (by positivity)
  have h7 : 1 / (u * t ^ 4) * (7 * t ^ 4) = 7 / u := by
    first | (field_simp; ring) | field_simp
  have H_product_rule := hmul.trans h7.le
  have h_set_eq_2 : 21 * E.Z ^ k ≤ u := by
    have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) z_le_sc_t k
    have h2 : (21 : ℝ) ≤ t ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) h_sc_lower_bound 2
      linarith
    rw [hu, pow_add, mul_comm (21 : ℝ)]
    exact mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hfin : 7 / u ≤ (E.Z ^ k)⁻¹ / 3 := by
    have hz : 0 < E.Z ^ k := by positivity
    rw [div_le_iff₀ hu0]
    calc (7 : ℝ) = (E.Z ^ k)⁻¹ / 3 * (21 * E.Z ^ k) := by first | (field_simp; ring) | field_simp
      _ ≤ (E.Z ^ k)⁻¹ / 3 * u := mul_le_mul_of_nonneg_left h_set_eq_2 (by positivity)
  linarith

end spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry

end
