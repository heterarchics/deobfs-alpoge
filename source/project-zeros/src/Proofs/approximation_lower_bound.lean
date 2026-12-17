module
public import Proofs.extension_data_structure
public import Proofs.galois_field_decomposition
public import Proofs.zmod_approximation_lift
public import Proofs.reduction_distance_bounds
public import Proofs.map_distance_parallelogram
public import Proofs.distance_height_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field spectral_character_approximation.lattice_approximation_and_height_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_lower_bound_approximation_perturbation_bounds (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (F : ℕ → main_structure_spectral_character_approximation.quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.bounded_increment_path m r F → ∀ h_filtration_3 : ℕ, cF ≤ h_filtration_3 → ∀ (K : extension_data_structure E m r F h_filtration_3) (j : Fin 2),
      automorphism_family_distance m (E.mk_word (F r)) (E.mk_word (F r)) - (E.Z ^ k)⁻¹ / 3 ≤ inner_product_form (E.S.residual_map (build_moment_sequence_via_M E.ℛ K.G K.C.weighted_step_function)) (E.eval_S (E.mk_word (F r)) (K.G.M 0) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω))) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm witt_map_eq hmn hr h_lin_indep_3 hF h_filtration_3 _ K j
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
  have smear_eq_sum_elim : K.C.weighted_step_function (K.G.n - 0) = E.mk_word (F r) := by
    rw [Nat.sub_zero, K.step_value_eq_word K.G.n le_rfl, hn]
  have hypotheses_imply_all_satisfying : chain_and_tails_property E.w E.sc E.nat_matrix_to_real E.B m (E.mk_word (F r)) := by
    rw [← K.step_value_eq_word r hrn]; exact K.to_witness r hrn
  have q_in_span : is_admissible_packing E.w E.sc m (K.G.M 0) := (K.adm 0 quadratic_form_real_part_nonnegativity).2
  have h_bound_56 : uniform_random_variable (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) :=
    additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.m_k_valid_for_k_le_n K.G (Nat.zero_le _)
  set residual_vector := E.ℛ.sieve_map_definition (E.mk_word (F r)) (K.G.M 0) (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω)) with hy0
  set f : ℕ → E.w.W.M.F := fun i => E.ℛ.sieve_map_definition (K.C.weighted_step_function (K.G.n - i)) (K.G.M i)
    (fun o => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M i) (K.G.lambda_at_least_100 i o)) with hf
  have h_main_bound_3 : inner_product_form (build_moment_sequence_via_M E.ℛ K.G K.C.weighted_step_function) residual_vector ≤
      inner_product_form (E.S.residual_map (build_moment_sequence_via_M E.ℛ K.G K.C.weighted_step_function)) (E.eval_S (E.mk_word (F r)) (K.G.M 0)
        (fun ω => basis_repr_to_zmod (E.w.basis_poly_term 1) (K.G.M 0) (K.G.lambda_at_least_100 0 ω))) := by
    simp only [main_structure_spectral_character_approximation.eval_S]
    exact spectral_character_approximation.main_structure_spectral_character_approximation.approximation_bounds_and_height_estimates.map_distance_nonincreasing E.S _ _
  have height_product_bound_height_invariance_and_dependence : ∑ i ∈ Finset.range K.G.n, inner_product_form (f i) residual_vector ≤ inner_product_form (build_moment_sequence_via_M E.ℛ K.G K.C.weighted_step_function) residual_vector :=
    spectral_character_approximation.main_structure_spectral_character_approximation.distance_and_height_bounds.distance_triangle_inequality_finset _ _ _
  have rational_in_zmultiples_implies_zero : automorphism_family_distance m (E.mk_word (F r)) (E.mk_word (F r)) - E.sc.e * E.sc.T ^ 2 ≤ inner_product_form (f 0) residual_vector := by
    have h := spectral_character_approximation.sieve_data_structure_spectral_character_approximation.resultant_difference_bound E.ℛ hc1 norm_inv_two_complex_le_one hypotheses_imply_all_satisfying hypotheses_imply_all_satisfying q_in_span h_bound_56
    have h_equiv_eq : f 0 = residual_vector := by simp only [hf, hy0, smear_eq_sum_elim]
    rw [h_equiv_eq]
    linarith [(abs_le.1 h).1]
  have finrank_pos_3 : ∀ i ∈ Finset.range (K.G.n - 1), -(E.sc.e * E.sc.T ^ 2) ≤ inner_product_form (f (i + 1)) residual_vector := by
    intro i hi
    have hi' : i + 1 < K.G.n := by have := Finset.mem_range.1 hi; omega
    exact spectral_character_approximation.sieve_data_structure_spectral_character_approximation.pairwise_height_lower_bound E.ℛ hc1 (K.to_witness _ (Nat.sub_le _ _)) hypotheses_imply_all_satisfying (K.adm (i + 1) hi').2 q_in_span
      (additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois.m_k_valid_for_k_le_n K.G hi'.le) h_bound_56
  have hsum : automorphism_family_distance m (E.mk_word (F r)) (E.mk_word (F r)) - K.G.n * (E.sc.e * E.sc.T ^ 2) ≤
      ∑ i ∈ Finset.range K.G.n, inner_product_form (f i) residual_vector := by
    obtain ⟨n', hn'⟩ : ∃ n', K.G.n = n' + 1 := ⟨K.G.n - 1, by omega⟩
    have h_prev := finrank_pos_3
    rw [hn'] at h_prev ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel] at h_prev
    have hs := Finset.sum_le_sum h_prev
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [rational_in_zmultiples_implies_zero]
  set t := E.sc.T with ht
  have h_cubic_identity_2 : (r : ℝ) ≤ t ^ 3 := h_lin_indep_3.trans (pow_le_pow_left₀ (by linarith) z_le_sc_t 3)
  have he0 : 0 ≤ E.sc.e := E.sc.chain_edge_lengths_positive.le
  have h_sq_bound_2 : (K.G.n : ℝ) * (E.sc.e * t ^ 2) ≤ (E.Z ^ k)⁻¹ / 3 := by
    rw [hn]
    have h_set_eq_2 : 3 * E.Z ^ k ≤ t ^ (k + 3) := by
      have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) z_le_sc_t k
      have h2 : (3 : ℝ) ≤ t ^ 3 := le_trans (by norm_num) (le_trans E.sc.sc_T_lower_bound (le_self_pow₀ analytic_approx (by norm_num)))
      rw [pow_add]
      nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
    have hz : 0 < E.Z ^ k := by positivity
    have h3 : (r : ℝ) * (E.sc.e * t ^ 2) ≤ t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) :=
      mul_le_mul h_cubic_identity_2 (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    have h4 : t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) = (t ^ (k + 3))⁻¹ := by
      rw [show k + 8 = (k + 3) + 5 by ring, pow_add]
      field_simp
    rw [h4] at h3
    refine h3.trans ?_
    rw [inv_le_comm₀ (by positivity) (by positivity), show ((E.Z ^ k)⁻¹ / 3)⁻¹ = 3 * E.Z ^ k by
      field_simp]
    exact h_set_eq_2
  linarith [h_main_bound_3, height_product_bound_height_invariance_and_dependence, hsum, h_sq_bound_2]

end spectral_character_approximation.density_estimate_extension.bilinear_form_root_geometry

end
