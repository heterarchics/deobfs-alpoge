import Proofs.rational_function_persistence
import Proofs.witt_vector_height_bounds_2

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds Height
open bounded_height_framework.V bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.V.number_field_p_adic_transfer.reduction_step_mod_p bounded_height_framework.V.number_field_p_adic_transfer.finsupp_weight_filtration
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

private theorem integrality_degree_monotone_polynomial_homogenization_lift {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

private theorem property_monotone_in_degree_mv_poly_degree_monotonicity {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : bounded_univariate_poly_of_mv g P) (hg : g ≤ g') : bounded_univariate_poly_of_mv g' P :=
  ⟨h.1.trans hg, fun j => integrality_degree_monotone_polynomial_homogenization_lift (h.2 j) hg⟩

private theorem upward_closed_field_jacobian_criterion_main_3 {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : auxiliary_decomposition_data_height_bound_specialization γ ι ζ φ} (h : is_good_parameter g 𝒜)
    (hg : g ≤ g') : is_good_parameter g' 𝒜 :=
  ⟨integrality_degree_monotone_polynomial_homogenization_lift h.1 hg, property_monotone_in_degree_mv_poly_degree_monotonicity h.2.1 hg, fun f i => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.1 f i) hg,
    fun f => property_monotone_in_degree_mv_poly_degree_monotonicity (h.2.2.2 f) hg⟩

section power_lift_condition
variable {M x y i j : ℕ}
private theorem nat_sum_power_bound (hM : 2 ≤ M) (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) :
    x + y ≤ M ^ (max i j + 1) := by
  have h1 : M ^ i ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : M ^ j ≤ M ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * M ^ max i j ≤ M ^ max i j * M := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hM
  rw [pow_succ]
  omega

private theorem nat_product_power_bound (hx : x ≤ M ^ i) (hy : y ≤ M ^ j) : x * y ≤ M ^ (i + j) :=
  (pow_add M i j).symm ▸ Nat.mul_le_mul hx hy

end power_lift_condition

section step_finite_decomposition
variable {a s : ℕ} {G : ℕ → ℕ}

private theorem grow_function_dominates_power (hG : dominates_tower a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
    x ≤ G b := by
  have lam_ge_hundred : 100 ≤ (a + 10) ^ 2 := by
    have := Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2
    norm_num at this ⊢
    exact this
  calc x ≤ (a + b + 2) ^ E := hx
    _ ≤ (a + b + 2) ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right (by omega) (hE.trans lam_ge_hundred)
    _ ≤ G b := hG.2 b

private theorem iterate_grow_dominates_power (hG : dominates_tower a G) {x E : ℕ} (i : ℕ) (hE : E ≤ 100)
    (hx : x ≤ (a + G^[i] s + 2) ^ E) : x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact grow_function_dominates_power hG hE hx

private theorem iterate_grow_monotone_number_field_approximation_and_witt_vectors (hG : dominates_tower a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => iterate_grow_dominates_power hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem iterate_bound_step_number_field_approximation_and_witt_vectors (hG : dominates_tower a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem iterate_bound_linear_number_field_approximation_and_witt_vectors {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem iterate_bound_via_a {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end step_finite_decomposition

private theorem lift_linear_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G')
    {s n k d h_left_kernel property_B_monotone_in_R shift_preserves_span_pair Hc g1 almost_commutes_with_matrix h_nat_sum_eq km eta2_over_eta3_cubed : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (h_coeff_vanishes_2 : h_left_kernel ≤ s)
    (hsa : property_B_monotone_in_R = s + a) (h_bound_instance : shift_preserves_span_pair = s + n * k)
    (h_continuous_on : Hc = bounded_height_framework.independent_pair_structure.bounded_model_framework.height_ratio_coefficient G property_B_monotone_in_R) (hg1 : g1 = Hc + property_B_monotone_in_R + n * k)
    (mem_adjoin_inverse_eval : almost_commutes_with_matrix ≤ G g1) (h_sum_bound_5 : h_nat_sum_eq = G shift_preserves_span_pair + property_B_monotone_in_R)
    (final_assembly_result : km = G h_nat_sum_eq + almost_commutes_with_matrix + 2 * d * property_B_monotone_in_R * property_B_monotone_in_R + d * property_B_monotone_in_R + 2 * property_B_monotone_in_R + k + 1)
    (hg3 : eta2_over_eta3_cubed = km + G shift_preserves_span_pair + 8 * (property_B_monotone_in_R * property_B_monotone_in_R) + 8 * property_B_monotone_in_R + 8) :
    G eta2_over_eta3_cubed + (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * s) ≤ G' s := by
  have hG : dominates_tower a G := hS.1
  have mono := iterate_grow_monotone_number_field_approximation_and_witt_vectors (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have transition_matrix_existence : k ≤ G^[0] s := hk
  have h_iterate_bound_10 : property_B_monotone_in_R ≤ G^[1] s := by
    rw [hsa]
    exact iterate_grow_dominates_power hG 0 (by norm_num)
      (nat_sum_power_bound (by omega) (iterate_bound_linear_number_field_approximation_and_witt_vectors hs0) (iterate_bound_via_a le_rfl))
  have h_iterate_bound_3 : shift_preserves_span_pair ≤ G^[1] s := by
    rw [h_bound_instance]
    exact iterate_grow_dominates_power hG 0 (by norm_num) (nat_sum_power_bound (by omega) (iterate_bound_linear_number_field_approximation_and_witt_vectors hs0)
      (nat_product_power_bound (iterate_bound_via_a hn) (iterate_bound_linear_number_field_approximation_and_witt_vectors transition_matrix_existence)))
  have h_iterate_bound_4 : G shift_preserves_span_pair ≤ G^[2] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_iterate_bound_3
  have iterate_bound_step : G property_B_monotone_in_R ≤ G^[2] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_iterate_bound_10
  have h_iterate_bound_11 : property_B_monotone_in_R ≤ G^[2] s := h_iterate_bound_10.trans (mono (by norm_num))
  have transfer_prop_a : k ≤ G^[2] s := transition_matrix_existence.trans (mono (by norm_num))
  have etale_lifting : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := iterate_bound_linear_number_field_approximation_and_witt_vectors (a := a) h_iterate_bound_11
  have section_map_morphism_pullback := iterate_bound_linear_number_field_approximation_and_witt_vectors (a := a) iterate_bound_step
  have pm_identity := nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting p1 pS) (nat_product_power_bound pS pS)
  have ev_negation_identity := nat_product_power_bound section_map_morphism_pullback pm_identity
  have four_arg_typed_product := nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting p1 ev_negation_identity) (nat_product_power_bound pS pS)
  have field_extension_rational_function_closure := nat_sum_power_bound etale_lifting (nat_product_power_bound (nat_sum_power_bound etale_lifting pS p1) four_arg_typed_product) ev_negation_identity
  have h_hc_bound : Hc = (property_B_monotone_in_R + 1) * (1 + G property_B_monotone_in_R * (1 + property_B_monotone_in_R + property_B_monotone_in_R * property_B_monotone_in_R) + property_B_monotone_in_R * property_B_monotone_in_R) +
      G property_B_monotone_in_R * (1 + property_B_monotone_in_R + property_B_monotone_in_R * property_B_monotone_in_R) := by rw [h_continuous_on]; rfl
  have h_g1_le_cube : g1 ≤ G^[3] s := by
    rw [hg1, h_hc_bound]
    exact iterate_grow_dominates_power hG 2 (by norm_num) (nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting field_extension_rational_function_closure pS)
      (nat_product_power_bound (iterate_bound_via_a hn) (iterate_bound_linear_number_field_approximation_and_witt_vectors transfer_prop_a)))
  have g_shift_bound : h_nat_sum_eq ≤ G^[3] s := by
    rw [h_sum_bound_5]
    exact iterate_grow_dominates_power hG 2 (by norm_num) (nat_sum_power_bound etale_lifting (iterate_bound_linear_number_field_approximation_and_witt_vectors h_iterate_bound_4) pS)
  have h_seminorm_iter : almost_commutes_with_matrix ≤ G^[4] s := mem_adjoin_inverse_eval.trans (iterate_bound_step_number_field_approximation_and_witt_vectors hG h_g1_le_cube)
  have h_iterate_bound_8 : G h_nat_sum_eq ≤ G^[4] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG g_shift_bound
  have h_iterate_bound : property_B_monotone_in_R ≤ G^[4] s := h_iterate_bound_10.trans (mono (by norm_num))
  have tk_plus_one_le : k ≤ G^[4] s := transition_matrix_existence.trans (mono (by norm_num))
  have h_matroid_closure : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have iterate_le_group : h_left_kernel ≤ G^[4] s := h_coeff_vanishes_2.trans (hs0.trans (mono (by norm_num)))
  have integrality_adjoint_kernel : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have reindex_multiset_element := iterate_bound_via_a (G := G) (s := s) (i := 4) hd
  have multiply_by_function_linear_map := iterate_bound_linear_number_field_approximation_and_witt_vectors (a := a) h_iterate_bound
  have km_le_iterate : km ≤ G^[5] s := by
    rw [final_assembly_result]
    have t1 := nat_sum_power_bound integrality_adjoint_kernel (iterate_bound_linear_number_field_approximation_and_witt_vectors h_iterate_bound_8) (iterate_bound_linear_number_field_approximation_and_witt_vectors h_seminorm_iter)
    have t2 := nat_sum_power_bound integrality_adjoint_kernel t1 (nat_product_power_bound (nat_product_power_bound (nat_product_power_bound r2 reindex_multiset_element) multiply_by_function_linear_map) multiply_by_function_linear_map)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := nat_sum_power_bound integrality_adjoint_kernel (nat_sum_power_bound integrality_adjoint_kernel t2 (nat_product_power_bound reindex_multiset_element multiply_by_function_linear_map)) (nat_product_power_bound r2 multiply_by_function_linear_map)
    exact iterate_grow_dominates_power hG 4 (by norm_num) (nat_sum_power_bound integrality_adjoint_kernel (nat_sum_power_bound integrality_adjoint_kernel bound_on_bind_one_pow_lie_lattice_entry_bounds (iterate_bound_linear_number_field_approximation_and_witt_vectors tk_plus_one_le)) r1)
  have x1 := nat_sum_power_bound integrality_adjoint_kernel (nat_product_power_bound (nat_product_power_bound r2 reindex_multiset_element) (iterate_bound_linear_number_field_approximation_and_witt_vectors iterate_le_group)) r1
  have C0prime_lower_bound := nat_sum_power_bound integrality_adjoint_kernel (nat_product_power_bound (nat_product_power_bound r2 (nat_sum_power_bound integrality_adjoint_kernel reindex_multiset_element r1)) (iterate_bound_linear_number_field_approximation_and_witt_vectors h_seminorm_iter)) r1
  have h_iterated_bound_4 : (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * s) ≤ G^[5] s :=
    iterate_grow_dominates_power hG 4 (by norm_num) (nat_product_power_bound x1 (nat_product_power_bound C0prime_lower_bound (iterate_bound_linear_number_field_approximation_and_witt_vectors h_matroid_closure)))
  have h_shift_le : G shift_preserves_span_pair ≤ G^[5] s := h_iterate_bound_4.trans (mono (by norm_num))
  have prop_b_mono : property_B_monotone_in_R ≤ G^[5] s := h_iterate_bound_10.trans (mono (by norm_num))
  have completion_graph_closure : 2 ≤ a + G^[5] s + 2 := by omega
  have jacobian_wronskian_descent_2 : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left completion_graph_closure 3
    norm_num at this
    exact this
  have tsum_power_series := iterate_bound_linear_number_field_approximation_and_witt_vectors (a := a) prop_b_mono
  have h_eta_bound_3 : eta2_over_eta3_cubed ≤ G^[6] s := by
    rw [hg3]
    exact iterate_grow_dominates_power hG 5 (by norm_num) (nat_sum_power_bound completion_graph_closure (nat_sum_power_bound completion_graph_closure (nat_sum_power_bound completion_graph_closure (nat_sum_power_bound completion_graph_closure
      (iterate_bound_linear_number_field_approximation_and_witt_vectors km_le_iterate) (iterate_bound_linear_number_field_approximation_and_witt_vectors h_shift_le)) (nat_product_power_bound jacobian_wronskian_descent_2 (nat_product_power_bound tsum_power_series tsum_power_series))) (nat_product_power_bound jacobian_wronskian_descent_2 tsum_power_series)) jacobian_wronskian_descent_2)
  have h_eta_bound_6 : G eta2_over_eta3_cubed ≤ G^[7] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_eta_bound_3
  have h_iterate_le_2 : (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * s) ≤ G^[7] s :=
    h_iterated_bound_4.trans (mono (by norm_num))
  have z_sub_x_ne_zero : G eta2_over_eta3_cubed + (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * s) ≤ G^[8] s :=
    iterate_grow_dominates_power hG 7 (by norm_num) (nat_sum_power_bound (by omega) (iterate_bound_linear_number_field_approximation_and_witt_vectors h_eta_bound_6) (iterate_bound_linear_number_field_approximation_and_witt_vectors h_iterate_le_2))
  exact (z_sub_x_ne_zero.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

private theorem power_bound_exponent {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

private theorem exists_small_scaling_factor_number_field_approximation_and_witt_vectors {P P' sz d h_left_kernel almost_commutes_with_matrix : ℕ} {δ h_main_result_7 : ℝ} (hP : 1 ≤ P)
    (h_one_le_sz : 1 ≤ sz) (h_delta_g_le : 1 ≤ (sz : ℝ) * δ) (h_product_lower_bound_2 : 1 ≤ (P : ℝ) * h_main_result_7)
    (h_bound_ge : P * (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * sz) ≤ P') :
    ∃ product_triple_homomorphism : ℝ, 1 ≤ P' * product_triple_homomorphism ∧ 0 < product_triple_homomorphism ∧ product_triple_homomorphism ≤ 1 ∧ product_triple_homomorphism ≤ h_main_result_7 ∧ 2 * d * h_left_kernel * product_triple_homomorphism ≤ h_main_result_7 ∧
      ((d : ℝ) + 1) * almost_commutes_with_matrix * product_triple_homomorphism ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * sz) := ⟨_, rfl⟩
  have b_pos_x : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have h_b_le_c_n : (0 : ℝ) < B := by exact_mod_cast b_pos_x
  have h_bound_exponent_eq : (B : ℝ) = P * (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * sz) := by
    rw [hB]; push_cast; ring
  have rho_le_bound : 0 < h_main_result_7 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have h_one_le_sz_2 : (1 : ℝ) ≤ sz := by exact_mod_cast h_one_le_sz
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * almost_commutes_with_matrix + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) h_one_le_sz_2
  have h_r_bound_le_qy : (1 : ℝ) ≤ P * (2 * d * h_left_kernel + 1) :=
    one_le_mul_of_one_le_of_one_le wronskian_valuation_bounds_2 (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ h_main_result_7 / (2 * d * h_left_kernel + 1) := by
    rw [div_le_div_iff₀ h_b_le_c_n (by positivity), one_mul, h_bound_exponent_eq]
    have h1 : (1 : ℝ) * (2 * d * h_left_kernel + 1) * 1 ≤
        (P * h_main_result_7) * (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * sz) := by
      gcongr
    linarith
  refine ⟨1 / B, ?_, by positivity, ?_,
    hm.trans (div_le_self rho_le_bound.le (le_add_of_nonneg_left (by positivity))), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ h_b_le_c_n, one_mul]
    exact_mod_cast hB ▸ h_bound_ge
  · rw [div_le_one h_b_le_c_n]; exact_mod_cast b_pos_x
  · have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this + h0
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * almost_commutes_with_matrix + 1) := by
      rw [div_le_div_iff₀ h_b_le_c_n (by positivity), one_mul, h_bound_exponent_eq]
      have h1 : (1 : ℝ) * (2 * (d + 1) * almost_commutes_with_matrix + 1) * 1 ≤
          (P * (2 * d * h_left_kernel + 1)) * (2 * (d + 1) * almost_commutes_with_matrix + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2

theorem main_result_placeholder_number_field_approximation_and_witt_vectors : step_input_to_final := by
  intro a G G' hS polynomial_bound_implies_main merge rho_def input h_input quot γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d sz Q δ C0 r
    hW hn witness_2 h_coeff_4 h_bound_57 hsize hcover h_delta_g_le strong_kernel_prop h_con_seq
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have f_is_additive : house_bound_and_subadditive_height := height_function_axioms_number_field_p_adic_transfer_3
  obtain ⟨-, -, denominator⟩ := integers_condition_holds_unconditionally height_function_axioms_number_field_p_adic_transfer_3
  have h_one_le_sz : 1 ≤ sz := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h, Nat.cast_zero, zero_mul] at h_delta_g_le; linarith
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have card_gamma_le_sz : card γ ≤ sz := by omega
  obtain ⟨property_B_monotone_in_R, hsa⟩ : ∃ property_B_monotone_in_R : ℕ, property_B_monotone_in_R = sz + a := ⟨_, rfl⟩
  have h_sz_le_mono_bound : sz ≤ property_B_monotone_in_R := by omega
  have h_card_le_bound : card γ ≤ property_B_monotone_in_R := by omega
  have h_card_bound_30 : card (σ ⊕ ν) ≤ property_B_monotone_in_R := by rw [Fintype.card_sum]; omega
  obtain ⟨shift_preserves_span_pair, h_bound_instance⟩ : ∃ shift_preserves_span_pair : ℕ, shift_preserves_span_pair = sz + n * k := ⟨_, rfl⟩
  obtain ⟨den, cof, num, h_denom, h_product_bound, hnum, hpres⟩ :=
    rho_def γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e shift_preserves_span_pair hW (by omega) (upward_closed_field_jacobian_criterion_main_3 hcover (by omega))
  obtain ⟨h_nat_sum_eq, h_sum_bound_5⟩ : ∃ h_nat_sum_eq : ℕ, h_nat_sum_eq = G shift_preserves_span_pair + property_B_monotone_in_R := ⟨_, rfl⟩
  obtain ⟨Hc, h_continuous_on⟩ : ∃ Hc : ℕ, Hc = bounded_height_framework.independent_pair_structure.bounded_model_framework.height_ratio_coefficient G property_B_monotone_in_R := ⟨_, rfl⟩
  obtain ⟨g1, hg1⟩ : ∃ g1 : ℕ, g1 = Hc + property_B_monotone_in_R + n * k := ⟨_, rfl⟩
  obtain ⟨almost_commutes_with_matrix, seminorm_bound, mem_adjoin_inverse_eval⟩ :=
    merge ζ φ d (n * k) g1 (Hc : ℝ) (by omega) (by exact_mod_cast (by omega : Hc ≤ g1))
  obtain ⟨km, final_assembly_result⟩ : ∃ km : ℕ, km = G h_nat_sum_eq + almost_commutes_with_matrix + 2 * d * property_B_monotone_in_R * property_B_monotone_in_R + d * property_B_monotone_in_R + 2 * property_B_monotone_in_R + k + 1 :=
    ⟨_, rfl⟩
  have h_alg_map_mem : G h_nat_sum_eq ≤ km := by omega
  have degree_le_x : k + 1 ≤ km := by omega
  have km_pos : 0 < km := by omega
  have transition_bound : (almost_commutes_with_matrix : ℝ) ≤ km := by exact_mod_cast (show almost_commutes_with_matrix ≤ km by omega)
  have h_det_ne_zero_9 : 2 * d * Fintype.card (σ ⊕ ν) * (sz : ℝ) ≤ km := by
    have h1 : 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ 2 * d * property_B_monotone_in_R * property_B_monotone_in_R :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h_card_bound_30) h_sz_le_mono_bound
    exact_mod_cast (show 2 * d * Fintype.card (σ ⊕ ν) * sz ≤ km by omega)
  have card_plus_two_le_km : (d : ℝ) * Fintype.card γ ≤ km := by
    have h1 : d * Fintype.card γ ≤ d * property_B_monotone_in_R := Nat.mul_le_mul_left _ h_card_le_bound
    exact_mod_cast (show d * Fintype.card γ ≤ km by omega)
  have h_km_pos : (0 : ℝ) < km := by exact_mod_cast km_pos
  have h_inv_km_le : 1 / (km : ℝ) ≤ δ / 2 := by
    have h1 : (2 * sz : ℝ) ≤ km := by exact_mod_cast (show 2 * sz ≤ km by omega)
    rw [div_le_div_iff₀ h_km_pos two_pos]
    nlinarith [mul_le_mul_of_nonneg_right h1 hδ.le]
  obtain ⟨eta2_over_eta3_cubed, hg3⟩ : ∃ eta2_over_eta3_cubed : ℕ, eta2_over_eta3_cubed = km + G shift_preserves_span_pair + 8 * (property_B_monotone_in_R * property_B_monotone_in_R) + 8 * property_B_monotone_in_R + 8 := ⟨_, rfl⟩
  have h_card_sum_3 : n + km + d + e + card (Option γ) + card (independent_pair_structure (σ ⊕ ν) φ) + card (germ_implicit_function ζ φ) +
      card (Option σ) ≤ eta2_over_eta3_cubed := by
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    have h2 : card φ * (2 * card ζ) ≤ 2 * (property_B_monotone_in_R * property_B_monotone_in_R) := by
      have := Nat.mul_le_mul (show card φ ≤ property_B_monotone_in_R by omega) (show card ζ ≤ property_B_monotone_in_R by omega)
      calc card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
        _ ≤ 2 * (property_B_monotone_in_R * property_B_monotone_in_R) := by omega
    omega
  have sigma_threshold : card (Option σ) + d ≤ a := by rw [Fintype.card_option]; omega
  obtain ⟨h_main_result_7, h_product_lower_bound_2, h_polynomial_bound⟩ := polynomial_bound_implies_main (Option γ) (independent_pair_structure (σ ⊕ ν) φ) (germ_implicit_function ζ φ) (Option σ) den
    num independent_pair_structure.embed_option_sigma (.inr (.inr 0)) n km d e eta2_over_eta3_cubed Q r sigma_threshold hn km_pos h_card_sum_3
    (integrality_degree_monotone_polynomial_homogenization_lift h_denom (by omega)) (fun l => integrality_degree_monotone_polynomial_homogenization_lift (hnum l) (by omega)) h_con_seq
  have hE := lift_linear_bound hS (h_left_kernel := card γ) (show n ≤ a by omega) (show d ≤ a by omega)
    (show k ≤ sz by omega) card_gamma_le_sz hsa h_bound_instance h_continuous_on hg1 seminorm_bound h_sum_bound_5 final_assembly_result hg3
  have h_bound_ge : (Q + 2) ^ G eta2_over_eta3_cubed * (2 * d * card γ + 1) * ((2 * (d + 1) * almost_commutes_with_matrix + 1) * sz) ≤
      (Q + 2) ^ G' sz := by
    rw [mul_assoc]; exact power_bound_exponent hE
  have one_le_power_times : 1 ≤ (((Q + 2) ^ G eta2_over_eta3_cubed : ℕ) : ℝ) * h_main_result_7 := by push_cast; exact h_product_lower_bound_2
  obtain ⟨product_triple_homomorphism, h_prop_4, h_pos_4, h_product_le_one, hom_bound, h_card_product_bound, h_delta_le_rho_delta⟩ :=
    exists_small_scaling_factor_number_field_approximation_and_witt_vectors (Nat.one_le_pow _ _ (by omega)) h_one_le_sz h_delta_g_le one_le_power_times h_bound_ge
  refine ⟨product_triple_homomorphism, by push_cast at h_prop_4; exact h_prop_4, ?_⟩
  intro F _ _ hd J c t ϑ pa pb hdisc hI hc h_norm_sq_nonneg h_threshold_pos hD bounded_integral_power_and_root hβ hfin hinf horder
  have ball_weighted_finsupp : discr_log_bound_height_bound_monomial_system F ≤ product_triple_homomorphism * J := hdisc
  have h_discr_bound : 1 ≤ discr_log_bound_height_bound_monomial_system F := (f_is_additive F).1
  have j_squared_eq_neg_one : 0 < J := pos_of_mul_pos_right (by linarith) h_pos_4.le
  have hJ1 : 1 ≤ J := by
    have := mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one
    linarith
  have h_discr_log_le_j : discr_log_bound_height_bound_monomial_system F ≤ J := ball_weighted_finsupp.trans (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
  have log_house_nonneg_2 : ∀ x : 𝓞 F, 0 ≤ log_house x := fun x => ((f_is_additive F).2 x 0).2.2.2.1
  have h_log_house_eq : ∀ m : ℤ, log_house (m : 𝓞 F) = negation_vector m := fun m => ((f_is_additive F).2 0 0).2.2.2.2.2.2.2.2.2 m
  have hdR : (finrank ℚ F : ℝ) = d := by rw [hd]
  have inj := IsFractionRing.injective (𝓞 F) F
  have h_nonneg_prod_2 : C0 * J ≤ sz * J := mul_le_mul_of_nonneg_right strong_kernel_prop j_squared_eq_neg_one.le
  have h_sz_j_le_bound : (sz : ℝ) * J ≤ property_B_monotone_in_R * J :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_sz_le_mono_bound) j_squared_eq_neg_one.le
  have h_extra_5 : ∀ j, ht (c j) ≤ J := fun j => (hc j).trans (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
  have htJ : ∀ l, ht (t l) ≤ sz * J := fun l => (h_norm_sq_nonneg l).trans h_nonneg_prod_2
  have ht_le_sz_mul_j : ht ϑ ≤ sz * J := h_threshold_pos.trans h_nonneg_prod_2
  have hquot : ∀ P, bounded_univariate_poly_of_mv sz P → ht (poly_eval_via_split_hom c t ϑ P / ring_hom_from_pq c t 𝒜.D) ≤ Hc * J :=
    fun P hP => h_continuous_on ▸ bounded_height_framework.independent_pair_structure.bounded_model_framework.height_ratio_bound_height_bounds_and_ax_schwarz_zilber quot (integrality_degree_monotone_polynomial_homogenization_lift hcover.1 h_sz_le_mono_bound)
      (property_monotone_in_degree_mv_poly_degree_monotonicity hP h_sz_le_mono_bound) h_card_le_bound h_card_bound_30 c t ϑ J hJ1 h_extra_5 (fun l => (htJ l).trans h_sz_j_le_bound)
      (ht_le_sz_mul_j.trans h_sz_j_le_bound)
  have hz : ∀ f i, ht (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) ≤ Hc * J :=
    fun f i => hquot _ (hcover.2.2.1 f i)
  have h_bound_23 : ∀ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D ≠ 0 ∧
      ht (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) ≤ Hc * J :=
    fun f => ⟨div_ne_zero (hβ f) hD, hquot _ (hcover.2.2.2 f)⟩
  obtain ⟨star_direction_dichotomy, point_y_coordinate, denominator_bound_2, denominator_bound, hyc⟩ := denominator F γ c
  obtain ⟨analytic_polynomial_approximation, opaque_satisfies_relation_at_tau, h_denominator_rel, h_denominator_prop, specialization_transfer_preservation_polynomial_evaluation_and_n⟩ := denominator F (σ ⊕ ν) t
  have hSc : ∑ g, ht (c g) ≤ Fintype.card γ * (product_triple_homomorphism * J) :=
    calc ∑ g, ht (c g) ≤ ∑ _g : γ, product_triple_homomorphism * J := Finset.sum_le_sum fun g _ => hc g
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSt : ∑ l, ht (t l) ≤ Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J) :=
    calc ∑ l, ht (t l) ≤ ∑ _l : σ ⊕ ν, (sz : ℝ) * J :=
        Finset.sum_le_sum fun l _ => (h_norm_sq_nonneg l).trans h_nonneg_prod_2
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_log_bound_19 : Real.log star_direction_dichotomy ≤ d * (Fintype.card γ * (product_triple_homomorphism * J)) := by
    rw [← hdR]; exact denominator_bound.trans (mul_le_mul_of_nonneg_left hSc (Nat.cast_nonneg _))
  have mem_hypothesis : ∀ g, log_house (point_y_coordinate g) ≤ 2 * d * (Fintype.card γ * (product_triple_homomorphism * J)) := fun g => by
    rw [← hdR]; exact (hyc g).2.trans (mul_le_mul_of_nonneg_left hSc (by positivity))
  have log_prime_ideal_bound : Real.log analytic_polynomial_approximation ≤ d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by
    rw [← hdR]; exact h_denominator_prop.trans (mul_le_mul_of_nonneg_left hSt (Nat.cast_nonneg _))
  have h_log_house_bound_17 : ∀ l, log_house (opaque_satisfies_relation_at_tau l) ≤ 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := fun l => by
    rw [← hdR]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).2.trans (mul_le_mul_of_nonneg_left hSt (by positivity))
  have log_house_eq_log : log_house (star_direction_dichotomy : 𝓞 F) = Real.log star_direction_dichotomy := by
    rw [← log_eq_cast_log star_direction_dichotomy denominator_bound_2, ← h_log_house_eq]; norm_cast
  have log_house_eq : log_house (analytic_polynomial_approximation : 𝓞 F) = Real.log analytic_polynomial_approximation := by
    rw [← log_eq_cast_log analytic_polynomial_approximation h_denominator_rel, ← h_log_house_eq]; norm_cast
  have h_card_bound_28 : 2 * d * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) ≤ km * J := by
    have := mul_le_mul_of_nonneg_right h_det_ne_zero_9 j_squared_eq_neg_one.le
    linarith
  obtain ⟨nn, ww, indexed_scalar_family, gg, U, M, μ, h_main_6, obtain_second_component_2, norm_sq_bound, hyg, h_10, fiber_product, h_bound_29, obtain_witness_2, omega1_relation, h_last_11, obtain_component_2, hS0, fiber_product_construction,
    hnorm⟩ :=
    mem_adjoin_inverse_eval F hd J (fun f i => poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D)
      (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) pa pb h_discr_log_le_j hz h_bound_23 hfin hinf
  obtain ⟨pair_zero_eq_encode_decode_state, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS0
  have h_nonneg_4 : 0 ≤ h_main_6 := (log_house_nonneg_2 _).trans (norm_sq_bound pair_zero_eq_encode_decode_state true).2.1
  have h_sum_nonneg_5 : 0 ≤ obtain_second_component_2 := (log_house_nonneg_2 _).trans (hyg pair_zero_eq_encode_decode_state).1
  let x : independent_pair_structure (σ ⊕ ν) φ → 𝓞 F := Sum.elim (fun o => o.elim (analytic_polynomial_approximation : 𝓞 F) opaque_satisfies_relation_at_tau)
    (Sum.elim
      (fun q => if q.2 = 2 then indexed_scalar_family q.1 else if q.2 = 3 then gg q.1 else nn q.1 (decide (q.2 = 1)))
      (fun j => if j = 0 then U else M))
  let w' : germ_implicit_function ζ φ → 𝓞 F := fun o => o.elim μ fun q => ww q.1 q.2.1 q.2.2
  let off_diagonal_block : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ → 𝓞 F := Sum.elim x w'
  let c' : Option γ → 𝓞 F := fun o => o.elim (star_direction_dichotomy : 𝓞 F) point_y_coordinate
  let τ : independent_pair_structure (σ ⊕ ν) φ ⊕ germ_implicit_function ζ φ → ℝ := Sum.elim
    (Sum.elim (fun _ => (km : ℝ))
      (Sum.elim (fun q => if q.2 = 2 then obtain_second_component_2 / J else if q.2 = 3 then (km : ℝ) else h_main_6 / J)
        (fun j => if j = 0 then (km : ℝ) else log_house M / J)))
    (fun o => o.elim (km : ℝ) fun _ => h_main_6 / J)
  have hxd : ∀ f s, x (independent_pair_structure.mk_n_pair f s) = nn f s := by intro f s; cases s <;> rfl
  have hx2 : ∀ f, x (.inr (.inl (f, 2))) = indexed_scalar_family f := fun f => rfl
  have hx3 : ∀ f, x (.inr (.inl (f, 3))) = gg f := fun f => rfl
  have hP := (hpres F (fun o => algebraMap (𝓞 F) F (c' o))
    (fun v => algebraMap (𝓞 F) F (x v))).2 c t ϑ
    (fun g => by
      change algebraMap (𝓞 F) F (point_y_coordinate g) = algebraMap (𝓞 F) F (star_direction_dichotomy : 𝓞 F) * c g
      rw [map_natCast]; exact (hyc g).1)
    (fun l => by
      change algebraMap (𝓞 F) F (opaque_satisfies_relation_at_tau l) = algebraMap (𝓞 F) F (analytic_polynomial_approximation : 𝓞 F) * t l
      rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n l).1) bounded_integral_power_and_root
  dsimp only at hP
  obtain ⟨h_first_component_4, -, h_p_witness⟩ := hP
  have h_tau_2 := fun j s => bilinear_form_expansion_height_multivariate_poly_evaluation_bounds (n * k) (fun v => algebraMap (𝓞 F) F (x v)) (ring_hom_from_pq c t 𝒜.D)
    (fun f => poly_eval_via_split_hom c t ϑ (𝒜.β f)) hD hβ j s
  have hS : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 2)))) *
      algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f true)) ^ (n * k) /
        (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (indexed_scalar_family f : F) * nn f true ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx2, hxd]
    try rfl
  have det_diophantine : ∑ f, algebraMap (𝓞 F) F (x (.inr (.inl (f, 3)))) *
      algebraMap (𝓞 F) F (x (independent_pair_structure.mk_n_pair f false)) ^ (n * k) /
        (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) =
      ∑ f, (gg f : F) * nn f false ^ (n * k) / (poly_eval_via_split_hom c t ϑ (𝒜.β f) / ring_hom_from_pq c t 𝒜.D) := by
    simp only [hx3, hxd]
    try rfl
  have H_product_rule : ∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f _ => hβ f
  have kernel_nonzero : ∀ {u : 𝓞 F}, u ≠ 0 → algebraMap (𝓞 F) F u ≠ 0 :=
    fun hu h => hu (inj (by rw [h, map_zero]))
  have hunit : IsUnit (ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o))
      (fun v => algebraMap (𝓞 F) F (x v)) den) := by
    refine h_first_component_4.mpr ⟨?_, ?_, isUnit_iff_ne_zero.mpr hD, fun f => isUnit_iff_ne_zero.mpr (hβ f),
      ?_, ?_, ?_⟩
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero (Nat.cast_ne_zero.mpr denominator_bound_2.ne'))
    · exact isUnit_iff_ne_zero.mpr (kernel_nonzero (Nat.cast_ne_zero.mpr h_denominator_rel.ne'))
    · intro f s
      rw [hxd]
      exact isUnit_iff_ne_zero.mpr (kernel_nonzero (norm_sq_bound f s).1)
    · intro j
      fin_cases j
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero h_bound_29)
      · exact isUnit_iff_ne_zero.mpr (kernel_nonzero omega1_relation)
    · rw [h_tau_2, hS]
      exact isUnit_iff_ne_zero.mpr (mul_ne_zero H_product_rule hS0)
  have hden : algebraMap (𝓞 F) F (ring_hom_from_pq c' x den) =
      ring_hom_from_pq (fun o => algebraMap (𝓞 F) F (c' o)) (fun v => algebraMap (𝓞 F) F (x v)) den :=
    split_eval_commutes_algebra_map _ _ _
  have hrel := (h_p_witness hunit (fun l => algebraMap (𝓞 F) F (w' l))).mpr ⟨fun f s i => by
      change ring_hom_from_pq c t 𝒜.D * algebraMap (𝓞 F) F (ww f s i) = _
      have hw : algebraMap (𝓞 F) F (ww f s i) = algebraMap (𝓞 F) F (nn f s) *
          (poly_eval_via_split_hom c t ϑ (𝒜.z f i) / ring_hom_from_pq c t 𝒜.D) := ((norm_sq_bound f s).2.2 i).1
      rw [hxd, hw]
      field_simp, by
      rw [h_tau_2, h_tau_2, hS, det_diophantine]
      change algebraMap (𝓞 F) F M * _ = algebraMap (𝓞 F) F U * (_ + algebraMap (𝓞 F) F μ * _)
      linear_combination (∏ f, poly_eval_via_split_hom c t ϑ (𝒜.β f)) * fiber_product_construction⟩
  have h_seminorm_le : (almost_commutes_with_matrix : ℝ) * J ≤ km * J := mul_le_mul_of_nonneg_right transition_bound j_squared_eq_neg_one.le
  have h_extra_5 : 2 * ((d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J))) ≤ h_main_result_7 * J := by
    have := mul_le_mul_of_nonneg_right h_card_product_bound j_squared_eq_neg_one.le
    linear_combination this
  have h_nonneg_product_14 : 0 ≤ (d : ℝ) * (Fintype.card γ * (product_triple_homomorphism * J)) := by positivity
  have hpost : 0 ≤ (d : ℝ) * (Fintype.card (σ ⊕ ν) * ((sz : ℝ) * J)) := by positivity
  have existence_special_eigenvector : auxiliary_solution_data den num km h_main_result_7 J c' off_diagonal_block τ (star_direction_dichotomy : ℤ) := by
    refine ⟨ball_weighted_finsupp.trans (mul_le_mul_of_nonneg_right ?_ j_squared_eq_neg_one.le), ?_, ?_, ?_, ?_, ?_⟩
    · exact hom_bound
    · intro o
      cases o with
      | none =>
        change log_house (star_direction_dichotomy : 𝓞 F) ≤ h_main_result_7 * J
        rw [log_house_eq_log]
        linear_combination h_log_bound_19 + h_nonneg_product_14 + h_extra_5
      | some g =>
        change log_house (point_y_coordinate g) ≤ h_main_result_7 * J
        linear_combination mem_hypothesis g + h_extra_5
    · rintro ((o | ⟨f, j⟩ | j) | o)
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house (analytic_polynomial_approximation : 𝓞 F) ≤ km * J
          rw [log_house_eq]
          linear_combination log_prime_ideal_bound + hpost + h_card_bound_28
        | some l =>
          exact ⟨(h_log_house_bound_17 l).trans h_card_bound_28, le_rfl⟩
      · fin_cases j
        · refine ⟨?_, ?_⟩
          · change log_house (nn f false) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f false).2.1
          · change h_main_6 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (nn f true) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (norm_sq_bound f true).2.1
          · change h_main_6 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house (indexed_scalar_family f) ≤ obtain_second_component_2 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact (hyg f).1
          · change obtain_second_component_2 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact fiber_product.trans h_seminorm_le
        · refine ⟨?_, le_rfl⟩
          change log_house (gg f) ≤ km * J
          exact (hyg f).2.trans h_seminorm_le
      · fin_cases j
        · refine ⟨?_, le_rfl⟩
          change log_house U ≤ km * J
          exact obtain_witness_2.trans h_seminorm_le
        · refine ⟨?_, ?_⟩
          · change log_house M ≤ log_house M / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']
          · change log_house M / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]
            exact (h_last_11.trans (mul_le_mul_of_nonneg_left h_discr_log_le_j (Nat.cast_nonneg almost_commutes_with_matrix))).trans h_seminorm_le
      · cases o with
        | none =>
          refine ⟨?_, le_rfl⟩
          change log_house μ ≤ km * J
          exact obtain_component_2.trans h_seminorm_le
        | some q =>
          obtain ⟨f, s, i⟩ := q
          refine ⟨?_, ?_⟩
          · change log_house (ww f s i) ≤ h_main_6 / J * J
            rw [div_mul_cancel₀ _ j_squared_eq_neg_one.ne']; exact ((norm_sq_bound f s).2.2 i).2
          · change h_main_6 / J ≤ km
            rw [div_le_iff₀ j_squared_eq_neg_one]; exact h_10.trans h_seminorm_le
    · intro h0
      have k_nonneg : ring_hom_from_pq c' x den = 0 := h0
      exact hunit.ne_zero (by rw [← hden, k_nonneg, map_zero])
    · intro l
      change ring_hom_from_pq c' x den * w' l = ring_hom_from_pq c' x (num l)
      apply inj
      rw [map_mul, hden, split_eval_commutes_algebra_map]
      exact hrel l
    · refine ⟨Nat.cast_ne_zero.mpr denominator_bound_2.ne', ?_⟩
      rw [log_eq_cast_log star_direction_dichotomy denominator_bound_2]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left j_squared_eq_neg_one.le h_product_le_one)
        (by positivity : (0 : ℝ) ≤ d * Fintype.card γ)
      have h2 := mul_le_mul_of_nonneg_right card_plus_two_le_km j_squared_eq_neg_one.le
      linear_combination h_log_bound_19 + h1 + h2
  have log_sum_bound_2 : 0 ≤ log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J) := by
    have := log_house_nonneg_2 M
    positivity
  have h_log_bound_24 : ((d : ℝ) * (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J)) + 1 / km) * J ≤
      negation_vector (Algebra.norm ℤ (off_diagonal_block (.inl (.inr (.inr 0))))) := by
    change _ ≤ negation_vector (Algebra.norm ℤ U)
    have expand : ((d : ℝ) * (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J)) + 1 / km) * J =
        d * log_house M + d * (obtain_second_component_2 + ((n * k : ℕ) : ℝ) * h_main_6) + 1 / km * J := by
      field_simp
      ring
    rw [expand]
    have h_a : (d : ℝ) * log_house M ≤ d * (almost_commutes_with_matrix * discr_log_bound_height_bound_monomial_system F) := mul_le_mul_of_nonneg_left h_last_11 (Nat.cast_nonneg d)
    have h_seminorm_bound : ((d : ℝ) + 1) * almost_commutes_with_matrix * discr_log_bound_height_bound_monomial_system F ≤ ((d : ℝ) + 1) * almost_commutes_with_matrix * (product_triple_homomorphism * J) :=
      mul_le_mul_of_nonneg_left ball_weighted_finsupp (by positivity)
    have h_c : ((d : ℝ) + 1) * almost_commutes_with_matrix * product_triple_homomorphism * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_delta_le_rho_delta j_squared_eq_neg_one.le
    have h_e : 1 / (km : ℝ) * J ≤ δ / 2 * J := mul_le_mul_of_nonneg_right h_inv_km_le j_squared_eq_neg_one.le
    linear_combination hnorm + horder + h_a + h_seminorm_bound + h_c + h_e
  have weighted_monomial_function : ∀ (p : ℕ) [Fact p.Prime], km < p → ¬ (p : ℤ) ∣ (star_direction_dichotomy : ℤ) →
      ∀ s : 𝓞 F →+* WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), decomposition_data_divisor_weight_renamings p _ n (specialize (s ∘ c') den)
        (fun l => specialize (s ∘ c') (num l)) independent_pair_structure.embed_option_sigma (.inr (.inr 0)) τ
        (log_house M / J + obtain_second_component_2 / J + ((n * k : ℕ) : ℝ) * (h_main_6 / J)) e km := by
    intro p _ hp h_prime_contains s
    have not_dvd : ¬ p ∣ star_direction_dichotomy := fun h => h_prime_contains (Int.natCast_dvd_natCast.mpr h)
    have hsN : IsUnit (s (star_direction_dichotomy : 𝓞 F)) := by
      rw [map_natCast]
      apply WittVector.isUnit_of_coeff_zero_ne_zero
      have h1 : (star_direction_dichotomy : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)).coeff 0 =
          WittVector.constantCoeff (star_direction_dichotomy : WittVector p (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) := rfl
      rw [h1, map_natCast]
      exact fun h0 => not_dvd ((CharP.cast_eq_zero_iff (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p star_direction_dichotomy).mp h0)
    have hu : s (star_direction_dichotomy : 𝓞 F) * ↑hsN.unit⁻¹ = 1 := hsN.mul_val_inv
    have h_t_mem_invariant := ideal_scaling_preservation hI star_direction_dichotomy point_y_coordinate (fun g => (hyc g).1) s _ hu
    have himp := h_bound_57 p (by omega) _ h_t_mem_invariant
    have s_comp_c_eq : ∀ g, (s ∘ c') (some g) = (s ∘ c') none * (↑hsN.unit⁻¹ * s (point_y_coordinate g)) := fun g => by
      change s (point_y_coordinate g) = s (star_direction_dichotomy : 𝓞 F) * (↑hsN.unit⁻¹ * s (point_y_coordinate g))
      rw [← mul_assoc, hu, one_mul]
    have hτ : ∀ f, τ (.inl (independent_pair_structure.mk_n_pair f true)) ≤ h_main_6 / J ∧
        τ (.inl (.inr (.inl (f, 2)))) ≤ obtain_second_component_2 / J ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ h_main_6 / J :=
      fun f => ⟨le_of_eq rfl, le_of_eq rfl, fun i => le_of_eq rfl⟩
    have : Nonempty φ := ⟨pair_zero_eq_encode_decode_state⟩
    exact input γ σ ν ζ φ 𝒜 n k e h_nat_sum_eq den cof num hn hW hpres (by omega)
      (upward_closed_field_jacobian_criterion_main_3 hcover (by omega)) (integrality_degree_monotone_polynomial_homogenization_lift h_denom (by omega))
      (integrality_degree_monotone_polynomial_homogenization_lift h_product_bound (by omega)) (fun l => integrality_degree_monotone_polynomial_homogenization_lift (hnum l) (by omega)) p (s ∘ c') _
      s_comp_c_eq himp τ (h_main_6 / J) (obtain_second_component_2 / J) (div_nonneg h_nonneg_4 j_squared_eq_neg_one.le) hτ km h_alg_map_mem
  have group_convolution_form := h_polynomial_bound F hd J _ c' off_diagonal_block τ (star_direction_dichotomy : ℤ) existence_special_eigenvector log_sum_bound_2 h_log_bound_24 weighted_monomial_function
  exact diophantine_approximation_transfer_height_multivariate_poly_evaluation_bounds f_is_additive _ (analytic_polynomial_approximation : 𝓞 F) (Nat.cast_ne_zero.mpr h_denominator_rel.ne')
    (fun l => opaque_satisfies_relation_at_tau (.inl l)) (fun l => t (.inl l)) rfl (fun l => rfl)
    (fun l => by rw [map_natCast]; exact (specialization_transfer_preservation_polynomial_evaluation_and_n (.inl l)).1) group_convolution_form

end bounded_height_framework.V.four_distinct_indices

