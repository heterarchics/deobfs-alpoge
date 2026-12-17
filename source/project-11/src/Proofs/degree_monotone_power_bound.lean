import Proofs.witt_vector_approximation
import Proofs.height_poly_evaluation_bound

namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module _root_.diophantine_approximation_height_bounds
  Height bounded_height_framework.V.algebraic_independence_bounding
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)
open Fintype (card)

theorem height_bound_monotonicity_resultant_height_bounds_2 {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : main_estimates_and_descent g P)
    (hg : g ≤ g') : main_estimates_and_descent g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem poly_height_le_mono {ι : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial ι ℤ)}
    (h : bounded_univariate_poly_of_mv g P) (hg : g ≤ g') : bounded_univariate_poly_of_mv g' P :=
  ⟨h.1.trans hg, fun j => height_bound_monotonicity_resultant_height_bounds_2 (h.2 j) hg⟩

theorem fast_growing_pred_monotone {γ ι ζ φ : Type} {g g' : ℕ} {𝒜 : auxiliary_polynomial_data_multivariate_polynomial_homogeneous γ ι ζ φ} (h :
    height_bound_main.is_good_structure g 𝒜)
    (hg : g ≤ g') : height_bound_main.is_good_structure g' 𝒜 :=
  ⟨height_bound_monotonicity_resultant_height_bounds_2 h.1 hg, poly_height_le_mono h.2.1 hg, fun f i => poly_height_le_mono (h.2.2.1 f i) hg,
    fun f => poly_height_le_mono (h.2.2.2 f) hg⟩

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

private theorem nonstrict_growth (hG : dominates_tower a G) {b x E : ℕ} (hE : E ≤ 100) (hx : x ≤ (a + b + 2) ^ E) :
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
  exact nonstrict_growth hG hE hx

private theorem iterate_grow_monotone_number_field_approximation_and_witt_vectors (hG : dominates_tower a G) : Monotone fun i => G^[i] s := by
  refine monotone_nat_of_le_succ fun i => iterate_grow_dominates_power hG i (E := 1) (by norm_num) ?_
  rw [pow_one]
  omega

private theorem iterate_bound_step_number_field_approximation_and_witt_vectors (hG : dominates_tower a G) {x i : ℕ} (hx : x ≤ G^[i] s) : G x ≤ G^[i + 1] s := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem g_upper_bound {x i : ℕ} (hx : x ≤ G^[i] s) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

private theorem iterate_bound_via_a {x i : ℕ} (hx : x ≤ a) : x ≤ (a + G^[i] s + 2) ^ 1 := by
  rw [pow_one]; omega

end step_finite_decomposition

theorem g_prime_lower_bound {a : ℕ} {G G' : ℕ → ℕ} (hS : field_lifting_and_implicit_function a G G')
    {s n k d h_left_kernel property_B_monotone_in_R shift_preserves_span_pair Hc g1 is_norm_on_R2 h_nat_sum_eq km eta2_over_eta3_cubed : ℕ} (hn : n ≤ a) (hd : d ≤ a) (hk : k ≤ s) (h_coeff_vanishes_2 : h_left_kernel ≤ s)
    (hsa : property_B_monotone_in_R = s + a) (h_bound_instance : shift_preserves_span_pair = s + n * k)
    (h_continuous_on : Hc = witt_vector_height_assembly.witt_vector_poly_eval.bounded_model_framework.height_ratio_coefficient G property_B_monotone_in_R) (hg1 : g1 = Hc + property_B_monotone_in_R + n * k)
    (mem_adjoin_inverse_eval : is_norm_on_R2 ≤ G g1) (h_sum_bound_4 : h_nat_sum_eq = G shift_preserves_span_pair + property_B_monotone_in_R)
    (final_assembly_result : km = G h_nat_sum_eq + is_norm_on_R2 + 2 * d * property_B_monotone_in_R * property_B_monotone_in_R + d * property_B_monotone_in_R + 2 * property_B_monotone_in_R + k + 1)
    (hg3 : eta2_over_eta3_cubed = km + G shift_preserves_span_pair + 8 * (property_B_monotone_in_R * property_B_monotone_in_R) + 8 * property_B_monotone_in_R + 8) :
    G eta2_over_eta3_cubed + (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * s) ≤ G' s := by
  have hG : dominates_tower a G := hS.1
  have mono := iterate_grow_monotone_number_field_approximation_and_witt_vectors (s := s) hG
  have hs0 : s ≤ G^[0] s := le_rfl
  have transition_matrix_existence : k ≤ G^[0] s := hk
  have h_iterate_bound_7 : property_B_monotone_in_R ≤ G^[1] s := by
    rw [hsa]
    exact iterate_grow_dominates_power hG 0 (by norm_num)
      (nat_sum_power_bound (by omega) (g_upper_bound hs0) (iterate_bound_via_a le_rfl))
  have h_iterate_bound_2 : shift_preserves_span_pair ≤ G^[1] s := by
    rw [h_bound_instance]
    exact iterate_grow_dominates_power hG 0 (by norm_num) (nat_sum_power_bound (by omega) (g_upper_bound hs0)
      (nat_product_power_bound (iterate_bound_via_a hn) (g_upper_bound transition_matrix_existence)))
  have h_iterate_bound_3 : G shift_preserves_span_pair ≤ G^[2] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_iterate_bound_2
  have iterate_bound_step : G property_B_monotone_in_R ≤ G^[2] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_iterate_bound_7
  have h_iterate_bound_8 : property_B_monotone_in_R ≤ G^[2] s := h_iterate_bound_7.trans (mono (by norm_num))
  have transfer_prop_a : k ≤ G^[2] s := transition_matrix_existence.trans (mono (by norm_num))
  have etale_lifting : 2 ≤ a + G^[2] s + 2 := by omega
  have p1 : 1 ≤ (a + G^[2] s + 2) ^ 0 := by simp
  have pS := g_upper_bound (a := a) h_iterate_bound_8
  have section_map_morphism_pullback := g_upper_bound (a := a) iterate_bound_step
  have pm_identity := nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting p1 pS) (nat_product_power_bound pS pS)
  have ev_negation_identity := nat_product_power_bound section_map_morphism_pullback pm_identity
  have four_arg_typed_product := nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting p1 ev_negation_identity) (nat_product_power_bound pS pS)
  have field_extension_rational_function_closure := nat_sum_power_bound etale_lifting (nat_product_power_bound (nat_sum_power_bound etale_lifting pS p1) four_arg_typed_product) ev_negation_identity
  have h_hc_bound : Hc = (property_B_monotone_in_R + 1) * (1 + G property_B_monotone_in_R * (1 + property_B_monotone_in_R + property_B_monotone_in_R * property_B_monotone_in_R) + property_B_monotone_in_R * property_B_monotone_in_R) +
      G property_B_monotone_in_R * (1 + property_B_monotone_in_R + property_B_monotone_in_R * property_B_monotone_in_R) := by rw [h_continuous_on]; rfl
  have h_g1_le_cube : g1 ≤ G^[3] s := by
    rw [hg1, h_hc_bound]
    exact iterate_grow_dominates_power hG 2 (by norm_num) (nat_sum_power_bound etale_lifting (nat_sum_power_bound etale_lifting field_extension_rational_function_closure pS)
      (nat_product_power_bound (iterate_bound_via_a hn) (g_upper_bound transfer_prop_a)))
  have g_shift_bound : h_nat_sum_eq ≤ G^[3] s := by
    rw [h_sum_bound_4]
    exact iterate_grow_dominates_power hG 2 (by norm_num) (nat_sum_power_bound etale_lifting (g_upper_bound h_iterate_bound_3) pS)
  have h_seminorm_iter : is_norm_on_R2 ≤ G^[4] s := mem_adjoin_inverse_eval.trans (iterate_bound_step_number_field_approximation_and_witt_vectors hG h_g1_le_cube)
  have h_iterate_bound_5 : G h_nat_sum_eq ≤ G^[4] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG g_shift_bound
  have h_iterate_bound : property_B_monotone_in_R ≤ G^[4] s := h_iterate_bound_7.trans (mono (by norm_num))
  have tk_plus_one_le : k ≤ G^[4] s := transition_matrix_existence.trans (mono (by norm_num))
  have h_matroid_closure : s ≤ G^[4] s := hs0.trans (mono (by norm_num))
  have iterate_le_group : h_left_kernel ≤ G^[4] s := h_coeff_vanishes_2.trans (hs0.trans (mono (by norm_num)))
  have integrality_adjoint_kernel : 2 ≤ a + G^[4] s + 2 := by omega
  have r1 : 1 ≤ (a + G^[4] s + 2) ^ 0 := by simp
  have r2 : 2 ≤ (a + G^[4] s + 2) ^ 1 := by rw [pow_one]; omega
  have reindex_multiset_element := iterate_bound_via_a (G := G) (s := s) (i := 4) hd
  have multiply_by_function_linear_map := g_upper_bound (a := a) h_iterate_bound
  have km_le_iterate : km ≤ G^[5] s := by
    rw [final_assembly_result]
    have t1 := nat_sum_power_bound integrality_adjoint_kernel (g_upper_bound h_iterate_bound_5) (g_upper_bound h_seminorm_iter)
    have t2 := nat_sum_power_bound integrality_adjoint_kernel t1 (nat_product_power_bound (nat_product_power_bound (nat_product_power_bound r2 reindex_multiset_element) multiply_by_function_linear_map) multiply_by_function_linear_map)
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := nat_sum_power_bound integrality_adjoint_kernel (nat_sum_power_bound integrality_adjoint_kernel t2 (nat_product_power_bound reindex_multiset_element multiply_by_function_linear_map)) (nat_product_power_bound r2 multiply_by_function_linear_map)
    exact iterate_grow_dominates_power hG 4 (by norm_num) (nat_sum_power_bound integrality_adjoint_kernel (nat_sum_power_bound integrality_adjoint_kernel bound_on_bind_one_pow_lie_lattice_entry_bounds (g_upper_bound tk_plus_one_le)) r1)
  have x1 := nat_sum_power_bound integrality_adjoint_kernel (nat_product_power_bound (nat_product_power_bound r2 reindex_multiset_element) (g_upper_bound iterate_le_group)) r1
  have C0prime_lower_bound := nat_sum_power_bound integrality_adjoint_kernel (nat_product_power_bound (nat_product_power_bound r2 (nat_sum_power_bound integrality_adjoint_kernel reindex_multiset_element r1)) (g_upper_bound h_seminorm_iter)) r1
  have h_iterated_bound_2 : (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * s) ≤ G^[5] s :=
    iterate_grow_dominates_power hG 4 (by norm_num) (nat_product_power_bound x1 (nat_product_power_bound C0prime_lower_bound (g_upper_bound h_matroid_closure)))
  have h_shift_le : G shift_preserves_span_pair ≤ G^[5] s := h_iterate_bound_3.trans (mono (by norm_num))
  have prop_b_mono : property_B_monotone_in_R ≤ G^[5] s := h_iterate_bound_7.trans (mono (by norm_num))
  have completion_graph_closure : 2 ≤ a + G^[5] s + 2 := by omega
  have jacobian_wronskian_descent_2 : 8 ≤ (a + G^[5] s + 2) ^ 3 := by
    have := Nat.pow_le_pow_left completion_graph_closure 3
    norm_num at this
    exact this
  have tsum_power_series := g_upper_bound (a := a) prop_b_mono
  have h_eta_bound_3 : eta2_over_eta3_cubed ≤ G^[6] s := by
    rw [hg3]
    exact iterate_grow_dominates_power hG 5 (by norm_num) (nat_sum_power_bound completion_graph_closure (nat_sum_power_bound completion_graph_closure (nat_sum_power_bound completion_graph_closure (nat_sum_power_bound completion_graph_closure
      (g_upper_bound km_le_iterate) (g_upper_bound h_shift_le)) (nat_product_power_bound jacobian_wronskian_descent_2 (nat_product_power_bound tsum_power_series tsum_power_series))) (nat_product_power_bound jacobian_wronskian_descent_2 tsum_power_series)) jacobian_wronskian_descent_2)
  have h_eta_bound_6 : G eta2_over_eta3_cubed ≤ G^[7] s := iterate_bound_step_number_field_approximation_and_witt_vectors hG h_eta_bound_3
  have h_iterate_le_2 : (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * s) ≤ G^[7] s :=
    h_iterated_bound_2.trans (mono (by norm_num))
  have z_sub_x_ne_zero : G eta2_over_eta3_cubed + (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * s) ≤ G^[8] s :=
    iterate_grow_dominates_power hG 7 (by norm_num) (nat_sum_power_bound (by omega) (g_upper_bound h_eta_bound_6) (g_upper_bound h_iterate_le_2))
  exact (z_sub_x_ne_zero.trans (mono (by norm_num : 8 ≤ 9))).trans (hS.2 s)

theorem exponential_power_bound_witt_vector_approximation_2 {Q E X T : ℕ} (h : E + X ≤ T) : (Q + 2) ^ E * X ≤ (Q + 2) ^ T := by
  calc (Q + 2) ^ E * X ≤ (Q + 2) ^ E * (Q + 2) ^ X := by
        gcongr
        exact X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) X)
    _ = (Q + 2) ^ (E + X) := (pow_add _ _ _).symm
    _ ≤ (Q + 2) ^ T := Nat.pow_le_pow_right (by omega) h

theorem existence_small_real_multiplier {P P' sz d h_left_kernel is_norm_on_R2 : ℕ} {δ h_main_result_4 : ℝ} (hP : 1 ≤ P)
    (h_one_le_sz : 1 ≤ sz) (h_delta_g_le : 1 ≤ (sz : ℝ) * δ) (h_product_lower_bound : 1 ≤ (P : ℝ) * h_main_result_4)
    (h_bound_ge : P * (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * sz) ≤ P') :
    ∃ product_triple_homomorphism : ℝ, 1 ≤ P' * product_triple_homomorphism ∧ 0 < product_triple_homomorphism ∧ product_triple_homomorphism ≤ 1 ∧ product_triple_homomorphism ≤ h_main_result_4 ∧ 2 * d * h_left_kernel * product_triple_homomorphism ≤ h_main_result_4 ∧
      ((d : ℝ) + 1) * is_norm_on_R2 * product_triple_homomorphism ≤ δ / 2 := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = P * (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * sz) := ⟨_, rfl⟩
  have b_pos_x : 0 < B := by
    rw [hB]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have h_b_le_c_n : (0 : ℝ) < B := by exact_mod_cast b_pos_x
  have h_bound_exponent_eq : (B : ℝ) = P * (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * sz) := by
    rw [hB]; push_cast; ring
  have rho_le_bound : 0 < h_main_result_4 := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg P)
  have h_one_le_sz_2 : (1 : ℝ) ≤ sz := by exact_mod_cast h_one_le_sz
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hδ : 0 < δ := pos_of_mul_pos_right (by linarith) (Nat.cast_nonneg sz)
  have hX1 : (1 : ℝ) ≤ (2 * (d + 1) * is_norm_on_R2 + 1) * sz :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (by positivity)) h_one_le_sz_2
  have h_r_bound_le_qy : (1 : ℝ) ≤ P * (2 * d * h_left_kernel + 1) :=
    one_le_mul_of_one_le_of_one_le wronskian_valuation_bounds_2 (le_add_of_nonneg_left (by positivity))
  have hm : 1 / (B : ℝ) ≤ h_main_result_4 / (2 * d * h_left_kernel + 1) := by
    rw [div_le_div_iff₀ h_b_le_c_n (by positivity), one_mul, h_bound_exponent_eq]
    have h1 : (1 : ℝ) * (2 * d * h_left_kernel + 1) * 1 ≤
        (P * h_main_result_4) * (2 * d * h_left_kernel + 1) * ((2 * (d + 1) * is_norm_on_R2 + 1) * sz) := by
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
  · have hm : 1 / (B : ℝ) ≤ δ / (2 * (d + 1) * is_norm_on_R2 + 1) := by
      rw [div_le_div_iff₀ h_b_le_c_n (by positivity), one_mul, h_bound_exponent_eq]
      have h1 : (1 : ℝ) * (2 * (d + 1) * is_norm_on_R2 + 1) * 1 ≤
          (P * (2 * d * h_left_kernel + 1)) * (2 * (d + 1) * is_norm_on_R2 + 1) * (sz * δ) := by
        gcongr
      linarith
    have := (le_div_iff₀ (by positivity)).mp hm
    have h0 : 0 ≤ 1 / (B : ℝ) := by positivity
    linear_combination this / 2 + h0 / 2
end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
