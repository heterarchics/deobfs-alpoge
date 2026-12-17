module
public import Proofs.lattice_eval_orthogonal
public import Proofs.inner_product_boxplus_ops

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.main_existence_theorem
open entropy_decomposition_determinant normed_smul_metric_space

variable {L : Type*} [valued_complete_lattice L]

theorem isometry_distance_bound (g : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) (hg : Isometry g) (height_product_bound_height_invariance_and_dependence : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F symplectic_change_of_basis : step_function_structure_entropy_decomposition_determinant L} {o orthogonal_pair_l : ℝ} (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair F symplectic_change_of_basis) (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F symplectic_change_of_basis y)
    (hu : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F symplectic_change_of_basis u) (squared_polynomial_bound : g F = F) (primitive_recursive_primitive_recursive_approximation_3 : fin_sum_inclusion y F = 0) (huF : fin_sum_inclusion u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (h_y_le_u_sq : fin_sum_inclusion y u ≤ fin_sum_inclusion u (g y) + orthogonal_pair_l) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * orthogonal_pair_l + 2 * o * (p_adic_norm_formula ((y ⊞₂ u) ⊞₂ F) + p_adic_norm_formula u) := by
  obtain ⟨p, hp⟩ : ∃ p : step_function_structure_entropy_decomposition_determinant L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have h_red : ∀ x, p_adic_norm_formula (g x) = p_adic_norm_formula x := fun x => by
    unfold p_adic_norm_formula
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, op_commutativity y u, h_le_two_s_minus_t.smooth_add_assoc hu hy, op_commutativity u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, h_le_two_s_minus_t.smooth_add_assoc hy hu]
  have h_height_decomp : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, height_product_bound_height_invariance_and_dependence]
  have inner_product_zero_4 : fin_sum_inclusion F (y ⊞₂ u) = 0 := by
    rw [h_le_two_s_minus_t.bilinear_addition_formula hy hu, hermitian_trace_form_symmetric F y, hermitian_trace_form_symmetric F u, primitive_recursive_primitive_recursive_approximation_3, huF]; ring
  have hp2 : p_adic_norm_formula p ^ 2 = p_adic_norm_formula y ^ 2 + p_adic_norm_formula u ^ 2 + p_adic_norm_formula F ^ 2 + 2 * fin_sum_inclusion y u := by
    rw [hp, norm_sq_expansion (y ⊞₂ u) F, hermitian_trace_form_symmetric (y ⊞₂ u) F, inner_product_zero_4, norm_sq_expansion y u]; ring
  have hA : fin_sum_inclusion (y ⊞₂ F) p = p_adic_norm_formula y ^ 2 + p_adic_norm_formula F ^ 2 + fin_sum_inclusion y u := by
    rw [e1, inner_product_identities.inner_op_left, norm_sq_expansion, hermitian_trace_form_symmetric (y ⊞₂ F) u, h_le_two_s_minus_t.additive_pairing hy hu, primitive_recursive_primitive_recursive_approximation_3, huF,
      hermitian_trace_form_symmetric u y]; ring
  have hB : fin_sum_inclusion (g p) (g (y ⊞₂ F)) = fin_sum_inclusion (y ⊞₂ F) p := by rw [hermitian_trace_form_symmetric, inner_isometry_preserved hg h0]
  have hC : fin_sum_inclusion (g p) (g (y ⊞₂ F)) - fin_sum_inclusion (g p) (y ⊞₂ F) ≤ p_adic_norm_formula p * o := by
    have h := inner_lipschitz_in_second_arg (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [h_red] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (norm_nonneg_normed_cone_structure_3 _))
  have hD : fin_sum_inclusion (g p) (y ⊞₂ F) + fin_sum_inclusion (g p) u ≤ fin_sum_inclusion (g p) p := by
    have h := additive_pairing (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : fin_sum_inclusion u (g y) + fin_sum_inclusion u (g (u ⊞₂ F)) ≤ fin_sum_inclusion u (g p) := by
    rw [h_height_decomp]; exact additive_pairing _ _ _
  have hF : fin_sum_inclusion u (u ⊞₂ F) - fin_sum_inclusion u (g (u ⊞₂ F)) ≤ p_adic_norm_formula u * o := by
    have h := inner_lipschitz_in_second_arg u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (norm_nonneg_normed_cone_structure_3 _))
  have hG : fin_sum_inclusion u (u ⊞₂ F) = p_adic_norm_formula u ^ 2 := by rw [inner_product_identities.inner_op_left, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * p_adic_norm_formula p ^ 2 - 2 * fin_sum_inclusion (g p) p := by
    rw [dist_sq_expansion_normed_cone_structure, h_red, hermitian_trace_form_symmetric]; ring
  have hcu : fin_sum_inclusion (g p) u = fin_sum_inclusion u (g p) := hermitian_trace_form_symmetric _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, h_y_le_u_sq]

theorem isometry_inner_product_bound (g : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) (hg : Isometry g) (height_product_bound_height_invariance_and_dependence : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F symplectic_change_of_basis a scaled_height C lam_phi_x_submodule h_prop_2 param_x h_aux_9 : step_function_structure_entropy_decomposition_determinant L} {term_qobevq κ H υ : ℝ} (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair F symplectic_change_of_basis)
    (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F symplectic_change_of_basis y) (hu : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F symplectic_change_of_basis u) (squared_polynomial_bound : g F = F)
    (mul_support_subset : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair param_x h_aux_9) (h_orthogonal_all_levels_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate param_x h_aux_9 ((y ⊞₂ u) ⊞₂ F)) (h_orthogonal_scaled : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate param_x h_aux_9 scaled_height)
    (term_mrdlpp : dist (g a ⊞₂ param_x) (scaled_height ⊞₂ param_x) ≤ term_qobevq) (hC : scaled_height ⊞₂ C = lam_phi_x_submodule ⊞₂ F) (h_height_bound_35 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F symplectic_change_of_basis lam_phi_x_submodule)
    (orthogonal_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair lam_phi_x_submodule h_prop_2) (h1 : 0 ≤ fin_sum_inclusion F a) (h2 : 0 ≤ fin_sum_inclusion y C) (h3 : 0 ≤ fin_sum_inclusion u C) (h4 : 0 ≤ fin_sum_inclusion u h_prop_2)
    (h5 : 0 ≤ fin_sum_inclusion F h_prop_2) (primitive_recursive_primitive_recursive_approximation_3 : fin_sum_inclusion y F ≤ 0) (huF : fin_sum_inclusion u F ≤ 0) (hκ : p_adic_norm_formula F ^ 2 - κ ≤ fin_sum_inclusion F C) (hH : -H ≤ fin_sum_inclusion y h_prop_2) (ratio_eq_first_third : υ ≤ fin_sum_inclusion u a) :
    fin_sum_inclusion y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * p_adic_norm_formula a +
      term_qobevq * p_adic_norm_formula ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : step_function_structure_entropy_decomposition_determinant L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at h_orthogonal_all_levels_2 ⊢
  have h_red : ∀ x, p_adic_norm_formula (g x) = p_adic_norm_formula x := fun x => by
    unfold p_adic_norm_formula
    rw [← hg.dist_eq x 0, h0]
  have hpk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F symplectic_change_of_basis p := by rw [hp]; exact h_le_two_s_minus_t.between_add_closed (h_le_two_s_minus_t.between_add_closed hy hu) h_le_two_s_minus_t.mirror_point_n
  have s1 : fin_sum_inclusion a y + fin_sum_inclusion a u ≤ fin_sum_inclusion a p := by
    have h := additive_pairing a y u
    have h' := additive_pairing a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ fin_sum_inclusion a F := by rw [hermitian_trace_form_symmetric]; exact h1
    linarith
  have s2 : fin_sum_inclusion a p = fin_sum_inclusion (g a) (g p) := (inner_isometry_preserved hg h0 a p).symm
  have cancellation_mod_three : fin_sum_inclusion (g a) (g p) - fin_sum_inclusion (g a) p ≤ dist p (g p) * p_adic_norm_formula a := by
    have h := inner_lipschitz_in_second_arg (g a) (g p) p
    rw [h_red, dist_comm] at h
    linarith [mul_comm (p_adic_norm_formula a) (dist p (g p))]
  have existence_bound_nat_param : fin_sum_inclusion p (g a) ≤ fin_sum_inclusion p scaled_height + term_qobevq * p_adic_norm_formula p := by
    have h := additive_pairing p (g a) param_x
    have h' := inner_lipschitz_in_second_arg p (g a ⊞₂ param_x) (scaled_height ⊞₂ param_x)
    have h'' := mul_support_subset.additive_pairing h_orthogonal_scaled h_orthogonal_all_levels_2
    have h_a4_ne_zero := mul_le_mul_of_nonneg_left term_mrdlpp (norm_nonneg_normed_cone_structure_3 p)
    linarith [mul_comm (p_adic_norm_formula p) term_qobevq]
  have iterated_ack_right_bound : fin_sum_inclusion p scaled_height + fin_sum_inclusion p C ≤ fin_sum_inclusion p lam_phi_x_submodule + fin_sum_inclusion p F := by
    have h := additive_pairing p scaled_height C
    rw [hC, h_le_two_s_minus_t.additive_pairing h_height_bound_35 hpk] at h
    exact h
  have e6_weight_finset := orthogonal_pair.determinant_increases_distance p
  have e7_weight_finset : fin_sum_inclusion p F ≤ p_adic_norm_formula F ^ 2 := by
    have h : fin_sum_inclusion F p = p_adic_norm_formula F ^ 2 + fin_sum_inclusion F (y ⊞₂ u) := by
      rw [hp, op_commutativity (y ⊞₂ u) F, inner_product_identities.inner_op_left]
    rw [h_le_two_s_minus_t.bilinear_addition_formula hy hu, hermitian_trace_form_symmetric F y, hermitian_trace_form_symmetric F u] at h
    rw [hermitian_trace_form_symmetric]; linarith
  have h_combined_bound : p_adic_norm_formula F ^ 2 - κ ≤ fin_sum_inclusion p C := by
    have h := additive_pairing C (y ⊞₂ u) F
    have h' := additive_pairing C y u
    rw [← hp] at h
    linarith [hermitian_trace_form_symmetric C y, hermitian_trace_form_symmetric C u, hermitian_trace_form_symmetric C F, hermitian_trace_form_symmetric C p]
  have h_shift_result : -H ≤ fin_sum_inclusion p h_prop_2 := by
    have h := additive_pairing h_prop_2 (y ⊞₂ u) F
    have h' := additive_pairing h_prop_2 y u
    rw [← hp] at h
    linarith [hermitian_trace_form_symmetric h_prop_2 y, hermitian_trace_form_symmetric h_prop_2 u, hermitian_trace_form_symmetric h_prop_2 F, hermitian_trace_form_symmetric h_prop_2 p]
  have c1 : fin_sum_inclusion a y = fin_sum_inclusion y a := hermitian_trace_form_symmetric _ _
  have c2 : fin_sum_inclusion a u = fin_sum_inclusion u a := hermitian_trace_form_symmetric _ _
  have abs_le_one_cases : fin_sum_inclusion (g a) p = fin_sum_inclusion p (g a) := hermitian_trace_form_symmetric _ _
  linarith

end additive_combinatorics_sieve.Field.main_existence_theorem
