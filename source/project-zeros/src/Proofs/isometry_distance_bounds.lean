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
    (h0 : g 0 = 0) {y u F analytic_growth_bounds : step_function_structure_entropy_decomposition_determinant L} {o orthogonal_pair_l : ℝ} (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair F analytic_growth_bounds) (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F analytic_growth_bounds y)
    (hu : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F analytic_growth_bounds u) (squared_polynomial_bound : g F = F) (primitive_recursive_primitive_recursive_approximation_3 : inner_product_form y F = 0) (huF : inner_product_form u F = 0)
    (hdy : dist (g (y ⊞₂ F)) (y ⊞₂ F) ≤ o) (hdu : dist (g (u ⊞₂ F)) (u ⊞₂ F) ≤ o)
    (h_y_le_u_sq : inner_product_form y u ≤ inner_product_form u (g y) + orthogonal_pair_l) :
    dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) ^ 2 ≤ 2 * orthogonal_pair_l + 2 * o * (norm_from_origin ((y ⊞₂ u) ⊞₂ F) + norm_from_origin u) := by
  obtain ⟨p, hp⟩ : ∃ p : step_function_structure_entropy_decomposition_determinant L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp]
  have h_red : ∀ x, norm_from_origin (g x) = norm_from_origin x := fun x => by
    unfold norm_from_origin
    rw [← hg.dist_eq x 0, h0]
  have e1 : p = (y ⊞₂ F) ⊞₂ u := by
    rw [hp, op_commutativity y u, h_le_two_s_minus_t.indep_add_assoc hu hy, op_commutativity u]
  have e2 : p = y ⊞₂ (u ⊞₂ F) := by rw [hp, h_le_two_s_minus_t.indep_add_assoc hy hu]
  have h_height_decomp : g p = g y ⊞₂ g (u ⊞₂ F) := by rw [e2, height_product_bound_height_invariance_and_dependence]
  have inner_product_zero_4 : inner_product_form F (y ⊞₂ u) = 0 := by
    rw [h_le_two_s_minus_t.weight_self_box_sum hy hu, inner_symm_normed_cone_structure F y, inner_symm_normed_cone_structure F u, primitive_recursive_primitive_recursive_approximation_3, huF]; ring
  have hp2 : norm_from_origin p ^ 2 = norm_from_origin y ^ 2 + norm_from_origin u ^ 2 + norm_from_origin F ^ 2 + 2 * inner_product_form y u := by
    rw [hp, norm_sq_expansion (y ⊞₂ u) F, inner_symm_normed_cone_structure (y ⊞₂ u) F, inner_product_zero_4, norm_sq_expansion y u]; ring
  have hA : inner_product_form (y ⊞₂ F) p = norm_from_origin y ^ 2 + norm_from_origin F ^ 2 + inner_product_form y u := by
    rw [e1, inner_product_identities.inner_op_left, norm_sq_expansion, inner_symm_normed_cone_structure (y ⊞₂ F) u, h_le_two_s_minus_t.additive_pairing hy hu, primitive_recursive_primitive_recursive_approximation_3, huF,
      inner_symm_normed_cone_structure u y]; ring
  have hB : inner_product_form (g p) (g (y ⊞₂ F)) = inner_product_form (y ⊞₂ F) p := by rw [inner_symm_normed_cone_structure, inner_isometry_preserved hg h0]
  have hC : inner_product_form (g p) (g (y ⊞₂ F)) - inner_product_form (g p) (y ⊞₂ F) ≤ norm_from_origin p * o := by
    have h := inner_lipschitz_in_second_arg (g p) (g (y ⊞₂ F)) (y ⊞₂ F)
    rw [h_red] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdy (norm_nonneg_normed_cone_structure_3 _))
  have hD : inner_product_form (g p) (y ⊞₂ F) + inner_product_form (g p) u ≤ inner_product_form (g p) p := by
    have h := additive_pairing (g p) (y ⊞₂ F) u
    rwa [← e1] at h
  have hE : inner_product_form u (g y) + inner_product_form u (g (u ⊞₂ F)) ≤ inner_product_form u (g p) := by
    rw [h_height_decomp]; exact additive_pairing _ _ _
  have hF : inner_product_form u (u ⊞₂ F) - inner_product_form u (g (u ⊞₂ F)) ≤ norm_from_origin u * o := by
    have h := inner_lipschitz_in_second_arg u (u ⊞₂ F) (g (u ⊞₂ F))
    rw [dist_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left hdu (norm_nonneg_normed_cone_structure_3 _))
  have hG : inner_product_form u (u ⊞₂ F) = norm_from_origin u ^ 2 := by rw [inner_product_identities.inner_op_left, huF]; ring
  have hd : dist p (g p) ^ 2 = 2 * norm_from_origin p ^ 2 - 2 * inner_product_form (g p) p := by
    rw [dist_sq_expansion_normed_cone_structure, h_red, inner_symm_normed_cone_structure]; ring
  have hcu : inner_product_form (g p) u = inner_product_form u (g p) := inner_symm_normed_cone_structure _ _
  rw [hd]
  nlinarith [hp2, hA, hB, hC, hD, hE, hF, hG, hcu, h_y_le_u_sq]

theorem isometry_inner_product_bound (g : step_function_structure_entropy_decomposition_determinant L → step_function_structure_entropy_decomposition_determinant L) (hg : Isometry g) (height_product_bound_height_invariance_and_dependence : ∀ x x', g (x ⊞₂ x') = g x ⊞₂ g x')
    (h0 : g 0 = 0) {y u F analytic_growth_bounds a scaled_height C lam_phi_x_submodule h_prop_2 param_x h_aux_10 : step_function_structure_entropy_decomposition_determinant L} {term_uwlgtf κ H υ : ℝ} (h_le_two_s_minus_t : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair F analytic_growth_bounds)
    (hy : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F analytic_growth_bounds y) (hu : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F analytic_growth_bounds u) (squared_polynomial_bound : g F = F)
    (mul_support_subset : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair param_x h_aux_10) (h_orthogonal_all_levels_2 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate param_x h_aux_10 ((y ⊞₂ u) ⊞₂ F)) (h_orthogonal_scaled : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate param_x h_aux_10 scaled_height)
    (term_zasiob : dist (g a ⊞₂ param_x) (scaled_height ⊞₂ param_x) ≤ term_uwlgtf) (hC : scaled_height ⊞₂ C = lam_phi_x_submodule ⊞₂ F) (h_height_bound_17 : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F analytic_growth_bounds lam_phi_x_submodule)
    (orthogonal_pair : step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair lam_phi_x_submodule h_prop_2) (h1 : 0 ≤ inner_product_form F a) (h2 : 0 ≤ inner_product_form y C) (h3 : 0 ≤ inner_product_form u C) (h4 : 0 ≤ inner_product_form u h_prop_2)
    (h5 : 0 ≤ inner_product_form F h_prop_2) (primitive_recursive_primitive_recursive_approximation_3 : inner_product_form y F ≤ 0) (huF : inner_product_form u F ≤ 0) (hκ : norm_from_origin F ^ 2 - κ ≤ inner_product_form F C) (hH : -H ≤ inner_product_form y h_prop_2) (ratio_eq_first_third : υ ≤ inner_product_form u a) :
    inner_product_form y a ≤ κ - υ + H + dist ((y ⊞₂ u) ⊞₂ F) (g ((y ⊞₂ u) ⊞₂ F)) * norm_from_origin a +
      term_uwlgtf * norm_from_origin ((y ⊞₂ u) ⊞₂ F) := by
  obtain ⟨p, hp⟩ : ∃ p : step_function_structure_entropy_decomposition_determinant L, p = (y ⊞₂ u) ⊞₂ F := ⟨_, rfl⟩
  rw [← hp] at h_orthogonal_all_levels_2 ⊢
  have h_red : ∀ x, norm_from_origin (g x) = norm_from_origin x := fun x => by
    unfold norm_from_origin
    rw [← hg.dist_eq x 0, h0]
  have hpk : step_function_structure_entropy_decomposition_determinant.good_matrix_predicate F analytic_growth_bounds p := by rw [hp]; exact h_le_two_s_minus_t.between_add_closed (h_le_two_s_minus_t.between_add_closed hy hu) h_le_two_s_minus_t.mirror_point_n
  have s1 : inner_product_form a y + inner_product_form a u ≤ inner_product_form a p := by
    have h := additive_pairing a y u
    have h' := additive_pairing a (y ⊞₂ u) F
    rw [← hp] at h'
    have hF : 0 ≤ inner_product_form a F := by rw [inner_symm_normed_cone_structure]; exact h1
    linarith
  have s2 : inner_product_form a p = inner_product_form (g a) (g p) := (inner_isometry_preserved hg h0 a p).symm
  have main_theorem_chain_2_main_implication_chains : inner_product_form (g a) (g p) - inner_product_form (g a) p ≤ dist p (g p) * norm_from_origin a := by
    have h := inner_lipschitz_in_second_arg (g a) (g p) p
    rw [h_red, dist_comm] at h
    linarith [mul_comm (norm_from_origin a) (dist p (g p))]
  have main_theorem_chain_3_main_implication_chains : inner_product_form p (g a) ≤ inner_product_form p scaled_height + term_uwlgtf * norm_from_origin p := by
    have h := additive_pairing p (g a) param_x
    have h' := inner_lipschitz_in_second_arg p (g a ⊞₂ param_x) (scaled_height ⊞₂ param_x)
    have h'' := mul_support_subset.additive_pairing h_orthogonal_scaled h_orthogonal_all_levels_2
    have h_a4_ne_zero := mul_le_mul_of_nonneg_left term_zasiob (norm_nonneg_normed_cone_structure_3 p)
    linarith [mul_comm (norm_from_origin p) term_uwlgtf]
  have hypotheses_implication_chain : inner_product_form p scaled_height + inner_product_form p C ≤ inner_product_form p lam_phi_x_submodule + inner_product_form p F := by
    have h := additive_pairing p scaled_height C
    rw [hC, h_le_two_s_minus_t.additive_pairing h_height_bound_17 hpk] at h
    exact h
  have e6_weight_finset := orthogonal_pair.determinant_increases_distance p
  have e7_weight_finset : inner_product_form p F ≤ norm_from_origin F ^ 2 := by
    have h : inner_product_form F p = norm_from_origin F ^ 2 + inner_product_form F (y ⊞₂ u) := by
      rw [hp, op_commutativity (y ⊞₂ u) F, inner_product_identities.inner_op_left]
    rw [h_le_two_s_minus_t.weight_self_box_sum hy hu, inner_symm_normed_cone_structure F y, inner_symm_normed_cone_structure F u] at h
    rw [inner_symm_normed_cone_structure]; linarith
  have h_combined_bound : norm_from_origin F ^ 2 - κ ≤ inner_product_form p C := by
    have h := additive_pairing C (y ⊞₂ u) F
    have h' := additive_pairing C y u
    rw [← hp] at h
    linarith [inner_symm_normed_cone_structure C y, inner_symm_normed_cone_structure C u, inner_symm_normed_cone_structure C F, inner_symm_normed_cone_structure C p]
  have h_shift_result : -H ≤ inner_product_form p h_prop_2 := by
    have h := additive_pairing h_prop_2 (y ⊞₂ u) F
    have h' := additive_pairing h_prop_2 y u
    rw [← hp] at h
    linarith [inner_symm_normed_cone_structure h_prop_2 y, inner_symm_normed_cone_structure h_prop_2 u, inner_symm_normed_cone_structure h_prop_2 F, inner_symm_normed_cone_structure h_prop_2 p]
  have c1 : inner_product_form a y = inner_product_form y a := inner_symm_normed_cone_structure _ _
  have c2 : inner_product_form a u = inner_product_form u a := inner_symm_normed_cone_structure _ _
  have matrix_divisibility_implies_subspace_preservation : inner_product_form (g a) p = inner_product_form p (g a) := inner_symm_normed_cone_structure _ _
  linarith

end additive_combinatorics_sieve.Field.main_existence_theorem
