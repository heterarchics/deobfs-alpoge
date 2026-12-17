import Proofs.valuation_ball_index

namespace bounded_height_framework_2.witt_vector_valuation_filtration

theorem index_lower_bound_from_place_witt_vector_valuation_filtration_3_3 (hA : weak_approximation_property_witt_vector_valuation_filtration_3) (hP : index_one_dim_formula)
    (hU : index_mul_integral_eq) (hB : valuation_mul_diagonal_scalar) (hE : integral_matrix_smith_normal_form)
    (h_local_bound_2 : matrix_determinant_valuation) (h_bilinear_bound_2 : det_valuation_implies_subgroup_bound) (hIM : injective_matrix_row_span)
    (cone_element_from_finset : cramer_rule_submatrix) (h_lv_zero : place_valuation_row_bound) (h_finrank_le_s : submatrix_and_subgroup_implies_final) :
    index_lower_bound_from_place_witt_vector_valuation_filtration_3_2 :=
  h_finrank_le_s (h_lv_zero hIM cone_element_from_finset) (h_bilinear_bound_2 hA (h_local_bound_2 hP hU hB hE))

theorem approximation_implies_successive_minima_witt_vector_valuation_filtration_3_3 (hF : archimedean_approximation_matrix_bound) (hB : archimedean_implies_main_result) :
    mixed_embedding_lattice :=
  fun _ => hB hF

end bounded_height_framework_2.witt_vector_valuation_filtration
