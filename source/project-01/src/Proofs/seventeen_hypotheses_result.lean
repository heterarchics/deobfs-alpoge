import Proofs.hypotheses_conjunction
import Proofs.witt_vector_growth_implication
import Proofs.growth_hierarchy_implications

namespace bounded_height_framework_2.witt_vector_valuation_filtration

theorem main_result_under_seventeen_hypotheses (hz : matrix_nonvanishing_property) (hh : tower_growth_bounds_2) (hb : weight_and_valuation_bounds) (hfc : nonsingular_submatrix_existence) (hn : property_from_hypotheses_a) (hfi : lu_decomposition)
    (hu : nonzero_property_from_hypotheses) (he : bounded_property_from_hypotheses) (hrel : subst_eval_pderiv_lemmas) (hinf : imp_prop_a) (hfin : nonarchimedean_valuation_matrix_bound)
    (maximal_ideal_to_height_one_spectrum : imp_prop_c) (hg : imp_prop_b) (hm : main_implication_statement_witt_vector_valuation_filtration_3_2) (hx : log_absolute_value_height_bound) (multi_index_state_construction : degree_bound_from_hypothesis) (h_place_height : place_height_inequality) : growth_hierarchy_and_bounded_poly_closure_conjunction := fun hF =>
  conjunction_of_hypotheses hz hh hb hfc hn hfi hu he hrel
    (hinf hF) hfin (maximal_ideal_to_height_one_spectrum hF) (hg hF) (hm hF) hx multi_index_state_construction h_place_height hF

end bounded_height_framework_2.witt_vector_valuation_filtration
