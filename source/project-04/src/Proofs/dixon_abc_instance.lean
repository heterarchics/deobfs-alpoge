import Proofs.place_extension_bound
import Proofs.valuation_ring_poly_eval
import Proofs.dixon_vojta_bound
import Proofs.bad_place_valuation_bounds
import Proofs.place_invariance_abc
import Proofs.nonarchimedean_coeff_bound
import Proofs.bivariate_poly_bounds

namespace bounded_height_framework.height_bound_conjectures_2.heights_valuations_kahler

theorem seq_elem : conjunction_bundle_main_implication_framework where
  dixon_abc_height_bound := bad_place_pairwise_valuation
  sum_log_bound := sum_log_bound_holds
  abc_implies_reduction_2 := valuation_ring_poly_reduction
  abc_height_bounds := nonarchimedean_coeff_bounds
  main_hypotheses := main_hypotheses_chain_theorem
  dixon_conclusion_2 := dixon_bound_x_minus_y
  h_binary_form_height := bivariate_poly_eval_bounds

end bounded_height_framework.height_bound_conjectures_2.heights_valuations_kahler
