import Proofs.log_abs_divisibility
import Proofs.log_approximation_progression
import Proofs.mv_poly_height_bound
import Proofs.rational_denominator_heights
import Proofs.padic_val_log_sum
import Proofs.frobenius_height_bounds
import Proofs.height_data_and_rules
import Proofs.zmod_lattice_rank
import Proofs.expression_tree_distance_bounds
import Proofs.frobenius_lift_filtration

section

namespace multivariate_polynomial_homogeneous.adelic_transcendence_setup


theorem log_height_bound_for_integer_polynomial : number_field_height_closure.eval_log_height_bound :=
    fun _ _ F z _ _ _ hF hA hB hc hz => eval_mv_poly_height_bound F z hF hA hB hc hz

theorem log_approximation_existence_teichmuller_witt_evaluation : number_field_height_closure.log_approximation_existence_number_field_height_closure := fun _ E _ hd hX => log_approximation_by_arithmetic_progression E hd hX

theorem rational_denominator_clearing : number_field_height_closure.rational_clearing_denominators :=
    fun _ _ t _ hB hB₀ => exists_common_denominator_with_height_bound t hB hB₀

theorem linear_combination_of_decomposition_components : number_field_height_closure.coprime_decomposition_bound_number_field_height_closure :=
    fun _ _ cls _ _ _ hb block_sign_matrix hd => prime_product_height_bound cls hb block_sign_matrix hd

theorem log_product_split_established : number_field_height_closure.log_product_split :=
    fun _ _ cls _ _ hx hy => padic_val_log_sum_multiplicative cls hx hy

end multivariate_polynomial_homogeneous.adelic_transcendence_setup
