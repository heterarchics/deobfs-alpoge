module
public import Proofs.entropy_step_convolution
public import Proofs.step_function_degree_bounds
public import Proofs.sieve_mass_height_bound
public import Proofs.height_additivity_supports
public import Proofs.ultrafilter_growth_witness
import Proofs.entropy_smoothness_bounds
import Proofs.eventually_node_condition
import Proofs.elliptic_height_prime_bounds
import Proofs.eventual_height_prime_bounds
import Proofs.sieve_log_inequality

@[expose] public section

open Filter
namespace entropy_decomposition_determinant.entropy_structure
variable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A)

theorem existence_of_d_property : ∃ C, d.good_curve_structure C := by
  have h : ∀ᶠ C in atTop, d.good_curve_structure C := by
    filter_upwards [eventually_ge_atTop 0, d.eventually_property_height_and_prime_bounds_4, d.uniform_measure_on_symmetric_interval, d.eventually_valid_constant,
      d.eventually_property_d_height_and_prime_bounds_6, d.eventually_property_d_height_and_prime_bounds_7, d.eventually_property_height_and_prime_bounds_7, d.eventually_property_d_height_and_prime_bounds_3, d.eventually_property_d_height_and_prime_bounds_9,
      d.eventually_property_d_height_and_prime_bounds_4] with C h0 hp hb divisibility_property_for_object hfh htf hgr hn hc ha
    exact ⟨h0, hp, hb, divisibility_property_for_object, hfh, htf, hgr, hn, hc, ha⟩
  exact h.exists

end entropy_decomposition_determinant.entropy_structure
