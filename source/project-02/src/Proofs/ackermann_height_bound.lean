import Proofs.bounded_approximation
import Proofs.additive_error_approximation
import Proofs.growth_function_transfer
import Proofs.inductive_hypothesis_bundle

namespace bounded_height_framework.smooth_proper_integral_curve

theorem ack_bound_field_extension_valuation_2 : height_upper_bound_with_growth fun s => ack 19 (s + 5) :=
  growth_function_property_transfer (G' := fun s => ack 19 (s + 5)) finite_bad_locus_property_field_extension_valuation_2 conclusion_bundle_theorem.separable_polynomial_pair_statement_theorem (fun _ => le_rfl)
    (fun s n le F E _ _ _ _ _ P u f α S deg a b c => ((height_ackermann_bounds_iff s).1 n le F E P u f α S deg a b c).trans
      (bound_by_exponential S le_rfl (Nat.cast_le.2 (ack_mono_left _ (by norm_num)))))
    fun s g n pos le => (((height_ackermann_bounds_iff s).2 g pos).2 n le).1

theorem ack_bound_field_extension_valuation_3 : height_approximation_with_error fun s => ack 19 (s + 5) := disc_mordell_implies_height_approximation additive_error_bound_main ack_bound_field_extension_valuation_2

end bounded_height_framework.smooth_proper_integral_curve
