import Proofs.lie_algebra_weight_support
import Proofs.poly_approximation_bounds
import Proofs.archimedean_height_extension
import Proofs.injective_linear_approximation
import Proofs.bounded_integral_element_2
import Proofs.valuation_subring_properties_2
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
open lie_adjugation_intertwining.contraction_like_map

theorem lipschitz_polynomial_coincidence_result : lipschitz_polynomial_coincidence := linear_approximation.distinct_indices_agree_locally_under_polynomial_constraint

theorem main_approximation_existence_result : coefficient_integrality_bound := fun d J => approximation_integrality.uniform_coefficient_bound_approximation_integrality (fun _ _ _ ackermann_13 z h => ⟨_, Polynomial.leadingCoeff_ne_zero.2 ackermann_13,
  root_integral_coeff_bound ackermann_13 z h _ (.inl rfl), root_integral_coeff_bound ackermann_13 z h _ (.inr rfl)⟩) d J fun _ => support_card_le_bound le_rfl

theorem discriminant_approximation_from_hypothesis : discriminant_and_approximation_bound := fun n => by
  obtain ⟨c, h⟩ := orthogonal_bracket_yields_scalar n
  refine ⟨n * n + n + 4 + (2 * c + 3), fun k X b fd hX hb => ?_⟩
  obtain ⟨s, s0, s1, s2⟩ := h k b X fd (by linarith) fun i => ⟨(hb i).1, (hb i).2.imp fun d e => ⟨e.1, by
    rintro _ (rfl | rfl)
    exacts [e.2.1, e.2.2]⟩⟩
  obtain ⟨r, product_sum_eval, height_zero_real, r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := valuation_subring.main_height_and_denominator_result (fun L _ _ => ring_hom_extension_exists) k b s fd hX (fun i => (hb i).1) s0 s1 s2
  exact ⟨r, product_sum_eval, height_zero_real, r1, r2, fun p v => minimum_exponential_sum_implies_zero_derivative p v.ν v.σ v.le_add_dup v.hp.1 (v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 v.hp.1.one_lt)))
    fun a => (v.fr a).2⟩
end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining
