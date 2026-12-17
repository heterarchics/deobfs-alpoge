import Proofs.degenerate_cone_sets
import Proofs.nonvanishing_poly_growth
set_option autoImplicit false
noncomputable section
namespace arithmetical_definability.nonvanishing_polynomials_and_growth_bounds
open MvPolynomial Filter analytic_box_measure_dynamics.A

theorem generic_prime_ideal_filter_property (prime_ideal_axiom_properties_hold : axiom_prime_ideal_properties) (dom : filter_map_eval_ratio) (atom_2 : valuation_existence_and_minimality_complex_height_admissible_measure) : arithmetical_definability.generic_prime_ideal_condition_arithmetical_definability := by
  intro ι _ p Z h zp morphism_evaluation_at_points
  obtain ⟨r, π, v, l, i⟩ := integrality_gluing h
  obtain ⟨B, e_base_sequence, hB⟩ := analytic_on_analytic_family_properties_3 prime_ideal_axiom_properties_hold dom h i morphism_evaluation_at_points
  obtain ⟨a, e, h1, h2⟩ := poly_difference_map atom_2 v
  have z : ∀ x ∈ Z, ∀ g ∈ p, eval x g = 0 := fun x q g o => zp q o
  filter_upwards [eventually_ge_atTop r, eventually_ge_atTop a, eventually_ge_atTop e, eventually_ge_atTop B.totalDegree] with b box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound
  refine ⟨r, box_power, a, box_scalar_multiple, ⟨π, B, l, e_base_sequence, complex_expression_le_bound, hB⟩, fun π' l' => ?_, fun A dA => or_iff_not_imp_left.2 fun n π' l' => ?_⟩
  · obtain ⟨C, C0, discriminant_of_z, q⟩ := h1 π' l'
    exact ⟨C, C0, discriminant_of_z, fun x o => (vanishing_lifting π' C x).symm.trans (z x o _ q)⟩
  · obtain ⟨C, C0, discriminant_of_z, Q, q⟩ := h2 A (fun o => n fun x u => z x u A o) dA π' l'
    refine ⟨C, C0, discriminant_of_z.trans card_le_two_pow_threshold, fun x o => ?_⟩
    have := z x o.1 _ q
    rwa [map_sub, map_mul, o.2, zero_mul, zero_sub, neg_eq_zero, vanishing_lifting] at this

end arithmetical_definability.nonvanishing_polynomials_and_growth_bounds
