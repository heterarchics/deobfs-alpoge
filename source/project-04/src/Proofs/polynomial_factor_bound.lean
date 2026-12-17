import Proofs.valuation_covering_conditions
import Proofs.coefficient_valuation_bound
set_option autoImplicit false

namespace transcendence_main_conjectures.coeff_valuation_integral.W

theorem polynomial_factorization_bound_instance : transcendence_main_conjectures.W.polynomial_factorization_bound_ackermann_growth_bounds_2 := by
  intro k F _ _ _ _ d Δ m e
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨f, S, N, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := product_factorization_with_valuation_bound d Δ m e
  refine ⟨f, S, N, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, fun O o γ l h => ?_⟩
  obtain ⟨b, c⟩ := a7 O (fun n => by simpa only [map_inv₀, map_natCast] using o (n : k)⁻¹) γ l h
  rintro a (s | ⟨i, rfl⟩)
  · exact b a s
  · exact c i
end transcendence_main_conjectures.coeff_valuation_integral.W
