module
public import Proofs.height_valuation_conjectures

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures

open NumberField IsDedekindDomain Real Module

theorem main_conjecture_composite_holds : main_conjecture_composite := by
  intro h_integrality_bounds h_intro_9 L _ _ N k ρ x x₀ z hρ hx hx₀ hz
  have h := h_intro_9 L k ρ x (nonvanishing_set_of_rho ρ x \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀))
    (fun _ => N / Nat.gcd N (k + 2) * (k + 2).choose 2) hρ hx
    (fun v boolean_component_weight m hm => h_integrality_bounds L N k ρ x x₀ z v hρ hx hx₀ hz
      (fun hb => boolean_component_weight.2 (Or.inl hb)) (fun hm₀ => boolean_component_weight.2 (Or.inr hm₀)) boolean_component_weight.1 m hm)
  rw [sum_of_weights_over_set, mul_comm, finsum_mem_mul]
  simpa only [mul_comm] using h

end bounded_height_framework.height_bound_conjectures
