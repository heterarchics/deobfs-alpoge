import Proofs.bounded_degree_implications
import Proofs.interpolation_degree_bounds
import Proofs.transcendence_degree_preserved
set_option autoImplicit false

namespace transcendence_main_conjectures.transcendence_degree_complexity.Y
open transcendence_main_conjectures.W transcendence_main_conjectures.valuation_approximation_interpolation.W

theorem bounded_by_power_7_300 (s : ℕ) : bounded_by_m 7 300 s (degree_bound_s s) := by
  have u : bounded_by_m 7 189 s (effective_complexity_bounds.U 9 s) := U_bound_by 9 s
  have d : bounded_by_m 7 190 s (effective_complexity_bounds.U 9 s * effective_complexity_bounds.U 9 s) := .mul u u
  have a : bounded_by_m 7 193 s (2 * (effective_complexity_bounds.U 9 s * effective_complexity_bounds.U 9 s + 1) ^ s) := .mul .le_of_le_default (.pow (.step_succ d) .le_of_le_R)
  have b : bounded_by_m 7 193 s (s * (effective_complexity_bounds.U 9 s * effective_complexity_bounds.U 9 s)) := (bounded_by_m.mul .le_of_le_R d).mono
  have c : bounded_by_m 7 194 s (2 * s) := .mul .le_of_le_default .le_of_le_R
  exact (bounded_by_m.ack_le_add_iter (U_bound_by 1 _) (.step_succ (.add (.add a b) c))).mono
theorem complexity_bound_iterated_ackermann (s : ℕ) : complexity_bound_s s ≤ iterated_ack 7 (100 ^ 3) s := by
  have a : bounded_by_m 7 900 s (effective_complexity_bounds.U 10 (degree_bound_s s)) := (bounded_by_m.ack_le_add_iter (U_bound_by 10 _) (bounded_by_power_7_300 s)).mono
  have b : bounded_by_m 7 900 s (effective_complexity_bounds.U 9 (degree_bound_s s)) := (bounded_by_m.ack_le_add_iter (U_bound_by 9 _) (bounded_by_power_7_300 s)).mono
  have c : bounded_by_m 7 901 s (effective_complexity_bounds.U 27 (degree_bound_s s)) := (bounded_by_m.ack_le_add_iter (U_bound_by 27 _) (bounded_by_power_7_300 s)).mono
  exact (bounded_by_m.ack_le_add_iter (U_bound_by 1 _) (.step_succ (.add c (.mul a b)))).mono

theorem pulled_back_tangent (binomial_poly_def : effective_complexity_bounds.ranking_property) (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property) (vanishing_ideal : effective_complexity_bounds.effective_vanishing_ideal) : transcendence_main_conjectures.Y.prop_minimal_prime_membership :=
  ⟨complexity_bound_s, complexity_bound_iterated_ackermann, fun _ _ _ _ _ _ _ _ _ _ S κ c h _ hq => rank_bound_induction binomial_poly_def arbitrary_element_extension vanishing_ideal S κ c h hq⟩
end transcendence_main_conjectures.transcendence_degree_complexity.Y
