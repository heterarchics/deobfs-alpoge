import Proofs.valuation_covering_conditions
import Proofs.integral_dependence_bound
set_option autoImplicit false

namespace transcendence_main_conjectures.diophantine_power_bounds.W
open transcendence_main_conjectures.W (bounded_by_m E)
theorem bounded_by_power_with_shifted_index {b c : ℕ → ℕ} {p q σ : ℕ} (tuple_x : b σ ≤ E p σ) (cc : ∀ s, c s ≤ E q s) : bounded_by_m 7 (q + (p + 1 + 1) + 1 + 1 + 1) σ (b σ * (c (b σ + σ + 1) + 1) ^ σ) :=
  bounded_by_m.mul (bounded_by_m.mono tuple_x (by omega)) (bounded_by_m.pow (bounded_by_m.step_succ (bounded_by_m.ack_le_add_iter (cc _) (bounded_by_m.step_succ (bounded_by_m.add tuple_x bounded_by_m.le_of_le_R)))) bounded_by_m.le_of_le_R)
theorem congruence_bound (cmp : transcendence_main_conjectures.W.property_closed_under_supremum) (rel : transcendence_main_conjectures.W.multivariate_polynomial_vanishing_condition) (implies_Y : transcendence_main_conjectures.approximation_by_bounded_points) (distance_inequality_on_interval : transcendence_main_conjectures.dominant_point_existence) : transcendence_main_conjectures.W.finite_net_property := by
  obtain ⟨b, tuple_x, cmp⟩ := cmp
  obtain ⟨c, cc, rel⟩ := rel
  exact ⟨fun σ => b σ * (c (b σ + σ + 1) + 1) ^ σ, fun σ => bounded_by_m.mono (bounded_by_power_with_shifted_index (tuple_x σ) cc) (by norm_num),
    fun σ k _ _ _ un N le X cut => coefficient_valuation_bound.covering_number_bound_coefficient_valuation_bound implies_Y distance_inequality_on_interval le (cmp σ k un N le X cut) (rel (b σ + σ + 1) k N (by omega))⟩
end transcendence_main_conjectures.diophantine_power_bounds.W
