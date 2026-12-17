import Proofs.valuation_covering_conditions
import Proofs.diophantine_approximation_4

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.diophantine_approx_bound.W
open transcendence_main_conjectures.W

theorem W_property_transfer (complexity_bound_axioms_assembly : transcendence_main_conjectures.W.inductive_bound_step) : transcendence_main_conjectures.W.uniform_bounded_configuration := by
  unfold transcendence_main_conjectures.W.uniform_bounded_configuration transcendence_main_conjectures.W.bounded_growth_witness
  refine ⟨fun s => iterated_ack 6 (5 * s + 1) s, fun s => ?_, fun s n => ?_⟩
  · have hb : bounded_by_m 7 1 s (5 * s + 1) := bounded_by_m.le_sq_bound (by have := iterated_ack_ge_self (k := 7) (j := 0) (x := s); nlinarith [Nat.mul_le_mul this this, Nat.le_mul_self s]) (by norm_num)
    exact (bounded_by_m.cross_level (k := 6) le_rfl (bounded_by_m.le_of_le_R (a := s)) hb).mono (by norm_num)
  · by_cases e : n ≤ s
    · exact diophantine_bound_monotone (diophantine_main_bound complexity_bound_axioms_assembly n s) (iterated_ack_monotone le_rfl (by omega) le_rfl)
    · exact diophantine_trivial_when_s_lt_n (by omega)

end transcendence_main_conjectures.diophantine_approx_bound.W
