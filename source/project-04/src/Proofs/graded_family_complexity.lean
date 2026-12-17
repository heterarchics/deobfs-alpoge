import Proofs.valuation_covering_conditions
import Proofs.algebraic_dependence_bound
import Proofs.valuation_height_bound
set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_integral_closure_2.W
open transcendence_main_conjectures.W derivation_approximation_framework

theorem graded_family_implies_derivation_complexity_bound (main_result_assembly_valuation_subring_algebra_extension_invariance : derivation_approximation_framework.limit_system_def) : transcendence_main_conjectures.W.derivation_complexity_bound_ackermann_growth_bounds_2 := by
  refine ⟨fun s => (s + 1) * ((s * (s + 1)) ^ s + 1), fun s => bounded_by_m.mono (j := 5) (.mul (.step_succ .le_of_le_R) (.step_succ (.pow (.mul .le_of_le_R (.step_succ .le_of_le_R)) .le_of_le_R))), ?_⟩
  intro s k K _ _ _ _ fg σ _ _ z D teichmuller_rep_eval ι _ x top hs l u ⟨_, u0, kernel_induced_distance, atom_2⟩ t _ w hw dep
  obtain ⟨A, e_two_arg_function, d, e⟩ := combined_construction (n := Fintype.card σ) (s := s) x top (by rw [← teichmuller_rep_eval.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype]) (fun b index_three =>
    ⟨cubic_rational_function_identity D (l * b), u ^ b, pow_ne_zero _ u0, (main_result_assembly_valuation_subring_algebra_extension_invariance k K fg σ z D teichmuller_rep_eval _).1, atom_2 b index_three, fun τ _ y a hy ha => pred_intersection_iff.2 fun O hO => by
      have box_power := (transcendence_main_conjectures.valuation_integral_closure_2.ht_monotone_in_diameter (b := x) (O := O)).1 le_rfl
      rw [mul_comm l, mul_comm (u ^ b)]
      refine ((kernel_induced_distance O hO).pow b).smul ?_
      rw [inv_pow, mul_inv_le_iff₀ (pow_pos (zero_lt_one.trans_le box_power.1) _), one_mul, map_prod]
      refine (Finset.prod_le_prod' fun i _ => (map_pow _ _ _).trans_le (pow_le_pow_left₀ zero_le (transcendence_main_conjectures.valuation_integral_closure_2.valuation_span_bound_valuation_integral_closure_2 O hO.2 box_power.2 (hy i)) _)).trans ?_
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ box_power.1 ha⟩) w hw dep
  refine ⟨A, e_two_arg_function, d.trans (Nat.mul_le_mul (by omega) (Nat.succ_le_succ ?_)), e⟩
  rcases Nat.eq_zero_or_pos s with rfl | p
  · rw [Nat.le_zero.1 hs]
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _).trans (Nat.pow_le_pow_right (Nat.mul_pos p s.succ_pos) hs)

end transcendence_main_conjectures.valuation_integral_closure_2.W
