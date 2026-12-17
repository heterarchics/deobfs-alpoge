import Proofs.collatz_height_exponential_bound
import Proofs.bounded_growth_minkowski
import Proofs.height_bound_transcendence_2
import Proofs.tower_iterate_computability
import Proofs.computable_func_ops
import Proofs.nat_computability_arith
import Proofs.busy_beaver_growth

namespace bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
open paired_orthogonality NumberField E.hydra_growth_complexity_bounds
open diophantine_approximation_height_bounds (sub_fin_succ)

def tower_double_exponential_height_bound_conjectures_4 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (4 * k + 160)
def iterated_tower_height_bound_conjectures_4 : ℕ → ℕ → ℕ := main_bound_function tower_double_exponential_height_bound_conjectures_4
def iterated_tower_single : ℕ → ℕ := global_degree_parameter iterated_tower_height_bound_conjectures_4

open monic_homogeneous_degree_condition.nat_computability in
theorem iterated_tower_computable : (Computable fun q : ℕ × ℕ => iterated_tower_height_bound_conjectures_4 q.1 q.2) ∧ Computable iterated_tower_single :=
  have h : Computable tower_double_exponential_height_bound_conjectures_4 := computable_pow_nat_computability (.const 2) (computable_pow_nat_computability (.const 2) (computable_pow_nat_computability (.const 2)
    (computable_add_nat_computability (computable_mul_nat_computability (.const 4) computable_id_nat_computability) (.const 160))))
  ⟨computable_pair_function_algebraic_number_theory_minkowski h, computable_composition_of_transform h⟩

variable (slope : bounded_estimate_prop)
include slope

theorem nonzero_reduction_uniform_bound_lemma : nonzero_reduction_uniform_bound tower_double_exponential_height_bound_conjectures_4 := by
  intro F _ _ ι κ _ _ n s k J hι hκ hn hnk hs left_kernel_of_one_minus_eps
  have one : k ≤ 2 ^ (k + 20) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have sigma_tendsto_at_top : 36 * (k + 20) + 460 ≤ 2 ^ (4 * k + 160) := by
    have := Nat.lt_two_pow_self (n := 4 * k)
    rw [pow_add]
    omega
  have factor : auxiliary_sequence_bound_tower_exponent_height_bounds n k k ≤ tower_double_exponential_height_bound_conjectures_4 k := eventually_rat_approximation_pow4.monotone_in_y_growth_bounds_diophantine
    (collatz_like_bound (by omega) hn (hnk.trans one) one (eventually_rat_approximation_pow4.from_power_bound one (by omega))) sigma_tendsto_at_top
  have exponent : tower_exponent_bound_main_estimates_and_descent n ≤ tower_double_exponential_height_bound_conjectures_4 k :=
    eventually_rat_approximation_pow4.from_power_bound (y := 2 ^ (4 * k + 160)) (bound_on_prime_function hn (hnk.trans one)) (by omega)
  refine approximation_teichmuller.equal_sums_powers_main.tower_bound_monotonicity.monotone_in_Q_of (property_holds_tower_exponent_height_bounds slope hn hnk F ι κ s k J hι hκ hs le_rfl ?_) factor
  exact (((error_term_basic_properties _ F).2.1 _ _ factor).trans ((compute_bound_expression_properties F).2.2.2.1 _ _ exponent)).trans left_kernel_of_one_minus_eps

theorem uniform_height_bound_exists_lemma : uniform_height_bound_exists_algebraic_number_theory_minkowski iterated_tower_height_bound_conjectures_4 :=
  bounded_function_implies_growth_condition (nonzero_reduction_uniform_bound_lemma slope)

open height_bound_transcendence in
theorem bivariate_root_height_bound_applied_to_iterated_tower : bivariate_root_height_bound iterated_tower_single :=
  main_result_under_hypotheses_algebraic_number_theory_minkowski (nonzero_reduction_uniform_bound_lemma slope) finite_place_uniformizer_existence
    (five_hypotheses_to_rational_and_integrality valuation_finiteness_result derivation_ratio_height_bound_holds (main_theorem_height_bound_transcendence derivation_ratio_height_bound_holds) finite_place_uniformizer_existence cramer_vector) main_result_10
    mk_n_pair auxiliary_relation_transfer_height_bound_transcendence_3

theorem ackermann_twelve_plus_five_height_bound_conjunction : approximation_teichmuller.equal_sums_powers_main.all_height_bounds_conjunction_parametrized_height_bounds_3 fun g => ack 12 (g + 5) :=
  (diophantine_approximation_bounds.diophantine_approximation_main_6.transform_preserves_property_diophantine_approximation_main_5 (nonzero_reduction_uniform_bound_lemma slope)).mono (busy_beaver_ackermann_bound fun j => by
    have h : 4 * j + 160 ≤ 2 ^ (j + 180) := by
      have := Nat.lt_two_pow_self (n := j)
      rw [pow_add]
      omega
    exact f_h_monotone 3 (h.trans (Nat.pow_le_pow_right two_pos (n_le_opaque_fn 4 _))))

theorem bounded_error_with_log_growth_height_bound_conjectures_4 : bounded_error_with_log_growth_algebraic_number_theory_minkowski := (diophantine_approximation_bounds.diophantine_approximation_main_6.bounded_error_with_log_growth_instance (nonzero_reduction_uniform_bound_lemma slope)).1

end bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent
