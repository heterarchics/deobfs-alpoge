import Proofs.empty_module_15
import Proofs.ideal_valuation_degree_bounds
import Proofs.polynomial_valuation_bounds_2
import Proofs.algebraic_dependence_degree_2
import Proofs.algebraic_independence_relations
import Proofs.empty_module_3
set_option autoImplicit false
open MvPolynomial IntermediateField reduction_valuation_roth E291425 bounded_ackermann_dependence_framework bounded_polynomial_systems.algebraic_independence_bounding
open Fintype (card)
noncomputable section
namespace effective_complexity_bounds.K

theorem effective_height_comparison_from_independence (ids : effective_algebraic_independence) : effective_height_comparison := by
  intro K σ κ _ _ _ _ g hc a b hs fatou_component
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q K).injective
  obtain ⟨τ, _, y, c1, ind, sub, al⟩ := valuation_bounds_from_roots.exists_alg_ind_ep_finite_dim (k := dual_algebraic_closure_Q) (Sum.elim a b)
  have c2 := hs.1
  have x : ∀ c {j}, hilbert_function_degree_bounds.Le j (hilbert_function_degree_bounds.T 0 (U c g)) (U c g) := fun c _ => .le_of_le_R (hilbert_function_degree_bounds.shifted_iterate_le_self 0 _)
  have degree_bound_s := U_lower_bound 0 g
  have g1 : U 0 g + U 0 g ≤ U 1 g := bounded_le_U_succ 0 1 (.add (x 0) (x 0))
  have g2 : U 1 g ≤ U 41 g := U_monotone
  have eta2_over_eta3_cubed : g + 65536 ≤ U 41 g := U_succ_lower_bound 40 g
  have analytic_zeta_polynomial_dependence_result := hilbert_function_degree_bounds.shifted_iterate_le_self 20 (U 41 g)
  have sz : ∀ l, cardinality_bounded_dependence_with_constant y (U 41 g) (Sum.elim a b l) := fun l => by
    have := (ids K (σ ⊕ κ) τ (U 1 g) (by omega) _ y ind).2.2 (hs.mono (U_lower_bound 1 g)) sub l (bounded_ackermann_dependence_framework.mem_adjoin_iff_is_algebraic.2 (al l))
    rwa [U_iterate_add] at this
  have key : ∀ i, a i ≠ 0 → ∃ R : MvPolynomial κ ℤ, main_estimates_and_descent (hilbert_function_degree_bounds.T 20 (hilbert_function_degree_bounds.T 20 (U 41 g))) R ∧
      aeval (fun l => b l / a i) R = 0 ∧ R.coeff 0 ≠ 0 := fun i hi =>
    hilbert_function_degree_bounds.B.nonconstant_polynomial_vanishing_on_independent_tuple_polynomial_vanishing_height_bounds_3 K τ κ (hilbert_function_degree_bounds.T 20 (U 41 g)) y (fun l => b l / a i) ⟨valuation_bounds_from_roots.right_component_weight ind, by omega, fun l =>
      ((bounded_ackermann_dependence_framework.algebraic_identity_TEPQ K τ (σ ⊕ κ) (U 41 g) y _ ind (by omega) (by omega) sz).2.1 _ ⟨X (.inr l), X (.inl i), valuation_bounds_from_roots.X_is_unit (by omega) _,
        valuation_bounds_from_roots.X_is_unit (by omega) _, by rwa [aeval_X], by rw [aeval_X, aeval_X]; exact mul_div_cancel₀ _ hi⟩).2⟩
      fun O hO => valuation_bounds_from_roots.tail_span O (fatou_component O (valuation_bounds_from_roots.extend_by_default (AlgebraicClosure.isAlgebraic ℚ) O hO)) hi
  have integer_null_vector_existence_result : hilbert_function_degree_bounds.T 20 (hilbert_function_degree_bounds.T 20 (U 41 g)) ≤ U 43 g := T_small_le_U_succ (c := 42) (T_small_le_U_succ (c := 41) le_rfl)
  have auxiliary_lie_divisor_coefficient_bound : 2 * (2 ^ U 43 g).factorial ≤ U 44 g := bounded_le_U_succ 43 5 (.mul .le_of_le_default (.le_factorial (.pow (j := 0) .le_of_le_default (x 43))))
  have main_hypotheses_implication_lie_lattice_entry_bounds : U 44 g ≤ U 90 g := U_monotone
  have secondary_hypotheses_implication : U 44 g ≤ U 91 g := U_monotone
  have valuation_bound_submodule := Nat.factorial_pos (2 ^ U 43 g)
  refine ⟨(2 ^ U 43 g).factorial, valuation_bound_submodule, by omega, fun α β h => ?_⟩
  obtain ⟨hi, hf⟩ := valuation_bounds_from_roots.both (α := α) (β := β) (G := 2 ^ U 43 g) fun i e => by
    obtain ⟨p, q⟩ := valuation_bounds_from_roots.spec (k := dual_algebraic_closure_Q) (z := Sum.elim a b) (z' := Sum.elim α β) (fun P p => h p) (.inl i) .inr e
    obtain ⟨R, r1, r2, real_inequality_convexity⟩ := key i p
    exact ⟨R, r1.2.trans (Nat.pow_le_pow_right two_pos integer_null_vector_existence_result), q R r2, real_inequality_convexity⟩
  refine ⟨hi, fun q => hf q.1, fun ha => ?_⟩
  have m := height_inequality_enumerated (b := β) ha trivial_bounded_log_height 0 0 _ valuation_bound_submodule (fun v => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hi v⟩)
    fun O => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hf O.1⟩
  generalize (2 ^ U 43 g).factorial = N at m auxiliary_lie_divisor_coefficient_bound
  have l1 := Real.log_natCast_nonneg N
  have q_times_H1_times_exp_le_H1_pi := Real.log_le_self (Nat.cast_nonneg N)
  have H1_pi_plus_terms_le_exp_T : (2 : ℝ) * N ≤ U 91 g := by exact_mod_cast auxiliary_lie_divisor_coefficient_bound.trans secondary_hypotheses_implication
  have cp_log_q_times_H1_pi_le_q_times := abs_log_height_nonneg β
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at m
  linarith

end effective_complexity_bounds.K
