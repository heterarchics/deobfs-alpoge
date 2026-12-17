import Proofs.iterate_admissibility_conjectures
import Proofs.dual_instance
import Proofs.monotone_triple_composition

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

private theorem growth_rate_monotone_upper_bound {G : ℕ → ℕ} (h : good_function_structure_probabilistic_independence_bounds G) (loc : lift_chain_structure G modular_action_structure) (fin_function_fin_equiv_combinatorics : valuation_conductor_and_jacobian G)
    {G' : ℕ → ℕ} (hG : ∀ b, iterated_99_composition G b ≤ G' b) : pairwise_property G' := by
  have k := valuation_algebraic_properties_and_monotonicity.pole_instance
  have t := valuation_algebraic_properties_and_monotonicity.level_instance
  have up : ∀ {i : ℕ}, i ≤ 99 → ∀ b, G^[99 ^ i] b ≤ G' b := fun hi b =>
    (h.pow_99_iterate_bounded_by_f_omega hi b).trans (hG b)
  have compact_in_large_ball : lift_chain_structure G^[99 ^ 0] boundary_divisor_structure := fun _ h' => (loc _ h').1
  have fr := h.lift_induction_step 0 fun _ h' => t.frames k.le _ _ h' (compact_in_large_ball.at h 0).2.2.1 (compact_in_large_ball.at h 0).2.2.2.1 fin_function_fin_equiv_combinatorics
  have weakly_quasi_finite_at_open_point := h.lift_induction_step 1 fun _ h' => t.quot _ _ h' (compact_in_large_ball.at h 1).2.2.1 (fr.at h 1)
  have tm := h.lift_induction_step 2 fun _ h' => t.pseudo_rank_sum _ _ h' (weakly_quasi_finite_at_open_point.at h 2)
  have d_dx2 := h.lift_induction_step 1 fun _ h' => t.field _ _ h' (compact_in_large_ball.at h 1).1 (compact_in_large_ball.at h 1).2.2.2.2.2.2.2.2.1 (fr.at h 1)
  have prime_divisor_valuation_one := h.lift_induction_step 2 fun _ h' => t.lift_height_transfer k.sum k.count _ _ h' (compact_in_large_ball.at h 2).1 (compact_in_large_ball.at h 2).2.2.2.2.2.2.2.1
    (compact_in_large_ball.at h 2).2.2.2.2.2.2.2.2.2 (d_dx2.at h 2)
  exact ⟨fr _ (up (by norm_num)), tm _ (up (by norm_num)), t.dominance_via_pointwise_bounds k.dual k.ext _ (prime_divisor_valuation_one _ (up (by norm_num)))⟩

theorem conjecture_8_implies_conjecture_9 (h_iterate_bounds : iterate_composition_bounds) : conjecture_9_iterate_admissibility := by
  intro A base G' hG'
  have ⟨hA, _, loc, _⟩ := base
  have fin_function_fin_equiv_combinatorics : valuation_conductor_and_jacobian (iterated_99_composition^[8] A) := h_iterate_bounds A base _ fun _ => le_rfl
  have hG : ∀ b, iterated_99_composition (iterated_99_composition^[8] A) b ≤ G' b := fun b => by
    have := hG' b
    rwa [Function.iterate_succ_apply'] at this
  exact growth_rate_monotone_upper_bound (hA.iterate_f_omega_is_fast_growing 8) (local_property_iterate hA loc 8) fin_function_fin_equiv_combinatorics hG

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.iterated_operator_height_bounds
