import Proofs.quadratic_form_bounded_approx
import Proofs.ackermann_bound_monotonicity

set_option autoImplicit false
namespace approximation_growth_bounds.U
open matrix_quadratic_form_bounds

theorem few_optimal_unfold (key : degree_growth_transfer) (lv : subring_containment_property) (par : auxiliary_system_transfer) (down : approximation_descent) (main_convergence_proved : iterate_covering_property) (equivariant_cancellation : lattice_element_comparison_property) (cut : dependence_transfer_lemma) (good : base_data_existence_prop) (property_theta_series_analytic_framework : main_implication_approximation_growth_bounds) (complex_analytic_bound : carlson_prop) :
    fast_growing_bounds_algebraic.B.divisibility_covering_bound := fun g M hM hd => by
  obtain ⟨bM, ceil_ratio_k⟩ := divides_implies_bound hM hd
  obtain ⟨p_adic_prime_nonzero, eq, -⟩ := equivariant_cancellation.1 g M 0 hM hd
  have bound_iterated : E 1 M ≤ entropy_bound_function M := (E_le_ack6 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := main_convergence_proved g M _ (fun e => ack 6 (e + M + 40)) p_adic_prime_nonzero eq ((bM.E 1).mono bound_iterated)
    ((le_one_of_le_enum bM (Le.pow (Le.le_of_le_R le_rfl) (Le.mul Le.rational_num_bound (Le.le_of_le_R ceil_ratio_k)))).trans bound_iterated)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (reflexive_relation_implies_property key lv par down equivariant_cancellation hM hd)
  have h_mu_property := good g M hM hd
  have t' := complex_analytic_bound g M _ (le_R_implies_le_E _ (h_mu_property.low.trans h_mu_property.le.1)) (property_theta_series_analytic_framework g M _ h_mu_property)
  rw [E_add_cancel, E_add_cancel] at t'
  refine ⟨p_adic_prime_nonzero, t', fun δ V hc => ?_⟩
  obtain ⟨a, b, c⟩ := t δ V hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[entropy_bound_function M + 2] (δ + entropy_bound_function M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ entropy_bound_function M := (E_geq_R_monotone_lower_bound 1 M).trans bound_iterated
    have it : ∀ y, growth_param_conditions y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y h_b_le_y my n => by
      induction n with
      | zero => exact A.le_of_le_R le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.A_succ2_E1 h_b_le_y (A.submodule_of_sub h_b_le_y (Le.add (Le.add (Le.le_of_le_R ih) (Le.le_of_le_R (A.le_of_le_R my))) Le.rational_num_bound)).A_succ_ack_step
    have my : M ≤ δ + entropy_bound_function M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.submodule_of_sub (bM.mono my) (Le.pow (Le.le_of_le_R (it _ (bM.mono my) my (entropy_bound_function M + 2))) (Le.rational_num_bound (a := 2)))
    refine h1.trans ?_
    have pair_set_bounded_dependence_structure : growth_param_conditions (δ + M) := bM.mono (Nat.le_add_left _ _)
    have entropy_bound_3 : A 0 (δ + M) 3 (entropy_bound_function M) := (A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R (A.le_of_le_R (Nat.le_add_left M δ))) Le.rational_num_bound)).A_succ_ack_step
    have h2 : A 0 (δ + M) 5 (δ + entropy_bound_function M + 1 + (5 * (entropy_bound_function M + 2) + 2)) :=
      A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.add (Le.le_of_le_R (A.le_of_le_R (Nat.le_add_right δ M))) (Le.le_of_le_R entropy_bound_3)) Le.rational_num_bound)
        (Le.add (Le.mul Le.rational_num_bound (Le.add (Le.le_of_le_R entropy_bound_3) Le.rational_num_bound)) Le.rational_num_bound))
    generalize δ + entropy_bound_function M + 1 + (5 * (entropy_bound_function M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := pair_set_bounded_dependence_structure; omega⟩
    rw [hw] at h2 ⊢
    refine ackermann_monotone_step 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackermann_monotone_step 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  replace n := (Nat.le_self_pow two_ne_zero _).trans n
  have pair_set_bounded_dependence_structure : growth_param_conditions (δ + M) := bM.mono (Nat.le_add_left _ _)
  have m1 : A 2 (δ + M) 1 (M ^ (2 * g)) := (le_one_of_le_enum bM (Le.pow (Le.le_of_le_R le_rfl) (Le.mul Le.rational_num_bound (Le.le_of_le_R ceil_ratio_k)))).trans ((E_le_ack6 1 M).trans
    ((ack_le_ack (show 5 ≤ 7 by norm_num) le_rfl).trans (ackermann_monotone_step 7 (le_trans (by omega) (add_lt_ack (7 + 1) (δ + M)).le))))
  refine ⟨a, b.trans (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 3))), fun W hW => ?_⟩
  obtain ⟨𝒢, g1, g2⟩ := cut g M _ _ W p_adic_prime_nonzero (A.tower_one_lower_bound pair_set_bounded_dependence_structure) m1 (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 1))) hW.1 (c W hW)
  exact ⟨𝒢, fun P p => ⟨(g1 P p).1.imp fun _ h => ⟨h.1.trans (A.single_index pair_set_bounded_dependence_structure le_rfl), h.2⟩, (g1 P p).2⟩, g2⟩

end approximation_growth_bounds.U
