import Proofs.lie_ideal_dimension_bounds_2
import Proofs.spectral_property_finiteness
import Proofs.ackermann_bound_monotonicity

set_option autoImplicit false
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds good_triples_height approximation_growth_bounds
open approximation_growth_bounds.U (ackermann_monotone_step)

theorem eval_poly_mv_at {m x k n a : ℕ} (pair_set_bounded_dependence_structure : growth_param_conditions x) (hn : U.A m x k n) (h : U.A m x k a) : U.A m x (k + 3) (E n a) :=
  (U.E_le_ack6 n a).trans (U.A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R h) (Le.mul Le.rational_num_bound (Le.le_of_le_R hn)))).A_succ_ack_step
theorem A_step_increment_two {m x k g r M : ℕ} (pair_set_bounded_dependence_structure : growth_param_conditions x) (hg : U.A m x k g) (hr : U.A m x k r) (hM : U.A m x k M) :
    U.A m x (k + 2) (Fintype.card (coefficient_sum_type g r M)) := (good_triples_height.siegel_parabolic_covering.card_bound_finite_set g r M).trans (U.A.submodule_of_sub pair_set_bounded_dependence_structure (Le.mul
      (Le.add (Le.mul (Le.le_of_le_R hr) (Le.le_of_le_R hr)) Le.rational_num_bound) (Le.pow (Le.le_of_le_R hM) (Le.add (Le.le_of_le_R hg) (Le.le_of_le_R hg)))))

theorem reflexive_relation_implies_property (lm : ∀ g M, OpSubgroupStructure 7 g M → lifting_condition_integrality_embedding_bounded g M ∧ W_x_T_l g M) (eq : finite_ideal_generator_completeness_good_triples_height) (z : instantiated_finiteness_property) (frobenius_lift_degree_bound_result : gamma_condition) (key : degree_growth_transfer) {g r M : ℕ} (lv : OpSubgroupStructure 9 g M)
    (e : ℕ) (V : Set (triplet_structure (g + r))) (hV : vector_weight_support M V) (he : parametric_algebraic_dependence (co M) (good_dim M V) e V) : nonvanishing_polynomial_condition_subvariety_transcendence_framework M (ack 6 (e + (M + r) + 40)) V := by
  have pair_set_bounded_dependence_structure : growth_param_conditions (e + (M + r)) := lv.product_with_multiplier.mono (by omega)
  have ceil_ratio_k := lv.g_le_b
  have idempotent_commutes_with_ad : ∀ {k}, U.A 0 (e + (M + r)) k e := U.A.le_of_le_R (by omega)
  have xM : ∀ {k}, U.A 0 (e + (M + r)) k M := U.A.le_of_le_R (by omega)
  have weighted_product_sum : ∀ {k}, U.A 0 (e + (M + r)) k g := U.A.le_of_le_R (by omega)
  have neg_twice_imag_part : ∀ {k}, U.A 0 (e + (M + r)) k r := U.A.le_of_le_R (by omega)
  generalize e + (M + r) = x at pair_set_bounded_dependence_structure idempotent_commutes_with_ad xM weighted_product_sum neg_twice_imag_part ⊢
  have nm : ∀ {k} a, a ≤ 65536 → U.A 0 x k a := fun a h => U.A.le_of_le_R (h.trans pair_set_bounded_dependence_structure)
  have symplectic_block_embed : U.A 0 x 2 (Fintype.card (coefficient_sum_type g r M)) := A_step_increment_two pair_set_bounded_dependence_structure weighted_product_sum neg_twice_imag_part xM
  obtain ⟨j, hj, xj⟩ : ∃ j, filter_mul_step (Fintype.card (coefficient_sum_type g r M)) e + (g + r) ^ 2 < j ∧ U.A 0 x 4 j :=
    ⟨_, Nat.lt_succ_self _, U.A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.add (Le.mul (Le.le_of_le_R symplectic_block_embed) (Le.pow (Le.add (Le.le_of_le_R idempotent_commutes_with_ad) Le.rational_num_bound)
      (Le.add (Le.le_of_le_R symplectic_block_embed) Le.rational_num_bound))) (Le.pow (Le.add (Le.le_of_le_R weighted_product_sum) (Le.le_of_le_R neg_twice_imag_part)) Le.rational_num_bound)) (Le.rational_num_bound (a := 1)))⟩
  have g_elem_2 : U.A 0 x 6 (g * j) := U.A.submodule_of_sub pair_set_bounded_dependence_structure (Le.mul (Le.le_of_le_R weighted_product_sum) (Le.le_of_le_R xj))
  have xR : U.A 0 x 6 (r * j) := U.A.submodule_of_sub pair_set_bounded_dependence_structure (Le.mul (Le.le_of_le_R neg_twice_imag_part) (Le.le_of_le_R xj))
  have valid_pair_predicate : U.A 0 x 8 (g * j + r * j) := U.A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R g_elem_2) (Le.le_of_le_R xR))
  obtain ⟨N, h_log_cubed_2, d1, choice_q_H_pi_bound⟩ : ∃ N, U.A 0 x 13 N ∧ M ∣ N ∧ OpSubgroupStructure 9 (g * j) N :=
    ⟨M * (E 9 (g * j + 65536)).factorial, U.A.submodule_of_sub pair_set_bounded_dependence_structure (Le.mul (Le.le_of_le_R xM) (Le.le_factorial (Le.le_of_le_R (eval_poly_mv_at (k := 8) pair_set_bounded_dependence_structure (nm 9 (by norm_num))
      (U.A.submodule_of_sub pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R g_elem_2) Le.rational_num_bound)))))), dvd_mul_right _ _, Nat.mul_pos lv.1 (Nat.factorial_pos _), dvd_mul_left _ _⟩
  have l1 := lv.divisibility_lift_from_elements choice_q_H_pi_bound.1 d1
  have bound_256C_sq_x_beta_le_C0prime : U.A 0 x 16 (E 95 N) := eval_poly_mv_at pair_set_bounded_dependence_structure (nm 95 (by norm_num)) h_log_cubed_2
  have q := eq g N (l1.mono (by norm_num) le_rfl) r _
    ⟨bound_256C_sq_x_beta_le_C0prime, (U.A.submodule_of_sub (k := 14) pair_set_bounded_dependence_structure (Le.add (Le.le_of_le_R weighted_product_sum) (Le.le_of_le_R neg_twice_imag_part)) : U.A 0 x 16 _)⟩
  have up : ∀ {a}, U.A 0 x 16 a → a ≤ E 9 (ack (0 + 6) (x + 16)) := fun h => h.trans (E_geq_R_monotone_lower_bound 9 _)
  have x0 : U.A 0 x 19 (E 9 (ack (0 + 6) (x + 16))) := eval_poly_mv_at pair_set_bounded_dependence_structure (nm 9 (by norm_num)) le_rfl
  generalize E 9 (ack (0 + 6) (x + 16)) = R at q up x0
  have h_product_finite_2 : U.A 0 x 25 (E (700 * ((g * j + r * j) ^ 2 + 3)) (E 3 R)) :=
    eval_poly_mv_at (k := 22) pair_set_bounded_dependence_structure (U.A.submodule_of_sub (k := 20) pair_set_bounded_dependence_structure (Le.mul Le.rational_num_bound (Le.add (Le.pow (Le.le_of_le_R valid_pair_predicate.mono) Le.rational_num_bound) Le.rational_num_bound)))
      (eval_poly_mv_at pair_set_bounded_dependence_structure (nm 3 (by norm_num)) x0)
  obtain ⟨Θ, ⟨⟨k, h1, h2⟩, h3⟩, h4⟩ := key g r j M N e R _ V (lm g M (lv.mono (by norm_num) le_rfl)).1
    (lm g M (lv.mono (by norm_num) le_rfl)).2 (lm g N (l1.mono (by norm_num) le_rfl)).1
    (fun i hi => (lm _ N (choice_q_H_pi_bound.mono (by norm_num) (Nat.mul_le_mul_left g hi))).1) d1 (up (nm _ le_rfl)) hj (up xj.mono) (up idempotent_commutes_with_ad)
    (up h_log_cubed_2.mono) (up symplectic_block_embed.mono) (up (A_step_increment_two pair_set_bounded_dependence_structure weighted_product_sum neg_twice_imag_part h_log_cubed_2).mono) (up (A_step_increment_two pair_set_bounded_dependence_structure g_elem_2.mono xR.mono h_log_cubed_2).mono) q
    ((E_geq_R_monotone_lower_bound 3 R).trans (E_geq_R_monotone_lower_bound _ _)) hV he fun w hw => frobenius_lift_degree_bound_result z _ N choice_q_H_pi_bound (lm _ N (choice_q_H_pi_bound.mono (by norm_num) le_rfl)).1 _ w _
      ⟨(up bound_256C_sq_x_beta_le_C0prime).trans (E_geq_R_monotone_lower_bound 3 R), (up valid_pair_predicate.mono).trans (E_geq_R_monotone_lower_bound 3 R)⟩ (hw.trans (E_mono_left (by norm_num) R))
  exact ⟨Θ, ⟨⟨k, h1.trans (eval_poly_mv_at pair_set_bounded_dependence_structure (nm 6 (by norm_num)) h_product_finite_2).mono, h2⟩, h3⟩, h4⟩

theorem main_result_61 (l : symplectic_orbit_axioms_bundle) (fb : frobenius_lift_theta_axioms_bundle) (main_existence_with_rank : tate_curve_property) : main_implication_prop_lie_ideal_dimension_bounds := by
  intro lm eq dg z frobenius_lift_degree_bound_result key main_convergence_proved g M lv r δ V hV
  obtain ⟨bM, choice_b_le_T, s⟩ := main_existence_with_rank g M lv
  have ceil_ratio_k := lv.g_le_b
  have pair_set_bounded_dependence_structure : growth_param_conditions (M + r) := bM.mono (Nat.le_add_right _ _)
  obtain ⟨D, e, nilpotent_vector_in_span, d2⟩ := diagonalization_existence (r := r) l fb (lm g M choice_b_le_T).1 (pair_set_bounded_dependence_structure.E 95)
    ⟨E_monotone 95 (Nat.le_add_right _ _), le_R_implies_le_E 95 (Nat.add_le_add_right ceil_ratio_k r)⟩
  have poly_struct_invariance := (pair_set_bounded_dependence_structure.E 95).E 1
  have d := condition_transfer_under_equiv e d2 ((dg g M choice_b_le_T r ⊥ D _ nilpotent_vector_in_span _).2 _ (s r ⊥ D).1.top ((s r ⊥ D).2 _ nilpotent_vector_in_span.1))
  rw [show D.theta_specialization = F.theta_specialization (co M) from invariant_under_reindexing_lie_ideal_dimension_bounds e d2 _] at d
  have t := main_convergence_proved g r M _ (fun e => ack 6 (e + (M + r) + 40)) (lm g M choice_b_le_T).1 (poly_struct_invariance.E 31)
    (le_R_implies_le_E 31 ((Fintype.card_congr e).symm.trans_le ((Fintype.card_fin _).trans_le nilpotent_vector_in_span.2.1)))
    (A.parametric_algebraic_dependence.mono d (approximate_function poly_struct_invariance (Le.pow (Le.add (Le.le_of_le_R (up le_rfl)) Le.rational_num_bound) (Le.le_of_le_R le_rfl))))
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (reflexive_relation_implies_property lm eq z frobenius_lift_degree_bound_result key lv) δ V hV
  refine ⟨_, ?_, t⟩
  rw [E_add_cancel, E_add_cancel, add_assoc δ]
  clear t d poly_struct_invariance nilpotent_vector_in_span
  generalize M + r = x at pair_set_bounded_dependence_structure ⊢
  have it : ∀ y, growth_param_conditions y → x ≤ y → ∀ n, U.A 1 y (7 * n) ((fun e => E 1 (ack 6 (E 1 e + x + 40)))^[n] y) := fun y h_b_le_y my n => by
    induction n with
    | zero => exact U.A.le_of_le_R le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact U.A.A_succ2_E1 h_b_le_y (U.A.submodule_of_sub h_b_le_y (Le.add (Le.add (Le.le_of_le_R (U.A.A_succ2_E1 h_b_le_y ih)) (Le.le_of_le_R (U.A.le_of_le_R my))) Le.rational_num_bound)).A_succ_ack_step
  have fin2_to_int_embedding : growth_param_conditions (δ + x) := pair_set_bounded_dependence_structure.mono (Nat.le_add_left _ _)
  have weighted_assignment_eval : U.A 0 (δ + x) 3 (E (31 + 1 + 95) x) :=
    eval_poly_mv_at fin2_to_int_embedding (U.A.le_of_le_R (le_trans (by norm_num) fin2_to_int_embedding)) (U.A.le_of_le_R (Nat.le_add_left _ _))
  have lb := E_geq_R_monotone_lower_bound (31 + 1 + 95) x
  generalize E (31 + 1 + 95) x = b at weighted_assignment_eval lb ⊢
  have my : x ≤ δ + E 1 b := (lb.trans (E_geq_R_monotone_lower_bound 1 b)).trans (Nat.le_add_left _ _)
  have h0 := it _ (pair_set_bounded_dependence_structure.mono my) my (b + 2)
  refine (U.A.submodule_of_sub (pair_set_bounded_dependence_structure.mono my) (Le.mul (Le.le_of_le_R h0) (Le.le_of_le_R h0))).trans ?_
  have h2 : U.A 0 (δ + x) 7 (δ + E 1 b + (7 * (b + 2) + 2)) :=
    U.A.submodule_of_sub fin2_to_int_embedding (Le.add (Le.add (Le.le_of_le_R (U.A.le_of_le_R (Nat.le_add_right δ x))) (Le.le_of_le_R (U.A.A_succ2_E1 fin2_to_int_embedding weighted_assignment_eval)))
      (Le.add (Le.mul Le.rational_num_bound (Le.add (Le.le_of_le_R weighted_assignment_eval.mono) Le.rational_num_bound)) Le.rational_num_bound))
  generalize δ + E 1 b + (7 * (b + 2) + 2) = y at h2 ⊢
  obtain ⟨w, hw⟩ : ∃ w, δ + x = w + 1 + 1 := ⟨δ + x - 2, by have : 65536 ≤ δ + x := fin2_to_int_embedding; omega⟩
  rw [hw] at h2 ⊢
  refine ackermann_monotone_step 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (ackermann_monotone_step 7 ?_)))
  exact le_trans (by omega) (Nat.succ_le_of_lt (add_lt_ack (7 + 1) w))

end theta_series_lie_algebra.lie_ideal_dimension_bounds
