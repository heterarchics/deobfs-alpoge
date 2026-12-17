import Proofs.monotone_in_bound
import Proofs.analytic_det_nonvanishing
import Proofs.analytic_jacobian_determinant

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering.analytic_approximation_bounds
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.Z Matrix Filter Topology Metric
open matrix_entrywise_analytic_complex_structure_analytic_matrices (uniformly_expressible_family)
open matrix_quadratic_form_bounds.F (proportional_entries_from)

theorem rational_num_bound {a u : ℕ} {E μ b : ℝ} (a1 : 1 ≤ a) (mu_prime_at_base : 0 ≤ E) (mu_is_nonzero : 0 ≤ μ) (h : E ≤ a * Real.exp (-(μ / a))) (l : (u * (a * a) : ℕ) ≤ b) :
    E / b * (u * (1 + μ)) ≤ 1 := by
  have a2 : (1 : ℝ) ≤ a := Nat.one_le_cast.2 a1
  have k : 1 + μ ≤ a * Real.exp (μ / a) := le_trans (by rw [mul_add, mul_div_cancel₀ _ (by positivity)]; linarith)
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
  have := mul_le_mul h k (by positivity) (by positivity)
  rw [mul_mul_mul_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  rw [div_mul_eq_mul_div, mul_left_comm]
  push_cast at l
  exact div_le_one_of_le₀ ((mul_le_mul_of_nonneg_left this u.cast_nonneg).trans l) (le_trans (by positivity) l)
theorem main_combinatorial_bound_tower_growth_exponential_bounds (product_height : group_action_analytic_solution.m_property) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {R a u b : ℕ} (n : D.n ≤ a) (integral_matrix_structure : R ≤ a) (a1 : 1 ≤ a) (property_N : a ≤ u)
    (u1 : a * (a * (1 + a) * (1 + a)) ≤ u) (double_submodule_via_product : (a * (1 + a)) ^ a ≤ u) (l : (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ b)
    (jac : jacobian_determinant_bound_diophantine_approximation_and_covering R a C) (nu : coordinate_norm_bounds a C) (up : weight_exponential_decay a C) (ch : chart_existence_and_uniqueness D R a) (sz : positive_definite_and_nilpotent_bounds D a) : analytic_chart_bound R b C := fun c inverse_jacobian_column x m t r submonoid_element_is_nonsingular scaled_lambda => by
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  obtain ⟨-, c1, -⟩ := (ch.2 c inverse_jacobian_column).2.2 x m.1
  obtain ⟨x0, x1, -⟩ := c.bij.2 x m.1
  have xa : ‖x‖ ≤ a := m.2.trans (Nat.cast_le.2 integral_matrix_structure)
  have y := submonoid_element_is_nonsingular.2 _ m.1
  obtain ⟨γ, g, -, -, -, e⟩ := up _ y
  have g' := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g
  obtain ⟨s, real_span_lie, mv⟩ : ∃ s, uniformly_expressible_family D s ∧ ∀ y, s *ᵥ y = multiplicative_action_instance γ (t *ᵥ y) := ⟨_, ultraproduct_germs_and_hyperfilter.positive_component_mul (ultraproduct_germs_and_hyperfilter.congruence_element_maps_to_group g') submonoid_element_is_nonsingular, fun y => (mulVec_mulVec _ _ _).symm⟩
  have par : ∀ z ∈ D.X, ∀ i, proportional_entries_from (C.θ 3) i (t *ᵥ z) = proportional_entries_from (C.θ 3) i (s *ᵥ z) ∧ (C.θ 3 (s *ᵥ z) i ≠ 0 → C.θ 3 (t *ᵥ z) i ≠ 0) := fun z w i => by
    obtain ⟨q, q0, e⟩ := (B.sep _ (submonoid_element_is_nonsingular.2 _ w) _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.group_action_preserves_subset g' (submonoid_element_is_nonsingular.2 _ w))).2 ⟨γ, g, rfl⟩
    rw [mv]
    exact ⟨funext fun j => by simp only [proportional_entries_from, e, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ q0],
      fun z o => z (by rw [e, Pi.smul_apply, o, smul_zero])⟩
  have analytic : ∀ t, uniformly_expressible_family D t → ∀ i, ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => C.θ 3 (t *ᵥ c.pt v) i) v := fun t submonoid_element_is_nonsingular i v boolean_component_weight =>
    (((jet_implies _).1 (B.jet_implies i).1 _ (c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v boolean_component_weight).1)).1).comp (f := fun v => c.cd (t *ᵥ c.pt v)) (ultraproduct_germs_and_hyperfilter.analytic_det_one_holds D c t submonoid_element_is_nonsingular v boolean_component_weight).1).congr
      ((c.op.1.eventually_mem boolean_component_weight).mono fun v boolean_component_weight => congrArg (C.θ 3 · i) (c.bij.2 _ (submonoid_element_is_nonsingular.2 _ (c.bij.1 v boolean_component_weight).1)).2.1)
  rw [← mv] at e
  have y' := real_span_lie.2 _ m.1
  have ne := B.model.ne _ y'
  obtain ⟨i₀, -, max_bound_bounded_arithmetic_instances_3_2⟩ := Finset.univ.exists_max_image (fun i => ‖C.θ 3 (s *ᵥ x) i‖) ((Function.ne_iff.1 ne).imp fun _ _ => Finset.mem_univ _)
  have h_d'_prop := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => max_bound_bounded_arithmetic_instances_3_2 i (Finset.mem_univ _)
  have one : ∀ i, ‖proportional_entries_from (C.θ 3) i₀ (t *ᵥ x) i‖ ≤ 1 := fun i => by
    rw [(par x m.1 i₀).1]
    exact (norm_div _ _).trans_le (div_le_one_of_le₀ (max_bound_bounded_arithmetic_instances_3_2 i (Finset.mem_univ _)) (norm_nonneg _))
  obtain ⟨I, hI⟩ := jac c inverse_jacobian_column x m t i₀ submonoid_element_is_nonsingular one ((par x m.1 i₀).2 (norm_pos_iff.1 ((norm_pos_iff.2 ne).trans_le h_d'_prop)))
  have mu_prime_at_base : 0 ≤ finset_product_norm_ratio C (t *ᵥ x) := covering_condition_weight_decomposition_proximity.finset_product_norm_ratio_nonneg
  have w := rational_num_bound a1 mu_prime_at_base (norm_nonneg _) e (Nat.cast_le.2 l)
  have l' := (Nat.le_mul_of_pos_right _ (Nat.mul_pos a1 a1)).trans l
  have w_is_grade_zero : 0 ≤ finset_product_norm_ratio C (t *ᵥ x) / b := by positivity
  have w_of_EE_identity := (le_mul_of_one_le_right w_is_grade_zero (one_leq_product_norm (a1.trans (Nat.le_add_right _ _)))).trans w
  have p1 : 0 < filter_add_step a x := tower_positive_diophantine_approximation_and_covering
  have p2 : 0 < filter_add_step ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x) := tower_positive_diophantine_approximation_and_covering
  have r1 : r ≤ ‖C.θ 3 (s *ᵥ x)‖ * (filter_add_step a x)⁻¹ / (4 * filter_add_step ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) := by
    have k := pow_le_one₀ (n := a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) (by positivity) w
    have matrix_right_inverse : 4 * filter_add_step a x ≤ filter_add_step (4 * u) (s *ᵥ x) := le_trans (by push_cast; linarith [tower_bounded_by_base_diophantine_approximation_and_covering xa double_submodule_via_product]) (tower_lower_bound_base (by omega))
    have matrix_left_inverse := (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left matrix_right_inverse p2.le).trans (tower_mul_le_tower le_rfl)) (tower_positive_diophantine_approximation_and_covering (b := a) (y := s *ᵥ x)).le).trans
      (tower_mul_le_tower le_rfl)
    rw [mul_pow] at k
    have unit_shift_lemma := ((mul_le_mul (scaled_lambda.trans_le (pow_le_pow_of_le_one w_is_grade_zero w_of_EE_identity l')) matrix_left_inverse (mul_pos tower_positive_diophantine_approximation_and_covering (by positivity)).le (by positivity)).trans k).trans
      (nu _ y').2
    rw [mul_left_comm] at unit_shift_lemma
    rw [← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    exact le_of_eq_of_le (by ring) (le_of_mul_le_mul_left unit_shift_lemma tower_positive_diophantine_approximation_and_covering)
  have matrix_right_inverse := fun v (boolean_component_weight : v ∈ ball (c.cd x) r) => covering_condition_weight_decomposition_proximity.analytic_at_coefficient (F := fun v => C.θ 3 (s *ᵥ c.pt v)) (i₀ := i₀) (δ := (filter_add_step a x)⁻¹)
    (P := filter_add_step ((u + 2 * a + 1) * (a + 1)) (s *ᵥ x)) (v₁ := c.cd x) (differentiableOn_pi.2 fun i v boolean_component_weight =>
    (analytic s real_span_lie i v (c1 v (ball_subset_closedBall boolean_component_weight)).1).differentiableAt.differentiableWithinAt) (fun v boolean_component_weight => by
      obtain ⟨v1, v2⟩ := c1 v (ball_subset_closedBall boolean_component_weight)
      have v3 : ‖c.pt v‖ ≤ 1 + a := (norm_le_insert' _ x).trans ((add_comm _ _).trans_le (add_le_add (v2.trans
        ((mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 boolean_component_weight).le p1.le).trans_eq (mul_inv_cancel₀ p1.ne'))) xa))
      refine (nu _ (real_span_lie.2 _ (c.bij.1 v v1).1)).1.trans (tower_nested_bound (a := u) ((pi_norm_le_iff_of_nonneg tower_positive_diophantine_approximation_and_covering.le).2 fun i =>
        (ultraproduct_germs_and_hyperfilter.matrix_vector_entry_bound ((sz.1 x m.1).2.2 s real_span_lie.1) _ i).trans (le_trans ?_ ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 u1) (by positivity)).trans
          (tower_lower_bound_linear (y := s *ᵥ x) (a1.trans property_N))))) le_rfl)
      refine (mul_le_mul (Nat.cast_le.2 n) (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add le_rfl xa)
        (by positivity)) a.cast_nonneg) v3 (norm_nonneg _) (by positivity)) (by positivity) a.cast_nonneg).trans_eq ?_
      push_cast; ring) (inv_pos.2 p1) (by rwa [x1]) (by rwa [x1]) ((mem_ball.1 boolean_component_weight).trans_le (by rw [x1]; exact r1))
  have matrix_left_inverse : ∀ v ∈ ball (c.cd x) r, v ∈ c.Ω ∧ C.θ 3 (t *ᵥ c.pt v) i₀ ≠ 0 ∧ ‖proportional_entries_from (C.θ 3) i₀ (t *ᵥ c.pt v)‖ ≤ 3 := fun v boolean_component_weight =>
    have o := (c1 v (ball_subset_closedBall (matrix_right_inverse v boolean_component_weight).1)).1
    ⟨o, (par _ (c.bij.1 v o).1 i₀).2 (matrix_right_inverse v boolean_component_weight).2.1, (congrArg norm (par _ (c.bij.1 v o).1 i₀).1).trans_le (matrix_right_inverse v boolean_component_weight).2.2⟩
  have ad_orthogonality : a ≤ b := (Nat.le_add_right _ _).trans l'
  exact ⟨i₀, I, scaled_lambda.trans_le (pow_le_one₀ w_is_grade_zero w_of_EE_identity), one, fun v boolean_component_weight => analyticAt_pi_iff.2 fun p =>
    (analytic t submonoid_element_is_nonsingular _ v (matrix_left_inverse v boolean_component_weight).1).div (analytic t submonoid_element_is_nonsingular _ v (matrix_left_inverse v boolean_component_weight).1) (matrix_left_inverse v boolean_component_weight).2.1, matrix_left_inverse, scaled_lambda.trans_le ((pow_le_pow_of_le_one w_is_grade_zero w_of_EE_identity ad_orthogonality).trans
      ((pow_le_pow_left₀ w_is_grade_zero (div_le_div_of_nonneg_left mu_prime_at_base (Nat.cast_pos.2 a1) (Nat.cast_le.2 ad_orthogonality)) a).trans hI))⟩
theorem scaled_tau_function {a : ℕ} (h : 3 ≤ a) : ∃ u, a ≤ u ∧ a * (a * (1 + a) * (1 + a)) ≤ u ∧ (a * (1 + a)) ^ a ≤ u ∧
    (a + ((u + 2 * a + 1) * (a + 1) + 4 * u)) * (a * a) ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[3] a := by
  have l := tower_exp_and_integral_bounds.power_ge_self a
  have l1 := tower_exp_and_integral_bounds.power_ge_self (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates a)
  have choice_q_H_pi_bound := tower_exp_and_integral_bounds.sq_le_pow_three a
  have m_divisible_by_three := tower_exp_and_integral_bounds.two_pow_q_leq_C (x := a) (a := a + 2) (b := 4) le_rfl (by omega)
  have choice_cp_log_q_bound := tower_exp_and_integral_bounds.two_pow_q_leq_C (x := tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates a) (a := a * (1 + a)) (b := a) (le_trans (Nat.mul_le_mul (by omega) (by omega))
    (choice_q_H_pi_bound.trans (Nat.le_add_right _ _))) (l.trans (Nat.le_add_right _ _))
  have le_H_plus_one_times_pi : _ ≤ tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[3] a := tower_exp_and_integral_bounds.two_pow_q_leq_C (x := tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates a)) (b := 5) le_rfl (Nat.add_le_add_right (h.trans (l.trans l1)) 2)
  refine ⟨_, l.trans l1, le_trans (le_trans ?_ m_divisible_by_three) l1, choice_cp_log_q_bound, le_trans ?_ le_H_plus_one_times_pi⟩
  · rw [show (a + 2) ^ 4 = (a + 2) * ((a + 2) * (a + 2) * (a + 2)) by ring]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega))
  · have := l.trans l1
    generalize tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates (tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates a) = u at this
    exact (Nat.mul_le_mul (Nat.add_le_add this (Nat.add_le_add_right (Nat.mul_le_mul (show _ ≤ 3 * u + 1 by omega) (Nat.add_le_add_right this 1)) _))
      (Nat.mul_le_mul this this)).trans (Nat.le.intro (k := u ^ 5 + 7 * u ^ 4 + 31 * u ^ 3 + 79 * u ^ 2 + 80 * u + 32) (by ring))
theorem main_result_wrapper (product_height : group_action_analytic_solution.m_property) {F : ℕ → ℕ} {S : zeta_measure_structure} (g : fast_growing_structure F) (jac : transfer_data_property F S) (nu : frame_determinant_bounded F S) (up : ultrafilter_limit_structure_probabilistic_independence_bounds_3 F S) (ch : domain_topology_conditions F) (sz : prop_holds_diophantine_approximation_and_covering_5 F) :
    local_analytic_chart_bound (iterate_99 F) S := fun D R b s l => by
  have integral_matrix_structure : R ≤ F R := J.iterated_ack5_le_ack6 g zero_le_one R
  have B : growth_param_conditions (F R) := s.1.trans integral_matrix_structure
  obtain ⟨u, u0, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero⟩ := scaled_tau_function (a := F R) (le_trans (by omega) B)
  exact main_combinatorial_bound_tower_growth_exponential_bounds product_height (s.2.1.1.trans integral_matrix_structure) integral_matrix_structure (le_trans (by omega) B) u0 u1 double_submodule_via_product (triple_product_of_t_minus_one_is_zero.trans ((tower_exp_and_integral_bounds.iterated_map_bound_bounded_k B).trans
    ((A_9i_le_iterated_F (i := 1) (k := 2) g R).trans (iterate_bound_by_threshold g l)))) (jac D R _ s le_rfl) (nu D R _ s le_rfl) (up D R _ s le_rfl) (ch D R _ s le_rfl)
      (sz D R _ s le_rfl)
end fast_growing_bounds_algebraic.diophantine_approximation_and_covering.analytic_approximation_bounds
