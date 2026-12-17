import Proofs.polynomial_growth_bound_4
import Proofs.approximation_bound_expressions

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.etale_lifting
open MvPolynomial W V K Matrix rational_polynomial_bounds
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra algebraic_closure_main_theorem)
open weighted_homogeneous_constructions (dim_monotone_in_subspace)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem opaque_bound_on_four_variable_function {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e a b c : ℕ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : a ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : b ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun x => alternating_form e a b c x := by
  simp only [alternating_form, card_le_two_pow_T, imag_det_def]
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)
theorem polynomial_expression_bound_at_ackermann_level_21 {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {a b : ℕ} (_ : a ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : b ≤ fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation) : fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 21 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun x => ((x + 3) ^ a + 1 + x + 2) ^ b := by
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.etale_lifting
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.etale_lifting
open MvPolynomial W V K Matrix rational_polynomial_bounds
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra algebraic_closure_main_theorem)
open weighted_homogeneous_constructions (dim_monotone_in_subspace)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
set_option maxHeartbeats 800000 in
theorem existence_of_bound_from_multiple_hypotheses {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (bs : divisibility_base_property) (commutator_x : m_def_5) (pr : matrix_determinant_diophantine_approximation.compact_escape_bound) (bounded_of_succ : generic_point_dense_in_prime_variety_smoothness_elimination_density_2) (analytic : covering_map_height_bound) {n : ℕ} (h0 : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation)
    (iterated_power_tower_bounded_height_finiteness : ∀ e ≤ n, ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : multivariate_polynomial_perturbation => h e) c) (ch : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : smoothness_elimination_density.weight_distribution_existence => h n) c)
    (zeta_norm_bounds : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : auxiliary_integral_condition => h n) c) (theta_log_map : ∀ e ≤ n, ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : bounded_power_solution_prop => h e (e + 2)) c) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 21 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : H.compactness_implies_independence => h n) c := by
  classical
  obtain ⟨c₁, s₁, ch⟩ := ch
  obtain ⟨c₃, s₃, zeta_norm_bounds⟩ := zeta_norm_bounds
  choose! c₂ s₂ iterated_power_tower_bounded_height_finiteness using iterated_power_tower_bounded_height_finiteness
  choose! c₄ s₄ theta_log_map using theta_log_map
  replace ch := fun D => ch D
  replace zeta_norm_bounds := fun D => zeta_norm_bounds D
  obtain ⟨h_witness_32, s₅, h₅⟩ : ∃ c ≤ fast_growing_bounds_algebraic.A 20 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ e ≤ n, ∀ x : ℝ, x ≥ 0 → |alternating_form e (c₂ e) c₃ (c₄ e) x| ≤ (x + 2) ^ c :=
    ⟨_, le_rfl, fun e l => opaque_bound_on_four_variable_function f_preserves_bound (l.trans h0) (s₂ e l) s₃ (s₄ e l)⟩
  obtain ⟨c, s₆, h₆, l₁⟩ : ∃ c ≤ fast_growing_bounds_algebraic.A 21 normalized_valuation_ratio_diophantine_approximation_and_valuation, (∀ x : ℝ, x ≥ 0 → |((x + 3) ^ c₁ + 1 + x + 2) ^ h_witness_32| ≤ (x + 2) ^ c) ∧ c₁ ≤ c :=
    ⟨_, le_rfl, polynomial_expression_bound_at_ackermann_level_21 f_preserves_bound s₁ s₅, fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer s₁⟩
  refine ⟨c, s₆, fun D r M w z Δ hn hM E β lam B e_base_sequence ⟨l1, p_adic_prime_nonzero, S, choice_q_H_pi_bound, m_divisible_by_three⟩ => ?_⟩
  have en : derivation_as_end D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₁ s₂ s₃ s₄ s₅ s₆ h0 f_preserves_bound
  obtain ⟨cd, cc⟩ := ex commutator_x l1
  obtain ⟨s, P, ⟨⟨A₀, a1, a2⟩, ⟨d₁, h_derivation_bound, h_last_cond_4, measurable_pair_projections⟩, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow, block_to_move_alt⟩, ⟨h, -, -, ad_H_is_diagonalizable⟩, d₂, h_eval, divisibility_cube, dist_upper_bound⟩ := ch D r M w z Δ hn hM E β lam
    B e_base_sequence ⟨l1, p_adic_prime_nonzero, S, ⟨choice_q_H_pi_bound.1, fun k u => choice_q_H_pi_bound.2 k (u.trans (Nat.pow_le_pow_right (by omega) l₁))⟩, m_divisible_by_three⟩ {D.y₀} (by simpa using matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V)
  obtain ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩ : ∃ Y : ℕ, (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ ≤ Y ∧ Δ ≤ Y ∧
      alternating_form (derivation_as_end D) (c₂ (derivation_as_end D)) c₃ (c₄ (derivation_as_end D)) Y ≤ (Δ + B + 2) ^ c := by
    have a := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
    have b := Real.log_nonneg (one_le_two (α := ℝ))
    refine ⟨⌈((Δ : ℝ) + B + 3) ^ c₁⌉₊ + Δ, ?_, Nat.le_add_left _ _, (le_abs_self _).trans ((h₅ _ ((Nat.div_le_self _ _).trans
      ((rank_le_width _).trans hn)) _ (Nat.cast_nonneg _)).trans (le_trans ?_ ((le_abs_self _).trans (h₆ _ (by positivity)))))⟩
    · rw [Finset.card_singleton, Nat.cast_one, one_add_one_eq_two, Nat.cast_add]
      exact (pow_le_pow_left₀ (by positivity) (by linarith) _).trans ((Nat.le_ceil _).trans (le_add_of_nonneg_right Δ.cast_nonneg))
    · rw [Nat.cast_add]
      exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.ceil_lt_add_one (show 0 ≤ ((Δ : ℝ) + B + 3) ^ c₁ by positivity)]) _
  generalize (Δ + B + Real.log (1 + ({D.y₀} : Finset _).card) + 2) ^ c₁ = B₁ at *
  generalize ((Δ : ℝ) + B + 2) ^ c = F at *
  clear h₅ h₆ ch choice_q_H_pi_bound m_divisible_by_three
  obtain ⟨-, M0, -, w_is_grade_zero, wr'⟩ := E.pos
  replace pow_four_le_two_pow := pow_four_le_two_pow _ (Finset.mem_singleton_self _)
  obtain ⟨p, p0, hecke_Hv_satisfies_condition, prime_bound_3, power_eight_le_two_pow⟩ := specialized_aeval p2 (fun z => pow_four_le_two_pow (by rw [z, map_zero])) two_pow_le_ack_three
  obtain ⟨U, q₀, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := iterated_power_tower_bounded_height_finiteness _ en p Y (Y + Y) p0 (hecke_Hv_satisfies_condition.trans (Nat.cast_le.1 (p1.trans one_le_y_x))) (by positivity)
    fun μ => matrix_determinant_and_nullspace.mono (prime_bound_3 μ) (by linarith)
  obtain ⟨q, hq⟩ := pad_prefix triple_product_of_t_minus_one_is_zero
  obtain ⟨T, T', t1, t2, sum_bounded_by_next_growth, opaque_implication_3⟩ := fromBlocks_2 U u1 (c := (Y + 2) ^ c₂ (derivation_as_end D)) (Nat.one_le_pow _ _ (by omega)) fun i j => by
    exact_mod_cast double_submodule_via_product i j
  have mm : ∀ {a b c : ℕ} (X : Matrix (Fin a) (Fin b) ℤ) (X' : Matrix (Fin b) (Fin c) ℤ) (v : Fin c → ℂ),
      X.map Int.cast *ᵥ X'.map Int.cast *ᵥ v = (X * X').map Int.cast *ᵥ v := fun X X' v =>
    (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) (Matrix.map_mul (f := Int.castRingHom ℂ)).symm)
  have i_two_ge_one : ∀ v : _ → ℂ, T.map Int.cast *ᵥ T'.map Int.cast *ᵥ v = v := fun v => by
    rw [mm, t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
  obtain ⟨A, val_in_ring_of_int, e1⟩ : ∃ A : Fin (derivation_as_end D + 1) → Fin r → ℂ, (∀ j i, A j i ∈ algebraic_closure_Q_in_C) ∧ ∀ y, sc_from_ack_two z A y = T'.map Int.cast *ᵥ s y :=
    ⟨fun j i => (T' * A₀) j i, fun _ _ => intCast_mem _ _, fun y => ((congrArg _ (a2 y)).trans (mm T' A₀ _)).symm⟩
  have e2 : ∀ y, s y = T.map Int.cast *ᵥ sc_from_ack_two z A y := fun y => by rw [e1, i_two_ge_one]
  have embed_torsion : ∀ y ∈ D.X, taylor_determinant D β (sc_from_ack_two z A) y = taylor_determinant D β s y := fun y m => by
    rw [funext e2, determinant_scaling_of cc (fun j => (linear_map_component_symplectic_property E A j).1.1) _ m, ← Int.cast_det, t2, Int.cast_one, one_mul]
  have covering_property_fast_growing_bounds_algebraic : (0 : ℝ) ≤ Y := Y.cast_nonneg
  have def_height_bounds_and_constructions_5 : w * (derivation_as_end D + 1) + 1 ≤ Y * (derivation_as_end D + 1) + 1 := Nat.succ_le_succ (Nat.mul_le_mul_right _ (by omega))
  have root_threshold : (r : ℝ) ≤ Y := Nat.cast_le.2 (by omega)
  have n1 : (0 : ℝ) ≤ derivation_as_end D * (Y + 2) ^ c₂ (derivation_as_end D) + (Y + (Y + Y) + 2) ^ c₂ (derivation_as_end D) := by positivity
  have shift_two : (0 : ℝ) ≤ Y + (Y * (derivation_as_end D + 1) + 1) * (derivation_as_end D + 1 + (Y + 2) ^ c₂ (derivation_as_end D)) := by positivity
  have up : ∀ k a, k ≤ Y * (derivation_as_end D + 1) + 1 → structure_ambient_group_axioms D.X B₁ k a s → structure_ambient_group_axioms D.X (card_le_two_pow_T (derivation_as_end D) (c₂ (derivation_as_end D)) Y) k a (sc_from_ack_two z A) := fun k a l u => by
    have := (algebraic_closure_main_theorem _ _ _ _ _ _ k 1 a s (sc_from_ack_two z A) one_pos u).1 fun j => approx_eq_substitution (house_bound_pair_determinant (T j) fun i => (sum_bounded_by_next_growth j i).1)
      fun y _ => congrFun (e2 y) j
    rw [mul_one, Fintype.card_fin] at this
    refine dim_monotone_in_subspace this (le_add_of_nonneg_of_le n1 (add_le_add one_le_y_x ?_))
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast l) (by positivity)
  replace measurable_pair_projections := fun i => up _ _ (Nat.le_add_left _ _) (measurable_pair_projections i)
  replace dist_upper_bound := approx_eq_substitution (up _ _ def_height_bounds_and_constructions_5 dist_upper_bound) fun y m => congrArg (fun t => d₂ * (lam * t ^ w)) (embed_torsion y m)
  have proper_subgroup_existence : symmetric_matrix_def z A := fun i => scaled_approx_to_int_approx (measurable_pair_projections i) h_derivation_bound
  have constraint_function := bounded_fn_smul lam (power_of_bounded_function_q_submodule_and_formal_series (composed_map_symplectic_at_scaled_weight pr E l1 A) w)
  have countable_alg_closed : ∀ {B d}, bounded_integral_element_conjecture_hypothesis_coercions B d → d ∈ algebraic_closure_Q_in_C := fun h => coeff_in_algebraic_closure ⟨_, h.1⟩
  have index_three : 0 ≤ card_le_two_pow_T (derivation_as_end D) (c₂ (derivation_as_end D)) Y := add_nonneg n1 shift_two
  have sz : ∀ j, spectral_gap_data (card_le_two_pow_T (derivation_as_end D) (c₂ (derivation_as_end D)) Y) (imag_det_def (derivation_as_end D) (c₂ (derivation_as_end D)) c₃ Y) (q j) := fun j => (hq j).2.1.le
    (by push_cast; exact le_add_of_nonneg_right shift_two) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have h_frame_k_eq : Y * (derivation_as_end D + 1) + 1 ≤ imag_det_def (derivation_as_end D) (c₂ (derivation_as_end D)) c₃ Y := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have rational_linear_combination_map : ∀ k ≤ Y * (derivation_as_end D + 1) + 1, (Δ + M + k + 2) ^ c₃ ≤ imag_det_def (derivation_as_end D) (c₂ (derivation_as_end D)) c₃ Y := fun k l =>
    (Nat.pow_le_pow_left (Nat.add_le_add_right (add_le_add (add_le_add y2 (hM.trans y2)) l) 2) _).trans (Nat.le_add_left _ _)
  rw [alternating_form, show imag_det_def (derivation_as_end D) (c₂ (derivation_as_end D)) c₃ (Y : ℝ) = (imag_det_def (derivation_as_end D) (c₂ (derivation_as_end D)) c₃ Y : ℕ) by simp [imag_det_def]] at h_zero_set_cover
  generalize imag_det_def (derivation_as_end D) (c₂ (derivation_as_end D)) c₃ Y = Q at *
  generalize card_le_two_pow_T (derivation_as_end D) (c₂ (derivation_as_end D)) Y = B₃ at *
  have scaling_factor_existence := fun y (v : vector_entries_in_subalgebra D.X (fun x (o : Option _) => o.elim (lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w) (z x)) y) k (t : algebraic_closure_Q_in_C) (o : Option _) f =>
    zeta_norm_bounds D r M w z Δ hn hM E A M k (fun x => t * o.elim (lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w) (z x)) y proper_subgroup_existence M0 dvd_rfl f
      (v.bounded_div_instance 1 (fun o' : Option _ => o'.elim (C t * X o) fun j => ∑ i, C ⟨_, val_in_ring_of_int j i⟩ * X (some i)) 0 (by simp) v.1 fun x m =>
        ⟨m, by simp, fun o' => by
          cases o' <;> simp only [Option.elim_none, Option.elim_some, map_sum, map_mul, aeval_C, aeval_X, map_one, one_pow, div_one] <;> rfl⟩)
  have f1 : ∀ (t : ℂ) i, D.symplectic_change_of_basis M (w * 1) fun x => t * z x i := fun t i => bounded_fn_smul t ((mul_one w).symm ▸ E.theta_specialization i)
  have g_at_base : ∀ y, vector_entries_in_subalgebra D.X (fun x (o : Option _) => o.elim (lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w) (z x)) y → lam * taylor_determinant D β (sc_from_ack_two z A) y ^ w ≠ 0 :=
    fun y v u => mul_ne_zero p_adic_prime_nonzero (pow_ne_zero w (embed_torsion _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V ▸ right_ne_zero_of_mul (ad_H_is_diagonalizable _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V ▸ pow_four_le_two_pow)))
      ((aeval_X _ none).symm.trans (v.2 (X none) ((aeval_X _ none).trans u) _ matrix_entrywise_analytic_complex_structure_analytic_matrices.P.zero_mem_V))
  have := countability_and_automorphisms.box_theta_transform
  have := countability_and_automorphisms.countable_mv_polynomial (Option (Fin r)) algebraic_closure_Q_in_C
  obtain ⟨y₀, v₀⟩ : ∃ y, vector_entries_in_subalgebra D.X (fun x (o : Option _) => o.elim (lam * taylor_determinant D β (sc_from_ack_two z A) x ^ w) (z x)) y :=
    cc.common_zero_exists_for_analytic_family _ (mvPoly_eval_analytic (algebraMap algebraic_closure_Q_in_C ℂ) fun o : Option _ => o.rec constraint_function.1.1 fun i => (E.theta_specialization i).1.1)
  obtain ⟨s0, ind, height_zero_real⟩ := scaling_factor_existence y₀ v₀ _ ⟨_, countable_alg_closed divisibility_cube⟩ none (bounded_fn_smul _ constraint_function)
  have al : ∀ i o, triangular_group_structure Q (ratio_sequence (sc_from_ack_two z A y₀)) (label_set w z β A lam d₁ d₂ i y₀ o) ∧ bounded_height_algebraic_element B₃ Q (label_set w z β A lam d₁ d₂ i y₀ o) (ratio_sequence (sc_from_ack_two z A y₀)) := by
    rintro i (_ | _ | j)
    · have a := approx_normalized_remainder dist_upper_bound v₀.1 s0
      exact ⟨transform_preserves_nonvanishing_and_bounds_height (height_zero_real (approx_implies_integral a)).1 (rational_linear_combination_map _ def_height_bounds_and_constructions_5), a.le le_rfl (def_height_bounds_and_constructions_5.trans h_frame_k_eq)⟩
    · have a := approx_normalized_remainder (measurable_pair_projections i) v₀.1 s0
      have b := ((scaling_factor_existence y₀ v₀ 1 ⟨_, countable_alg_closed h_last_cond_4⟩ (some i) (f1 _ i)).2.2 (approx_implies_integral a)).1
      rw [pow_one] at a b
      exact ⟨transform_preserves_nonvanishing_and_bounds_height b (rational_linear_combination_map _ (Nat.le_add_left _ _)), a.le le_rfl ((Nat.le_add_left _ _).trans h_frame_k_eq)⟩
    · exact ⟨transform_preserves_nonvanishing_and_bounds_height (eval_x_j_conditions j).1 ((Nat.le_add_left _ _).trans h_frame_k_eq), (eval_x_j_conditions j).2.le index_three ((Nat.le_add_left _ _).trans h_frame_k_eq)⟩
  have approx_zero_diophantine_approximation_main_3 := div_ne_zero (mul_ne_zero h_eval (g_at_base y₀ v₀)) (pow_ne_zero (w * (derivation_as_end D + 1) + 1) s0)
  have matrix_map_subtype : IsCoveringMapOn (fun p : D.X × ℂˣ => (p.2 : ℂ) • sc_from_ack_two z A p.1) {x | eval (T.map Int.cast *ᵥ x) P ≠ 0} := by
    simp only [e1, ← mulVec_smul]
    exact block_to_move_alt.homeomorph_comp ⟨⟨(T'.map Int.cast *ᵥ ·), (T.map Int.cast *ᵥ ·), i_two_ge_one, fun v => by
      beta_reduce; rw [mm, mul_eq_one_comm.1 t1, Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]⟩,
      continuous_const.matrix_mulVec continuous_id, continuous_const.matrix_mulVec continuous_id⟩
  choose d d0 d1 d2 using fun i => theta_log_map _ en _ (label_set w z β A lam d₁ d₂ i y₀) (some ∘ some) (some none) none q Q w B₃ (by simp)
    ⟨⟨Nat.succ_pos'.trans_le h_frame_k_eq, ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_of_succ_le def_height_bounds_and_constructions_5)).trans h_frame_k_eq, index_three⟩, ⟨ind, approx_zero_diophantine_approximation_main_3⟩, al i,
      fun j => ⟨sz j, nonvanishing_under_algebraic_independence_approximation_integrality_unimodular_lift ind (hq j).1, fun v c u => by rw [(hq j).2.2.2, u]; fin_cases c <;> simp⟩,
      analytic_at_coefficient bs bounded_of_succ pr analytic cc E proper_subgroup_existence matrix_map_subtype (fun y m l u o => u (by
        rw [mulVec_smul, ← e2]
        exact (scaled_power_adjoin_integral.linear_bound_by_E (RingHom.id ℂ) p2 l _).trans (mul_eq_zero_of_right _ ((ad_H_is_diagonalizable y m).trans (by rw [← embed_torsion y m, o, mul_zero]))))) (C := (Y + 2) ^ c₂ (derivation_as_end D)) (fun x u => by
        obtain ⟨ρ, ψ, a, b, c, e, f⟩ := u4 x fun j => left_ne_zero_of_mul ((hq j).2.2.2 x ▸ u j)
        refine ⟨ρ - x, ψ, fun j => ?_, b, c, fun v m o => e v m ((power_eight_le_two_pow _).trans ((congrArg (eval · P) (opaque_implication_3 (Fin.cons 1 (ψ v))).symm).trans o)),
          by simpa only [norm_prod, Pi.sub_apply, norm_sub_rev (ρ _)] using f⟩
        rw [(hq j).2.2.2, show x + Pi.single j ((ρ - x) j) = Function.update x j (ρ j) from funext fun i => by
          by_cases y : i = j <;> simp [y], a, zero_mul]) (relation_preserved_on_nonzero_subset val_in_ring_of_int (countable_alg_closed h_last_cond_4) (countable_alg_closed divisibility_cube) v₀ s0) approx_zero_diophantine_approximation_main_3 fun o => (al i o).2⟩
  have block_matrix_assembly : 0 ≤ (Q + B₃ + 2) ^ c₄ (derivation_as_end D) := by positivity
  generalize (Q + B₃ + 2) ^ c₄ (derivation_as_end D) = B₄ at *
  have le_two_pow_T := mul_nonneg covering_property_fast_growing_bounds_algebraic block_matrix_assembly
  have Q_nonneg_diagonal : (0 : ℝ) ≤ Q := Q.cast_nonneg
  have d3 : ∀ I : Finset (Fin r), bounded_integral_element_conjecture_hypothesis_coercions (Y * B₄) (∏ i ∈ I, d i) := fun I => matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.height_prod_le I d _ fun i _ => d1 i) (by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (I.card_le_univ.trans_eq (Fintype.card_fin r))).trans root_threshold) block_matrix_assembly)
  have li := fun j => (algebraic_closure_main_theorem _ _ _ D.X _ _ 1 1 _ s z one_pos (approx_eq_substitution (house_bound_pair_determinant (T' j) fun i => (sum_bounded_by_next_growth j i).2) fun y _ =>
    congrFun (e1 y) j)).1 fun j => approx_eq_substitution (house_bound_pair_determinant (A₀ j) (a1 j)) fun y _ => congrFun (a2 y) j
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_mul] at li
  have poly_struct_invariance : (0 : ℝ) ≤ derivation_as_end D + 1 + (derivation_as_end D + 1).factorial * ((Y + 2) ^ c₂ (derivation_as_end D)) ^ (derivation_as_end D + 1) := by positivity
  generalize (derivation_as_end D + 1 + (derivation_as_end D + 1).factorial * ((Y + 2) ^ c₂ (derivation_as_end D)) ^ (derivation_as_end D + 1) : ℝ) = upper_set at *
  refine ⟨Q, A, q, d₁ * (∏ i, d i) * d₂, ⟨mul_ne_zero (mul_ne_zero h_derivation_bound (Finset.prod_ne_zero_iff.2 fun i _ => d0 i)) h_eval,
    matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.mul (matrix_determinant_and_nullspace.mul h_last_cond_4 (d3 _)) divisibility_cube) (by linarith), by linarith⟩, ⟨proper_subgroup_existence, val_in_ring_of_int, fun j => dim_monotone_in_subspace (li j) (by linarith)⟩,
    dim_monotone_in_subspace (approx_eq_substitution (scaling_preserves_vanishing_bound dist_upper_bound (matrix_determinant_and_nullspace.mul h_last_cond_4 (d3 _))) fun _ _ => mul_assoc _ _ _) (by linarith),
    fun j => ⟨(sz j).1, (hq j).2.2.1⟩, fun y v => ?_⟩
  obtain ⟨s1, iterated_covering_nonvanishing, -⟩ := scaling_factor_existence y v _ 1 none (bounded_fn_smul _ constraint_function)
  have g1 := g_at_base y v
  refine ⟨g1, s1, fun j => nonvanishing_under_algebraic_independence_approximation_integrality_unimodular_lift iterated_covering_nonvanishing (hq j).1, fun i => ⟨?_, ?_⟩⟩
  · have a := (isIntegral_algebraMap (x := (⟨_, le_sup_left (a := algebraic_closure_Q_in_C) (inv_mem (countable_alg_closed h_last_cond_4))⟩ : main_structure_holds (ratio_sequence (sc_from_ack_two z A y))))).mul
      (approx_implies_integral (approx_normalized_remainder (measurable_pair_projections i) v.1 s1))
    have b := ((scaling_factor_existence y v 1 1 (some i) (f1 _ i)).2.2 ((congrArg (IsIntegral _) (show d₁⁻¹ * (d₁ * z y i / _) = 1 * z y i / _ by
      rw [← mul_div_assoc, ← mul_assoc, inv_mul_cancel₀ h_derivation_bound])).mp a)).1
    rw [pow_one] at b
    exact transform_preserves_nonvanishing_and_bounds_height (one_mul (z y i) ▸ b :) (rational_linear_combination_map _ (Nat.le_add_left _ _))
  · obtain ⟨φ, eval_alg_hom, alg_hom_def⟩ := v₀.gamma_in_level3_implies_L_property v
    have h_eval_coeff : ∀ j, φ (sc_from_ack_two z A y₀ j) = sc_from_ack_two z A y j := fun j => (map_sum φ _ _).trans (Finset.sum_congr rfl fun k _ => by
      rw [map_mul, eval_alg_hom _ (val_in_ring_of_int j k)]; exact congrArg _ (alg_hom_def (some k)))
    have a := valuation_to_additive_mul (ring_equiv_invariance (d2 i) φ eval_alg_hom) (matrix_determinant_and_nullspace.mul (matrix_determinant_and_nullspace.mul divisibility_cube (d3 (Finset.univ.erase i))) divisibility_cube)
    rw [show φ ∘ label_set w z β A lam d₁ d₂ i y₀ ∘ some ∘ some = ratio_sequence (sc_from_ack_two z A y) from funext fun j => (map_div₀ φ _ _).trans (congrArg₂ _ (h_eval_coeff _) (h_eval_coeff _))] at a
    refine log_bound_by_cubic ((congrArg (auxiliary_structure_hypotheses_transcendence_flatness_framework q _ _ w) ?_).mp a) (by linarith)
    change _ * φ (d i * (d₁ * z y₀ i / _ / (d₂ * _ / _ ^ _))) = _
    rw [map_mul, map_div₀, map_div₀, map_div₀, map_pow, map_mul, map_mul φ d₂, h_eval_coeff, eval_alg_hom _ (countable_alg_closed h_last_cond_4), eval_alg_hom _ (countable_alg_closed divisibility_cube), eval_alg_hom _ (countable_alg_closed (d1 i)),
      show φ (z y₀ i) = z y i from alg_hom_def (some i), show φ (lam * _) = lam * taylor_determinant D β (sc_from_ack_two z A) y ^ w from alg_hom_def none,
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    generalize lam * taylor_determinant D β (sc_from_ack_two z A) y ^ w = G, sc_from_ack_two z A y 0 = t at g1 s1
    field_simp
    ring
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.etale_lifting
