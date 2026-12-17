import Proofs.polynomial_growth_bound_4
import Proofs.exponential_height_transfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem bounded_complexity_function_bound {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) {e c₁ c₂ c₃ h_witness_32 : ℕ} {c₄ : ℝ} (_ : e ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₁ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₂ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : c₃ ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (s : |c₄| ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (_ : h_witness_32 ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) :
    fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation) fun x => card_le_two_pow_T (bound_iterated e ((x + 2) ^ c₁ + x)) (k_leq_R_bound c₂ c₃ h_witness_32 ((x + 2) ^ c₁ + x)) |c₄| ((x + 2) ^ c₁ + x) := by
  obtain ⟨Y, hy, e⟩ : ∃ Y, fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure (fast_growing_bounds_algebraic.A 3 normalized_valuation_ratio_diophantine_approximation_and_valuation) Y ∧ ∀ x, (x + 2) ^ c₁ + x = Y x := ⟨_, by
    show fast_growing_bounds_algebraic.polynomial_growth_bound.rho_structure _ fun x => (x + 2) ^ c₁ + x
    repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide), fun _ => rfl⟩
  simp only [e, bound_iterated, k_leq_R_bound, card_le_two_pow_T]
  repeat' first | (with_reducible first | apply fast_growing_bounds_algebraic.polynomial_growth_bound.prime_in_base_ring f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.pm f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.nat_poly_bound_growth_bound_predicates f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.principal_ideal_pair f_preserves_bound | exact hy.mono (fast_growing_bounds_algebraic.gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)) | exact fast_growing_bounds_algebraic.polynomial_growth_bound.probability_x f_preserves_bound s | exact fast_growing_bounds_algebraic.polynomial_growth_bound.poly_q_is f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.p_ne_two_jet_integral_uniqueness f_preserves_bound | exact fast_growing_bounds_algebraic.polynomial_growth_bound.two_pow_le_ack_three f_preserves_bound | apply fast_growing_bounds_algebraic.polynomial_growth_bound.sum_of_coefficients f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | (apply fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer; assumption) | assumption) | exact fast_growing_bounds_algebraic.gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide)
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
open MvPolynomial W V K
open algebraic_closure_elimination (combined_structural_conditions_analytic_coordinate_subalgebra)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)
theorem equivalence_on_closed_ball {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (f_preserves_bound : fast_growing_bounds_algebraic.growth_param_conditions normalized_valuation_ratio_diophantine_approximation_and_valuation) (lie_main_result : m_def_5) (standard_derivative_on_ratfunc : derivations_extend_to_transcendence_basis) {n : ℕ} (h0 : n ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation) (cl : ∀ e ≤ n, ∃ c : ℝ, |c| ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ local_data_structure_local_embedding_approximation_2 e c) (rk : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, finite_generation_bound c)
    (scaling_factor_existence : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : auxiliary_integral_condition => h n) c) (pt : ∀ e ≤ n, ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, complex_structure_data e c) (p_lifts_to_ring : ∃ c ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : H.compactness_implies_independence => h n) c) :
    ∃ c ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, fast_growing_bounds_algebraic.polynomial_growth_bound.extract_witness_from_existential_bounded_field_degree_framework (fun h : diophantine_approximation_transfer_polynomial_coefficient_bounds_approximation => h n) c := by
  choose! c₃ s₃ pt using pt
  choose! c₄ s₄ cl using cl
  obtain ⟨h_witness_32, s₅, rk⟩ := rk
  obtain ⟨c₁, s₁, p_lifts_to_ring⟩ := p_lifts_to_ring
  obtain ⟨c₂, s₂, scaling_factor_existence⟩ := scaling_factor_existence
  replace rk := fun D => rk D
  replace p_lifts_to_ring := fun D => p_lifts_to_ring D
  replace scaling_factor_existence := fun D => scaling_factor_existence D
  obtain ⟨c, s₀, hc⟩ : ∃ c ≤ fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation, ∀ e ≤ n, c₁ ≤ c ∧ ∀ x : ℝ, x ≥ 0 → |card_le_two_pow_T (bound_iterated e ((x + 2) ^ c₁ + x)) (k_leq_R_bound c₂ (c₃ e) h_witness_32 ((x + 2) ^ c₁ + x)) |c₄ e|
      ((x + 2) ^ c₁ + x)| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => ⟨fast_growing_bounds_algebraic.gl_scaling_invariance.base_three_property_automorphism_valuation_transfer s₁, bounded_complexity_function_bound f_preserves_bound (l.trans h0) s₁ s₂ (s₃ e l) (s₄ e l) s₅⟩⟩
  refine ⟨c, s₀, fun D D' r r' M M' w w' z z' Δ β β' lam h_poly_witness B L ν hn hn' hM hM' e_base_sequence h_zero_smul weight_bound_mul E E' la la' => ?_⟩
  have en : derivation_as_end D ≤ n := ((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn
  clear s₀ s₁ s₂ s₃ s₄ s₅ h0 f_preserves_bound
  obtain ⟨h1, h2⟩ := hc (derivation_as_end D) (((Nat.div_le_self _ _).trans (Matrix.rank_le_width _)).trans hn)
  obtain ⟨Q, A, q, d, l⟩ := p_lifts_to_ring D r M w z Δ hn hM E β lam B e_base_sequence (lambda_bounded_by_D la (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨Q', A', q', d', l'⟩ := p_lifts_to_ring D' r' M' w' z' Δ hn' hM' E' β' h_poly_witness B e_base_sequence (lambda_bounded_by_D la' (Nat.pow_le_pow_right (by omega) h1))
  obtain ⟨cd, k⟩ := ex lie_main_result la.1
  obtain ⟨h_cont_diff_4, k'⟩ := ex lie_main_result la'.1
  have p0 : 0 ≤ Real.log (L * ν) := by exact_mod_cast Real.log_natCast_nonneg (L * ν)
  have p1 : ((L * ν : ℕ) : ℝ) = Real.exp (Real.log (L * ν)) := by rw [Real.exp_log (by positivity), Nat.cast_mul]
  generalize Real.log (L * ν) = u at *
  have zero_pos_def : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  have p2 : (Δ + B + 2) ^ c₁ ≤ (Δ + B + u + 2) ^ c₁ := pow_le_pow_left₀ (by positivity) (by linarith) _
  have two_pow_le_ack_three : 0 ≤ (Δ + B + 2) ^ c₁ := by positivity
  replace h2 := (le_abs_self _).trans (h2 (Δ + B + u) (by positivity))
  generalize (Δ + B + 2) ^ c₁ = B₁ at *
  obtain ⟨one_le_y_x, y2, h_zero_set_cover⟩ : B₁ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧ Δ ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) ∧
    u ≤ (Δ + B + u + 2) ^ c₁ + (Δ + B + u) := ⟨by linarith, by linarith, by linarith⟩
  generalize (Δ + B + u + 2) ^ c₁ + (Δ + B + u) = Y at *
  have def_delta_weighted_term : ∀ {a : ℕ}, a ≤ Δ → (a : ℝ) ≤ Y := fun h => (Nat.cast_le.2 h).trans y2
  have h_self_of_nhds_2 : exp_bound_exponential_bounds_separability_subfields Y (L * ν) := ⟨p0.trans h_zero_set_cover, p1.trans_le (Real.exp_le_exp.2 h_zero_set_cover)⟩
  have h_pred : ((Q + Q' : ℕ) : ℝ) ≤ Y + Y := (Nat.cast_add _ _).trans_le (add_le_add (l.d0.2.2.trans one_le_y_x) (l'.d0.2.2.trans one_le_y_x))
  have linearized_direction_value := def_delta_weighted_term (le_self_add.trans E.pos.2.2.2.2)
  have delta_weighted_term := def_delta_weighted_term (le_self_add.trans E'.pos.2.2.2.2)
  have h_growth_bound_9 : ∀ a : ℕ, ((a * w : ℕ) : ℝ) ≤ a * Y := fun a => (Nat.cast_mul _ _).trans_le (mul_le_mul_of_nonneg_left linearized_direction_value a.cast_nonneg)
  have x1 : exp_bound_exponential_bounds_separability_subfields (bound_iterated (derivation_as_end D) Y) _ := ((h_self_of_nhds_2.le (Nat.le_mul_of_pos_left ν h_zero_smul)).mul ((exp_bound_exponential_bounds_separability_subfields.bounded_factorial_instance h_pred).pow ((Nat.cast_succ r').trans_le
    (add_le_add_left (def_delta_weighted_term (le_add_self.trans E'.pos.2.2.2.2)) 1)))).pow (h_growth_bound_9 _)
  have c0_prime_bound : exp_bound_exponential_bounds_separability_subfields (k_leq_R_bound c₂ (c₃ (derivation_as_end D)) h_witness_32 Y) _ := ((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound h_pred).add (((((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound y2).add ((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound (def_delta_weighted_term hM')).mul ((exp_bound_exponential_bounds_separability_subfields.of_exists_and_bound (def_delta_weighted_term hM)).mul
    (h_self_of_nhds_2.le (Nat.le_mul_of_pos_right L weight_bound_mul))))).add (.of_exists_and_bound linearized_direction_value)).iterate_R_ge_two.pow le_rfl).iterate_R_ge_two.pow le_rfl)).iterate_R_ge_two.pow (h_growth_bound_9 _)
  have integer_matrix_one := x1.1
  have total_scale := c0_prime_bound.1
  have power_p_minus_one_in_closure := h_self_of_nhds_2.1
  have four_vector_interleave := abs_nonneg (c₄ (derivation_as_end D))
  refine ⟨_, ?_, matrix_determinant_and_nullspace.mono (matrix_determinant_and_nullspace.mul (matrix_determinant_and_nullspace.pow (matrix_determinant_and_nullspace.mul x1.integer_bounded_by_99 l.d0.2.1) w') (matrix_determinant_and_nullspace.pow l'.d0.2.1 w)) (.trans ?_ h2), fun π J T co i =>
    monotonicity_in_bound (self_add_zero_implies_zero standard_derivative_on_ratfunc k k' E E' (pt _ en) (cl _ en) rk l l' (dvd_mul_left _ M') (Nat.pow_pos (Nat.succ_pos _)) (fun a y f v _ e => e ▸
      (scaling_factor_existence D' r' M' w' z' Δ hn' hM' E' A' _ w a y l'.lin.1 (Nat.mul_pos E'.pos.2.1 (Nat.mul_pos E.pos.2.1 h_zero_smul)) (dvd_mul_right _ _) f v).2.2)
      rfl x1 c0_prime_bound T co i) (.trans ?_ h2)⟩
  · exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.pow_pos (Nat.mul_pos weight_bound_mul (Nat.pow_pos (Nat.factorial_pos _)))).ne')
      l.d0.1)) (pow_ne_zero _ l'.d0.1)
  · exact (add_le_add (mul_le_mul delta_weighted_term (by linarith) (by linarith) power_p_minus_one_in_closure) (mul_le_mul linearized_direction_value one_le_y_x two_pow_le_ack_three power_p_minus_one_in_closure)).trans
      ((le_add_of_nonneg_right (mul_nonneg four_vector_interleave power_p_minus_one_in_closure)).trans (le_add_of_nonneg_right (mul_nonneg power_p_minus_one_in_closure power_p_minus_one_in_closure)))
  · exact add_le_add (add_le_add (add_le_add (mul_le_mul delta_weighted_term (by linarith) (by linarith) power_p_minus_one_in_closure) (mul_le_mul linearized_direction_value one_le_y_x two_pow_le_ack_three power_p_minus_one_in_closure))
      (mul_le_mul (le_abs_self _) linearized_direction_value w.cast_nonneg four_vector_interleave)) (mul_le_mul linearized_direction_value one_le_y_x two_pow_le_ack_three power_p_minus_one_in_closure)
end almost_complex_lattice_automorphic.smoothness_elimination_density.H.X
