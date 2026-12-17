import Proofs.weighted_poly_irreducibility_2
import Proofs.valuation_derivative_laws
import Proofs.frobenius_rename_vanishing
import Proofs.polynomial_norm_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)
open D (complex_p_adic_instances rename_to_fin3_fin2_root_height_bounds_3 defining_derivation uniform_degree_two witt_vector_constant_coeff index_pair_to_var rename_to_witt_poly witt_coeff_extraction_root_height_bounds_3 power_of_weighted_homogeneous ball_radius_monotone)

namespace growth_bound_inequalities

theorem growth_bound_square {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    2 * (upper_degree_bound a N + 1 + 2 * N * (bound_intermediate a N + 1)) + 2 * N * (upper_degree_bound a N + 1 + bound_intermediate a N) ≤ coarse_degree_bound a N ∧ 30 * a * N ^ 2 ≤ coarse_degree_bound a N := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp only [upper_degree_bound, spectral_decomposition_core, bound_intermediate, coarse_degree_bound, show M + 2 - 1 = M + 1 from rfl]
  constructor <;> ring_nf <;> omega

theorem exp_bound_from_log_inequality (p : ℕ) {a N : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    p * (2 * N * (bound_intermediate a N + 1)) ≤ spectral_decomposition_core a N * (2 * N * arithmetic_expression_p_a_N p a N + 2 * N * ceiling_quotient_formula p N) := by
  have hk : p ≤ 8 * N * ceiling_quotient_formula p N := by
    have h1 := Nat.div_add_mod (p + 8 * N - 1) (8 * N)
    have h2 := Nat.mod_lt (p + 8 * N - 1) (show 0 < 8 * N by omega)
    unfold ceiling_quotient_formula
    omega
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  generalize ceiling_quotient_formula p (M + 1) = k at hk ⊢
  have h2 : p * (2 * a * M + 1) ≤ spectral_decomposition_core a (M + 1) * k :=
    calc p * (2 * a * M + 1) ≤ p * (2 * a * (M + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ (8 * (M + 1) * k) * (2 * a * (M + 1)) := Nat.mul_le_mul_right _ hk
      _ = _ := by unfold spectral_decomposition_core; ring
  have h3 := Nat.mul_le_mul_left (2 * (M + 1)) h2
  simp only [bound_intermediate, arithmetic_expression_p_a_N, Nat.add_sub_cancel]
  nlinarith [h3]

end growth_bound_inequalities

open growth_bound_inequalities in
theorem main_hypothesis_chain_theorem : growth_bound_inequalities := by
  intro h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero hL h_sub_ne_zero h_etale_chart hP hF hW a N l p _ hp G m0 ζ hG
  have ha : 1 ≤ a := hG.data.a1
  have hN : 2 ≤ N := hG.data.N2
  have t_pow_bound : 30 * a * N ^ 2 < p := (growth_bound_square ha hN).2.trans_lt hp
  obtain ⟨h_next_component, homogeneous_eval, homogeneous_form_eval_diophantine_approximation_main_2, house_zero_eq_zero_house_function_and_theta_polynomials, total_coeff_degree, scaled_eval_bound_2⟩ := hW p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G m0 ζ
  replace total_coeff_degree := total_coeff_degree ha (by omega)
  obtain ⟨C0, valuation_compat_3, hc0, hc1⟩ := h7 p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G hG.shape
  obtain ⟨b, h_periodic_affine⟩ := z_sub_x_ne_zero p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N l _ C0 hG.data hG.irreducible_of_monic_mod_maximal valuation_compat_3
  have hdl := hG.data.R 1 (one_dvd _) (one_dvd _)
  have hdisc : (poly_resultant (G.map (mapRingHom witt_vector_constant_coeff)) (derivative (G.map (mapRingHom witt_vector_constant_coeff)))).eval
    (witt_coeff_extraction_root_height_bounds_3 ζ (0, 0) / witt_coeff_extraction_root_height_bounds_3 ζ (2, 0) ^ (2 * N)) ≠ 0 := hG.abbrev_polynomial_in_X
  generalize poly_resultant (G.map (mapRingHom witt_vector_constant_coeff)) (derivative (G.map (mapRingHom witt_vector_constant_coeff))) = Δ at h_periodic_affine hdl hdisc
  generalize G.map (mapRingHom witt_vector_constant_coeff) = rank_bound_condition_rank_bound_group_action at h_periodic_affine valuation_compat_3 hc0 hc1
  have h_w_nonneg := hc0 ▸ house_zero_eq_zero_house_function_and_theta_polynomials (hG.rel 0) 0 (by norm_num)
  have implies_sum_bounds := hc1 ▸ house_zero_eq_zero_house_function_and_theta_polynomials (hG.rel 0) 1 (by norm_num)
  have hx : witt_coeff_extraction_root_height_bounds_3 ζ (0, 0) ≠ 0 := hG.x0
  have hw : witt_coeff_extraction_root_height_bounds_3 ζ (2, 0) ≠ 0 := hG.kronecker_delta_index
  obtain ⟨h_witness_49, h_approx_bound_10, special_eigenvector_prop, h_special_eigenvector, existence_special_eigenvector⟩ := hL p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N rank_bound_condition_rank_bound_group_action b Δ C0 h_periodic_affine valuation_compat_3
  obtain ⟨hat, hg⟩ := existence_special_eigenvector _ h_w_nonneg hw hdisc
  obtain ⟨q, qs, vanishing_of_t_entries, R, R', h_mem_5, local_smoothness, kernel_nonzero⟩ := h5 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ b _ _ h_periodic_affine t_pow_bound _ _
    (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ) (lead p (2 * N) 0) / witt_coeff_extraction_root_height_bounds_3 ζ (2, 0) ^ (p * (2 * N + 1))) hat hdisc
  have cost_structure_2 : cost_structure p a N Δ 0 R R' :=
    ⟨(D.auxiliary_weight_bounds_hold (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a).2.2.1 _ _ _ (by omega) local_smoothness.1, (D.auxiliary_weight_bounds_hold (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a).2.2.1 _ _ _ (by omega) local_smoothness.2⟩
  obtain ⟨q', h_q_exists_7, h_q_prime, ρ, -, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero, d1, d2, d3⟩ := reduction_coordinate_height_dichotomy (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p a N _ b _ _ h_periodic_affine t_pow_bound q qs vanishing_of_t_entries R R' h_mem_5 cost_structure_2
  obtain ⟨log_height_bound_5, h_comap_iff, probabilistic_bound⟩ := h_sub_ne_zero p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N rank_bound_condition_rank_bound_group_action b Δ C0 h_periodic_affine valuation_compat_3 t_pow_bound q' h_q_exists_7 h_q_prime ρ R R' local_smoothness period_matrix_col0 between_points_inequality weight_vector_root_height_bounds_3_3 torsion_setup_w_four_eq_zero d1 d2 d3
  have h_q_ne_bot := probabilistic_bound _ h_w_nonneg implies_sum_bounds hw kernel_nonzero
  have hg0 : defining_derivation p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (rename_to_fin3_fin2_root_height_bounds_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weighted_homogenization_irreducibility_height_bounds a N rank_bound_condition_rank_bound_group_action)) ≠ 0 := fun h => hg (by rw [h, map_zero])
  obtain ⟨h_is_homogeneous_2, α, β, log_height_division_bound, hα, hβ⟩ := h_etale_chart p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N (spectral_decomposition_core a N) (a * N * (N - 1)) (bound_intermediate a N + 1) Δ h_periodic_affine.ne h_periodic_affine.nat_degree_eq
  have e1 : 2 * N * (a * (N - 1)) + weight_vector_irreducibility_height_bounds_3 a N 1 = 2 * N * (a * N) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [weight_vector_irreducibility_height_bounds_3, Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  obtain ⟨V, A, schwarz_lemma_monotonicity, weighted_finsupp_sum_def, hV, last_component_4, prime_spec, hA, h_e_eq_zero, fourier_parity⟩ := hP p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weight_vector_irreducibility_height_bounds_3 a N) _ _ _ _ (spectral_decomposition_core a N) _ _ _ _ _ rfl hg0 h_witness_49
    h_approx_bound_10 (e1 ▸ special_eigenvector_prop) (e1 ▸ h_special_eigenvector) log_height_bound_5 h_is_homogeneous_2 h_comap_iff (exp_bound_from_log_inequality p ha hN)
  have e2 : spectral_decomposition_core a N * (2 * N * arithmetic_expression_p_a_N p a N) + 2 * p * (2 * N * (a * (N - 1))) = p * (2 * N * bound_intermediate a N) := by
    unfold bound_intermediate arithmetic_expression_p_a_N; ring
  rw [e2] at hV hA h_e_eq_zero fourier_parity
  obtain ⟨u, hu⟩ : ∃ u, spectral_decomposition_core a N * Δ.natDegree = u + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.mul_ne_zero (by unfold spectral_decomposition_core; positivity) (by omega))
  obtain ⟨v, boolean_component_weight⟩ : ∃ v, spectral_decomposition_core a N * (a * N * (N - 1)) = u + 1 + v :=
    Nat.exists_eq_add_of_le (hu ▸ Nat.mul_le_mul_left _ h_periodic_affine.nat_degree_eq)
  have h_reg_cond : upper_degree_bound a N = u + 1 + v + bound_intermediate a N := by unfold upper_degree_bound; rw [boolean_component_weight]
  have eval_rename_sum_inr_eq_aeval_map : p * spectral_decomposition_core a N * (2 * N * Δ.natDegree) = p * (2 * N * (u + 1)) := by rw [← hu]; ring
  rw [eval_rename_sum_inr_eq_aeval_map] at hA h_e_eq_zero fourier_parity
  rw [boolean_component_weight, hu, show u + 1 + v + (bound_intermediate a N + 1) - (u + 1) = v + bound_intermediate a N + 1 by omega] at hα
  rw [boolean_component_weight] at hβ log_height_division_bound
  rw [show p * (2 * N * (u + 1)) + p * (2 * N * bound_intermediate a N) - p * (2 * N * (bound_intermediate a N + 1)) = p * (2 * N * u) from
    Nat.sub_eq_of_eq_add (by ring)] at hA
  have h_alpha_eq_p := power_of_weighted_homogeneous hα p
  have h_nonvanishing_5 : (α ^ p * A + β ^ p * V).IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) (p * (2 * N * upper_degree_bound a N)) := by
    refine MvPolynomial.IsWeightedHomogeneous.add ?_ ?_
    · convert h_alpha_eq_p.mul hA using 1
      rw [h_reg_cond]; ring
    · convert (power_of_weighted_homogeneous hβ p).mul hV using 1
      rw [h_reg_cond]; ring
  have h_poly_decomp : MvPolynomial.X (2, 0) ^ (p * (2 * N * (bound_intermediate a N + 1))) * (α ^ p * A + β ^ p * V) =
      V * (MvPolynomial.X (0, 0) ^ p) ^ (upper_degree_bound a N + 1) + -(α ^ p * schwarz_lemma_monotonicity) * rename_to_fin3_fin2_root_height_bounds_3 (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (weighted_homogenization_irreducibility_height_bounds a N rank_bound_condition_rank_bound_group_action) ^ p +
        -(α ^ p * weighted_finsupp_sum_def) * tree_eval_degree_bound p a N rank_bound_condition_rank_bound_group_action C0 := by
    have h := congrArg (· ^ p) log_height_division_bound
    simp only [add_pow_char, mul_pow, ← pow_mul] at h
    rw [mul_comm (spectral_decomposition_core a N) p, mul_comm (2 * N * (bound_intermediate a N + 1)) p, mul_comm _ p] at h
    rw [← pow_mul, h_reg_cond, add_assoc (u + 1 + v), h]
    linear_combination (-α ^ p) * prime_spec
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_product_bound : ∀ (e : ℕ) (E : complex_p_adic_instances (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), E.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p) e →
      e ≤ p * (2 * N * (upper_degree_bound a N + 1 + bound_intermediate a N)) →
      rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) E ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((2 * N * (upper_degree_bound a N + 1 + bound_intermediate a N) : ℕ) : ℝ) := by
    intro e E hE he
    refine ball_radius_monotone (total_coeff_degree e E hE).2 ?_
    rw [div_le_iff₀ hp0, mul_comm]
    exact_mod_cast he
  have hE : ∀ {E : complex_p_adic_instances (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} {j : ℕ}, E.IsWeightedHomogeneous (tag_of (weight_vector_irreducibility_height_bounds_3 a N) p)
      (p * (2 * N * (u + 1)) + p * (2 * N * bound_intermediate a N) - j) →
      rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (-(α ^ p * E)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p uniform_degree_two (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((2 * N * (upper_degree_bound a N + 1 + bound_intermediate a N) : ℕ) : ℝ) := by
    intro E j hE
    rw [map_neg]
    refine neg_mem (h_product_bound _ _ (h_alpha_eq_p.mul hE) ((Nat.add_le_add_left (Nat.sub_le _ _) _).trans (le_of_eq ?_)))
    rw [h_reg_cond]; ring
  have h_divides := h_product_bound _ _ h_nonvanishing_5 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
  have heq := congrArg (rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) h_poly_decomp
  rw [← hc0, ← hc1] at heq
  simp only [map_add (rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (_ + _), map_add (rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (V * _), map_mul (rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (-_),
    map_mul (rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) V, map_mul (rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (MvPolynomial.X _ ^ _), map_pow] at heq
  rw [h_next_component 0 (by norm_num), h_next_component 1 (by norm_num), ← scaled_eval_bound_2,
    show rename_to_witt_poly (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (MvPolynomial.X (2, 0)) = MvPolynomial.X (index_pair_to_var 2 0) by simp [rename_to_witt_poly, D.fin_three_to_fin_five_embedding]] at heq
  have hk := (growth_bound_square ha hN).1
  refine ⟨rename_to_witt_poly _ (α ^ p * A + β ^ p * V), ball_radius_monotone h_divides (Nat.cast_le.2 (by omega)), ?_,
    hF p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (witt_eval_pair p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) a N G m0) (witt_vector_constant_coeff m0) _ _ _ _ _ _ _ _ hG.m0' homogeneous_eval h_divides
      (h_product_bound _ _ hV (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) (hE h_e_eq_zero) (hE fourier_parity) heq (by omega) hk, ?_⟩
  · refine ball_radius_monotone (total_coeff_degree _ _ h_nonvanishing_5).1 (le_of_eq ?_)
    have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]
    intro h
    have h' := congrArg (MvPolynomial.eval (witt_coeff_extraction_root_height_bounds_3 ζ)) h_poly_decomp
    rw [map_mul, h, mul_zero] at h'
    simp only [map_add, map_mul, map_pow, h_w_nonneg, implies_sum_bounds, MvPolynomial.eval_X, zero_pow (Fact.out : p.Prime).ne_zero,
      mul_zero, add_zero, last_component_4 _ h_w_nonneg] at h'
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ h_q_ne_bot)) (pow_ne_zero _ (pow_ne_zero _ hx)) h'.symm

end bounded_height_framework.irreducibility_height_bounds
