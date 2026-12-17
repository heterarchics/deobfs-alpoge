import Proofs.degree_bound_computation
import Proofs.height_bound_estimates_2

namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Polynomial entropy_decomposition_determinant bounded_height_framework.D height_bound_monomial_system bounded_height_framework.D.auxiliary_solution_data

private lemma lower_bound_64a_plus_N_plus_2 (a N : ℕ) : (64 : ℝ) * (a + N + 2) ≤ poly_bound_64_times_pow8 a N := by
  have h : 64 * (a + N + 2) ≤ poly_bound_64_times_pow8 a N := by
    unfold poly_bound_64_times_pow8
    have := Nat.le_self_pow (by norm_num : 8 ≠ 0) (a + N + 2)
    omega
  exact_mod_cast h

private lemma four_inequalities_under_K_bound {a N : ℕ} {Λ E h K : ℝ} (ha : 1 ≤ a) (hΛ : 0 ≤ Λ) (hE : 1 ≤ E)
    (hK : 64 * ((a : ℝ) + N + 2) ≤ K) :
    4 * E + 2 ≤ K * (Λ + E) ∧ (N : ℝ) + Λ ≤ K * (Λ + E) ∧ Real.log 2 ≤ K * (Λ + E) ∧
      (N : ℝ) + a * N + Λ + a * (h + 2 * E + 1) ≤ a * (h + K * (Λ + E)) := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_lower_bound_9 : 64 ≤ K := by linarith
  have hKN : 2 * (N : ℝ) + 3 ≤ K := by linarith
  have cone_height_bound : 64 * E ≤ K * E := mul_le_mul_of_nonneg_right h_lower_bound_9 (by linarith)
  have h_compact : Λ ≤ K * Λ := le_mul_of_one_le_left hΛ (by linarith)
  have hK1 : K ≤ K * E := le_mul_of_one_le_right (by linarith) hE
  have generator_Lambda_formula : K * (Λ + E) = K * Λ + K * E := by ring
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have s1 : (a : ℝ) * (2 * N + 3) * E ≤ a * K * E := by
    have := mul_le_mul_of_nonneg_left hKN (by linarith : (0 : ℝ) ≤ a)
    exact mul_le_mul_of_nonneg_right this (by linarith)
  have s2 : Λ ≤ a * K * Λ := le_mul_of_one_le_left hΛ (by nlinarith)
  have main_theorem_chain_2_main_implication_chains : (N : ℝ) ≤ a * N := le_mul_of_one_le_left valuation_bound_submodule_2 ha'
  have main_theorem_chain_3_main_implication_chains : (a : ℝ) * N ≤ a * N * E := le_mul_of_one_le_right (by positivity) hE
  have hypotheses_implication_chain : (a : ℝ) ≤ a * E := le_mul_of_one_le_right (by linarith) hE
  have e1 : (a : ℝ) * (h + K * (Λ + E)) = a * h + a * K * Λ + a * K * E := by ring
  have e2 : (a : ℝ) * (2 * N + 3) * E = 2 * (a * N * E) + 2 * (a * E) + a * E := by ring
  rw [e1]
  linarith

theorem satisfies_algebraic_number_theory_minkowski_3 : Weierstrass_cyclotomic_data poly_bound_64_times_pow8 := by
  intro a N F _ _ G s t Λ ha hN hG h1t existence_special_eigenvector height_of_pair_u_one
  obtain ⟨x, z, hx0, hz, hxw, hnx, hI⟩ := bounded_element_integral_approximation_algebraic_number_theory_minkowski t height_of_pair_u_one
  obtain ⟨m₀, u₁, sum_problem_instance_parameters, hm0, hrel, h_mu_bound_2⟩ := ideal_generator_bound x z hx0 hI
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ diophantine_approximation_height_bounds.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  have fourier_parity : 1 ≤ height_bound_constant_def F := field_lower_bound
  obtain ⟨rank_subset_le, h_l_zero, hlm, h_exp_bounds, h_exp_half_bound⟩ := number_field_height_bounds_algebraic_number_theory_minkowski t height_of_pair_u_one house_degree_at_least_two height_bound_with_discriminant_height_and_lattice_definitions fourier_parity discriminant_exp_inequality
    x z m₀ u₁ sum_problem_instance_parameters hz hxw h_mu_bound_2 hrel
  have hM : (1 : ℝ) ≤ Real.exp (diophantine_approximation_height_bounds.ht t + 2 * height_bound_constant_def F + 1) := Real.one_le_exp (by linarith)
  have h_extra_32 : house (x : F) ≤ Real.exp (diophantine_approximation_height_bounds.ht t + 2 * height_bound_constant_def F + 1) :=
    (house_le_exp_log x).trans (Real.exp_le_exp.2 (by linarith))
  have house_bound_z : house (z : F) ≤ Real.exp (diophantine_approximation_height_bounds.ht t + 2 * height_bound_constant_def F + 1) :=
    (house_le_exp_log z).trans (Real.exp_le_exp.2 h_l_zero)
  obtain ⟨y, -, hy0, hyh⟩ := existence_root_with_house_bound hG.form (by omega) hG.size existence_special_eigenvector x z hz hM h_extra_32 house_bound_z
  have hensel_lift_result := house_height_inequality y hG.nonneg (by linarith) hyh
  obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2⟩ := four_inequalities_under_K_bound (h := diophantine_approximation_height_bounds.ht t) ha hG.nonneg fourier_parity (lower_bound_64a_plus_N_plus_2 a N)
  have build_W_prime_M_F_from_E : a * N ≤ coarse_degree_bound a N := by
    have h1 : a * N ≤ a * N * (a * N ^ 3) := Nat.le_mul_of_pos_right _ (by positivity)
    have h2 : a * N * (a * N ^ 3) = a ^ 2 * N ^ 4 := by ring
    show a * N ≤ bound_intermediate a N + 100 * a ^ 2 * N ^ 4 + 5
    nlinarith [Nat.zero_le (bound_intermediate a N)]
  have transfer_prop_a : 2 ≤ coarse_degree_bound a N := by
    have : 2 ≤ a * N := by nlinarith
    omega
  refine ⟨m₀, ![x, y, z, u₁, sum_problem_instance_parameters], ⟨fun i => ?_, by linarith, fun l => ?_, ?_, ⟨hm0, hx0⟩, ?_⟩⟩
  · fin_cases i
    · refine ⟨(total_degree_bound_from ha hG.form).trans build_W_prime_M_F_from_E,
        fun m => (iterated_coeff_height_bound hG.form hG.nonneg hG.size m).trans degree_formula_local_embedding_approximation, ?_⟩
      show MvPolynomial.eval _ (extend_index_to_fin7 G) = 0
      rw [eval_rename_eval2_commute]
      exact hy0
    · refine ⟨?_, fun m => (coeff_height_bound_x3x0_x4x2 m₀ m).trans (by linarith), ?_⟩
      · show (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 * MvPolynomial.X 2 :
          MvPolynomial (Fin 5) (𝓞 F)).totalDegree ≤ _
        refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
          (max_le ?_ ?_)) ?_)
        · rw [MvPolynomial.totalDegree_C]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
        · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
          rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
      · show MvPolynomial.eval _ (MvPolynomial.C m₀ - MvPolynomial.X 3 * MvPolynomial.X 0 - MvPolynomial.X 4 *
          MvPolynomial.X 2) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        simp only [Matrix.cons_val]
        linear_combination hrel
  · fin_cases l
    · show log_house x ≤ 1 * _
      linarith
    · show log_house y ≤ (a : ℝ) * _
      linarith
    · show log_house z ≤ 1 * _
      linarith
    · show log_house u₁ ≤ 1 * _
      linarith
    · show log_house sum_problem_instance_parameters ≤ 1 * _
      linarith
  · show _ ≤ local_height_weight x
    linarith
  · have hΔ := derivative_eval_nonvanishing_scaling (helper_predicate_transfer hG.form) (by exact_mod_cast hx0 : (x : F) ≠ 0) h1t
    have hz' : (x : F) * t = (z : F) := by rw [hz, mul_comm]
    rw [hz'] at hΔ
    exact hΔ

end bounded_height_framework.algebraic_number_theory_minkowski
