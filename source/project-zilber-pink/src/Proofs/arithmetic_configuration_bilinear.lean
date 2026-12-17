module
public import Proofs.step_function_degree_bounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
open normed_smul_metric_space

variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {C : ℝ} {k : ℕ}

structure arithmetic_configuration (d : entropy_structure A) (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  parameterized_level_map : ∀ v, E.parameterized_level_map v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, p_adic_norm_formula (E.z v).is_rat_of = n₀

variable {E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}

private theorem bilinear_form_one_evaluates_to_zero (y z : A.M.F) : A.power_param 1 y z = 0 := by
  have h0 : ∀ ℓ : Nat.Primes, A.local_log_bilinear_form ℓ 1 y z = 0 := fun ℓ => by
    simp only [matroid_structure_entropy_decomposition_determinant_3.local_log_bilinear_form, padicValInt.one, Nat.cast_zero, normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_3, theory_with_continuous_lub.norm_zero_eq_zero_integer_to_real_norm_bounds, theory_with_continuous_lub.b_at_origin_is_zero,
      mul_zero]
  simp only [matroid_structure_entropy_decomposition_determinant_3.power_param, h0, finsum_zero]

namespace arithmetic_configuration

theorem u_expansion (h : arithmetic_configuration d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family.u, h.parameterized_level_map v]

theorem identity_lift_in_equivalence_class (h : arithmetic_configuration d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.bounded_prime_predicate (imag_det_def p) := by
  refine ⟨fun h0 => ?_, fun v => ?_⟩
  · have h1 : ((p.1 : ℤ) : ℚ) = 0 := congrArg Prod.fst h0
    exact h₁.ne' (by exact_mod_cast h1)
  · have pos : (0 : ℤ) < p.1 + (v : ℕ) * p.2 := by positivity
    have hq : (0 : ℚ) < p.1 + (v : ℕ) * p.2 := by exact_mod_cast pos
    simpa [matrix_step_filtration_foundations.matrix_step_function_data_structure.linear_combination_of_evaluations, E.cast v, h.parameterized_level_map v, imag_det_def] using hq.ne'

theorem weighted_sum_energy_bound (h : arithmetic_configuration d E ρ D₀ n₀) (hF : d.elliptic_height_decomposition C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (distance_bound_for_approximants_probabilistic_independence_bounds : IsCoprime p.1 p.2) : ∑ v, A.power_param (E.u v p) (E.box_sum_over_finite_set (imag_det_def p)) (E.z v) ≤
      A.power_param p.1 (E.box_sum_over_finite_set (imag_det_def p)) (E.z 0) +
        k * (ht p * n₀ * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def p)).is_rat_of + error_term_polynomial C (k + 1) ρ E.H) := by
  obtain ⟨-, reindex_valuation, -⟩ := hF E ρ p (.triv A) h.range distance_bound_for_approximants_probabilistic_independence_bounds (h.identity_lift_in_equivalence_class h₁ h₂) (by simp [matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv])
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), h.u_expansion 0 p]
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  gcongr
  refine (Finset.sum_le_sum fun v _ => (reindex_valuation v).trans_eq (by rw [h.norm v])).trans_eq ?_
  simp [Finset.card_erase_of_mem, mul_add]

theorem sum_equals_k_plus_one_times_D0 (h : arithmetic_configuration d E ρ D₀ n₀) : ∑ v, d.corrected_integral_def (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.trivial_equals_D, h.height]
end arithmetic_configuration

theorem ht_pair_u_one_is_log_u {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by
  simp [ht, max_eq_left hu]
theorem ht_pair_one_u_is_log_u {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by
  simp [ht, max_eq_right hu]

theorem log_ratio_nonpositive_when_m_ge_u {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  have le : (u : ℝ) ≤ |(m : ℝ)| := (by exact_mod_cast hm : ((u : ℤ) : ℝ) ≤ m).trans (le_abs_self _)
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log pos le))

theorem arithmetic_configuration.fin (h : arithmetic_configuration d E ρ D₀ n₀) (hF : d.elliptic_height_decomposition C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (u, 1))).is_rat_of ^ 2 - k * (Real.log u * n₀ * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (u, 1))).is_rat_of) +
      d.D (E.box_sum_over_finite_set (imag_det_def (u, 1))) - (k + 1) * D₀ - (k + 1) * error_term_polynomial C (k + 1) ρ E.H ≤
    A.power_param u (E.box_sum_over_finite_set (imag_det_def (u, 1))) (E.z 0) := by
  have hu1 : 1 ≤ u := by omega
  have h₁ : (0 : ℤ) < ((u : ℤ), (1 : ℤ)).1 := by
    simp only
    omega
  have distance_bound_for_approximants_probabilistic_independence_bounds : IsCoprime ((u : ℤ), (1 : ℤ)).1 ((u : ℤ), (1 : ℤ)).2 := isCoprime_one_right
  obtain ⟨low, -, -⟩ := hF E ρ ((u : ℤ), 1) (.triv A) h.range distance_bound_for_approximants_probabilistic_independence_bounds (h.identity_lift_in_equivalence_class h₁ one_pos)
    (by simp [matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv])
  have up := h.weighted_sum_energy_bound hF h₁ one_pos distance_bound_for_approximants_probabilistic_independence_bounds
  have h_weights : ∑ v, max (ht ((u : ℤ), 1) - Real.log |((E.u v ((u : ℤ), 1) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [ht_pair_u_one_is_log_u hu1, h.u_expansion]
      exact log_ratio_nonpositive_when_m_ge_u hu1 (by simp)
  rw [h_weights, h.sum_equals_k_plus_one_times_D0, d.trivial_equals_D, ht_pair_u_one_is_log_u hu1] at low
  rw [ht_pair_u_one_is_log_u hu1] at up
  linarith

theorem arithmetic_configuration.good_map_inter (h : arithmetic_configuration d E ρ D₀ n₀) (hF : d.elliptic_height_decomposition C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (1, u))).is_rat_of ^ 2 - k * (Real.log u * n₀ * p_adic_norm_formula (E.box_sum_over_finite_set (imag_det_def (1, u))).is_rat_of) +
      d.D (E.box_sum_over_finite_set (imag_det_def (1, u))) - (k + 1) * D₀ - (k + 1) * error_term_polynomial C (k + 1) ρ E.H ≤
    d.cross_entropy_sum (E.box_sum_over_finite_set (imag_det_def (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have hu1 : 1 ≤ u := by omega
  have h₂ : (0 : ℤ) < ((1 : ℤ), (u : ℤ)).2 := by
    simp only
    omega
  have distance_bound_for_approximants_probabilistic_independence_bounds : IsCoprime ((1 : ℤ), (u : ℤ)).1 ((1 : ℤ), (u : ℤ)).2 := isCoprime_one_left
  have g_at_base : E.parameterized_level_map 0 = 1 := by rw [h.parameterized_level_map, Matrix.one_fin_two]; simp
  obtain ⟨-, -, indicator_threshold_function⟩ := hF E ρ ((1 : ℤ), u) (.triv A) h.range distance_bound_for_approximants_probabilistic_independence_bounds (h.identity_lift_in_equivalence_class one_pos h₂)
    (by simp [matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv])
  have low := indicator_threshold_function 0 g_at_base (by simp only [Int.natAbs_one, Int.natAbs_natCast]; omega)
  have up := h.weighted_sum_energy_bound hF one_pos h₂ distance_bound_for_approximants_probabilistic_independence_bounds
  have h_weights : ∑ v with v ≠ 0, max (ht ((1 : ℤ), (u : ℤ)) - Real.log |((E.u v ((1 : ℤ), u) : ℤ) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v boolean_component_weight => by
      have v1 : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 boolean_component_weight).2 (Fin.ext (by simp [e]))
        omega
      rw [ht_pair_one_u_is_log_u hu1, h.u_expansion]
      exact log_ratio_nonpositive_when_m_ge_u hu1 (by simp only; nlinarith)
  have x : ((((1 : ℤ), (u : ℤ)).2 : ℚ) / (((1 : ℤ), (u : ℤ)).1 : ℚ)) = (u : ℚ) := by simp
  rw [h_weights, h.sum_equals_k_plus_one_times_D0, d.trivial_equals_D, ht_pair_one_u_is_log_u hu1, x] at low
  rw [ht_pair_one_u_is_log_u hu1, bilinear_form_one_evaluates_to_zero] at up
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.arithmetic_config_height
