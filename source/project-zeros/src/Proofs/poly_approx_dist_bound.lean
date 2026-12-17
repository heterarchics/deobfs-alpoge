module

public import Proofs.sieve_weighted_measure
public import Proofs.additive_comb_sieve
public import Proofs.rational_approximation_projection
public import Proofs.weighted_integral_cone
public import Proofs.rational_approx_predicate
public import Proofs.approximate_linear_combination
public import Proofs.entropy_norm_bounds
public import Proofs.cone_divergence_independence
public import Proofs.radius_log_inequalities
public import Proofs.product_metric_distance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem dist_bound_for_polynomial_approximation {sc : sieve_parameter_context} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.field_sieve_data sc (q α) (a α)) {X : ∀ α, product_finite_type → ZMod (q α)} (hX : uniform_random_variable fun ω α => X α ω)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) :
    sc.ω.weight_exception_sum_bound (1 / 8) fun P =>
      ∀ E : σ → product_finite_type → ZMod ((P : ℕ) ^ sc.n), uniform_random_variable (fun ω α => E α ω) →
        (∀ α, probability_x (fun ω => E α ω ≠ slice_by_fixed_q _ (lift_vec_to_O (X α)) ω) ≤ sc.τ) →
        dist (w.A.field_map P (w.multi_sieve_apply J X)) (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (E α)) ≤
          22 * Fintype.card σ * sc.e := by
  classical
  set N := Fintype.card σ with h_n_def
  have hT : 100 ≤ sc.T := sc.sc_T_lower_bound
  have h_ideal_gen_prop : sc.T ≤ sc.G := sc.t_upper_bound
  have he : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_ramification_tower : sc.e ≤ 1 / sc.T := sc.linear_log_cubic_bound
  have he1 : sc.e ≤ 1 / 100 := h_ramification_tower.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans h_ideal_gen_prop
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.zero_of_all sc.ω (Q := fun _ => True)
      fun _ _ => trivial) (by norm_num) ?_
    intro P _ _ E _ _
    have h_sieve_vanishes : w.multi_sieve_apply J X = 0 := by
      unfold main_construction_data_additive_combinatorics_sieve.multi_sieve_apply span_of_finset_pairwise
      simp [Finset.univ_eq_empty]
    have valuation_compat_3 : (span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (E α)) = 0 := by
      unfold span_of_finset_pairwise
      simp [Finset.univ_eq_empty]
    have valuation_bound_submodule_2 : (N : ℝ) = 0 := by simp [h_n_def, Fintype.card_eq_zero]
    rw [h_sieve_vanishes, valuation_compat_3, valuation_bound_submodule_2]
    have h1 : dist (w.A.field_map P 0) 0 = norm_from_origin (w.A.field_map P 0) := rfl
    have h2 : norm_from_origin (0 : w.A.M.F) = dist (0 : w.A.M.F) 0 := rfl
    rw [h1, matroid_structure_entropy_decomposition_determinant_3.map_preserves_lattice_configuration_box_element_4, h2, dist_self]
    norm_num
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have e_le_n_times_e : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_ramification_tower (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have three_n_le_gn : 10 * (N : ℝ) ≤ sc.G := hN.trans h_ideal_gen_prop
  have proper_analytic_action_4 : ∀ α, uniform_random_variable (X α) := independent_projection_additive_combinatorics_sieve hX
  obtain ⟨-, hcomm⟩ := w.approximate_linear_combination_bound Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (X α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (proper_analytic_action_4 α)) (fun α _ => (J α).approx _ (proper_analytic_action_4 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (log_bound_le_lambda hG he he1 hN1 three_n_le_gn sc.scale_bound)
  simp only [one_smul] at hcomm
  have h_matrix_eq_2 : sc.ω.weight_exception_sum_bound (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O (X α)) →
        dist (w.A.field_map P ((J α).Y (X α))) (w.parallel_set P sc.n (a α) E) ≤ sc.e :=
    prime_weight_structure.weight_condition_finset_sum sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : product_finite_type → ZMod ((P : ℕ) ^ sc.n), exceptional_set_density_prop sc.τ E (lift_vec_to_O (X α)) →
        dist (w.A.field_map P ((J α).Y (X α))) (w.parallel_set P sc.n (a α) E) ≤ sc.e)
      fun α _ => (J α).names (X α) (proper_analytic_action_4 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_n_def] at h_matrix_eq_2
  refine prime_weight_structure.weight_exception_sum_bound.mono sc.ω (prime_weight_structure.weight_exception_sum_bound.and_complexity sc.ω h_matrix_eq_2 hcomm) (by linarith) ?_
  rintro P - ⟨h_find_spec, hPc⟩ E trunc_error_bound sorted_enumeration_tail
  set C := span_of_finset_pairwise Finset.univ fun α => w.parallel_set P sc.n (a α) (E α) with h_c_def_2
  set bounded_matrix_approximation_condition := span_of_finset_pairwise Finset.univ fun α => w.A.field_map P ((J α).Y (X α)) with matrix_approx_cond
  have cone_element_from_finset : dist C bounded_matrix_approximation_condition ≤ N * sc.e := by
    have h1 := spectral_character_approximation.product_metric_distance_bounds.product_metric_dist_bound_crt_reconstruction_and_entropy Finset.univ
      (fun α => w.parallel_set P sc.n (a α) (E α)) (fun α => w.A.field_map P ((J α).Y (X α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.parallel_set P sc.n (a α) (E α)) (w.A.field_map P ((J α).Y (X α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact h_find_spec α hα (E α) ⟨independent_projection_additive_combinatorics_sieve trunc_error_bound α, sorted_enumeration_tail α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_n_def] at h2
    linarith only [h1, h2]
  have h_weights_transform : dist bounded_matrix_approximation_condition (w.A.field_map P (w.multi_sieve_apply J X)) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have t := dist_triangle (w.A.field_map P (w.multi_sieve_apply J X)) bounded_matrix_approximation_condition C
  rw [dist_comm (w.A.field_map P (w.multi_sieve_apply J X)) bounded_matrix_approximation_condition, dist_comm bounded_matrix_approximation_condition C] at t
  linarith only [t, cone_element_from_finset, h_weights_transform, e_le_n_times_e, he]

end spectral_character_approximation.jacobian_chart_compatibility_lifting.outer_measure_approximation_bounds
