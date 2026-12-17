module
public import Proofs.gauss_sum_moment_function
import Proofs.cone_volume_truncation
import Proofs.measurable_process_ops
import Proofs.cone_approximation_distance
import Proofs.cone_inner_product_bound
import Proofs.cone_construction_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.truncation_cone_approximation

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W}

private theorem le_implies_zero_bound {r n : ℕ} {x y : (product_finite_type → Fin (r + 1) → ZMod (p ^ n)) → W.M.F} {δ δ' : ℝ}
    (h : approx_pair_shift_probabilistic_independence_bounds_2 δ x y) (hle : δ ≤ δ') : approx_pair_shift_probabilistic_independence_bounds_2 δ' x y := by
  intro E E' hE
  exact (h E E' hE).trans hle

private theorem cone_eval_sum_independent {σ : Type} [Fintype σ] [DecidableEq σ] (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}
    {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (A α)) {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n A E) (kernel_quotient_path_construction W E) = ∑ α, additive_combinatorics_sieve.Cone.top_val p n (A α) := by
  classical
  have fiberwise_indep : ∀ α, uniform_random_variable fun ω => E ω α := fun α => ((indep_pi_iff (E := fun α ω => E ω α)).1 hE).1 α
  have hypothesis_name_2 : ∀ α, measurable_wrt (fun ω => E ω α) E := fun α ω ω' h => congrFun h α
  have top_val_eq : ∀ α, inner_product_form (kernel_quotient_path_construction W E) (additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α) = additive_combinatorics_sieve.Cone.top_val p n (A α) := by
    intro α
    obtain ⟨m, Y, hind, h₁, h₂⟩ := additive_combinatorics_sieve.Cone.cone_independent_decomposition hE (fiberwise_indep α) (hypothesis_name_2 α)
    rw [W_eq_of_mutual_equiv h₂ h₁]
    exact additive_combinatorics_sieve.Cone.cone_inner_product_with_W_indep S (hA α) (fiberwise_indep α) hind
  have hfix : ∀ α ∈ (Finset.univ : Finset σ).toList, stabilizer_of_coloring E (additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α) :=
    fun α _ => ((additive_combinatorics_sieve.Cone.cone_construction_is_cone S (hA α)).eqv.span_implies (fiberwise_indep α)).mono (hypothesis_name_2 α)
  have h := (additive_combinatorics_sieve.Cone.cone_fold_sum_decomposition hE (fun α => additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α) _ hfix).2
  rw [inner_symm_normed_cone_structure]
  show inner_product_form _ (span_of_finset_pairwise Finset.univ fun α => additive_combinatorics_sieve.mollifier_function_construction S n (A α) fun ω => E ω α) = _
  rw [span_of_finset_pairwise, h, Finset.sum_map_toList]
  exact Finset.sum_congr rfl fun α _ => top_val_eq α

private theorem difference_operator_bound (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r - k + 1)) (j : ℕ) (μ : ℝ) :
    shifted_threshold_coefficient r (r - k) k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold shifted_threshold_coefficient
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem iterated_difference_bound (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    index_shift_operator r k (shifted_threshold_coefficient r (r - k) k f) i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold index_shift_operator
  split_ifs
  · exact difference_operator_bound r k f _ j μ
  · positivity

private theorem recursive_difference_bound (r k : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    sup_over_shifted_coefficients r k f i j μ ≤ ((6 * r : ℕ) : ℝ≥0) := by
  unfold sup_over_shifted_coefficients
  exact Finset.sup_le fun k' _ => iterated_difference_bound r k' f i j μ

private theorem full_difference_bound (r : ℕ) (f : ℝ → ℕ) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    taylor_coefficient_matrix r f i j μ ≤ ((10 * r : ℕ) : ℝ≥0) := by
  unfold taylor_coefficient_matrix
  split_ifs
  · exact Nat.cast_le.mpr (by omega)
  · positivity

private theorem base_case_recursive_identity (r : ℕ) (f : ℝ → ℕ) : sup_over_shifted_coefficients r 0 f = index_shift_operator r 0 (shifted_threshold_coefficient r (r - 0) 0 f) := by
  funext i j μ
  simp only [sup_over_shifted_coefficients, zero_add, Finset.range_one, Finset.sup_singleton]

private theorem recursive_step_identity (r k : ℕ) (f : ℝ → ℕ) :
    sup_over_shifted_coefficients r (k + 1) f = fun i j μ =>
      max (sup_over_shifted_coefficients r k f i j μ) (index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f) i j μ) := by
  funext i j μ
  simp only [sup_over_shifted_coefficients]
  rw [show Finset.range (k + 1 + 1) = insert (k + 1) (Finset.range (k + 1)) by
      ext x; simp only [Finset.mem_insert, Finset.mem_range]; omega,
    Finset.sup_insert, sup_comm]

theorem cone_approximation_error_bound_sieve_approximation (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) {r n : ℕ} (hr : 1 ≤ r) (hpr : r < p)
    (hn : 1 ≤ n) {ϖ : ℝ≥0} (hϖ : 0 < ϖ) {f : ℝ → ℕ} (hf : bounded_support_function p n ϖ f) {δ : ℝ} (hδ : 0 ≤ δ)
    (h_degree_bound_13 : ∀ k ≤ r, approx_pair_shift_probabilistic_independence_bounds_2 δ (additive_combinatorics_sieve.Cone.cone_module_from_family S n (index_shift_operator r k (shifted_threshold_coefficient r (r - k) k f))) (weighted_average_moment_function S n ϖ r 0 f))
    (h0 : ∀ E : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable E → norm_from_origin (proj_onto_set (weighted_average_moment_function S n ϖ r 0 f E)) ≤ δ)
    {E : product_finite_type → Fin (r + 1) → ZMod (p ^ n)} (hE : uniform_random_variable E) :
    dist (weighted_average_moment_function S n ϖ r 0 f E) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) ^ 2 ≤
      10 * (r + 1) * δ * (10 * r * norm_from_origin (kernel_quotient_path_construction W E) + norm_from_origin (weighted_average_moment_function S n ϖ r 0 f E) + norm_from_origin (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) +
        (r + 1) * δ) := by
  have hh : Eqv (weighted_average_moment_function S n ϖ r 0 f) := equivariance_of_truncation (m := r) (k := 0) S hW hp hn hϖ hf
  have key : ∀ k, k ≤ r → approx_pair_shift_probabilistic_independence_bounds_2 (((k : ℝ) + 1) * δ) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (sup_over_shifted_coefficients r k f)) (weighted_average_moment_function S n ϖ r 0 f) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [base_case_recursive_identity]
      convert h_degree_bound_13 0 (Nat.zero_le _) using 1
      simp
    | succ k ih =>
      intro h_ker_finrank_eq
      obtain ⟨c, hc, bound_monotone_exponent, h_equiv_2⟩ := exists_measurable_correction (r := r) hf (k := k) (by omega)
      have hmax := cone_bound_addition S hW (ξ₁ := sup_over_shifted_coefficients r k f) (ξ₂ := index_shift_operator r (k + 1) (shifted_threshold_coefficient r (r - (k + 1)) (k + 1) f))
        (truncated_function_has_property hf) (truncation_preserves_property_truncation_cone_approximation (of_truncation_cone_approximation hf)) (K := ((6 * r : ℕ) : ℝ≥0))
        (fun α i μ _ => recursive_difference_bound r k f α i μ) (fun α i μ _ => iterated_difference_bound r (k + 1) f α i μ)
        hc bound_monotone_exponent h_equiv_2 hh (ih (by omega)) (h_degree_bound_13 (k + 1) h_ker_finrank_eq)
      rw [recursive_step_identity]
      convert hmax using 1
      push_cast
      ring
  have hT : approx_pair_shift_probabilistic_independence_bounds_2 (((r : ℝ) + 1) * δ) (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f)) (weighted_average_moment_function S n ϖ r 0 f) := by
    have h_sum_elim_eq : sup_over_shifted_coefficients r r f = taylor_coefficient_matrix r f := funext fun i => funext fun j => funext fun μ => truncation_coincidence_at_r i j μ
    have := key r le_rfl
    rwa [h_sum_elim_eq] at this
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_delta_prime_bound : 0 ≤ ((r : ℝ) + 1) * δ := by positivity
  have h_pairwise_approx : approx_pair_shift_probabilistic_independence_bounds_2 (((r : ℝ) + 1) * δ) (weighted_average_moment_function S n ϖ r 0 f) fun E => ((10 * r : ℕ) : ℝ≥0) • kernel_quotient_path_construction W E :=
    le_implies_zero_bound (bounded_by_scaled_cone S hW hp hn hϖ hf) h_delta_prime_bound
  have k_nonneg : ∀ E : product_finite_type → Fin (r + 1) → ZMod (p ^ n), uniform_random_variable E → norm_from_origin (proj_onto_set (weighted_average_moment_function S n ϖ r 0 f E)) ≤ ((r : ℝ) + 1) * δ :=
    fun E hE => (h0 E hE).trans (le_mul_of_one_le_left hδ (by linarith))
  have log_bound_8 := cone_approximation_squared_distance_bound S hW (b := taylor_coefficient_matrix r f) (base_truncation_has_property hf) (K := ((10 * r : ℕ) : ℝ≥0))
    (fun α i μ _ => full_difference_bound r f α i μ) hh h_delta_prime_bound hT h_pairwise_approx k_nonneg hE
  have hm : inner_product_form (weighted_average_moment_function S n ϖ r 0 f E) (kernel_quotient_path_construction W E) = inner_product_form (additive_combinatorics_sieve.Cone.cone_module_from_family S n (taylor_coefficient_matrix r f) E) (kernel_quotient_path_construction W E) := by
    rw [cone_volume_exact_formula S hW hp hn hϖ hf hE, cone_eval_sum_independent S (base_truncation_has_property hf) hE, ← exact_formula (r := r) hf]
    rfl
  rw [hm, sub_self, mul_zero, zero_add] at log_bound_8
  rw [dist_comm]
  convert log_bound_8 using 1
  push_cast
  ring

end spectral_character_approximation.normalization_structure
