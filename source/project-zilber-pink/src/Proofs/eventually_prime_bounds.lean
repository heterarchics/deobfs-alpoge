module
public import Proofs.weighted_triple_approximation
public import Proofs.schanuel_growth_parameters
public import Proofs.rational_approximation_bounds_4
public import Proofs.weighted_triple_approximation_2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
variable [bounded_height_framework.schanuel_constants_2.OpSubgroupStructure]
open normed_smul_metric_space sieve_projection_bounds
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : lifting_structure_weighted_triple_approximation s m q q')
include h
end Box
theorem _root_.bounded_height_framework.schanuel_constants_2.prime_lower_bound_eventually {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ p : product_dimension_structure C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_c_le_J 7 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with s left_kernel_of_one_minus_eps p
  exact_mod_cast (left_kernel_of_one_minus_eps.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.bounded_height_framework.schanuel_constants_2.power_approximation_eventually (n C₀ : ℕ)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] [bounded_height_framework.schanuel_constants_2.shift_le_out (C₀ : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ p : product_dimension_structure C₀ s.J,
    base_change_data ((p.1 : ℕ) ^ n) s.lam (bounded_height_framework.schanuel_constants_2.inv_sq s) (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_log_J_le_scale,
    bounded_height_framework.schanuel_constants_2.eventually_t_le_lam_le_J,
    bounded_height_framework.schanuel_constants_2.eventually_entropy_bound 1 (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_t (n * (C₀ + 1)) (bounded_height_framework.schanuel_constants_2.n_times_C0_plus_one_le_threshold_T n C₀),
    bounded_height_framework.schanuel_constants_2.aeval_bind1_substitution_eq 1 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)) (bounded_height_framework.schanuel_constants_2.tower_10_pow_100 (by intro _ _; omega)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_lam 80 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num)),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 2 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with
    s h_log_norm_eq_2 ⟨ht, main_result_with_hypotheses_padic_matrix_lie_algebra, h_compat_2⟩ mutual_info_fano_fintype hn hl h80 left_kernel_of_one_minus_eps p
  have j_squared_eq_neg_one : 0 < s.J := by linarith
  have h_last_bound_4 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have loc_membership : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ ≤ (C₀ + 1) * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left h_log_norm_eq_2 (by positivity)
  have matrix_eq_entrywise : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * (bounded_height_framework.schanuel_constants_2.trace_norm_weight s)) := by gcongr
      _ ≤ (bounded_height_framework.schanuel_constants_2.trace_norm_weight s) ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨h_last_bound_4.le, by unfold bounded_height_framework.schanuel_constants_2.inv_sq; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, matrix_eq_entrywise⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ (by linarith))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := mutual_info_fano_fintype _ _ (by positivity) share (matrix_eq_entrywise.trans (by linarith))
    rw [Sc.sc_inv_lam_pow_c, pow_one, pow_one, ← le_div_iff₀' h_last_bound_4] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem _root_.bounded_height_framework.schanuel_constants_2.eventually_monotone_sequence (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [bounded_height_framework.schanuel_constants_2.shift_le_out (n : ℝ)] : ∀ᶠ s : Sc in bounded_height_framework.schanuel_constants_2.good_filter, ∀ (p : product_dimension_structure C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    lifting_structure_weighted_triple_approximation s ((p.1 : ℕ) ^ n) (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k') (s.weight_function_sieve_bilinear_intersection_axioms n C₀ k) := by
  filter_upwards [bounded_height_framework.schanuel_constants_2.eventually_X_satisfies_property n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.triple_bound_on_w_and_v n (C₀ := C₀) (by omega),
    bounded_height_framework.schanuel_constants_2.eventually_c_le_J 18 (bounded_height_framework.schanuel_constants_2.bound_by_million (by norm_num))] with
    s nilpotent_vector_in_span ⟨_, _, base⟩ left_kernel_of_one_minus_eps p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.lift_to_extended_index n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have z_le_gamma : ∀ i, 1 ≤ i → s.lift_to_extended_index n C₀ ≤ s.weight_function_sieve_bilinear_intersection_axioms n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.sc_field_size_at_least_two _ _ _, s.sc_field_size_at_least_two _ _ _, fun X hX => (nilpotent_vector_in_span _ X (z_le_gamma k' (by omega)) hX).2 p,
    fun Y hY => (nilpotent_vector_in_span _ Y (z_le_gamma k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.weight_function_sieve_bilinear_intersection_axioms n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.weight_function_sieve_bilinear_intersection_axioms, Sc.weight_function_sieve_bilinear_intersection_axioms]
    push_cast
    have pow : (1 : ℝ) ≤ s.lift_to_extended_index n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.lift_to_extended_index n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.lift_to_extended_index n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k * s.lift_to_extended_index n C₀ := by gcongr
      _ ≤ (s.lift_to_extended_index n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end entropy_decomposition_determinant.probabilistic_independence_bounds.weighted_triple_approximation
