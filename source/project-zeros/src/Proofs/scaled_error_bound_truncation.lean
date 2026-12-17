module
public import Proofs.sequence_parameter_wrapper
public import Proofs.p_adic_cone_construction
public import Proofs.matrix_sieve_construction
public import Proofs.measurable_bounded_algebra
public import Proofs.measurable_bounded_integrability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.measurable_bounded_integrals
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller sequence_construction_and_weighted_identities Cone measurable_bounded_integrability

def scaled_om_plus_one_truncated (t : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then t.toNNReal * (om i μ + 1) else 0

def scaled_om (t : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => t.toNNReal * om i μ

def om_plus_one_truncated (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 := fun i μ => if i < n then om i μ + 1 else 0

def truncated_measurable_bounded_integrals (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => if i < n then truncated_a_prime t lam e om n i μ else 0

def density_x (t : ℝ) : ℝ → ℝ≥0 := fun μ => (min μ t).toNNReal

def toNNReal_2 : ℝ → ℝ≥0 := fun μ => μ.toNNReal

def composition_measurable_bounded_integrals (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := additive_combinatorics_sieve.scaled_error_bound_gamma (adjusted_difference t lam) e om

def base_error_term (e : ℝ) (om : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := additive_combinatorics_sieve.error_bound_no_gamma e om

def difference_term (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => pS t lam e om n i μ - q_sequence t lam e om n i μ

def scaled_combination_measurable_bounded_integrals (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℕ → ℝ → ℝ≥0 :=
  fun i μ => lam.toNNReal * (difference_term t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ - base_error_term e om i μ)

def main_expression (p : ℕ) [Fact p.Prime] (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  cross_sum_p_adic p n (fun i μ => a i μ + c i μ) (q_sequence t lam e om n) +
    ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (c i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_term t lam e om n i))

variable {p : ℕ} [Fact p.Prime] {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}

omit [Fact p.Prime] in
private lemma satisfies_property_measurable_bounded_integrals_2 (hw : prime_interval_and_condition_prop) : measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p toNNReal_2 μ : ℝ)) := toNNReal_integrable hw

omit [Fact p.Prime] in
private lemma satisfies_property_measurable_bounded_integrals_3 (t : ℝ) : measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (density_x t) μ : ℝ)) := (measurable_bounded_measurable_bounded_integrability.density_x t).measurable_bounded_implies_integrable_measurable_bounded_integrability

private lemma eq_min_x (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {μ : ℝ} (hμ : 0 < μ) : (density_x t μ : ℝ) = min μ t :=
  Real.coe_toNNReal _ (le_min hμ.le h.good_regime_t_positive.le)

private lemma eq_id_x {μ : ℝ} (hμ : 0 < μ) : (toNNReal_2 μ : ℝ) = μ := Real.coe_toNNReal _ hμ.le

private lemma eq_t_times_count_plus_one (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {i : ℕ} (hi : i < n) (μ : ℝ) :
    (scaled_om_plus_one_truncated t om n i μ : ℝ) = t * (sequence_construction_and_weighted_identities.cast_om_to_real om μ i + 1) := by
  simp only [scaled_om_plus_one_truncated, hi, ite_true, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
    Real.coe_toNNReal _ h.good_regime_t_positive.le]
  rfl

private lemma eq_t_times_count (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) (μ : ℝ) :
    (scaled_om t om i μ : ℝ) = t * sequence_construction_and_weighted_identities.cast_om_to_real om μ i := by
  simp only [scaled_om, NNReal.coe_mul, Real.coe_toNNReal _ h.good_regime_t_positive.le]
  rfl

private lemma eq_count_plus_one {i : ℕ} (hi : i < n) (μ : ℝ) :
    (om_plus_one_truncated om n i μ : ℝ) = sequence_construction_and_weighted_identities.cast_om_to_real om μ i + 1 := by
  simp only [om_plus_one_truncated, hi, ite_true, NNReal.coe_add, NNReal.coe_one]
  rfl

private lemma unfolds_measurable_bounded_integrals_2 (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) {i : ℕ} (hi : i < n) {μ : ℝ} (hμ : 0 < μ) :
    (truncated_measurable_bounded_integrals t lam e om n i μ : ℝ) =
      langlands_T_sequence_bounds.a' e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) n i := by
  simp only [truncated_measurable_bounded_integrals, hi, ite_true]
  exact (sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ i).2.2.2 hi.le

private lemma unfolds_measurable_bounded_integrals_3 (i : ℕ) (μ : ℝ) :
    (composition_measurable_bounded_integrals t lam e om i μ : ℝ) = langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i :=
  (sequence_construction_and_weighted_identities.pairwise_reduction_identity t lam e om i μ).1

private lemma unfolds_measurable_bounded_integrals_4 (i : ℕ) (μ : ℝ) : (base_error_term e om i μ : ℝ) = langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i :=
  (sequence_construction_and_weighted_identities.pairwise_reduction_identity 1 1 e om i μ).2

private lemma base_error_leq (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    base_error_term e om i μ ≤ composition_measurable_bounded_integrals t lam e om i μ := by
  rw [← NNReal.coe_le_coe, unfolds_measurable_bounded_integrals_3, unfolds_measurable_bounded_integrals_4]
  exact (langlands_T_sequence_bounds.sandwiches (sequence_construction_and_weighted_identities.holds_sequence_construction_and_weighted_identities h hμ) i).1

private lemma difference_of_and_base_error (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ((composition_measurable_bounded_integrals t lam e om i μ - base_error_term e om i μ : ℝ≥0) : ℝ) =
      langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i - langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i := by
  rw [NNReal.coe_sub (base_error_leq h i hμ), unfolds_measurable_bounded_integrals_3, unfolds_measurable_bounded_integrals_4]

private lemma aux_seq_eq_transformed (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (difference_term t lam e om n i μ : ℝ) = langlands_T_sequence_bounds.delta_i e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i := by
  obtain ⟨hp, hq, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h hμ i
  have hle := (langlands_T_sequence_bounds.q_p_chain_of_inequalities (sequence_construction_and_weighted_identities.holds_sequence_construction_and_weighted_identities h hμ) i).2.1
  unfold difference_term
  rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe, hp, hq]; exact hle), hp, hq]
  unfold langlands_T_sequence_bounds.p
  ring

private lemma aux_seq2_eq_lambda_times_combo (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) (i : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    (scaled_combination_measurable_bounded_integrals t lam e om n i μ : ℝ) = lam * (langlands_T_sequence_bounds.delta_i e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i +
      langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i - langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i) := by
  unfold scaled_combination_measurable_bounded_integrals
  rw [NNReal.coe_mul, Real.coe_toNNReal _ (lam_is_positive h).le,
    NNReal.coe_sub ((base_error_leq h i hμ).trans le_add_self), NNReal.coe_add, aux_seq_eq_transformed h i hμ, unfolds_measurable_bounded_integrals_3, unfolds_measurable_bounded_integrals_4]

theorem four_sequences_satisfy_property (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    decreasing_truncated_sequence_prop n (scaled_om_plus_one_truncated t om n) ∧ decreasing_truncated_sequence_prop n (scaled_om t om) ∧ decreasing_truncated_sequence_prop n (om_plus_one_truncated om n) ∧ decreasing_truncated_sequence_prop n (truncated_measurable_bounded_integrals t lam e om n) := by
  obtain ⟨hm, ⟨B, hB⟩, ha, hz⟩ := h.iterative_join
  have opaque_X_property_from_group_data := index_bound_from_hypothesis h
  obtain ⟨-, -, -, ⟨h_key_result_3, ⟨integral_element_in_integral_closure_valuation_integral_closure, hBA⟩, hAa, -⟩⟩ := sequence_construction_and_weighted_identities.for_shifted_and_truncated h
  refine ⟨⟨fun m => ?_, ⟨t.toNNReal * (B + 1), fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨t.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨B + 1, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩,
    ⟨fun m => ?_, ⟨integral_element_in_integral_closure_valuation_integral_closure, fun m μ => ?_⟩, fun m μ => ?_, fun m hnm => ?_⟩⟩
  · have := hm m; unfold scaled_om_plus_one_truncated; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [scaled_om_plus_one_truncated]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [scaled_om_plus_one_truncated]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [scaled_om_plus_one_truncated, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := hm m; unfold scaled_om; fun_prop
  · have := hB m μ; dsimp only [scaled_om]; gcongr
  · have := ha m μ; dsimp only [scaled_om]; gcongr
  · funext μ; simp [scaled_om, hz m (opaque_X_property_from_group_data.trans hnm)]
  · have := hm m; unfold om_plus_one_truncated; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [om_plus_one_truncated]; split_ifs <;> first | exact bot_le | (have := hB m μ; gcongr)
  · simp only [om_plus_one_truncated]; split_ifs <;> first | omega | exact bot_le | (have := ha m μ; gcongr)
  · funext μ; simp only [om_plus_one_truncated, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  · have := h_key_result_3 m; unfold truncated_measurable_bounded_integrals; by_cases hmn : m < n <;> simp only [hmn, ite_true, ite_false] <;> fun_prop
  · simp only [truncated_measurable_bounded_integrals]; split_ifs <;> first | exact bot_le | exact hBA m μ
  · simp only [truncated_measurable_bounded_integrals]; split_ifs <;> first | omega | exact bot_le | exact hAa m μ
  · funext μ; simp only [truncated_measurable_bounded_integrals, Pi.zero_apply]; exact ite_eq_right_iff.2 fun h => absurd h (by omega)

theorem restrict_parameters_to_smaller_exponent (hw : prime_interval_and_condition_prop) (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    (k : ℝ) * (cross_sum_p_adic p n (fun i μ => scaled_om_plus_one_truncated t om n i μ + scaled_om t om i μ) (base_error_term e om) +
        ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => scaled_om t om i μ + density_x t μ))
          (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => composition_measurable_bounded_integrals t lam e om i μ - base_error_term e om i μ))) -
      ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => composition_measurable_bounded_integrals t lam e om i μ - base_error_term e om i μ)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p toNNReal_2) -
      lam * langlands_T_sequence_bounds.sigma_r_V e * (top_val p n (composition_measurable_bounded_integrals t lam e om) + top_val p n (base_error_term e om)) =
    lam * (cross_sum_p_adic p n (composition_measurable_bounded_integrals t lam e om) (composition_measurable_bounded_integrals t lam e om) + cross_sum_p_adic p n (base_error_term e om) (base_error_term e om)) := by
  obtain ⟨hA, hC, -, -⟩ := four_sequences_satisfy_property h
  obtain ⟨hbx, hby⟩ : decreasing_truncated_sequence_prop n (composition_measurable_bounded_integrals t lam e om) ∧ decreasing_truncated_sequence_prop n (base_error_term e om) := sequence_construction_and_weighted_identities.for_composite_functions h
  have difference_of_variables_degree_one := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hbx i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have h_integrable_3 := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hby i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have integrability := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hA i).add (measurable_bounded_measurable_bounded_integrability.iterative_join hC i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have h_integrable_7 : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (fun μ => scaled_om t om i μ + density_x t μ) μ : ℝ)) :=
    fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hC i).add (measurable_bounded_measurable_bounded_integrability.density_x t)).measurable_bounded_implies_integrable_measurable_bounded_integrability
  have le_power_sum_bound := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hbx i).comp_2 (measurable_bounded_measurable_bounded_integrability.iterative_join hby i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  unfold cross_sum_p_adic
  rw [inner_product_integral_formula_measurable_bounded_integrability integrability h_integrable_3, inner_product_integral_formula_measurable_bounded_integrability h_integrable_7 le_power_sum_bound, inner_product_integral_formula_measurable_bounded_integrability le_power_sum_bound (fun _ => satisfies_property_measurable_bounded_integrals_2 hw), val_eq_M_val difference_of_variables_degree_one, val_eq_M_val h_integrable_3,
    inner_product_integral_formula_measurable_bounded_integrability difference_of_variables_degree_one difference_of_variables_degree_one, inner_product_integral_formula_measurable_bounded_integrability h_integrable_3 h_integrable_3, integral_add_measurable_bounded (integrability_of_product_sum integrability h_integrable_3) (integrability_of_product_sum h_integrable_7 le_power_sum_bound), rep_mul_integrable p (k : ℝ),
    integral_add_measurable_bounded (integrability_of_sum difference_of_variables_degree_one) (integrability_of_sum h_integrable_3), rep_mul_integrable p (lam * langlands_T_sequence_bounds.sigma_r_V e),
    integral_sub_measurable_bounded (((integrability_of_product_sum integrability h_integrable_3).add (integrability_of_product_sum h_integrable_7 le_power_sum_bound)).small_scalar_mul _) (integrability_of_product_sum le_power_sum_bound (fun _ => satisfies_property_measurable_bounded_integrals_2 hw)),
    integral_sub_measurable_bounded ((((integrability_of_product_sum integrability h_integrable_3).add (integrability_of_product_sum h_integrable_7 le_power_sum_bound)).small_scalar_mul _).comp_2 (integrability_of_product_sum le_power_sum_bound (fun _ => satisfies_property_measurable_bounded_integrals_2 hw)))
      (((integrability_of_sum difference_of_variables_degree_one).add (integrability_of_sum h_integrable_3)).small_scalar_mul _),
    integral_add_measurable_bounded (integrability_of_product_sum difference_of_variables_degree_one difference_of_variables_degree_one) (integrability_of_product_sum h_integrable_3 h_integrable_3), rep_mul_integrable p lam]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
  · have h0 := measure_is_positive hw hμ
    have hs := langlands_T_sequence_bounds.sum_identity_squares (sequence_construction_and_weighted_identities.holds_sequence_construction_and_weighted_identities h h0)
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hs
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← mul_zero lam, ← hs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [NNReal.coe_add]
    rw [difference_of_and_base_error h i h0, eq_t_times_count_plus_one h hi', eq_t_times_count h, eq_min_x h h0, eq_id_x h0, unfolds_measurable_bounded_integrals_3, unfolds_measurable_bounded_integrals_4]
    have exists_orthogonal_nilpotent_element := t_times_truncated_eq_min h h0
    have hph := lam_times_scaled_eq_identity h h0
    have hl := h.log_sum_expansion
    generalize langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i = X
    generalize langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i = Y
    generalize sequence_construction_and_weighted_identities.complement_weight t μ = A at exists_orthogonal_nilpotent_element ⊢
    generalize sequence_construction_and_weighted_identities.build_lattice_element lam μ = F at hph ⊢
    generalize sequence_construction_and_weighted_identities.cast_om_to_real om μ i = W
    generalize min μ t = m at exists_orthogonal_nilpotent_element ⊢
    linear_combination (-((2 * W + 1) * Y + W * (X - Y) + A * (X - Y))) * hl - ((k : ℝ) * (X - Y)) * exists_orthogonal_nilpotent_element +
      (X - Y) * hph
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

theorem upper_set (hw : prime_interval_and_condition_prop) (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    main_expression p t lam e om n (truncated_measurable_bounded_integrals t lam e om n) (truncated_c_prime t lam e om n) - main_expression p t lam e om n (om_plus_one_truncated om n) om =
      cross_sum_p_adic p n (pS t lam e om n) (pS t lam e om n) + cross_sum_p_adic p n (q_sequence t lam e om n) (q_sequence t lam e om n) ∧
    cross_sum_p_adic p n (pS t lam e om n) (pS t lam e om n) = defect_log p n (truncated_c_prime t lam e om n) om ∧
    cross_sum_p_adic p n (q_sequence t lam e om n) (q_sequence t lam e om n) = defect_log p n (truncated_measurable_bounded_integrals t lam e om n) (om_plus_one_truncated om n) := by
  obtain ⟨hp, hq, -, -⟩ := sequence_construction_and_weighted_identities.for_pS_and_helpers h
  obtain ⟨-, -, hc, -⟩ := sequence_construction_and_weighted_identities.for_shifted_and_truncated h
  obtain ⟨-, -, hO, hA⟩ := four_sequences_satisfy_property h
  have hT : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_term t lam e om n i) μ : ℝ)) := fun i =>
    (measurable_bounded_measurable_bounded_integrability.comp_2 (measurable_bounded_measurable_bounded_integrability.iterative_join hp i) (measurable_bounded_measurable_bounded_integrability.iterative_join hq i)).measurable_bounded_implies_integrable_measurable_bounded_integrability
  have conditional_selector := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hp i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have bQ := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hq i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have base_parameter_b := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hc i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have exponent_bound_approximation_framework := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join h.iterative_join i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have A_j_is_valid_bound := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hA i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have unit_submodule_one := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hO i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have integrability := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hA i).add (measurable_bounded_measurable_bounded_integrability.iterative_join hc i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have h_iterative_join_integrable := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hO i).add (measurable_bounded_measurable_bounded_integrability.iterative_join h.iterative_join i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  refine ⟨?_, ?_, ?_⟩
  · unfold main_expression cross_sum_p_adic
    rw [inner_product_integral_formula_measurable_bounded_integrability integrability bQ, inner_product_integral_formula_measurable_bounded_integrability base_parameter_b hT, inner_product_integral_formula_measurable_bounded_integrability h_iterative_join_integrable bQ, inner_product_integral_formula_measurable_bounded_integrability exponent_bound_approximation_framework hT, inner_product_integral_formula_measurable_bounded_integrability conditional_selector conditional_selector, inner_product_integral_formula_measurable_bounded_integrability bQ bQ,
      integral_add_measurable_bounded (integrability_of_product_sum integrability bQ) (integrability_of_product_sum base_parameter_b hT), integral_add_measurable_bounded (integrability_of_product_sum h_iterative_join_integrable bQ) (integrability_of_product_sum exponent_bound_approximation_framework hT), integral_add_measurable_bounded (integrability_of_product_sum conditional_selector conditional_selector) (integrability_of_product_sum bQ bQ),
      integral_sub_measurable_bounded ((integrability_of_product_sum integrability bQ).add (integrability_of_product_sum base_parameter_b hT)) ((integrability_of_product_sum h_iterative_join_integrable bQ).add (integrability_of_product_sum exponent_bound_approximation_framework hT))]
    refine integral_congr_ae (ae_of_all _ fun μ => ?_)
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
    · have h0 := measure_is_positive hw hμ
      obtain ⟨hp', hq', hx, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, NNReal.coe_add]
      rw [unfolds_measurable_bounded_integrals_2 h hi' h0, hc', hq', hp', aux_seq_eq_transformed h i h0, eq_count_plus_one hi']
      unfold langlands_T_sequence_bounds.a' langlands_T_sequence_bounds.c' langlands_T_sequence_bounds.p; rw [show sequence_construction_and_weighted_identities.cast_om_to_real om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · unfold cross_sum_p_adic
    rw [inner_product_integral_formula_measurable_bounded_integrability conditional_selector conditional_selector, squared_difference_integral_formula base_parameter_b exponent_bound_approximation_framework]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
    · have h0 := measure_is_positive hw hμ
      obtain ⟨hp', -, hx, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h h0 i
      obtain ⟨-, -, -, -, hc'⟩ := hx hi'
      simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      rw [hc', hp']
      unfold langlands_T_sequence_bounds.c'; rw [show sequence_construction_and_weighted_identities.cast_om_to_real om μ i = (om i μ : ℝ) from rfl]; ring
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]
  · unfold cross_sum_p_adic
    rw [inner_product_integral_formula_measurable_bounded_integrability bQ bQ, squared_difference_integral_formula A_j_is_valid_bound unit_submodule_one]
    refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.1 hi
    by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
    · have h0 := measure_is_positive hw hμ
      obtain ⟨-, hq', -, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h h0 i
      simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      rw [unfolds_measurable_bounded_integrals_2 h hi' h0, hq', eq_count_plus_one hi']
      unfold langlands_T_sequence_bounds.a'; ring
    · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

theorem sum_symmetry_swap (hw : prime_interval_and_condition_prop) (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (density_x t)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_term t lam e om n i)) =
      ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_term t lam e om n i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p toNNReal_2) := by
  obtain ⟨hp, hq, -, -⟩ := sequence_construction_and_weighted_identities.for_pS_and_helpers h
  have hT : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_term t lam e om n i) μ : ℝ)) := fun i =>
    (measurable_bounded_measurable_bounded_integrability.comp_2 (measurable_bounded_measurable_bounded_integrability.iterative_join hp i) (measurable_bounded_measurable_bounded_integrability.iterative_join hq i)).measurable_bounded_implies_integrable_measurable_bounded_integrability
  rw [inner_product_integral_formula_measurable_bounded_integrability (fun _ => satisfies_property_measurable_bounded_integrals_3 t) hT, inner_product_integral_formula_measurable_bounded_integrability hT (fun _ => satisfies_property_measurable_bounded_integrals_2 hw)]
  refine integral_congr_ae (ae_of_all _ fun μ => Finset.sum_congr rfl fun i _ => ?_)
  by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
  · have h0 := measure_is_positive hw hμ
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
    rw [eq_min_x h h0, eq_id_x h0, mul_comm]
    rcases (NNReal.coe_nonneg (difference_term t lam e om n i μ)).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul, zero_mul]
    · have h2 := langlands_T_sequence_bounds.le_inv_T_pow4 (sequence_construction_and_weighted_identities.holds_sequence_construction_and_weighted_identities h h0) i
      rw [aux_seq_eq_transformed h i h0] at h1
      have h3 := t_times_truncated_eq_min h h0
      have ht := h.good_regime_t_positive
      have h4 : min μ t < t := by rw [← h3]; nlinarith
      rw [min_eq_left ((min_lt_iff.1 h4).resolve_right (lt_irrefl t)).le]
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

theorem k_times_t_identity (hw : prime_interval_and_condition_prop) (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    (k : ℝ) * t * (cross_sum_p_adic p n (fun i μ => w_sequence t lam e om n i μ + sequence_x t lam e om n i μ) (q_sequence t lam e om n) +
        ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (w_sequence t lam e om n i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_term t lam e om n i))) -
      ∑ i ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_term t lam e om n i)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p toNNReal_2) =
    lam * (cross_sum_p_adic p n (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) (pS t lam e om n) +
      cross_sum_p_adic p n (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) (q_sequence t lam e om n)) := by
  obtain ⟨hp, hq, hx, hy⟩ := sequence_construction_and_weighted_identities.for_pS_and_helpers h
  obtain ⟨hbx, hby⟩ : decreasing_truncated_sequence_prop n (composition_measurable_bounded_integrals t lam e om) ∧ decreasing_truncated_sequence_prop n (base_error_term e om) := sequence_construction_and_weighted_identities.for_composite_functions h
  have hT : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (difference_term t lam e om n i) μ : ℝ)) := fun i =>
    (measurable_bounded_measurable_bounded_integrability.comp_2 (measurable_bounded_measurable_bounded_integrability.iterative_join hp i) (measurable_bounded_measurable_bounded_integrability.iterative_join hq i)).measurable_bounded_implies_integrable_measurable_bounded_integrability
  have conditional_selector := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hp i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have bQ := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hq i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have left_gap_positive_part_langlands_T_sequence_bounds := fun i => (measurable_bounded_measurable_bounded_integrability.iterative_join hx i).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have integrability_fn := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hx i).add (measurable_bounded_measurable_bounded_integrability.iterative_join hy i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have integrability_bound := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hp i).add (measurable_bounded_measurable_bounded_integrability.iterative_join hbx i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have h_integrability := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hq i).add (measurable_bounded_measurable_bounded_integrability.iterative_join hby i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  unfold cross_sum_p_adic
  rw [inner_product_integral_formula_measurable_bounded_integrability integrability_fn bQ, inner_product_integral_formula_measurable_bounded_integrability left_gap_positive_part_langlands_T_sequence_bounds hT, inner_product_integral_formula_measurable_bounded_integrability hT (fun _ => satisfies_property_measurable_bounded_integrals_2 hw), inner_product_integral_formula_measurable_bounded_integrability integrability_bound conditional_selector, inner_product_integral_formula_measurable_bounded_integrability h_integrability bQ,
    integral_add_measurable_bounded (integrability_of_product_sum integrability_fn bQ) (integrability_of_product_sum left_gap_positive_part_langlands_T_sequence_bounds hT), integral_add_measurable_bounded (integrability_of_product_sum integrability_bound conditional_selector) (integrability_of_product_sum h_integrability bQ), rep_mul_integrable p ((k : ℝ) * t), rep_mul_integrable p lam,
    integral_sub_measurable_bounded (((integrability_of_product_sum integrability_fn bQ).add (integrability_of_product_sum left_gap_positive_part_langlands_T_sequence_bounds hT)).small_scalar_mul _) (integrability_of_product_sum hT (fun _ => satisfies_property_measurable_bounded_integrals_2 hw))]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
  · have h0 := measure_is_positive hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h h0 i
    obtain ⟨x_eq_phi_zero, h_eval_nonzero, -, -, -⟩ := hxy hi'
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, NNReal.coe_add]
    have hτ := NNReal.coe_nonneg (difference_term t lam e om n i μ)
    rw [x_eq_phi_zero, h_eval_nonzero, hq', hp', aux_seq_eq_transformed h i h0, eq_id_x h0, unfolds_measurable_bounded_integrals_3, unfolds_measurable_bounded_integrals_4]
    rw [aux_seq_eq_transformed h i h0] at hτ
    have hk : langlands_T_sequence_bounds.delta_i e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i *
        langlands_T_sequence_bounds.f_i e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i =
        langlands_T_sequence_bounds.delta_i e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i * sequence_construction_and_weighted_identities.build_lattice_element lam μ := by
      rcases hτ.eq_or_lt with h1 | h1
      · rw [← h1, zero_mul, zero_mul]
      · rw [(langlands_T_sequence_bounds.positivity_implies_equality_and_bound (sequence_construction_and_weighted_identities.holds_sequence_construction_and_weighted_identities h h0) i hi' h1).1]
    have hph := lam_times_scaled_eq_identity h h0
    have hl := h.log_sum_expansion
    unfold langlands_T_sequence_bounds.combined_left_adjustment langlands_T_sequence_bounds.combined_right_adjustment langlands_T_sequence_bounds.p
    generalize langlands_T_sequence_bounds.delta_i e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i = T at hk ⊢
    generalize langlands_T_sequence_bounds.f_i e (sequence_construction_and_weighted_identities.complement_weight t μ) (sequence_construction_and_weighted_identities.build_lattice_element lam μ) (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i = K at hk ⊢
    generalize sequence_construction_and_weighted_identities.build_lattice_element lam μ = F at hk hph ⊢
    generalize langlands_T_sequence_bounds.q e (sequence_construction_and_weighted_identities.complement_weight t μ) F (sequence_construction_and_weighted_identities.cast_om_to_real om μ) n i = Q
    generalize langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.complement_weight t μ) F (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i = X
    generalize langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e (sequence_construction_and_weighted_identities.cast_om_to_real om μ) i = Y
    linear_combination ((k : ℝ) * t) * hk - (T * F + ((Q + T + X) * (Q + T) + (Q + Y) * Q)) * hl + T * hph
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

theorem half_bilinear_identity (hw : prime_interval_and_condition_prop) (h : hypothesis_bundle_sequence_construction_and_weighted_identities t lam e S k i₀ n om) :
    cross_sum_p_adic p n (fun i μ => lam.toNNReal * (w_sequence t lam e om n i μ + sequence_x t lam e om n i μ))
        (fun i μ => lam.toNNReal * (w_sequence t lam e om n i μ + sequence_x t lam e om n i μ)) / 2 +
      cross_sum_p_adic p n (scaled_combination_measurable_bounded_integrals t lam e om n) (scaled_combination_measurable_bounded_integrals t lam e om n) / 2 =
    lam ^ 2 * (cross_sum_p_adic p n (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ)
        (fun i μ => pS t lam e om n i μ + composition_measurable_bounded_integrals t lam e om i μ) +
      cross_sum_p_adic p n (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ) (fun i μ => q_sequence t lam e om n i μ + base_error_term e om i μ)) := by
  obtain ⟨hp, hq, hx, hy⟩ := sequence_construction_and_weighted_identities.for_pS_and_helpers h
  obtain ⟨hbx, hby⟩ : decreasing_truncated_sequence_prop n (composition_measurable_bounded_integrals t lam e om) ∧ decreasing_truncated_sequence_prop n (base_error_term e om) := sequence_construction_and_weighted_identities.for_composite_functions h
  have bG : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (scaled_combination_measurable_bounded_integrals t lam e om n i) μ : ℝ)) := fun i =>
    (((measurable_bounded_measurable_bounded_integrability.comp_2 (measurable_bounded_measurable_bounded_integrability.iterative_join hp i) (measurable_bounded_measurable_bounded_integrability.iterative_join hq i)).add (measurable_bounded_measurable_bounded_integrability.iterative_join hbx i)).comp_2 (measurable_bounded_measurable_bounded_integrability.iterative_join hby i)).small_scalar_mul _ |>.measurable_bounded_implies_integrable_measurable_bounded_integrability
  have bL : ∀ i, measurable_bounded_measurable_bounded_integrals (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p
      (fun μ => lam.toNNReal * (w_sequence t lam e om n i μ + sequence_x t lam e om n i μ)) μ : ℝ)) :=
    fun i => (((measurable_bounded_measurable_bounded_integrability.iterative_join hx i).add (measurable_bounded_measurable_bounded_integrability.iterative_join hy i)).small_scalar_mul _).measurable_bounded_implies_integrable_measurable_bounded_integrability
  have integrability_bound := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hp i).add (measurable_bounded_measurable_bounded_integrability.iterative_join hbx i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  have h_integrability := fun i => ((measurable_bounded_measurable_bounded_integrability.iterative_join hq i).add (measurable_bounded_measurable_bounded_integrability.iterative_join hby i)).measurable_bounded_implies_integrable_measurable_bounded_integrability (p := p)
  unfold cross_sum_p_adic
  rw [inner_product_integral_formula_measurable_bounded_integrability bL bL, inner_product_integral_formula_measurable_bounded_integrability bG bG, inner_product_integral_formula_measurable_bounded_integrability integrability_bound integrability_bound, inner_product_integral_formula_measurable_bounded_integrability h_integrability h_integrability, div_eq_inv_mul, div_eq_inv_mul,
    rep_mul_integrable p (2 : ℝ)⁻¹, rep_mul_integrable p (2 : ℝ)⁻¹,
    integral_add_measurable_bounded ((integrability_of_product_sum bL bL).small_scalar_mul _) ((integrability_of_product_sum bG bG).small_scalar_mul _), integral_add_measurable_bounded (integrability_of_product_sum integrability_bound integrability_bound) (integrability_of_product_sum h_integrability h_integrability),
    rep_mul_integrable p (lam ^ 2)]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  by_cases hμ : μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p p
  · have h0 := measure_is_positive hw hμ
    obtain ⟨hp', hq', hxy, -⟩ := sequence_construction_and_weighted_identities.pS_and_helpers_equal_reference_quantities h h0 i
    obtain ⟨x_eq_phi_zero, h_eval_nonzero, -, -, -⟩ := hxy hi'
    simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ, NNReal.coe_add, NNReal.coe_mul]
    rw [aux_seq2_eq_lambda_times_combo h i h0, x_eq_phi_zero, h_eval_nonzero, hq', hp', unfolds_measurable_bounded_integrals_3, unfolds_measurable_bounded_integrals_4, Real.coe_toNNReal _ (lam_is_positive h).le]
    unfold langlands_T_sequence_bounds.combined_left_adjustment langlands_T_sequence_bounds.combined_right_adjustment langlands_T_sequence_bounds.p; ring
  · simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ]

end additive_combinatorics_sieve.measurable_bounded_integrals
