module
public import Proofs.measure_cone_integral_bounds
public import Proofs.telescoping_sum_cone
public import Proofs.cone_integral_error_bound
public import Proofs.cone_integral_inequality_2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem entropy_additivity_entropy_bilinear_form_identities (hW : prime_interval_and_condition_prop) {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {cross_coefficient_bilinear_form derivation_wronskian_galois_invariance germ_at_zero : ℝ} (hbf : ∀ μ ∈ open_interval_one_to_p p, (f μ : ℝ) ≤ cross_coefficient_bilinear_form) (hbg : ∀ μ ∈ open_interval_one_to_p p, (g μ : ℝ) ≤ derivation_wronskian_galois_invariance)
    (b_is_homogeneous : ∀ μ, (h μ : ℝ) ≤ germ_at_zero) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f + g)) h = inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) h + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g) h := by
  have h_support_measurable : MeasurableSet (open_interval_one_to_p p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hint : ∀ {u : ℝ → ℝ≥0} {transcendence_valuation_approximation : ℝ}, Measurable u → (∀ μ ∈ open_interval_one_to_p p, (u μ : ℝ) ≤ transcendence_valuation_approximation) →
      Integrable (fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p u μ : ℝ) * h μ) (inverse_measure_on_Ico p) := by
    intro u transcendence_valuation_approximation hu hbu
    refine bounded_measurable_integrable_cone ((hu.indicator h_support_measurable).coe_nnreal_real.mul hh.coe_nnreal_real) (max transcendence_valuation_approximation 0 * germ_at_zero)
      fun μ => ?_
    rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
    have h1 : (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p u μ : ℝ) ≤ max transcendence_valuation_approximation 0 := by
      by_cases hμ : μ ∈ open_interval_one_to_p p
      · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
        exact (hbu μ hμ).trans (le_max_left _ _)
      · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, NNReal.coe_zero]
        exact le_max_right _ _
    exact mul_le_mul h1 (b_is_homogeneous μ) (NNReal.coe_nonneg _) (le_max_right _ _)
  have h_k_g_snd : additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (f + g) = additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f + additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p g := Set.indicator_add' _ _ _
  unfold inner_product_module_map_teichmuller
  rw [h_k_g_snd]
  simp only [Pi.add_apply, NNReal.coe_add, add_mul]
  exact integral_add (hint hf hbf) (hint hg hbg)

theorem main_inequality_bound_cone_partition_and_integral_bounds (hW : prime_interval_and_condition_prop) (hA : decreasing_truncated_sequence_prop n A) (hC : decreasing_truncated_sequence_prop n C)
    (hAC : ∀ m, ∀ μ ∈ open_interval_one_to_p p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {integral_element_in_integral_closure_valuation_integral_closure : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ integral_element_in_integral_closure_valuation_integral_closure)
    {J : Type} [Fintype J] {vec_to_int : J → ℕ → ℝ → ℝ≥0} {h_linear_comb : ℝ≥0} (h_bound_cj : ∀ j m μ, vec_to_int j m μ ≤ h_linear_comb)
    {ρ : J → ℕ → ℝ → ℝ≥0} (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ open_interval_one_to_p p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ}
    (h_delta_prime_bound : 0 ≤ δ') {U : ι → Set ℝ} (hU : good_partition_def p δ' (cone_indicator_function p n A C ρ) U) (j : J)
    {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (hc : decreasing_truncated_sequence_prop n (vec_to_int j)) {ε δ : ℝ} (hε0 : 0 ≤ ε) (epsilon_minus_one_mem : ε ≤ 1)
    (h_sum_bound_3 : δ' * (n * (h_linear_comb * p * (inverse_measure_on_Ico p).real Set.univ +
      ((1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure * p) + (2 * n + 3) * integral_element_in_integral_closure_valuation_integral_closure * p ^ 2) * (inverse_measure_on_Ico p).real Set.univ)) ≤ δ) :
    cross_sum_p_adic p n (a + vec_to_int j) C +
        ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j m + ρ j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ρ j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) ≤
      cross_sum_p_adic p n (a + vec_to_int j) (corrected_coefficient_def n U A C) +
        ∑ q ∈ Finset.range n ×ˢ Finset.univ, (infimum_ratio_def n U A C q.1 q.2 : ℝ) *
          (cross_sum_p_adic p n (a + vec_to_int j) (truncate_at_j q.1 (combined_subspace (U q.2))) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j q.1)) (combined_subspace (U q.2)) +
            ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * integral_single p (combined_subspace (U q.2)) *
              (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) + δ := by
  have hb := add_sequence_properties_and_bounds_2 ha hc
  rw [telescoping_sum_decomposition_cone_partition_and_integral_bounds hW hA hC hAC hU hb]
  have h_support_measurable : MeasurableSet (open_interval_one_to_p p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hsplit : ∀ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j m + ρ j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) =
      inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ρ j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) := by
    intro m _
    refine entropy_additivity_entropy_bilinear_form_identities hW (hc.1 m) (hρ j m).1 (((hA.1 m).sub (hC.1 m)).indicator h_support_measurable) (cross_coefficient_bilinear_form := h_linear_comb) (derivation_wronskian_galois_invariance := p)
      (germ_at_zero := integral_element_in_integral_closure_valuation_integral_closure) (fun μ _ => by exact_mod_cast h_bound_cj j m μ)
      (fun μ hμ => by
        rw [hW.1 p] at hμ
        exact ((hρ j m).2 μ (by rw [hW.1 p]; exact hμ)).trans hμ.2.le) fun μ => ?_
    by_cases hμ : μ ∈ open_interval_one_to_p p
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_mem hμ]
      exact_mod_cast tsub_le_self.trans (hBA m μ)
    · simp only [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact NNReal.coe_nonneg _
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have sieve_nonzero_cond : ∀ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) ≤
      ∑ i, (infimum_ratio_def n U A C m i : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j m)) (combined_subspace (U i)) +
        δ' * (h_linear_comb * p * (inverse_measure_on_Ico p).real Set.univ) := fun m hm =>
    integral_bound_with_cone_error hW hA hC hAC h_delta_prime_bound hU (Finset.mem_range.1 hm) (hc.1 m) (h_bound_cj j m)
  have h_preservation_2 : ∀ m ∈ Finset.range n, (1 - 4 * n * ε) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ρ j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) ≤
      ∑ i, (infimum_ratio_def n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * integral_single p (combined_subspace (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure * p) + (2 * n + 3) * integral_element_in_integral_closure_valuation_integral_closure * p ^ 2) * (inverse_measure_on_Ico p).real Set.univ) :=
    fun m hm => cone_integral_inequality_cone_partition_and_integral_bounds hW hA hC hAC hBA hρ h_delta_prime_bound hU (Finset.mem_range.1 hm) j hε0 epsilon_minus_one_mem
  have s1 := Finset.sum_le_sum sieve_nonzero_cond
  have s2 := Finset.sum_le_sum h_preservation_2
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at s1 s2
  rw [← Finset.mul_sum] at s2
  have e1 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (infimum_ratio_def n U A C q.1 q.2 : ℝ) *
        (cross_sum_p_adic p n (a + vec_to_int j) (truncate_at_j q.1 (combined_subspace (U q.2))) + inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j q.1)) (combined_subspace (U q.2)) +
          ((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * integral_single p (combined_subspace (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (infimum_ratio_def n U A C q.1 q.2 : ℝ) * cross_sum_p_adic p n (a + vec_to_int j) (truncate_at_j q.1 (combined_subspace (U q.2))) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (infimum_ratio_def n U A C q.1 q.2 : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j q.1)) (combined_subspace (U q.2)) +
        ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (infimum_ratio_def n U A C q.1 q.2 : ℝ) *
          (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * integral_single p (combined_subspace (U q.2)) *
            (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have e2 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        (infimum_ratio_def n U A C q.1 q.2 : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j q.1)) (combined_subspace (U q.2)) =
      ∑ m ∈ Finset.range n, ∑ i, (infimum_ratio_def n U A C m i : ℝ) * inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (vec_to_int j m)) (combined_subspace (U i)) :=
    Finset.sum_product _ _ _
  have eval_rename_sum_inr_eq_aeval_map : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (infimum_ratio_def n U A C q.1 q.2 : ℝ) *
        (((⨅ μ : U q.2, ρ j q.1 μ : ℝ≥0) : ℝ) * integral_single p (combined_subspace (U q.2)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      ∑ m ∈ Finset.range n, ∑ i, (infimum_ratio_def n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) *
          integral_single p (combined_subspace (U i)) * (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) :=
    Finset.sum_product _ _ _
  have bounded_rational_projection_from_linear_map : (1 - 4 * n * ε) * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ρ j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) =
      ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ρ j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) -
        4 * n * ε * ∑ m ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (ρ j m)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (A m - C m)) := by ring
  have bounded_height_and_index_main_implication : (n : ℝ) * (δ' * (h_linear_comb * p * (inverse_measure_on_Ico p).real Set.univ)) +
      n * (δ' * (((1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure * p) + (2 * n + 3) * integral_element_in_integral_closure_valuation_integral_closure * p ^ 2) * (inverse_measure_on_Ico p).real Set.univ)) =
      δ' * (n * (h_linear_comb * p * (inverse_measure_on_Ico p).real Set.univ +
        ((1 + 4 * n) * (p ^ 2 + integral_element_in_integral_closure_valuation_integral_closure * p) + (2 * n + 3) * integral_element_in_integral_closure_valuation_integral_closure * p ^ 2) * (inverse_measure_on_Ico p).real Set.univ)) := by ring
  rw [e1, e2, eval_rename_sum_inr_eq_aeval_map]
  linarith

end additive_combinatorics_sieve.Cone.cone_partition_and_integral_bounds
