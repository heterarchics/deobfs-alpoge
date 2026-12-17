module

public import Proofs.valuation_truncation_identities
public import Proofs.spectrum_truncation
public import Proofs.sieve_parameter_estimates

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.cone_sequence_polynomial_identities

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.coprime_polynomial_existence spectral_character_approximation.Filter spectral_character_approximation.Filter.admissible_data_probabilistic_independence_bounds

theorem integral_div_on_support {p : ℕ} [Fact p.Prime] (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (h_subset_support : U ⊆ open_interval_one_to_p p)
    {g : ℝ → ℝ} (hg : ∀ μ, μ ∉ U → g μ = 0) : ∫ μ, g μ ∂inverse_measure_on_Ico p = ∫ μ in U, g μ / μ := by
  have hIoo : ∀ μ ∈ U, 1 < μ ∧ μ < p := fun μ hμ => additive_combinatorics_sieve.Cone.spectrum_member_strict_bounds hW (h_subset_support hμ)
  rw [additive_combinatorics_sieve.measure_integral_transform (fun μ hμ => hIoo μ (by by_contra h; exact hμ (hg μ h)))]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    (fun μ hμ => show (0 : ℝ) < μ by linarith [(hIoo μ hμ).1]) (fun μ hμ => ?_)
  rw [hg μ hμ.2, zero_div]

theorem pairing_indicator_f_integral {p : ℕ} [Fact p.Prime] (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_support : U ⊆ open_interval_one_to_p p) (f : ℝ → ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (U.indicator 1)) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold inner_product_module_map_teichmuller
  rw [integral_div_on_support hW h_subset_support (g := fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (U.indicator 1) μ)
    (fun μ hμ => by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, h_subset_support hμ]

theorem pairing_f_indicator_integral {p : ℕ} [Fact p.Prime] (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_support : U ⊆ open_interval_one_to_p p) (f : ℝ → ℝ≥0) :
    inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (U.indicator 1)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f) = ∫ μ in U, (f μ : ℝ) / μ := by
  unfold inner_product_module_map_teichmuller
  rw [integral_div_on_support hW h_subset_support (g := fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (U.indicator 1) μ : ℝ) * additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p f μ)
    (fun μ hμ => by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, h_subset_support hμ]

theorem pairing_indicator_self_integral {p : ℕ} [Fact p.Prime] (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_support : U ⊆ open_interval_one_to_p p) : integral_single p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (U.indicator 1)) = ∫ μ in U, 1 / μ := by
  unfold integral_single
  rw [integral_div_on_support hW h_subset_support (g := fun μ => (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (U.indicator 1) μ : ℝ))
    (fun μ hμ => by simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ])]
  refine setIntegral_congr_fun hU (fun μ hμ => ?_)
  simp [additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps, hμ, h_subset_support hμ]

theorem sum_truncated_constant {m n : ℕ} (h : m ≤ n) (c : ℝ) :
    ∑ j ∈ Finset.range n, (if j < m then c else 0) = m * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hf : (Finset.range n).filter (fun j => j < m) = Finset.range m := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

theorem sum_quadratic_polynomial (r : ℕ) (a b c : ℝ) :
    ∑ i ∈ Finset.range (r + 1), (a + b * i + c * (i : ℝ) ^ 2) =
      a * (r + 1) + b * (r * (r + 1) / 2) + c * (r * (r + 1) * (2 * r + 1) / 6) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem triangular_number_shifted_real_formula (r : ℕ) : (triangular_number_shifted r : ℝ) = r * (r + 1) * (r + 2) / 6 := by
  have e1 : (r + 1) * r = (r + 1).choose 2 * 2 := by
    have := Nat.add_one_mul_choose_eq r 1
    rwa [Nat.choose_one_right] at this
  have e2 : (r + 2) * (r + 1).choose 2 = (r + 2).choose 3 * 3 := Nat.add_one_mul_choose_eq (r + 1) 2
  have h_finrank_sum_eq : ((r : ℝ) + 1) * r = ((r + 1).choose 2 : ℝ) * 2 := by exact_mod_cast e1
  have finrank_dual_sum : ((r : ℝ) + 2) * ((r + 1).choose 2 : ℝ) = ((r + 2).choose 3 : ℝ) * 3 := by exact_mod_cast e2
  have norm_inv_two_complex_le_one : ((r + 1).choose 2 : ℝ) = ((r : ℝ) + 1) * r / 2 := by linarith
  rw [norm_inv_two_complex_le_one] at finrank_dual_sum
  unfold triangular_number_shifted
  linarith

theorem cone_pairing_scaled_indicator {p : ℕ} [Fact p.Prime] (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_support : U ⊆ open_interval_one_to_p p) {r n m k : ℕ} (hm : m ≤ r) (hmn : m ≤ n) (γ : ℝ → ℝ≥0) :
    additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (k • additive_combinatorics_sieve.Cone.truncate_at_j r γ) (additive_combinatorics_sieve.sigma_reindexed_sum m U) =
      m * (k * ∫ μ in U, (γ μ : ℝ) / μ) := by
  unfold additive_combinatorics_sieve.Cone.cross_sum_p_adic
  rw [← sum_truncated_constant hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · have iterated_ratio_eq_g : j < r := lt_of_lt_of_le hj hm
    rw [if_pos hj]
    simp only [additive_combinatorics_sieve.sigma_reindexed_sum, if_pos hj, Pi.smul_apply, additive_combinatorics_sieve.Cone.truncate_at_j, if_pos iterated_ratio_eq_g]
    rw [pairing_indicator_f_integral hW hU h_subset_support, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
    simp [nsmul_eq_mul, mul_div_assoc]
  · rw [if_neg hj]
    simp [additive_combinatorics_sieve.sigma_reindexed_sum, if_neg hj, inner_product_module_map_teichmuller, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]

theorem cone_pairing_indicator_integral {p : ℕ} [Fact p.Prime] (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_support : U ⊆ open_interval_one_to_p p) {n m : ℕ} (hmn : m ≤ n) :
    additive_combinatorics_sieve.Cone.top_val p n (additive_combinatorics_sieve.sigma_reindexed_sum m U) = m * ∫ μ in U, 1 / μ := by
  unfold additive_combinatorics_sieve.Cone.top_val
  rw [← sum_truncated_constant hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [additive_combinatorics_sieve.sigma_reindexed_sum, if_pos hj]
    exact pairing_indicator_self_integral hW hU h_subset_support
  · rw [if_neg hj]
    simp [additive_combinatorics_sieve.sigma_reindexed_sum, if_neg hj, integral_single, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]

theorem sum_pairing_identity_mu {p : ℕ} [Fact p.Prime] (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_support : U ⊆ open_interval_one_to_p p) {n m : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.range n, inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (additive_combinatorics_sieve.sigma_reindexed_sum m U j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal) =
      m * ∫ μ in U, μ / μ := by
  rw [← sum_truncated_constant hmn]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases hj : j < m
  · rw [if_pos hj]
    simp only [additive_combinatorics_sieve.sigma_reindexed_sum, if_pos hj]
    rw [pairing_f_indicator_integral hW hU h_subset_support]
    refine setIntegral_congr_fun hU (fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := by linarith [(additive_combinatorics_sieve.Cone.spectrum_member_strict_bounds hW (h_subset_support hμ)).1]
    simp only [Real.coe_toNNReal _ hμ0.le]
  · rw [if_neg hj]
    simp [additive_combinatorics_sieve.sigma_reindexed_sum, if_neg hj, inner_product_module_map_teichmuller, additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps]

theorem indicator_monotone_in_index {U : Set ℝ} {m m' j j' : ℕ} (h : j < m → j' < m') (μ : ℝ) :
    additive_combinatorics_sieve.sigma_reindexed_sum m U j μ ≤ additive_combinatorics_sieve.sigma_reindexed_sum m' U j' μ := by
  unfold additive_combinatorics_sieve.sigma_reindexed_sum
  by_cases h1 : j < m
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]
    exact zero_le

theorem measure_integral_identities_for_prime_power (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) {p : ℕ} [Fact p.Prime] {r n : ℕ} (hrn : r ≤ n) {U : Set ℝ} (hU : MeasurableSet U)
    (h_subset_support : U ⊆ open_interval_one_to_p p) {γ : ℝ → ℝ≥0} (hγ : Measurable γ) :
    cone_pairing_sum p n (decreasing_scalar_cone_sequence r r γ) (decreasing_weight_vector r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) + triangular_number_shifted r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      cone_pairing_sum_reversed p n (decreasing_scalar_cone_sequence r r γ) (decreasing_weight_vector r U) =
        ((r : ℝ) * ((r : ℝ) * (r + 1) / 2) - triangular_number_shifted r) / 2 * ∫ μ in U, (γ μ : ℝ) / μ ∧
      weighted_cone_sum_cone_evaluation_bounds_3 p n (decreasing_weight_vector r U) = (triangular_number_shifted r : ℝ) * ∫ μ in U, μ / μ ∧
      cone_self_pairing_sum p n (decreasing_weight_vector r U) = (r : ℝ) * (r + 1) / 2 * ∫ μ in U, 1 / μ ∧
      all_satisfy_predicate n (decreasing_weight_vector r U) ∧ nondecreasing_with_shifted_j p (decreasing_weight_vector r U) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cone_pairing_sum
    have hi : ∀ i : Fin (r + 1), additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (decreasing_scalar_cone_sequence r r γ i) (decreasing_weight_vector r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := fun i =>
      cone_pairing_scaled_indicator hW hU h_subset_support (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hrn) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        ((r : ℝ) ^ 2 + (-2 * r) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_polynomial, triangular_number_shifted_real_formula]
    ring
  · unfold cone_pairing_sum_reversed cone_pairing_sum
    have hi : ∀ i : Fin (r + 1), additive_combinatorics_sieve.Cone.cross_sum_p_adic p n (decreasing_scalar_cone_sequence r r γ i) ((decreasing_weight_vector r U ∘ Fin.rev) i) =
        ((i : ℕ) : ℝ) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) := by
      intro i
      have hlt := i.isLt
      have h_degree_bound_28 : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = i := by rw [Fin.val_rev]; omega
      rw [Function.comp_apply]
      unfold decreasing_weight_vector
      rw [h_degree_bound_28]
      exact cone_pairing_scaled_indicator hW hU h_subset_support (by omega) (by omega) γ
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show (i : ℝ) * (((r - i : ℕ) : ℝ) * ∫ μ in U, (γ μ : ℝ) / μ) =
        (0 + (r : ℝ) * i + (-1) * (i : ℝ) ^ 2) * ∫ μ in U, (γ μ : ℝ) / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_polynomial, triangular_number_shifted_real_formula]
    ring
  · unfold weighted_cone_sum_cone_evaluation_bounds_3
    have hi : ∀ i : Fin (r + 1), density_x r i * ∑ j ∈ Finset.range n,
        inner_product_module_map_teichmuller p (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p (decreasing_weight_vector r U i j)) (additive_combinatorics_sieve.step_indicator_diff_orthogonal_pair_lattice_steps p fun μ => μ.toNNReal) =
        ((r : ℝ) / 2 - ((i : ℕ) : ℝ)) * (((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, μ / μ) := fun i =>
      congrArg (density_x r i * ·) (sum_pairing_identity_mu hW hU h_subset_support (le_trans (Nat.sub_le _ _) hrn))
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range
      (fun i : ℕ => ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ)) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r : ℝ) / 2 - (i : ℝ)) * (((r - i : ℕ) : ℝ) * ∫ μ in U, μ / μ) =
        ((r : ℝ) ^ 2 / 2 + (-3 * r / 2) * i + 1 * (i : ℝ) ^ 2) * ∫ μ in U, μ / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_polynomial, triangular_number_shifted_real_formula]
    ring
  · unfold cone_self_pairing_sum
    have hi : ∀ i : Fin (r + 1), additive_combinatorics_sieve.Cone.top_val p n (decreasing_weight_vector r U i) =
        ((r - (i : ℕ) : ℕ) : ℝ) * ∫ μ in U, 1 / μ := fun i =>
      cone_pairing_indicator_integral hW hU h_subset_support (le_trans (Nat.sub_le _ _) hrn)
    rw [Finset.sum_congr rfl (fun i _ => hi i)]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ) (r + 1)]
    rw [Finset.sum_congr rfl (fun (i : ℕ) hi => show ((r - i : ℕ) : ℝ) * ∫ μ in U, 1 / μ =
        ((r : ℝ) + (-1) * i + 0 * (i : ℝ) ^ 2) * ∫ μ in U, 1 / μ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]; ring)]
    rw [← Finset.sum_mul, sum_quadratic_polynomial]
    ring
  · exact fun i => cone_ball (le_trans (Nat.sub_le _ _) hrn) hU
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · exact indicator_monotone_in_index (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ
    · exact indicator_monotone_in_index (fun h => by simp only [Fin.val_succ, Fin.coe_castSucc] at h ⊢; omega) μ

end spectral_character_approximation.Filter.cone_sequence_polynomial_identities
