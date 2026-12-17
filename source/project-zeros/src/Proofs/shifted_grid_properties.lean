module

public import Proofs.sieve_cone_construction
public import Proofs.slice_truncation_counting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates.shifted_grid_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

theorem measurable_of_shifted_grid_properties (P : grid_function_type) (h η : ℝ) (j : ℕ) : Measurable (grid_function_type.iterative_join P h η j) := by
  unfold grid_function_type.iterative_join
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

theorem bounded_by_one_shifted_grid_properties (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ ≤ 1 := by
  unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs <;> simp

theorem monotone_decreasing_in_j_shifted_grid_properties (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η (j + 1) μ ≤ grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ := by
  unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs <;> first | omega | simp

theorem vanishes_when_bounded (g : ℤ → ℕ) (h η : ℝ) {j : ℕ} (hj : ∀ t, g t ≤ j) (μ : ℝ) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ = 0 := by
  unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs with h1 h2
  · exact absurd h2 (not_lt.2 (hj _))
  · rfl
  · rfl

theorem as_sum_of {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    weight_function_sum_over_finite (n := n) f h η t j μ = ∑ k' : Fin n, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f t k - k') h η j μ := by
  simp [weight_function_sum_over_finite, Finset.sum_apply]

theorem per_index_weight_bound {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    weight_function_sum_over_finite (n := n) f h η t j μ ≤ n := by
  rw [as_sum_of]
  calc ∑ k' : Fin n, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun k => f t k - k') h η j μ
      ≤ ∑ card_sum_eq : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => bounded_by_one_shifted_grid_properties _ _ _ _ _
    _ = n := by simp

theorem nonzero_implies_mu_bounds {N n M k : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (β : Fin N × Fin n × Fin M) (h_ball_bound_2 : bounded_frequency_condition_spectral_character_approximation β₀ η k (f β.1)) (hβ₀ : β₀ ≤ 1 / 100) (j : ℕ) (μ : ℝ)
    (kernel_nonzero_2 : weight_function_for_triple f h η β j μ ≠ 0) : 0 < μ ∧ μ ≤ 3 * h := by
  unfold weight_function_for_triple grid_function_type.iterative_join grid_function_type.exists_J_prime_halved at kernel_nonzero_2
  split_ifs at kernel_nonzero_2 with hμ hj
  · refine ⟨hμ, ?_⟩
    have hft : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
      dsimp only at hj
      omega
    have h1 := (h_ball_bound_2.2 _ hft).2
    have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
      have := Int.le_ceil (Real.log (μ / h) / η)
      push_cast
      linarith
    have h3 : Real.log (μ / h) ≤ 1 / 100 := by
      rw [div_le_iff₀ hη] at h2
      linarith
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hμ hh)
    rw [inv_div] at h4
    have reduction_coordinate_height_dichotomy : 99 / 100 ≤ h / μ := by linarith
    rw [le_div_iff₀ hμ] at reduction_coordinate_height_dichotomy
    linarith
  · simp at kernel_nonzero_2
  · simp at kernel_nonzero_2

theorem nnreal_cast_bound (r : ℕ) (i : Fin (r + 1)) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (obtain_component : μ ≤ 3 * h) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * spectral_character_approximation.cone_evaluation_bounds.density_x r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hc1 : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ 2 * μ / (3 * h) := by positivity
  unfold spectral_character_approximation.cone_evaluation_bounds.density_x
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc0) (sub_nonneg.2 kernel_preservation_bounded_height_polynomials_and_eigenform_exi),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hi)]

theorem and_bound_for {ω : prime_weight_structure} {n k N M r : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop)
    (hw : parameter_conditions ω n k f β₀ h η) (hk : 1 ≤ k) (hr : r = 50 * k) {P : Nat.Primes} (hP : P ∈ ω.S)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) :
    decreasing_truncated_sequence_prop n (combined_weight_element_with_hbar (n := k) f h η r h β i) ∧ ∀ m μ, (combined_weight_element_with_hbar (n := k) f h η r h β i m μ : ℝ) ≤ 51 * k := by
  obtain ⟨hh, hη, -, main_result_q_submodule_and_formal_series, h_ball_bound_2, hβ₀, -, -⟩ := hw
  have hb1 : ∀ j μ, weight_function_for_triple f h η β j μ ≤ 1 := fun j μ => bounded_by_one_shifted_grid_properties _ _ _ _ _
  have hbound : ∀ m μ, combined_weight_element_with_hbar (n := k) f h η r h β i m μ ≤ ((51 * k : ℕ) : ℝ≥0) := by
    intro m μ
    unfold combined_weight_element_with_hbar weight_function_adjusted
    have hc := per_index_weight_bound (n := k) f h η β.1 m μ
    have hcb : ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * spectral_character_approximation.cone_evaluation_bounds.density_x r i).toNNReal * weight_function_for_triple f h η β m μ ≤
        (r : ℝ≥0) := by
      by_cases hz : weight_function_for_triple f h η β m μ = 0
      · simp [hz]
      · obtain ⟨hμ, obtain_component⟩ := nonzero_implies_mu_bounds hh hη β (h_ball_bound_2 β.1) hβ₀ m μ hz
        calc _ ≤ (r : ℝ≥0) * 1 := mul_le_mul' (nnreal_cast_bound r i hh hμ obtain_component) (hb1 m μ)
          _ = r := mul_one _
    calc _ ≤ (k : ℝ≥0) + (r : ℝ≥0) := add_le_add hc hcb
      _ = ((51 * k : ℕ) : ℝ≥0) := by rw [hr]; push_cast; ring
  refine ⟨⟨fun m => ?_, ⟨_, hbound⟩, fun m μ => ?_, fun m hm => ?_⟩, fun m μ => ?_⟩
  · unfold combined_weight_element_with_hbar weight_function_adjusted
    have preservation : Measurable (weight_function_sum_over_finite (n := k) f h η β.1 m) := by
      have : weight_function_sum_over_finite (n := k) f h η β.1 m =
          fun μ => ∑ k' : Fin k, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun t => f β.1 t - k') h η m μ := by
        funext μ
        exact as_sum_of _ _ _ _ _ _
      rw [this]
      exact Finset.measurable_sum _ fun _ _ => measurable_of_shifted_grid_properties _ _ _ _
    have main_result_assembled_ultrametric_germ_davenport : Measurable (weight_function_for_triple f h η β m) := measurable_of_shifted_grid_properties _ _ _ _
    have co_intertwining : Measurable fun μ : ℝ =>
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * spectral_character_approximation.cone_evaluation_bounds.density_x r i).toNNReal :=
      (measurable_const.add ((measurable_const.sub
        ((measurable_const.mul measurable_id).div_const _)).mul_const _)).real_toNNReal
    exact preservation.add (co_intertwining.mul main_result_assembled_ultrametric_germ_davenport)
  · unfold combined_weight_element_with_hbar weight_function_adjusted
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (monotone_decreasing_in_j_shifted_grid_properties _ _ _ _ _) (zero_le))
    rw [as_sum_of, as_sum_of]
    exact Finset.sum_le_sum fun _ _ => monotone_decreasing_in_j_shifted_grid_properties _ _ _ _ _
  · funext μ
    unfold combined_weight_element_with_hbar weight_function_adjusted
    have hz : ∀ c : ℕ, ∀ t, f β.1 t - c ≤ m := fun c t =>
      le_trans (Nat.sub_le _ _) (le_trans ((h_ball_bound_2 β.1).1 t) (le_trans main_result_q_submodule_and_formal_series hm))
    have corollary_Q : weight_function_for_triple f h η β m μ = 0 := vanishes_when_bounded _ _ _ (hz _) _
    have hc0 : weight_function_sum_over_finite (n := k) f h η β.1 m μ = 0 := by
      rw [as_sum_of]
      exact Finset.sum_eq_zero fun c _ => vanishes_when_bounded _ _ _ (hz c) _
    simp [corollary_Q, hc0]
  · have := hbound m μ
    have h' : (combined_weight_element_with_hbar (n := k) f h η r h β i m μ : ℝ) ≤ ((51 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'

theorem slice_preserves_property_and_bounded {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : decreasing_truncated_sequence_prop n a) (D : ℕ) {Θ : ℝ} (hΘ : 0 < Θ) (α : ℕ) :
    decreasing_truncated_sequence_prop n (slice D Θ a α) ∧ ∀ m μ, slice D Θ a α m μ ≤ 1 := by
  obtain ⟨hm, -, hanti, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := ha
  have hle : ∀ m μ, slice D Θ a α m μ ≤ 1 := fun m μ => min_le_left _ _
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm' => ?_⟩, hle⟩
  · unfold slice
    exact measurable_const.min
      (((measurable_const.mul (hm m).coe_nnreal_real).div_const Θ).sub_const _).real_toNNReal
  · unfold slice
    refine min_le_min_left _ (Real.toNNReal_le_toNNReal ?_)
    have h1 : (a (m + 1) μ : ℝ) ≤ a m μ := by exact_mod_cast hanti m μ
    have h2 : (D : ℝ) * a (m + 1) μ ≤ D * a m μ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 := div_le_div_of_nonneg_right h2 hΘ.le
    linarith
  · funext μ
    simp [slice, house_zero_eq_zero_house_function_and_theta_polynomials m hm']

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.main_sieve_estimates.shifted_grid_properties
