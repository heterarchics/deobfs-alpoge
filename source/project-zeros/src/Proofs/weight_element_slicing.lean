module

public import Proofs.slice_truncation_counting
public import Proofs.log_ratio_slice_monotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.weight_element_slicing

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.log_ratio_step

section multilinear_decomposition_property

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem basis_vector_as_linear_combination {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    combined_weight_element_with_hbar (n := k) f h η r h β i j μ = weight_function_sum_over_finite (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i).toNNReal * weight_function_for_triple f h η β j μ := rfl

theorem as_sum_of (t : Fin N) (j : ℕ) (μ : ℝ) :
    weight_function_sum_over_finite (n := k) f h η t j μ = ∑ k' : Fin k, grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved fun K => f t K - k') h η j μ := by
  simp [weight_function_sum_over_finite, Finset.sum_apply]

theorem monotone_in_j_weight_element_slicing_2 (g : ℤ → ℕ) {j' j : ℕ} (j_eq_j_prime : j' ≤ j) (μ : ℝ) :
    grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ ≤ grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j' μ := by
  unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num

theorem bounded_by_one_weight_element_slicing (g : ℤ → ℕ) (j : ℕ) (μ : ℝ) : grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved g) h η j μ ≤ 1 := by
  unfold grid_function_type.iterative_join grid_function_type.exists_J_prime_halved
  split_ifs <;> simp

theorem monotone_in_j_weight_element_slicing_3 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j' j : ℕ} (j_eq_j_prime : j' ≤ j) (μ : ℝ) :
    combined_weight_element_with_hbar (n := k) f h η r h β i j μ ≤ combined_weight_element_with_hbar (n := k) f h η r h β i j' μ := by
  rw [basis_vector_as_linear_combination, basis_vector_as_linear_combination, as_sum_of, as_sum_of]
  exact add_le_add (Finset.sum_le_sum fun k' _ => monotone_in_j_weight_element_slicing_2 _ j_eq_j_prime μ)
    (mul_le_mul_of_nonneg_left (monotone_in_j_weight_element_slicing_2 _ j_eq_j_prime μ) (by positivity))

theorem g_pair_nonzero (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {j : ℕ} {μ : ℝ} (kernel_nonzero_2 : combined_weight_element_with_hbar (n := k) f h η r h β i j μ ≠ 0) :
    0 < μ ∧ j < k ∧ 0 ≤ galois_action_shift h η μ ∧ (galois_action_shift h η μ + 1) * η ≤ β₀ := by
  by_cases hμ : 0 < μ
  · by_cases hj : j < f β.1 (galois_action_shift h η μ)
    · have hw := h_ball_bound_2 β.1
      have hf : f β.1 (galois_action_shift h η μ) ≠ 0 := by omega
      exact ⟨hμ, lt_of_lt_of_le hj (hw.1 _), (hw.2 _ hf).1, (hw.2 _ hf).2⟩
    · exfalso
      apply kernel_nonzero_2
      have hz : ∀ c : ℕ, ¬ j < f β.1 (galois_action_shift h η μ) - c := fun c hc => hj (lt_of_lt_of_le hc (Nat.sub_le _ _))
      rw [basis_vector_as_linear_combination, as_sum_of]
      simp only [weight_function_for_triple, slice_eq_eval_at_floor hμ, grid_function_type.exists_J_prime_halved, hz, if_false, Finset.sum_const_zero, mul_zero, add_zero]
  · exfalso
    apply kernel_nonzero_2
    rw [basis_vector_as_linear_combination, as_sum_of]
    simp [grid_function_type.iterative_join, hμ, weight_function_for_triple]

theorem scaled_weight_element_stability_bound (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {D : ℕ} (generic_point_support : η ≤ 1 / D) (j : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') (hK : galois_action_shift h η μ' = galois_action_shift h η μ) (hK0 : 0 ≤ galois_action_shift h η μ)
    (h_orthogonal_levels : (galois_action_shift h η μ + 1) * η ≤ β₀) :
    |(D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k)| ≤ 3 / 5 := by
  have transition_matrix_existence : (0 : ℝ) < k := by exact_mod_cast hk
  have homogenized_eval_eq_b_pow_D_eval_div : weight_function_sum_over_finite (n := k) f h η β.1 j μ' = weight_function_sum_over_finite (n := k) f h η β.1 j μ := by
    rw [as_sum_of, as_sum_of]
    simp only [slice_eq_eval_at_floor hμ, slice_eq_eval_at_floor hμ', hK]
  have hb_eq : weight_function_for_triple f h η β j μ' = weight_function_for_triple f h η β j μ := by
    simp only [weight_function_for_triple, slice_eq_eval_at_floor hμ, slice_eq_eval_at_floor hμ', hK]
  have corollary_Q : (0 : ℝ) ≤ (weight_function_for_triple f h η β j μ : ℝ) := NNReal.coe_nonneg _
  have hb1 : (weight_function_for_triple f h η β j μ : ℝ) ≤ 1 := by exact_mod_cast bounded_by_one_weight_element_slicing _ j μ
  have hdiff : (combined_weight_element_with_hbar (n := k) f h η r h β i j μ' : ℝ) - combined_weight_element_with_hbar (n := k) f h η r h β i j μ =
      ((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * cone_evaluation_bounds.density_x r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i).toNNReal : ℝ)) * (weight_function_for_triple f h η β j μ : ℝ) := by
    rw [basis_vector_as_linear_combination, basis_vector_as_linear_combination, homogenized_eval_eq_b_pow_D_eval_div, hb_eq]
    push_cast
    ring
  have hmem := log_ratio_step_bounds hh hη hμ
  have tau_maps_into_o := log_ratio_step_bounds hh hη hμ'
  rw [hK] at tau_maps_into_o
  have bounded_section : (0 : ℝ) ≤ (galois_action_shift h η μ : ℝ) := by exact_mod_cast hK0
  have preserves_independence : |μ' - μ| ≤ h * Real.exp ((galois_action_shift h η μ + 1) * η) - h * Real.exp (galois_action_shift h η μ * η) := by
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2, tau_maps_into_o.1, tau_maps_into_o.2]
  have h_vanishing : η ≤ β₀ := by nlinarith
  have k_eta_bound_2 : (galois_action_shift h η μ : ℝ) * η ≤ β₀ := by nlinarith
  have he1 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_pos hη] at this
    exact (le_abs_self _).trans this
  have h_exp_bound_21 : Real.exp β₀ ≤ 1 + 2 * β₀ := by
    have := Real.abs_exp_sub_one_le (x := β₀) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ β₀ by linarith)] at this
    linarith [(le_abs_self (Real.exp β₀ - 1)).trans this]
  have h_all_e_in_k2 : Real.exp (galois_action_shift h η μ * η) ≤ Real.exp β₀ := Real.exp_le_exp.2 k_eta_bound_2
  have bound_second : h * Real.exp ((galois_action_shift h η μ + 1) * η) - h * Real.exp (galois_action_shift h η μ * η) ≤
      h * (1 + 2 * β₀) * (2 * η) := by
    have hsplit : Real.exp ((galois_action_shift h η μ + 1) * η) = Real.exp (galois_action_shift h η μ * η) * Real.exp η := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have h_cc_nonzero : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    calc h * (Real.exp (galois_action_shift h η μ * η) * Real.exp η) - h * Real.exp (galois_action_shift h η μ * η)
        = h * Real.exp (galois_action_shift h η μ * η) * (Real.exp η - 1) := by ring
      _ ≤ h * (1 + 2 * β₀) * (2 * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h_all_e_in_k2.trans h_exp_bound_21) hh.le) he1 h_cc_nonzero (by nlinarith)
  have hρ : |cone_evaluation_bounds.density_x r i| ≤ (r : ℝ) / 2 := by
    unfold cone_evaluation_bounds.density_x
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have ha : |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * cone_evaluation_bounds.density_x r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i)|
      ≤ 2 / (3 * h) * |μ' - μ| * ((r : ℝ) / 2) := by
    have heq : ((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * cone_evaluation_bounds.density_x r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i)
        = -(2 / (3 * h)) * (μ' - μ) * cone_evaluation_bounds.density_x r i := by
      field_simp
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * h))]
    exact mul_le_mul_of_nonneg_left hρ (by positivity)
  have hs : |(combined_weight_element_with_hbar (n := k) f h η r h β i j μ' : ℝ) - combined_weight_element_with_hbar (n := k) f h η r h β i j μ| ≤ 34 * k * η := by
    rw [hdiff, abs_mul, abs_of_nonneg corollary_Q]
    have hmax : |((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * cone_evaluation_bounds.density_x r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i).toNNReal : ℝ))| ≤
        |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * cone_evaluation_bounds.density_x r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i)| := by
      rw [Real.coe_toNNReal', Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs _ _ _
    have complex_sign_to_zmod2 : 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((50 * (k : ℝ)) / 2) =
        100 / 3 * (1 + 2 * β₀) * (k * η) := by
      field_simp
      ring
    have h_eta_identity : 0 ≤ (k : ℝ) * η := by positivity
    calc _ ≤ |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * cone_evaluation_bounds.density_x r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * cone_evaluation_bounds.density_x r i)| * 1 :=
          mul_le_mul hmax hb1 corollary_Q (abs_nonneg _)
      _ ≤ 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((r : ℝ) / 2) := by
          rw [mul_one]
          refine ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (preserves_independence.trans bound_second) (by positivity)) (by positivity))
      _ = 100 / 3 * (1 + 2 * β₀) * (k * η) := by rw [hr]; push_cast; exact complex_sign_to_zmod2
      _ ≤ 34 * k * η := by nlinarith
  have h_val_lt_one_9 : (D : ℝ) * η ≤ 1 := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · simp [h0]
    · have hD0 : (0 : ℝ) < D := by exact_mod_cast h0
      have := (le_div_iff₀ hD0).1 generic_point_support
      linarith
  have hasFDeriv_re_of_hasDerivAt : (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) =
      (D / (64 * k)) * ((combined_weight_element_with_hbar (n := k) f h η r h β i j μ' : ℝ) - combined_weight_element_with_hbar (n := k) f h η r h β i j μ) := by ring
  rw [hasFDeriv_re_of_hasDerivAt, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) / (64 * k) * |(combined_weight_element_with_hbar (n := k) f h η r h β i j μ' : ℝ) - combined_weight_element_with_hbar (n := k) f h η r h β i j μ| ≤ (D : ℝ) / (64 * k) * (34 * k * η) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 34 / 64 * (D * η) := by field_simp
    _ ≤ 3 / 5 := by nlinarith

theorem nonzero_weight_element_index_range (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (kernel_nonzero_2 : combined_weight_element_with_hbar (n := k) f h η r h β i j μ ≠ 0) :
    j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) := by
  obtain ⟨hμ, hjk, hK0, h_orthogonal_levels⟩ := g_pair_nonzero f h_ball_bound_2 β i kernel_nonzero_2
  have hmem := log_ratio_step_bounds hh hη hμ
  have bounded_section : (0 : ℝ) ≤ (galois_action_shift h η μ : ℝ) := by exact_mod_cast hK0
  refine ⟨hjk, ?_, ?_⟩
  · have : h ≤ h * Real.exp (galois_action_shift h η μ * η) :=
      le_mul_of_one_le_right hh.le (Real.one_le_exp (by positivity))
    linarith [hmem.1]
  · exact hmem.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h_orthogonal_levels) hh.le)

theorem slice_binary_approximation (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (generic_point_support : η ≤ 1 / D) (n : ℕ) {j : ℕ} (hj : j < n) (μ : ℝ) (α : ℕ) :
    (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ = 1 ∧ (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ = 1) ∨
      (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ = 0 ∧ ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ = 0 ∨ ((α : ℝ) < (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2))) := by
  classical
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' j_eq_j_prime => slice_monotone_in_j transition_matrix_existence α (monotone_in_j_weight_element_slicing_3 f β i j_eq_j_prime μ')
  have hle : ∀ j' μ', slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  by_cases hμ : 0 < μ
  · rw [slice_eq_eval_at_floor hμ]
    simp only [grid_function_type.exists_J_prime_halved]
    by_cases hlt : j < count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n (galois_action_shift h η μ)
    · left
      refine ⟨if_pos hlt, ?_⟩
      exact (slice_index_lt_iff_all_one _ hanti hle hj _).1 hlt μ (log_ratio_step_bounds hh hη hμ).1 (log_ratio_step_bounds hh hη hμ).2
    · right
      refine ⟨if_neg hlt, ?_⟩
      by_cases hz : (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ = 0
      · exact Or.inl hz
      · right
        have hpos : (α : ℝ) < (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) := by
          by_contra hc
          apply hz
          unfold slice
          rw [Real.toNNReal_eq_zero.2 (by linarith)]
          simp
        have hsne : combined_weight_element_with_hbar (n := k) f h η r h β i j μ ≠ 0 := by
          intro h0
          rw [h0] at hpos
          simp at hpos
          linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
        obtain ⟨-, -, hK0, h_orthogonal_levels⟩ := g_pair_nonzero f h_ball_bound_2 β i hsne
        have hnot : ¬ ∀ μ', h * Real.exp (galois_action_shift h η μ * η) < μ' → μ' ≤ h * Real.exp ((galois_action_shift h η μ + 1) * η) →
            (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ' = 1 := fun cubic_diophantine_bound_for_helper_fn => hlt ((slice_index_lt_iff_all_one _ hanti hle hj _).2 cubic_diophantine_bound_for_helper_fn)
        push_neg at hnot
        obtain ⟨μ', h1, h2, hne1⟩ := hnot
        have hμ' : 0 < μ' := lt_of_le_of_lt (by positivity) h1
        have hK' : galois_action_shift h η μ' = galois_action_shift h η μ := floor_log_exp_unique hh hη h1 h2
        have hx' : (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ' : ℝ) / (64 * k) < α + 1 := by
          by_contra hc
          apply hne1
          unfold slice
          have h_coeff_eq_5 : (1 : ℝ≥0) ≤ Real.toNNReal ((D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - α) := by
            rw [← Real.toNNReal_one]
            exact Real.toNNReal_le_toNNReal (by linarith)
          exact min_eq_left h_coeff_eq_5
        have boolean_component_weight := scaled_weight_element_stability_bound f hβ₀ hh hη hr hk β i generic_point_support j hμ hμ' hK' hK0 h_orthogonal_levels
        rw [abs_le] at boolean_component_weight
        exact ⟨hpos, by linarith [boolean_component_weight.1, boolean_component_weight.2]⟩
  · right
    refine ⟨by simp [grid_function_type.iterative_join, hμ], Or.inl ?_⟩
    have hs0 : combined_weight_element_with_hbar (n := k) f h η r h β i j μ = 0 := by
      by_contra h0
      exact hμ (g_pair_nonzero f h_ball_bound_2 β i h0).1
    simp [slice, hs0]

theorem sliced_function_satisfies_property (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (generic_point_support : η ≤ 1 / D) (n : ℕ) (main_result_q_submodule_and_formal_series : k ≤ n) (α : ℕ) :
    bounded_frequency_condition_spectral_character_approximation β₀ η k (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n) := by
  classical
  have from_membership : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' j_eq_j_prime => slice_monotone_in_j transition_matrix_existence α (monotone_in_j_weight_element_slicing_3 f β i j_eq_j_prime μ')
  have hle : ∀ j' μ', slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  have house_one_le_one_house_function_and_theta_polynomials : ∀ (K : ℤ) (j : ℕ), (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) →
      (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ = 1) → j < k ∧ 0 ≤ K ∧ (K + 1) * η ≤ β₀ := by
    intro K j hP
    have hlt : h * Real.exp (K * η) < h * Real.exp ((K + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hh
    have h1 := hP _ hlt le_rfl
    have kernel_nonzero_2 : combined_weight_element_with_hbar (n := k) f h η r h β i j (h * Real.exp ((K + 1) * η)) ≠ 0 := by
      intro h0
      rw [slice, h0] at h1
      simp at h1
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    obtain ⟨-, hjk, hK0, h_orthogonal_levels⟩ := g_pair_nonzero f h_ball_bound_2 β i kernel_nonzero_2
    rw [floor_log_exp_unique hh hη hlt le_rfl] at hK0 h_orthogonal_levels
    exact ⟨hjk, hK0, h_orthogonal_levels⟩
  constructor
  · intro K
    unfold count_active_slices
    refine (Finset.card_le_card (t := Finset.range k) fun j hj => ?_).trans (Finset.card_range k).le
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact (house_one_le_one_house_function_and_theta_polynomials K j hj.2).1
  · intro K hK
    have h_norm_lower_2 : 0 < n := by omega
    have hpos : 0 < count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n K := Nat.pos_of_ne_zero hK
    have hP := (slice_index_lt_iff_all_one _ hanti hle h_norm_lower_2 K).1 hpos
    exact ⟨(house_one_le_one_house_function_and_theta_polynomials K 0 hP).2.1, (house_one_le_one_house_function_and_theta_polynomials K 0 hP).2.2⟩

theorem indicator_sum_bound_weight_element_slicing (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (j : ℕ) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  by_cases hc : j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀)
  · rw [if_pos hc, Finset.sum_boole, mul_one]
    exact_mod_cast filter_lt_lt_succ_card_le_two _ D
  · rw [if_neg hc, mul_zero]
    refine (Finset.sum_eq_zero fun α _ => if_neg fun hα => hc ?_).le
    have kernel_nonzero_2 : combined_weight_element_with_hbar (n := k) f h η r h β i j μ ≠ 0 := by
      intro h0
      have := hα.1
      rw [h0] at this
      simp at this
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    exact nonzero_weight_element_index_range f h_ball_bound_2 hh hη β i kernel_nonzero_2

theorem slice_approximation_error_bound (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (generic_point_support : η ≤ 1 / D) (n : ℕ) (main_result_q_submodule_and_formal_series : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) -
        (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ)) ^ 2 ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  refine le_trans (Finset.sum_le_sum fun α _ => ?_) (indicator_sum_bound_weight_element_slicing f h_ball_bound_2 hh hη β i D j μ)
  have hS0 : (0 : ℝ) ≤ ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
  have hS1 : ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ ≤ 1)
  rcases slice_binary_approximation f h_ball_bound_2 hβ₀ hh hη hr hk β i generic_point_support n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, if_pos h2]
    push_cast
    nlinarith

theorem sum_beta_bound (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (generic_point_support : η ≤ 1 / D) (n : ℕ) (main_result_q_submodule_and_formal_series : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) ≤
      ∑ α ∈ Finset.range D, (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) +
        2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  have log_height_bound : ∀ α, ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) ≤ (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by
    intro α
    have hS1 : ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ ≤ 1)
    have hI0 : (0 : ℝ) ≤ (if (α : ℝ) < (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rcases slice_binary_approximation f h_ball_bound_2 hβ₀ hh hη hr hk β i generic_point_support n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, if_pos h2]; push_cast; linarith
  calc ∑ α ∈ Finset.range D, ((slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) j μ : ℝ)
      ≤ ∑ α ∈ Finset.range D, ((grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0)) := Finset.sum_le_sum fun α _ => log_height_bound α
    _ = ∑ α ∈ Finset.range D, (grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (count_active_slices (slice D (64 * k) (combined_weight_element_with_hbar (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (combined_weight_element_with_hbar (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (indicator_sum_bound_weight_element_slicing f h_ball_bound_2 hh hη β i D j μ)

end multilinear_decomposition_property

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.weight_element_slicing
