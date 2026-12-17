module
public import Proofs.sieve_support_threshold
public import Proofs.grid_index_construction
public import Proofs.frequency_window_major_arc
public import Proofs.solution_transport_bounds
public import Proofs.admissible_function_sieve
public import Proofs.sieve_parity_spectral_tools
public import Proofs.exponential_weight_sum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_parameter_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.main_sieve_estimate.sieve_parity_and_spectral_tools spectral_character_approximation.main_sieve_estimate.bounded_index_compression

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}

def index_reindexing_equiv (β : ℝ) (r h₀ N₂ : ℕ) (Φ : Type) :
    (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1) ≃ (integral_section_main Φ β r × Fin N₂) × Fin (2 ^ h₀) where
  toFun a := ((((a.1.2.1, Fin.rev a.2), (grid_index_bounds.grid_index_equiv β r h₀ a.1.1).1), a.1.2.2), (grid_index_bounds.grid_index_equiv β r h₀ a.1.1).2)
  invFun x := (((grid_index_bounds.grid_index_equiv β r h₀).symm (x.1.1.2, x.2), (x.1.1.1.1, x.1.2)), Fin.rev x.1.1.1.2)
  left_inv a := by
    obtain ⟨⟨t, φ, n⟩, s⟩ := a
    simp
  right_inv x := by
    obtain ⟨⟨⟨⟨φ, i⟩, l⟩, n⟩, lv⟩ := x
    simp

theorem equiv_preserves_weighted_sum (hN : large_params_struct h η β r k₀) {h₀ N₂ : ℕ}
    (a : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    binary_threshold_indicator h₀ (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) (index_reindexing_equiv β r h₀ N₂ Φ a) =
      subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) a := by
  obtain ⟨⟨t, φ, n⟩, s⟩ := a
  show binary_threshold_indicator h₀ (compute_shifted_sequence (Φ := Φ) (β := β) (r := r) h η)
      (((φ, Fin.rev s), (grid_index_bounds.grid_index_equiv β r h₀ t).1), (grid_index_bounds.grid_index_equiv β r h₀ t).2) = _
  rw [remainder_indexing_identity hN φ (Fin.rev s) (grid_index_bounds.grid_index_equiv β r h₀ t).1 (grid_index_bounds.grid_index_equiv β r h₀ t).2]
  unfold subexponential_matrix.wrapped_shifted_frequency_grid subexponential_matrix.shifted_frequency_function grid_index_bounds.indexed_integer_sequence_from_grid
  congr 1
  funext k
  have hs := s.isLt
  simp only [Prod.mk.eta, Fin.val_rev]
  omega

theorem exp_times_eta_bounded_by_two {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 20) :
    Real.exp ((subexponential_matrix.log_threshold_exponent η : ℝ) * η) ≤ 2 := by
  have h1 : ((subexponential_matrix.log_threshold_exponent η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold subexponential_matrix.log_threshold_exponent
    exact Int.ceil_lt_add_one _
  have h2 : (subexponential_matrix.log_threshold_exponent η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right h1 hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η < 1 / (1 - η) := Real.exp_bound_div_one_sub_of_interval' hη (by linarith)
  have h4 : 1 / (1 - η) ≤ 20 / 19 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 1 - η)]
    linarith
  have h5 : Real.exp ((subexponential_matrix.log_threshold_exponent η : ℝ) * η) ≤ 1.8 * Real.exp η := by
    calc Real.exp ((subexponential_matrix.log_threshold_exponent η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.2 h2.le
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  have one_le_pow_eighteen : (1.8 : ℝ) = 9 / 5 := by norm_num
  rw [one_le_pow_eighteen] at h5
  linarith

theorem exp_step_nonneg_reindexing_and_parameter_bounds {η : ℝ} (hη : 0 < η) (k : ℤ) : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
  sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))

theorem grid_weight_nonneg_at_zero (P : grid_function_type) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₁ : ℤ) : 0 ≤ grid_function_type.wt P η m 0 k₁ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ => mul_nonneg (P _ k).2 (exp_step_nonneg_reindexing_and_parameter_bounds hη k)

theorem wt_bounded_by_m {P : grid_function_type} (hP : ∀ j k, P j k ≤ 1) {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1 / 20) (m : ℕ) :
    grid_function_type.wt P η m 0 (subexponential_matrix.log_threshold_exponent η) ≤ m := by
  have hK : (0 : ℤ) ≤ subexponential_matrix.log_threshold_exponent η := by
    unfold subexponential_matrix.log_threshold_exponent
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 : grid_function_type.wt P η m 0 (subexponential_matrix.log_threshold_exponent η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (subexponential_matrix.log_threshold_exponent η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold grid_function_type.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (exp_step_nonneg_reindexing_and_parameter_bounds hη k) h'
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition.telescoping_exp_sum_exponential_weight_telescoping η _ hK] at h1
  have h2 := exp_times_eta_bounded_by_two hη eta_le_one
  nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    (by linarith : (0 : ℝ) ≤ 2 - Real.exp ((subexponential_matrix.log_threshold_exponent η : ℝ) * η))]

theorem nonempty_transfer_via_equiv (hN : large_params_struct h η β r k₀) {h₀ N₂ e : ℕ} {D R o ε : ℝ}
    (s : approximation_data_admissible_function_sieve w sc h η (binary_threshold_indicator h₀ fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) (fun _ => 2 ^ e) D R o ε) :
    Nonempty (approximation_data_admissible_function_sieve w sc h η (subexponential_matrix.wrapped_shifted_frequency_grid r fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1)
      (fun _ => 2 ^ e) D R o ε) := by
  obtain ⟨s', -⟩ := transport_across_equiv_bounded_index_compression (index_reindexing_equiv β r h₀ N₂ Φ) s
  obtain ⟨s'', -⟩ := approximation_data_admissible_function_sieve.eq_subst_admissible_function_sieve (funext fun a => equiv_preserves_weighted_sum hN a) s'
  exact ⟨s''⟩

theorem wt_properties_under_equiv (hN : large_params_struct h η β r k₀) {h₀ N₂ : ℕ} (α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1)) :
    (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α).valid_encoding_structure_conditional_midpoint_protocol r 0
        (subexponential_matrix.log_threshold_exponent η) ∧
      0 ≤ grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0
        (subexponential_matrix.log_threshold_exponent η) ∧
      grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0
        (subexponential_matrix.log_threshold_exponent η) ≤ r := by
  have hη := hN.h_eta_pos_4
  have eta_le_one : η ≤ 1 / 20 := by
    have := hN.eta_bound_7
    have := hN.beta_bound_4
    linarith
  have h_theta_param_2 : (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α).valid_encoding_structure_conditional_midpoint_protocol r 0
      (subexponential_matrix.log_threshold_exponent η) := by
    have h := product_fin_variant h₀ (P := fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1)
      (fun p => remainder_poly_coefficient_bound hN p.1) (index_reindexing_equiv β r h₀ N₂ Φ α)
    rwa [equiv_preserves_weighted_sum hN α] at h
  exact ⟨h_theta_param_2, grid_weight_nonneg_at_zero _ hη r _, wt_bounded_by_m h_theta_param_2.2.1 hη eta_le_one r⟩

theorem sum_bound_via_reindexing_reindexing_and_parameter_bounds (hN : large_params_struct h η β r k₀) {h₀ N₂ : ℕ} :
    (2 : ℝ) ^ h₀ * ∑ p : integral_section_main Φ β r × Fin N₂, grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η) ≤
      ∑ α : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
          grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) α) η r 0
            (subexponential_matrix.log_threshold_exponent η) +
        r * Fintype.card (integral_section_main Φ β r × Fin N₂) := by
  have hη := hN.h_eta_pos_4
  have eta_le_one : η ≤ 1 / 20 := by
    have := hN.eta_bound_7
    have := hN.beta_bound_4
    linarith
  have hK : (0 : ℤ) ≤ subexponential_matrix.log_threshold_exponent η := by
    unfold subexponential_matrix.log_threshold_exponent
    exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have hE := exp_times_eta_bounded_by_two hη eta_le_one
  have result_x : ∀ p : integral_section_main Φ β r × Fin N₂, (compute_shifted_sequence (β := β) h η p.1).valid_encoding_structure_conditional_midpoint_protocol r 0 (subexponential_matrix.log_threshold_exponent η) :=
    fun p => remainder_poly_coefficient_bound hN p.1
  have hP1 : ∀ p : integral_section_main Φ β r × Fin N₂, ∀ j k, compute_shifted_sequence (β := β) h η p.1 j k ≤ 1 := fun p => (result_x p).2.1
  have reduce_polynomial_identity_to_S : ∀ p : integral_section_main Φ β r × Fin N₂, (2 : ℝ) ^ h₀ * grid_function_type.wt (compute_shifted_sequence (β := β) h η p.1) η r 0 (subexponential_matrix.log_threshold_exponent η) ≤
      ∑ l : Fin (2 ^ h₀), grid_function_type.wt (binary_threshold_indicator h₀ (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) (p, l)) η r 0
        (subexponential_matrix.log_threshold_exponent η) + r := by
    intro p
    have h1 := wt_sum_eq_scaled_wt h₀ (m := r) (k₀ := 0) (k₁ := subexponential_matrix.log_threshold_exponent η)
      (P := fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) hP1 η p
    have h2 := wt_difference_bound h₀ (P := fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1)
      result_x hη.le hK p
    simp only [Int.cast_zero, zero_mul, Real.exp_zero] at h2
    try dsimp only at h1 h2
    have h3 := mul_le_mul_of_nonneg_left (by linarith : Real.exp ((subexponential_matrix.log_threshold_exponent η : ℝ) * η) - 1 ≤ 1)
      (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
    linarith
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) => reduce_polynomial_identity_to_S p
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have e1 : ∑ x : (integral_section_main Φ β r × Fin N₂) × Fin (2 ^ h₀),
        grid_function_type.wt (binary_threshold_indicator h₀ (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) x) η r 0 (subexponential_matrix.log_threshold_exponent η) =
      ∑ p : integral_section_main Φ β r × Fin N₂, ∑ l : Fin (2 ^ h₀),
        grid_function_type.wt (binary_threshold_indicator h₀ (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) (p, l)) η r 0 (subexponential_matrix.log_threshold_exponent η) :=
    Fintype.sum_prod_type _
  have e2 : ∑ a : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        grid_function_type.wt (binary_threshold_indicator h₀ (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) (index_reindexing_equiv β r h₀ N₂ Φ a)) η r 0
          (subexponential_matrix.log_threshold_exponent η) =
      ∑ x : (integral_section_main Φ β r × Fin N₂) × Fin (2 ^ h₀),
        grid_function_type.wt (binary_threshold_indicator h₀ (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) x) η r 0 (subexponential_matrix.log_threshold_exponent η) :=
    Equiv.sum_comp (index_reindexing_equiv β r h₀ N₂ Φ)
      (fun x => grid_function_type.wt (binary_threshold_indicator h₀ (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) x) η r 0 (subexponential_matrix.log_threshold_exponent η))
  have eval_rename_sum_inr_eq_aeval_map : ∑ a : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        grid_function_type.wt (binary_threshold_indicator h₀ (fun p : integral_section_main Φ β r × Fin N₂ => compute_shifted_sequence (β := β) h η p.1) (index_reindexing_equiv β r h₀ N₂ Φ a)) η r 0
          (subexponential_matrix.log_threshold_exponent η) =
      ∑ a : (Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂)) × Fin (r + 1),
        grid_function_type.wt (subexponential_matrix.wrapped_shifted_frequency_grid r (fun t : Fin (grid_index_bounds.grid_size β r h₀) × (Φ × Fin N₂) => grid_index_bounds.indexed_integer_sequence_from_grid η β r h₀ t.1) a) η r 0
          (subexponential_matrix.log_threshold_exponent η) :=
    Finset.sum_congr rfl fun a _ => by rw [equiv_preserves_weighted_sum hN a]
  linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.reindexing_and_parameter_bounds
