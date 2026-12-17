module

public import Proofs.scaled_box_rescaling
public import Proofs.approximation_transfer_2
public import Proofs.integral_operator_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.transport_and_filter_properties

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem commute_with_transform (P : grid_function_type) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) (h η : ℝ) :
    grid_function_type.iterative_join (fun j k => f (P j k)) h η = fun j μ => f (P.iterative_join h η j μ) := by
  funext j μ
  unfold grid_function_type.iterative_join
  split_ifs <;> simp [hf]

theorem monotone_map_preserves_property_monotone_map_inequalities {P : grid_function_type} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.valid_encoding_structure_conditional_midpoint_protocol m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : grid_function_type.valid_encoding_structure_conditional_midpoint_protocol (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k kernel_nonzero_2 => h4 j k ?_⟩
  intro h0
  apply kernel_nonzero_2
  simp [h0, hf]

theorem log_threshold_bound (r : ℕ) (hr : 1 ≤ r) {η : ℝ} (hη : 0 < η) {k₀ : ℤ} (hk₀ : k₀ ≤ 0) (i : ℕ) :
    (exponential_decay_weight r η k₀ i).valid_encoding_structure_conditional_midpoint_protocol r k₀ ⌈Real.log 2 / η⌉ := by
  have hK : (0 : ℤ) < ⌈Real.log 2 / η⌉ := Int.ceil_pos.mpr (div_pos (Real.log_pos one_lt_two) hη)
  have hr0 : (0 : ℝ≥0) < 5 * (r : ℝ≥0) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [exponential_decay_weight]
    split_ifs with from_membership transfer_prop_a hj hj'
    · gcongr
    · exact le_rfl
    · omega
    · exact zero_le_one
    · exact le_rfl
    · exact le_rfl
  · intro j k
    simp only [exponential_decay_weight]
    split_ifs
    · rw [div_le_one hr0]
      have : r - (i + j) ≤ 5 * r := by omega
      exact_mod_cast this
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  · intro j k hj
    simp only [exponential_decay_weight]
    have : r - (i + j) = 0 := by omega
    split_ifs with from_membership transfer_prop_a hj'
    · simp [this]
    · omega
    · rfl
    · rfl
  · intro j k kernel_nonzero_2
    by_contra hk
    apply kernel_nonzero_2
    simp only [exponential_decay_weight]
    rw [if_neg (by omega), if_neg (by omega)]

def transport_along_function_equality {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : structure_with_cell_distance_bound w sc q F) : structure_with_cell_distance_bound w sc q G :=
  e ▸ ζ

theorem transport_preserves_underlying_data {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    (ζ : structure_with_cell_distance_bound w sc q F) : (transport_along_function_equality e ζ).toapproximation_data_field_sieve_construction = ζ.toapproximation_data_field_sieve_construction := by
  subst e
  rfl

theorem congr_preserves_property_under_eq {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {q : ℕ} [NeZero q] {F G : ℕ → ℝ → ℝ≥0} (e : F = G)
    {ζ : structure_with_cell_distance_bound w sc q F} (hζ : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) : zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (transport_along_function_equality e ζ) := by
  subst e
  exact hζ

theorem smul_pair_proximity {w : main_construction_data_additive_combinatorics_sieve} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) {F G : ∀ α, approximation_data_field_sieve_construction w (Γ α)} {e : σ → ℝ} (h : ∀ α, corner_distance_structure (approximation_data_field_sieve_construction.smul c (F α)) (G α) (e α)) :
    corner_distance_structure (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x F)) (approximation_data_field_sieve_construction.iInf_mem_x G) (Real.sqrt (∑ α, e α ^ 2)) := by
  intro X hX
  have h2 := corner_distance_structure.iInf_mem_x h X hX
  change dist (approximation_data_field_sieve_construction.max_of_equivariance_maps (fun α => approximation_data_field_sieve_construction.smul c (F α)) X) (approximation_data_field_sieve_construction.max_of_equivariance_maps G X) ≤ _ at h2
  change dist (c • approximation_data_field_sieve_construction.max_of_equivariance_maps F X) (approximation_data_field_sieve_construction.max_of_equivariance_maps G X) ≤ _
  unfold approximation_data_field_sieve_construction.max_of_equivariance_maps at h2 ⊢
  rw [spectral_character_approximation.zmod_equidistribution_main.scalar_sum_integral_bounds.scalar_mul_sum_commutes]
  exact h2

theorem sqrt_sum_const {σ : Type} [Fintype σ] {e : ℝ} (he : 0 ≤ e) :
    Real.sqrt (∑ _α : σ, e ^ 2) = e * Real.sqrt (Fintype.card σ) := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he,
    mul_comm]

theorem add_zero_left_identity_Y {w : main_construction_data_additive_combinatorics_sieve} {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) (X : product_finite_type → Γ) :
    (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle 0) y).Y X = y.Y X := by
  simp [matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, approximation_data_field_sieve_construction.scaled_cycle]

end spectral_character_approximation.sieve_construction_estimates.main_existence_framework_2.transport_and_filter_properties
