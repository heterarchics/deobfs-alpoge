module
public import Proofs.sieve_hypothesis_bundle
public import Proofs.weighted_function_bound
public import Proofs.tensor_solution_construction
public import Proofs.chebyshev_energy_correction
public import Proofs.step_function_evaluation
public import Proofs.omega_constraint_construction
public import Proofs.weight_predicate_preservation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.lattice_approximation_constructions

section witt_vector_bound

variable {r : ℕ}

private theorem nonneg_chebyshev_energy_correction_bounds_3 (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : 0 ≤ correction_term_lattice_approximation_constructions a b j μ := le_max_left _ _

private theorem upper_bound_chebyshev_energy_correction_bounds_3 {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : correction_term_lattice_approximation_constructions a b j μ ≤ 3 * a * b j μ := by
  unfold correction_term_lattice_approximation_constructions
  have hb : (0 : ℝ) ≤ b j μ := NNReal.coe_nonneg _
  have h1 := min_le_left (a * b j μ) μ
  have h2 := min_le_right (a * b j μ) μ
  have h3 : 0 ≤ a * b j μ := mul_nonneg ha hb
  refine max_le (by positivity) ?_
  nlinarith

private theorem max_min_expression_lipschitz_chebyshev_energy_correction_bounds {a : ℝ} (ha : 0 ≤ a) {x y : ℝ} (hxy : x ≤ y) (μ : ℝ) :
    |max 0 (6 * min (a * x) μ - 3 * a * x - 2 * μ) - max 0 (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
  have hax : a * x ≤ a * y := mul_le_mul_of_nonneg_left hxy ha
  have h_linear_map_2 : |(6 * min (a * x) μ - 3 * a * x - 2 * μ) - (6 * min (a * y) μ - 3 * a * y - 2 * μ)| ≤
      3 * a * (y - x) := by
    rw [abs_le]
    rcases min_cases (a * x) μ with ⟨h1, h_coeff_eq_5⟩ | ⟨h1, h_coeff_eq_5⟩ <;>
      rcases min_cases (a * y) μ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;> rw [h1, h2] <;> constructor <;> linarith
  calc _ = |max (6 * min (a * x) μ - 3 * a * x - 2 * μ) 0 - max (6 * min (a * y) μ - 3 * a * y - 2 * μ) 0| := by
        rw [max_comm 0, max_comm 0]
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _
    _ ≤ _ := h_linear_map_2

private theorem combined_expression_monotone {a : ℝ} (ha : 0 ≤ a) (b : ℕ → ℝ → ℝ≥0) {j j' : ℕ} {μ : ℝ} (hb : b j' μ ≤ b j μ) {ρ : ℝ}
    (hρ : |ρ| ≤ r / 2) :
    3 * a * r * (b j' μ : ℝ) / 2 + correction_term_lattice_approximation_constructions a b j' μ * ρ ≤ 3 * a * r * (b j μ : ℝ) / 2 + correction_term_lattice_approximation_constructions a b j μ * ρ := by
  have hb' : (b j' μ : ℝ) ≤ b j μ := by exact_mod_cast hb
  have h := max_min_expression_lipschitz_chebyshev_energy_correction_bounds ha hb' μ
  have hpos : 0 ≤ 3 * a * ((b j μ : ℝ) - b j' μ) := mul_nonneg (by positivity) (by linarith)
  have hm : (correction_term_lattice_approximation_constructions a b j' μ - correction_term_lattice_approximation_constructions a b j μ) * ρ ≤ 3 * a * ((b j μ : ℝ) - b j' μ) * (r / 2) := by
    calc _ ≤ |(correction_term_lattice_approximation_constructions a b j' μ - correction_term_lattice_approximation_constructions a b j μ) * ρ| := le_abs_self _
      _ = |correction_term_lattice_approximation_constructions a b j' μ - correction_term_lattice_approximation_constructions a b j μ| * |ρ| := abs_mul _ _
      _ ≤ _ := mul_le_mul h hρ (abs_nonneg _) hpos
  nlinarith

private theorem root_of_unity_bound (i : Fin (r + 1)) : |cone_evaluation_bounds.density_x r i| ≤ r / 2 := by
  unfold cone_evaluation_bounds.density_x
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.2
  rw [abs_le]
  constructor <;> linarith

end witt_vector_bound

private theorem property_upward_closed {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : additive_combinatorics_sieve.decreasing_truncated_sequence_prop m b) (hmn : m ≤ n) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun j hj => hb.2.2.2 j (hmn.trans hj)⟩

private theorem combined_decay_bound {n r : ℕ} {a : ℝ} (ha : 0 ≤ a) {b c : ℕ → ℝ → ℝ≥0} (h_lin_indep_2 : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n b)
    (imag_lower_bound : additive_combinatorics_sieve.decreasing_truncated_sequence_prop n c) (hb1 : ∀ m μ, b m μ ≤ 1) (hcf : ∀ m μ, b m μ + c (m + 1) μ ≤ c m μ) :
    all_satisfy_predicate n (tensor_entry_construction r a b c) := by
  obtain ⟨main_result_assembled_ultrametric_germ_davenport, ⟨q_expansion_image_ball, h_extra_bound_3⟩, hba, hbz⟩ := h_lin_indep_2
  obtain ⟨preservation, ⟨centralizer_extension, hBc⟩, hca, hcz⟩ := imag_lower_bound
  intro i
  refine ⟨fun m => ?_, ⟨(3 * a * (centralizer_extension + r / 2) + 6 * a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · have hb := main_result_assembled_ultrametric_germ_davenport m
    have hc := preservation m
    refine Measurable.indicator ?_ (measurableSet_Ici : MeasurableSet (Set.Ici (0.76 * a)))
    unfold correction_term_lattice_approximation_constructions
    fun_prop
  · simp only [tensor_entry_construction, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (c m μ : ℝ) ≤ centralizer_extension := by exact_mod_cast hBc m μ
      have h_eq_6 : (b m μ : ℝ) ≤ 1 := by exact_mod_cast hb1 m μ
      have corollary_Q : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have hg0 := nonneg_chebyshev_energy_correction_bounds_3 a b m μ
      have hg := upper_bound_chebyshev_energy_correction_bounds_3 ha b m μ
      have hρ := (abs_le.mp (root_of_unity_bound (r := r) i)).2
      have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      have h1 : correction_term_lattice_approximation_constructions a b m μ * cone_evaluation_bounds.density_x r i ≤ correction_term_lattice_approximation_constructions a b m μ * (r / 2) := mul_le_mul_of_nonneg_left hρ hg0
      have h2 : correction_term_lattice_approximation_constructions a b m μ * (r / 2) ≤ 3 * a * (r / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith
      have h3 : a * c m μ ≤ a * centralizer_extension := mul_le_mul_of_nonneg_left hc ha
      have h4 : a * r * b m μ ≤ a * r * 1 := mul_le_mul_of_nonneg_left h_eq_6 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ a * r := mul_nonneg ha hr
      linarith
    · exact zero_le
  · simp only [tensor_entry_construction, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have h_witness_69 : (b m μ : ℝ) + c (m + 1) μ ≤ c m μ := by exact_mod_cast hcf m μ
      have corollary_Q : (0 : ℝ) ≤ b m μ := NNReal.coe_nonneg _
      have h := combined_expression_monotone (r := r) ha b (hba m μ) (root_of_unity_bound i)
      nlinarith
    · exact le_refl _
  · funext μ
    have corollary_Q : b m μ = 0 := by simp [hbz m hm]
    have hc0 : c m μ = 0 := by simp [hcz m hm]
    have hg : correction_term_lattice_approximation_constructions a b m μ = 0 := by
      unfold correction_term_lattice_approximation_constructions
      rw [corollary_Q]
      simp only [NNReal.coe_zero, mul_zero, sub_zero]
      apply max_eq_left
      have := min_le_left (0 : ℝ) μ
      have := min_le_right (0 : ℝ) μ
      linarith
    simp only [tensor_entry_construction, Set.indicator, Pi.zero_apply]
    rw [hg, corollary_Q, hc0]
    simp

theorem main_existence_with_decay : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ} {local_embedding : Φ × Fin (r + 1) → grid_function_type},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    (∀ α j k, (local_embedding α j k : ℝ) ≤ r * ((local_embedding α j k : ℝ) - local_embedding α (j + 1) k)) →
    (∀ α j k, local_embedding α j k ≤ sieve_construction_estimates.op_a r η k₀ α.2 j k) → (∀ α j k, ¬ sieve_construction_estimates.exp_in_range_condition η k → local_embedding α j k = 0) →
    (∀ x : integral_section_main Φ β r, additive_combinatorics_sieve.decreasing_truncated_sequence_prop sc.n (weighted_function_existence.weighted_function_construction h η β r local_embedding x)) ∧
    (∀ α, all_satisfy_predicate sc.n (tensor_entry_construction (ceiling_step_count β r) (scaled_height h) ((local_embedding α).iterative_join h η) (grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding α j k) h η))) ∧
    (∀ α, all_satisfy_predicate sc.n (fun l : Fin (ceiling_step_count β r + 1) => (apply_scaled_map (β := β) h η local_embedding (α, l)).iterative_join h η)) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc local_embedding hN hR hst hle hoff
  have hrn : r ≤ sc.n := hR.r_le
  have h_theta_param_2 : ∀ α, (local_embedding α).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := fun α =>
    omega_construction_from_constraints hN (hst α) (hle α) (hoff α)
  refine ⟨fun x => ?_, fun α => ?_, fun α l => ?_⟩
  · exact chebyshev_energy_correction_bounds.scalar_mul_preserves_bound (grid_function_type.S_is (h_theta_param_2 x.1) h η) hrn _
  · have hc : grid_function_type.iterative_join (fun j k => (r : ℝ≥0) * local_embedding α j k) h η = (r : ℝ≥0) • (local_embedding α).iterative_join h η := by
      funext j μ
      simp only [grid_function_type.iterative_join, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hc]
    refine combined_decay_bound (by unfold scaled_height; linarith [hN.h_pos])
      (property_upward_closed (grid_function_type.S_is (h_theta_param_2 α) h η) hrn)
      (chebyshev_energy_correction_bounds.scalar_mul_preserves_bound (grid_function_type.S_is (h_theta_param_2 α) h η) hrn _) (fun m μ => ?_) (fun m μ => ?_)
    · simp only [grid_function_type.iterative_join]
      split_ifs
      · exact (h_theta_param_2 α).2.1 _ _
      · exact zero_le_one
    · simp only [grid_function_type.iterative_join, Pi.smul_apply, smul_eq_mul]
      split_ifs
      · have hs := hst α m (⌈Real.log (μ / h) / η⌉ - 1)
        rw [← NNReal.coe_le_coe]
        push_cast
        linarith
      · simp
  · exact property_upward_closed (grid_function_type.S_is (weight_preservation_under_construction hN (h_theta_param_2 α) (Nat.lt_succ_iff.mp l.isLt)) h η) hrn

end spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds
