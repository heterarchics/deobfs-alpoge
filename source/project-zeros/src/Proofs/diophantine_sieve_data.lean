module

public import Proofs.weight_sieve_construction
public import Proofs.step_count_height_bounds
public import Proofs.sieve_lift_combination
public import Proofs.predicate_monotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

structure partial_rref_form (ce c C₀ : ℕ) (B x witt_vector_root_data Θ : ℝ) (sc : sieve_parameter_context) (h η : ℝ) (M : ℕ) : Prop where
  transcendental_adjoin_dedekind_finite : sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h
  step : sieve_construction_estimates.threshold_conditions c Θ sc h η M
  h_lower_bound_31 : 100 ≤ witt_vector_root_data
  w_le_theta : witt_vector_root_data ≤ Θ
  h_eta_pos_4 : 0 < η
  eta_bound_7 : η ≤ witt_vector_root_data ^ (-(C₀ : ℝ))
  param_b_n_k_product : sc.n * Real.log sc.Y ≤ witt_vector_root_data
  hT : Real.log (h * sc.T) ≤ witt_vector_root_data
  log_bound_31 : c * Real.log (h * sc.T) ≤ sc.n

theorem partial_rref_form.mono {ce c c' C₀ C₀' : ℕ} {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x)
    (hc : c' ≤ c) (hC : C₀' ≤ C₀) (hM : M' ≤ M) (s : partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η M) :
    partial_rref_form ce c' C₀' B x witt_vector_root_data Θ sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have h_diff_in_ideal_2 : (1 : ℝ) ≤ witt_vector_root_data := le_trans (by norm_num) s.h_lower_bound_31
  refine ⟨grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx hc s.transcendental_adjoin_dedekind_finite, { s.step with
      pow_le := (pow_le_pow_right₀ hΘ hc).trans s.step.pow_le
      names := (Nat.cast_le.mpr hM).trans s.step.names }, s.h_lower_bound_31, s.w_le_theta, s.h_eta_pos_4, ?_, s.param_b_n_k_product, s.hT, ?_⟩
  · refine s.eta_bound_7.trans (Real.rpow_le_rpow_of_exponent_le h_diff_in_ideal_2 ?_)
    have : (C₀' : ℝ) ≤ C₀ := Nat.cast_le.mpr hC
    linarith
  · have : (c' : ℝ) ≤ c := Nat.cast_le.mpr hc
    nlinarith [s.log_bound_31]

theorem partial_rref_form.pow {ce c C₀ j : ℕ} {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {M M' : ℕ} (hx : 1 ≤ x) (hj : 1 ≤ j)
    (hM : (M' : ℝ) ≤ Θ ^ j) (s : partial_rref_form ce (c * j) C₀ B x witt_vector_root_data Θ sc h η M) :
    partial_rref_form ce c C₀ B x witt_vector_root_data (Θ ^ j) sc h η M' := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans s.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have h_mem_t : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg (by nlinarith)
  have hΘ : (1 : ℝ) ≤ Θ := le_trans (by norm_num) s.step.ge
  have defect_pow_le : Θ ≤ Θ ^ j := le_self_pow₀ hΘ (by omega)
  have hcj : c ≤ c * j := Nat.le_mul_of_pos_right c hj
  refine ⟨grid_index_bounds.predicate_monotone_in_c_grid_index_bounds hx hcj s.transcendental_adjoin_dedekind_finite, { s.step with
      ge := s.step.ge.trans defect_pow_le
      pow_le := by rw [← pow_mul, mul_comm]; exact s.step.pow_le
      names := hM
      eta := s.step.eta.trans defect_pow_le
      param_b_n_k_product := s.step.param_b_n_k_product.trans defect_pow_le
      hT := s.step.hT.trans defect_pow_le }, s.h_lower_bound_31, s.w_le_theta.trans defect_pow_le, s.h_eta_pos_4, s.eta_bound_7, s.param_b_n_k_product, s.hT, ?_⟩
  have : (c : ℝ) ≤ ((c * j : ℕ) : ℝ) := Nat.cast_le.mpr hcj
  nlinarith [s.log_bound_31]

structure box_sieve_data (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η β : ℝ) (r : ℕ) (Φ : Type) [Fintype Φ] [DecidableEq Φ]
    (local_embedding : Φ × Fin (r + 1) → grid_function_type) (k₀ : ℤ) (e e₂ : ℕ) (D R o S Λ em lo U δ δ₁ : ℝ) where
  u : approximation_data_field_sieve_construction w (Box fun _ : integral_section_main Φ β r => 2 ^ e)
  rat : shift_invariance_bounds u R D o
  mod : valuation_ordering_property u S Λ em
  abv : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun x : integral_section_main Φ β r => (apply_scaled_map (β := β) h η local_embedding x).iterative_join h η) u lo U δ
  upper : ∀ ζ : ∀ x : integral_section_main Φ β r, structure_with_cell_distance_bound w sc (2 ^ e₂) ((compute_scaled_config (β := β) h η k₀ x).iterative_join h η), (∀ x, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ x)) →
    Le zmod_shift_add u (approximation_data_field_sieve_construction.iInf_mem_x fun x => (ζ x).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card (integral_section_main Φ β r)))

structure sigma_sieve_data (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (θ : ℝ≥0)
    (K P : σ → grid_function_type) (e ex e₃ : ℕ) (D R o ε S Λ em lo U δ δ₁ : ℝ) where
  st : approximation_data_admissible_function_sieve w sc h η (Sum.elim (cap_threshold θ K) P) (Sum.elim (fun _ : σ => 2 ^ e) (fun _ : σ => 2 ^ ex)) D R o ε
  mod : valuation_ordering_property st.y S Λ em
  phi_from_scaled : ∀ (measurability_and_transfer : σ → ℕ) [∀ i, NeZero (measurability_and_transfer i)], (∀ i, ((2 ^ ex : ℕ) : ℝ) * sc.T ^ 10 ≤ measurability_and_transfer i) →
    (∀ i, lo ≤ Real.log (measurability_and_transfer i) ∧ Real.log (measurability_and_transfer i) ≤ U) → ∀ J : ∀ i, w.field_sieve_data sc (measurability_and_transfer i) (approx_bound_fn h η P i),
      Le lift_right_injection (approximation_data_field_sieve_construction.iInf_mem_x fun i => (J i).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction) st.y (δ * Real.sqrt (Fintype.card σ))
  upper : ∀ cell_distance_bound : ∀ i, structure_with_cell_distance_bound w sc (2 ^ e₃) (approx_bound_fn h η P i), (∀ i, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (cell_distance_bound i)) →
    Le lift_sum_injection st.y (approximation_data_field_sieve_construction.iInf_mem_x fun i => (cell_distance_bound i).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card σ))

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
