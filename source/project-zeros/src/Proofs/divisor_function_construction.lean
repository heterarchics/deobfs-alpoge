module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.complexity_bound_proof
public import Proofs.geometric_grid_existence
public import Proofs.geometric_grid_partition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.asymptotic_bound_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

open Classical

theorem support_finite_window_r {σ₀ : Type} {η : ℝ} {m r : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hr : 1 ≤ r)
    (h_intro_ctx : exponential_growth_condition η m g) (a : σ₀) (l : ℕ) :
    (piecewise_linear_weight_sieve_construction_estimates r (g a) l).valid_encoding_structure_conditional_midpoint_protocol m 0 ⌈Real.log 1.47 / η⌉ := by
  have hr' : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' hjj'
    simp only [piecewise_linear_weight_sieve_construction_estimates]
    split_ifs with h1 h2 h2
    · apply div_le_div_of_nonneg_right _ hr'.le
      exact_mod_cast (by omega)
    all_goals first | positivity | exact le_rfl | (exfalso; omega)
  · intro j k
    simp only [piecewise_linear_weight_sieve_construction_estimates]
    split_ifs with h1
    · rw [div_le_one hr']
      have : (5 * r + (r - (l + j)) - (l + j + 1 - g a k) : ℕ) ≤ 10 * r := by omega
      exact_mod_cast this
    · positivity
  · intro j k hj
    have : ¬ j < g a k := by have := h_intro_ctx.1 a k; omega
    simp [piecewise_linear_weight_sieve_construction_estimates, this]
  · intro j k kernel_nonzero_2
    have hj : j < g a k := by
      by_contra hj
      exact kernel_nonzero_2 (by simp [piecewise_linear_weight_sieve_construction_estimates, hj])
    obtain ⟨h1, h2⟩ := h_intro_ctx.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have : Real.exp (k * η) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      linarith
    · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        have := Real.log_le_log (Real.exp_pos _) h2
        rwa [Real.log_exp] at this
      have h4 : (k : ℝ) + 1 ≤ Real.log 1.47 / η := by rw [le_div_iff₀ hη]; exact h3
      have h5 : ((k + 1 : ℤ) : ℝ) ≤ ⌈Real.log 1.47 / η⌉ := by
        push_cast
        exact le_trans h4 (Int.le_ceil _)
      have reduction_coordinate_height_dichotomy : k + 1 ≤ ⌈Real.log 1.47 / η⌉ := by exact_mod_cast h5
      omega

theorem main_theorem_nonempty_construction (hH : uniform_nonempty_property) : ∀ ce : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → exponential_growth_condition η m g → 0 < η → η ≤ 1 / 10000 → zmod_equidistribution_main.sieve_condition sc →
    ∀ (Q₀ : ℕ) [NeZero Q₀], sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ → Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (∀ α : σ₀ × Fin (r + 1), w.field_sieve_data sc Q₀ ((piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η)) := by
  intro ce
  obtain ⟨cF, hF⟩ := canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  refine ⟨max cF 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g graded_ring_inst matrix_reduction h1r hrm hmn h_intro_ctx h_cc_nonzero eta_le_one _ Q₀ _ prod_monic h_log_bound_158
  have hcF : cF ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have norm_le_one_2 : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) graded_ring_inst.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have one_le_ht : 1 ≤ h * sc.T := by nlinarith
  have h_eta_le : η ≤ 1 / 50 := by linarith
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith [matrix_reduction.ge]) (by omega)) matrix_reduction.pow_le
  have h_pow_le_pow_43 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ one_le_ht hcF
  have h_r_bound_le_qy : 1 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    have h1 := (sc.scaled_component_has P hP)
    have h2 : 1 ≤ sc.lo := le_trans (one_le_pow₀ one_le_ht) graded_ring_inst.lower_endpoint_bound
    linarith [h1.1, h1.2]
  set k₁ : ℤ := ⌈Real.log 1.47 / η⌉ with hk₁
  set to_onnf_abbrev := canonical_submodule_pair.geometric_grid_existence.geometric_grid_config height_bound_with_discriminant_height_and_lattice_definitions h_cc_nonzero h_eta_le 0 k₁ with hgr
  have hβ : to_onnf_abbrev.β = h := by simp [to_onnf_abbrev, canonical_submodule_pair.geometric_grid_existence.geometric_grid_config]
  have nonvanishing_log_representation : Real.log 1.47 ≤ 1 / 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.47)
    linarith
  have hx0 : 0 ≤ Real.log 1.47 / η := div_nonneg (Real.log_nonneg (by norm_num)) h_cc_nonzero.le
  have h_k1_nonneg : 0 ≤ k₁ := Int.ceil_nonneg hx0
  have hK : (to_onnf_abbrev.K : ℝ) = k₁ := by
    simp only [to_onnf_abbrev, canonical_submodule_pair.geometric_grid_existence.geometric_grid_config, sub_zero]
    exact_mod_cast Int.toNat_of_nonneg h_k1_nonneg
  have k1_lt_log : (k₁ : ℝ) < Real.log 1.47 / η + 1 := Int.ceil_lt_add_one _
  have h_remainder_9 : to_onnf_abbrev.η = η := by simp [to_onnf_abbrev, canonical_submodule_pair.geometric_grid_existence.geometric_grid_config]
  have h_extra_27 : integral_section_main cF sc to_onnf_abbrev sc.T := by
    refine ⟨?_, ?_, ?_, ?_, ?_, graded_ring_inst.lo_is_nat_floor, ?_, graded_ring_inst.Y_sandwich_bound⟩
    · rw [hK]
      have h1 : Real.log 1.47 / η ≤ 1 / 2 * η⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right nonvanishing_log_representation (inv_nonneg.2 h_cc_nonzero.le)
      have h2 := matrix_reduction.eta
      have h3 := matrix_reduction.ge
      nlinarith
    · rw [hK, h_remainder_9]
      have h1 : (k₁ : ℝ) * η ≤ 1 := by
        have : (k₁ : ℝ) * η < (Real.log 1.47 / η + 1) * η := mul_lt_mul_of_pos_right k1_lt_log h_cc_nonzero
        rw [add_mul, div_mul_cancel₀ _ h_cc_nonzero.ne'] at this
        linarith
      have h2 : Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h1
      have h3 := Real.exp_one_lt_d9
      linarith
    · rw [hβ]; exact le_trans (pow_le_pow_right₀ analytic_approx hcF) graded_ring_inst.t_pow_le_h
    · rw [hβ]; exact le_trans h_pow_le_pow_43 graded_ring_inst.lower_endpoint_bound
    · rw [hβ]; exact le_trans h_pow_le_pow_43 graded_ring_inst.scale_bound
    · intro P hP
      obtain ⟨h1, h2⟩ := graded_ring_inst.thin P hP
      refine ⟨h1, le_trans h2 ?_⟩
      have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ analytic_approx hcF)
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hG : (to_onnf_abbrev.β * sc.T) ^ cF ≤ sc.G := by rw [hβ]; exact le_trans h_pow_le_pow_43 graded_ring_inst.threshold_bound_5
  have hτ : to_onnf_abbrev.β⁻¹ ≤ sc.τ := by rw [hβ]; exact graded_ring_inst.h_inv_le_tau
  have hmn' : m ≤ sc.n := by exact_mod_cast hmn
  have h_y_eq_2 : sc.Y ^ sc.n * (to_onnf_abbrev.β * sc.T) ^ cF ≤ Q₀ := by
    rw [hβ]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ h_r_bound_le_qy (by omega)) h_pow_le_pow_43 (by positivity)
      (by positivity)) prod_monic
  have h_log_abs_norm : Real.log Q₀ ≤ sc.T := by
    refine le_trans h_log_bound_158 ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  refine ⟨fun α => Classical.choice ?_⟩
  obtain ⟨hIs, hle, h_main_implication_2, -⟩ := canonical_submodule_pair.geometric_grid_existence.partition_grid_properties (piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2)
    (support_finite_window_r h_cc_nonzero h1r h_intro_ctx α.1 α.2) height_bound_with_discriminant_height_and_lattice_definitions h_cc_nonzero h_eta_le
  have aeval_gen_sqrt_eta : decreasing_truncated_sequence_prop sc.n ((piecewise_linear_weight_sieve_construction_estimates r (g α.1) α.2).iterative_join h η) :=
    ⟨hIs.1, hIs.2.1, hIs.2.2.1, fun j hj => hIs.2.2.2 j (le_trans hmn' hj)⟩
  exact hF w sc to_onnf_abbrev h_extra_27 hG graded_ring_inst.minimal_poly_degree_equals_height hτ _ Q₀ aeval_gen_sqrt_eta h_main_implication_2 hle h_y_eq_2 h_log_abs_norm

end spectral_character_approximation.sieve_construction_estimates.asymptotic_bound_existence
