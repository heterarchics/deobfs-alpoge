module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.pigeonhole_mod_lift
public import Proofs.zeta_approximation_smoothness
public import Proofs.geometric_grid_existence
public import Proofs.step_function_evaluation
public import Proofs.power_bound_estimates
public import Proofs.sieve_constant_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.double_threshold_log_bounds_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem double_threshold_existence_with_log_bounds (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (M m q₃ : ℕ),
    sieve_bootstrap_existence.sieve_certificate_structure ce c B x sc h → threshold_conditions c Θ sc h η M → (m : ℝ) ≤ sc.n →
    sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q₃ →
    ∀ P : grid_function_type, P.valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) →
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ Θ →
        ∃ ζ : structure_with_cell_distance_bound w sc Q (P.iterative_join h η), zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main ζ) ∧
      (∀ (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → Real.log Q ≤ sc.T →
        Nonempty (w.field_sieve_data sc Q (P.iterative_join h η))) := by
  obtain ⟨mod_Mprime_lift, hC⟩ := spectral_character_approximation.jacobian_chart_compatibility_lifting.main_theorem_zeta_smoothness hH
  refine ⟨mod_Mprime_lift, fun ce hce => ?_⟩
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  refine ⟨max (max mod_Mprime_lift cF) 2, fun c hc => ?_⟩
  have h_witness_62 : mod_Mprime_lift ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have norm_inv_two_complex_le_one : 2 ≤ c := le_trans (le_max_right _ _) hc
  intro Θ B x w sc h η M m q₃ hS hSt hm hq3_2 P hP
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith [sc.sc_T_lower_bound]
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans hS.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_cc_nonzero := hSt.coeff_at_shifted_index
  have h_bound_117 := hSt.eta_le_s_neg_three
  have h_eta_le : η ≤ 1 / 50 := h_bound_117.trans (by norm_num)
  have hmN : m ≤ sc.n := by exact_mod_cast hm
  have h_pow_lt_one : (7 : ℝ) ≤ sc.Y := sc.Y_lower_bound_seven
  have h_theta_ge_100 := hSt.ge
  have h_scaled_bound_le_threshold : Θ ≤ sc.T / 4 := by
    have h2 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ (by linarith) norm_inv_two_complex_le_one).trans hSt.pow_le
    nlinarith
  have ceil_nonneg_2 : 0 ≤ log_threshold_exponent η := Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) h_cc_nonzero.le)
  have h_log_threshold : ((log_threshold_exponent η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := Int.ceil_lt_add_one _
  set K : ℕ := (log_threshold_exponent η).toNat with h_k_def_2
  have main_result_component : (K : ℤ) = log_threshold_exponent η := Int.toNat_of_nonneg ceil_nonneg_2
  have k_div_r_nonneg : (K : ℝ) = ((log_threshold_exponent η : ℤ) : ℝ) := by rw [← main_result_component]; norm_cast
  have h_log_bound_68 : Real.log 1.8 ≤ 0.7 := by
    have h1 : Real.log 1.8 ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
    linarith [Real.log_two_lt_d9]
  have h_log_nonneg_3 : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have opaque_proposition_trivial_proof : (K : ℝ) ≤ sc.T := by
    have h1 : Real.log 1.8 / η ≤ Real.log 1.8 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hSt.eta h_log_nonneg_3
    nlinarith
  have k_eta_bound_2 : (K : ℝ) * η ≤ Real.log 1.8 + η := by
    have h1 := mul_lt_mul_of_pos_right h_log_threshold h_cc_nonzero
    have h2 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by field_simp
    rw [k_div_r_nonneg]; linarith
  have h_w_eta_bound : Real.exp η * (1 - η) ≤ 1 := by
    have h1 := Real.add_one_le_exp (-η)
    have h2 := Real.exp_pos η
    calc Real.exp η * (1 - η) ≤ Real.exp η * Real.exp (-η) := by
          apply mul_le_mul_of_nonneg_left _ h2.le; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  have exp_eta_bound : Real.exp η ≤ 1.0002 := by
    have h1 : (0 : ℝ) < 1 - η := by linarith
    nlinarith [Real.exp_pos η]
  have h_log_bound_96 : Real.exp ((K : ℝ) * η) ≤ 1.81 := by
    calc Real.exp ((K : ℝ) * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr k_eta_bound_2
      _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ 1.81 := by linarith
  let g : Parameters := ⟨h, η, K, height_bound_with_discriminant_height_and_lattice_definitions, h_cc_nonzero, h_eta_le⟩
  have hW : integral_section_main c sc g sc.T :=
    ⟨opaque_proposition_trivial_proof, by show Real.exp ((K : ℝ) * η) ≤ sc.T; linarith [sc.sc_T_lower_bound], hS.t_pow_le_h, hS.lower_endpoint_bound, hS.scale_bound,
      hS.lo_is_nat_floor, hS.thin, hS.Y_sandwich_bound⟩
  have hon : g.consistent_weighting (P.iterative_join h η) := grid_function_type.evaluation_bound_under_condition hP g le_rfl main_result_component.ge
  have padic_val_bound : ∀ j μ, P.iterative_join h η j μ ≤ 1 := by
    intro j μ; unfold grid_function_type.iterative_join; split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  refine ⟨fun Q _ hQ h_l_bound => ?_, fun Q _ hQ h_l_bound => ?_⟩
  · have heC : sc.e ≤ (sc.T ^ mod_Mprime_lift)⁻¹ := by
      rw [hS.minimal_poly_degree_equals_height]; exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx hce)
    have parameter_constraints_main : main_hypothesis_bundle_main_sieve_estimate mod_Mprime_lift sc g := ⟨⟨heC, hS.h_inv_le_tau⟩, additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing hW h_witness_62⟩
    have galois_equivariance : (g.β * sc.T) ^ mod_Mprime_lift ≤ sc.G := (pow_le_pow_right₀ h_mem_t h_witness_62).trans hS.threshold_bound_5
    have h_exp_bound_9 : Real.exp ((K : ℝ) * g.η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
      have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) sc.sc_T_lower_bound
      show Real.exp ((K : ℝ) * η) ≤ ((2 : ℕ) : ℝ) * (1 - 1 / sc.T)
      push_cast; linarith
    have h_iter_join_ne_zero : ∀ j μ, P.iterative_join h η j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + K), μ ∈ g.pairing_map i := by
      intro j μ kernel_nonzero_2
      by_contra hno
      apply kernel_nonzero_2
      apply hon.2 j μ
      intro i hi hμ
      exact hno ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simp only [zero_add]; exact hi⟩, hμ⟩
    have hq : ((2 : ℕ) : ℝ) ^ m * sc.T ^ mod_Mprime_lift ≤ Q := by
      have h1 : (2 : ℝ) ^ m ≤ sc.Y ^ sc.n :=
        (pow_le_pow_right₀ (by norm_num) hmN).trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
      have h2 : sc.T ^ mod_Mprime_lift ≤ (h * sc.T) ^ c :=
        (pow_le_pow_left₀ valuation_subring_integral.le (by nlinarith) mod_Mprime_lift).trans (pow_le_pow_right₀ h_mem_t h_witness_62)
      have h3 : (2 : ℝ) ^ m * sc.T ^ mod_Mprime_lift ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul h1 h2 (pow_pos valuation_subring_integral _).le (pow_nonneg (by linarith) _)
      push_cast; linarith
    exact hC w sc g parameter_constraints_main galois_equivariance 2 Nat.prime_two (by push_cast; linarith [sc.sc_T_lower_bound]) 0 K
      (Nat.zero_add K).le h_exp_bound_9 (P.iterative_join h η) m hmN (grid_function_type.S_is hP h η) padic_val_bound hon
      h_iter_join_ne_zero Q hq (h_l_bound.trans h_scaled_bound_le_threshold)
  · have h_valid_encoding : P.valid_encoding_structure_conditional_midpoint_protocol sc.n 0 (log_threshold_exponent η) :=
      ⟨hP.1, hP.2.1, fun j k hj => hP.2.2.1 j k (hmN.trans hj), hP.2.2.2⟩
    have h_option_equiv_eq : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_mem_t hcF).trans hS.threshold_bound_5
    have lie_basis_def : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
      have h2 : (h * sc.T) ^ cF ≤ (h * sc.T) ^ c := pow_le_pow_right₀ h_mem_t hcF
      have h3 : sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ sc.Y ^ sc.n * (h * sc.T) ^ c :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) _)
      show sc.Y ^ sc.n * (h * sc.T) ^ cF ≤ Q
      linarith
    exact hF w sc g (additive_combinatorics_sieve.power_and_inverse_bounds.downward_closing hW hcF) h_option_equiv_eq hS.minimal_poly_degree_equals_height hS.h_inv_le_tau (P.iterative_join h η) Q
      (grid_function_type.S_is h_valid_encoding h η) hon padic_val_bound lie_basis_def h_l_bound

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.double_threshold_log_bounds_existence
