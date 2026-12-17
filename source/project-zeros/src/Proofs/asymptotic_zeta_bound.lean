module

public import Proofs.iterative_zeta_inductive_data
public import Proofs.sum_elim_scaled_assembly
public import Proofs.spectral_frame_parameters
public import Proofs.zmod_sieve_equidistribution
public import Proofs.parameter_inequalities_large_t
public import Proofs.cardinality_sqrt_inequalities
public import Proofs.diophantine_sieve_frames
public import Proofs.sieve_support_threshold
public import Proofs.trunc_shift_coefficients
public import Proofs.admissible_witness_existence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.sieve_construction_estimates

open Classical

set_option maxHeartbeats 800000 in
theorem sieve_main_estimate_sieve_approximation_existence : ∀ (c₀ : ℕ) (CA : ℝ), ∃ (h_threshold : ℕ) (C : ℝ), 2 ≤ C ∧ CA ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (n m r : ℕ) (σ : Type) [Fintype σ] [DecidableEq σ]
      (N' eq eq₂ q₃ : ℕ) (k₀ : ℤ) (a b : σ → grid_function_type) (D R o e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η n m r σ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ cost_structure h_cost em →
    ∀ q' : σ → ℕ, (∀ i, q' i = 2 ^ (5 * sc.n)) →
    ∀ R₀ D₀ orthogonal_pair_l ε : ℝ,
      R₀ = 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T →
      D₀ = N' * D + sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) → orthogonal_pair_l = Real.sqrt N' * o + 1 / sc.T → ε = e + 2 / sc.T →
    (1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o ∧ R ≤ sc.T ∧ (N' : ℝ) ≤ sc.T ∧
        N' * D ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧ R ^ 2 ≤ N') ∧
      (1 ≤ R₀ ∧ R₀ ≤ sc.T ∧ 0 ≤ D₀ ∧ D₀ ≤ h * sc.T ∧ 0 ≤ orthogonal_pair_l ∧ orthogonal_pair_l ≤ ((2 * Θ) ^ 10)⁻¹ ∧ 0 ≤ ε ∧ ε ≤ 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧ 1 ≤ h * sc.T ∧
      D₀ - N' * ∑ i : σ, sum_of_integrals sc.n (eval_scaled_sum_elim h η a (Sum.inr i)) *
          (Real.log (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ (h * sc.T) ^ 2 / 10 ^ 9 ∧
      2 * N' * ∑ i : σ, Real.log (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) ≤ cost_structure ∧
      Real.sqrt N' * (e * Real.sqrt (Fintype.card σ)) + Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N', (2 / sc.T) ^ 2) ≤
        ε * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) ∧
      D₀ - N' * ∑ i : σ, sum_of_integrals sc.n (eval_scaled_sum_elim h η a (Sum.inr i)) *
          (Real.log (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i)) - Real.log (q' i) - (2 * c₀ + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * h * (20 * ε * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) +
        sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤
        N' * (D - h * (∑ α, grid_function_type.wt (cap_at_threshold (a α) (1 / 2)) η m 0 (log_threshold_exponent η)) * (eq * Real.log 2)) +
          C * h * Fintype.card σ * N' * (n ^ 2 + e * n * (eq * Real.log 2) ^ 2 + 1) ∧
      2 * R₀ + (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T + 1 / sc.T ≤ Θ ^ C * N' ∧
      orthogonal_pair_l + 2 / sc.T + 2 * (1 / sc.T) ≤ Real.sqrt N' * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        (C * e + zmod_equidistribution_main.sieve_decay_power sc 9) * Real.sqrt (Fintype.card (σ × Fin N')) ∧
      (ε + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) + Real.sqrt (∑ _k : σ × Fin N', (2 / sc.T) ^ 2) ≤
        Real.sqrt (Fintype.card (σ × Fin N')) ∧
      N' * h_cost + 2 * (2 * Θ) ^ 10 ≤ C * N' * (h_cost + Θ ^ C) ∧ N' * em ≤ C * N' * em := by
  intro c₀ CA
  refine ⟨0, max CA 1000, le_trans (by norm_num) (le_max_right _ _), le_max_left _ _, fun ce _ =>
    ⟨max (2 * c₀ + 1) 10000, ?_⟩⟩
  intro c hc Θ B x w sc h η n m r σ _ _ N' eq eq₂ q₃ k₀ a b D R o e U δ δ₁ cost_structure h_cost em hH q' hq' R₀ D₀ orthogonal_pair_l ε
    hR₀ h_eventually h_basic_proj hε
  subst hR₀ h_eventually h_basic_proj hε
  have hn := hH.n_eq
  subst hn
  haveI : Nonempty σ := hH.nonempty
  have hS := hH.step
  have thousand_le_max : (1000 : ℝ) ≤ max CA 1000 := le_max_right _ _
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.ge
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have c1_nonneg : 10000 ≤ c := le_trans (le_max_right _ _) hc
  have norm_inv_two_complex_le_one : 2 * c₀ + 1 ≤ c := le_trans (le_max_left _ _) hc
  have matroid_iso : Θ ^ 10000 ≤ sc.T := (pow_le_pow_right₀ h_defect_lower_bound c1_nonneg).trans hS.pow_le
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by norm_num)) matroid_iso
  have theta_cubed_bound : Θ * Θ ^ 2 ≤ sc.T := le_trans (by rw [← pow_succ']; exact pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) matroid_iso
  have hN1 : (1 : ℝ) ≤ N' := le_trans (one_le_pow₀ h_defect_lower_bound) hH.n_at_least_eight
  have hP :=
    parameter_inequalities_for_large_t.power_dominance_for_large_S h_sc_lower_bound h_theta_ge_100 matroid_iso hN1 hH.lattice_norm_exp_bound hH.offset_nonneg hH.bound_20beta_times_pow
  clear matroid_iso c1_nonneg
  have h_continuous_3 : sc.T ^ 8 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega : 8 ≤ c)).trans hH.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have norm_le_one_2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ analytic_approx) h_continuous_3
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have one_le_ht : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have h_log_bound_51 : Real.log (h * sc.T) ≤ Θ := hS.hT
  have log_nonneg_12 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg one_le_ht
  have h_u_exists : Real.log sc.T ≤ Θ := (Real.log_le_log valuation_subring_integral (le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2)).trans h_log_bound_51
  have h_lt_ne_zero : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have log_t_ge_one : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le valuation_subring_integral]
    linarith [Real.exp_one_lt_d9]
  have hL2 : Real.log ((h * sc.T) ^ 2) = 2 * Real.log (h * sc.T) := by
    rw [Real.log_pow]
    push_cast
    ring
  have n_le_theta : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left sc.sieve_context_lower_bounds.2.1 (Nat.cast_nonneg sc.n)
    linarith [hS.param_b_n_k_product]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have from_membership : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have transition_matrix_existence : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have h_cf_mul_theta : (Fintype.card σ : ℝ) ≤ Θ := hS.names
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N' := by linarith
  have hmn : (m : ℝ) ≤ sc.n := hH.m_leq_D_n
  have log_two_le_theta_2 : (eq : ℝ) * Real.log 2 ≤ Θ := hH.log_q_le_t
  have he0 := hH.error_nonnegativity
  have he1 := hH.linear_log_cubic_bound
  have h_o_nonneg := hH.offset_nonneg
  have h_sqrt_nonneg_11 : 0 ≤ Real.sqrt (N' : ℝ) := Real.sqrt_nonneg _
  have h_size_bound_4 : 1 ≤ Real.sqrt (N' : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hN1
  have sqrt_le_n : Real.sqrt (N' : ℝ) ≤ N' := by
    have h1 := Real.sq_sqrt valuation_bound_submodule_2
    have h2 := mul_le_mul_of_nonneg_left h_size_bound_4 h_sqrt_nonneg_11
    linarith
  have theta_plus_four_le : Θ ≤ Θ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left h_cast_nonneg_4 h_defect_lower_bound
  have h_norm_sq_bound_9 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  have h_sqrt_nonneg_7 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h_delta_nonneg_2 : 0 ≤ 1 / sc.T := by positivity
  have h_inv_le_one_2 : ((2 * Θ) ^ 10)⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have h_valuation_positive : o ≤ Real.sqrt N' * o := le_mul_of_one_le_left h_o_nonneg h_size_bound_4
  have h_eq_image : o ≤ 1 := by linarith [hP.2.2.1]
  have h_sqrt_bound_19 : Real.sqrt ((m + 1) * Fintype.card σ) ≤ 2 * Θ := by
    have h1 := mul_le_mul (by linarith : (m : ℝ) + 1 ≤ Θ + 1) h_cf_mul_theta transition_matrix_existence (by linarith)
    have h2 : ((m : ℝ) + 1) * Fintype.card σ ≤ (2 * Θ) ^ 2 := by linarith
    exact (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq (by linarith))
  have sqrt_card_ge_one : 1 ≤ Real.sqrt ((m + 1) * Fintype.card σ) := by
    have := Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le
      (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)] : (1 : ℝ) ≤ m + 1) from_membership)
    rwa [Real.sqrt_one] at this
  have r_nonneg : 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T ≤
      80 * Θ ^ 2 * Real.sqrt N' := by
    have hX : 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 ≤ 8 * Θ := by linarith
    calc 10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N' * (8 * Θ) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hX (by positivity)) h_u_exists h_lt_ne_zero
            (mul_nonneg (by positivity) (by linarith))
      _ = 80 * Θ ^ 2 * Real.sqrt N' := by ring
  have h_det_norm_lower_bound : (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      3072 * Θ ^ 13 * Real.sqrt N' := by
    have h1 := cardinality_sqrt_inequalities.sqrt_card_sigma_sigma_bound (σ := σ) (N := N') h_cf_mul_theta h_defect_lower_bound
    have h2 : (0 : ℝ) ≤ (2 * Θ) ^ 11 := pow_nonneg (by linarith) _
    calc (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T
        ≤ (2 * Θ) ^ 11 * (3 / 2 * (Θ * Real.sqrt N')) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 h2) h_u_exists h_lt_ne_zero
            (mul_nonneg h2 (mul_nonneg (by norm_num) (mul_nonneg h_cast_nonneg_4 h_sqrt_nonneg_11)))
      _ = 3072 * Θ ^ 13 * Real.sqrt N' := by ring
  have sqrt_n_bound_2 : Θ ^ 2 * Real.sqrt N' ≤ Θ ^ 13 * Real.sqrt N' :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) h_sqrt_nonneg_11
  have logarithmic_error_bound : 2 * (10 * Real.sqrt N' * (3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1) * Real.log sc.T) +
      (2 * Θ) ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N' : ℕ) : ℝ) * Real.log sc.T ≤
      5000 * Θ ^ 13 * Real.sqrt N' := by linarith [mul_nonneg (pow_nonneg h_cast_nonneg_4 13) h_sqrt_nonneg_11]
  have h_log_height_nonneg_2 : (0 : ℝ) ≤ eq * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)
  have h_eq_ge_ten : (10 : ℝ) ≤ eq := by
    have h1 : sc.T ^ 10 ≤ (2 : ℝ) ^ eq₂ * sc.T ^ 10 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    have h2 : (2 : ℝ) ^ 10 ≤ 2 ^ eq :=
      ((pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ sc.T) 10).trans h1).trans hH.zeta_bound_2
    have h3 : 10 ≤ eq := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h2
    exact_mod_cast h3
  have h_entropy_bound_6 : (6 : ℝ) ≤ eq * Real.log 2 := by
    have := mul_le_mul h_eq_ge_ten (le_of_lt Real.log_two_gt_d9) (by norm_num) (Nat.cast_nonneg eq)
    linarith
  have inv_mul_eq_one_2 : 10 / ((eq : ℝ) * Real.log 2) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have n_lt_q : (sc.n : ℝ) * (eq * Real.log 2) ^ 2 ≤ Θ * Θ ^ 2 :=
    mul_le_mul n_le_theta (pow_le_pow_left₀ h_log_height_nonneg_2 log_two_le_theta_2 2) (sq_nonneg _) h_cast_nonneg_4
  have w_log_bound : 2 / sc.T * ((sc.n : ℝ) * (eq * Real.log 2) ^ 2) ≤ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ valuation_subring_integral]
    linarith
  have hA : 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) ≤ 6 * sc.n := by
    have h1 : (2 * (c₀ : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast norm_inv_two_complex_le_one) log_nonneg_12).trans hH.log_bound_9
    have h2 := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) quadratic_form_real_part_nonnegativity
    linarith
  have h_poly_coeff_nonneg : 0 ≤ 5 * (sc.n : ℝ) * Real.log 2 + (2 * c₀ + 1) * Real.log (h * sc.T) := by
    have := Real.log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    positivity
  have h_bound_117 : η ≤ 1 / 10 ^ 4 := by
    have := hS.eta_le_s_neg_three
    norm_num at this ⊢
    exact this
  have hW : ∀ i, 0 ≤ grid_function_type.wt (cap_at_threshold (a i) (1 / 2)) η m 0 (log_threshold_exponent η) ∧
      grid_function_type.wt (cap_at_threshold (a i) (1 / 2)) η m 0 (log_threshold_exponent η) ≤ m := fun i =>
    spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.wt_at_threshold_le_m hS.coeff_at_shifted_index h_bound_117 fun j k => (min_le_left _ _).trans ((hH.a_components_have_property i).2.1 j k)
  have h_m_le_n_2 : m ≤ sc.n := by exact_mod_cast hmn
  have h_gamma_bound_3 : ∀ i, sum_of_integrals sc.n (eval_scaled_sum_elim h η a (Sum.inr i)) =
      h * grid_function_type.wt (cap_at_threshold (a i) (1 / 2)) η m 0 (log_threshold_exponent η) := fun i =>
    spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.evaluation_identity_diophantine_sieve_existence height_bound_with_discriminant_height_and_lattice_definitions hS.coeff_at_shifted_index h_m_le_n_2 (bijective_pairing_existence.monotone_map_inequalities.trunc_preserves_property_polytope_transform_property_preservation (hH.a_components_have_property i) (1 / 2))
  have hlq : ∀ i, Real.log (sum_elim_nat_iterative_zeta_approximation_assembly σ (2 ^ eq) (2 ^ eq₂) (Sum.inr i) : ℝ) = eq * Real.log 2 := fun i => by
    show Real.log ((2 ^ eq : ℕ) : ℝ) = _
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h_l_eq_q : ∀ i, Real.log (q' i : ℝ) = 5 * sc.n * Real.log 2 := fun i => by
    rw [hq' i, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    push_cast
    ring
  have hper : ∀ i, h * grid_function_type.wt (cap_at_threshold (a i) (1 / 2)) η m 0 (log_threshold_exponent η) * (eq * Real.log 2) - h * (6 * sc.n ^ 2) ≤
      h * grid_function_type.wt (cap_at_threshold (a i) (1 / 2)) η m 0 (log_threshold_exponent η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := fun i => by
    have a2 := mul_le_mul ((hW i).2.trans hmn) hA h_poly_coeff_nonneg quadratic_form_real_part_nonnegativity
    have a3 := mul_le_mul_of_nonneg_left a2 height_bound_with_discriminant_height_and_lattice_definitions.le
    linarith
  have h_intro_6 : h * (∑ α, grid_function_type.wt (cap_at_threshold (a α) (1 / 2)) η m 0 (log_threshold_exponent η)) * (eq * Real.log 2) -
      Fintype.card σ * (h * (6 * sc.n ^ 2)) ≤
      ∑ i, h * grid_function_type.wt (cap_at_threshold (a i) (1 / 2)) η m 0 (log_threshold_exponent η) *
        (eq * Real.log 2 - 5 * sc.n * Real.log 2 - (2 * c₀ + 1) * Real.log (h * sc.T)) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hper i
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at this
    exact this
  have h_mul_le_7 := mul_le_mul_of_nonneg_left h_intro_6 valuation_bound_submodule_2
  have h_w_nonneg_2 : 0 ≤ N' * (h * (∑ α, grid_function_type.wt (cap_at_threshold (a α) (1 / 2)) η m 0 (log_threshold_exponent η)) * (eq * Real.log 2)) :=
    mul_nonneg valuation_bound_submodule_2 (mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le (Finset.sum_nonneg fun i _ => (hW i).1)) h_log_height_nonneg_2)
  obtain ⟨h_t_sq_ge_9, h_32, h_poly_ineq, h_poly_inequality⟩ := cardinality_sqrt_inequalities.polynomial_inequalities_for_T h_sc_lower_bound h_scaled_bound_le_threshold h_continuous_3
  have h_log_bound_152 : sc.T ^ 5 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 5) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left h_log_bound_51 (pow_nonneg valuation_subring_integral.le 5)
    linarith
  have log_ineq : sc.T ^ 6 * Real.log ((h * sc.T) ^ 2) ≤ 2 * (Θ * sc.T ^ 6) := by
    rw [hL2]
    have := mul_le_mul_of_nonneg_left h_log_bound_51 (pow_nonneg valuation_subring_integral.le 6)
    linarith
  have h_log_nonneg_47 : 0 ≤ Real.log ((h * sc.T) ^ 2) := Real.log_nonneg (one_le_pow₀ one_le_ht)
  have h_height_lower_3 : (10 ^ 18 : ℝ) ≤ h * sc.T := by
    have := pow_le_pow_left₀ (by norm_num) h_sc_lower_bound 9
    norm_num at this
    linarith
  have h_scale_bound_4 : 10 ^ 18 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
    mul_le_mul_of_nonneg_right h_height_lower_3 (by positivity)
  have h_nonneg_product_15 := hH.log_sum_le_T_sq_div_billion
  have hD0 := hH.nonneg_D_when_N_zero
  have transition_bound : (Fintype.card σ : ℝ) * N' ≤ Θ * N' := mul_le_mul_of_nonneg_right h_cf_mul_theta valuation_bound_submodule_2
  have one_le_card_mul : (1 : ℝ) ≤ Fintype.card σ * N' := one_le_mul_of_one_le_of_one_le from_membership hN1
  have h_le_mul_5 := mul_le_mul_of_nonneg_right hP.2.1 height_bound_with_discriminant_height_and_lattice_definitions.le
  have card_sigma_times_sc_sq_le : (Fintype.card σ : ℝ) * sc.n ^ 2 ≤ Θ ^ 4 := by
    have h1 := mul_le_mul h_cf_mul_theta (pow_le_pow_left₀ quadratic_form_real_part_nonnegativity n_le_theta 2) (sq_nonneg _) h_cast_nonneg_4
    have h2 : Θ * Θ ^ 2 ≤ Θ ^ 4 := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    linarith
  have card_bound_5 : (N' : ℝ) * (Fintype.card σ * (h * (6 * sc.n ^ 2))) ≤ 6 * (Θ ^ 4 * N' * h) := by
    have := mul_le_mul_of_nonneg_left card_sigma_times_sc_sq_le (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) valuation_bound_submodule_2) height_bound_with_discriminant_height_and_lattice_definitions.le)
    linarith
  have nonneg_double_product : 0 ≤ 2 * ((Fintype.card σ : ℝ) * N') * h := mul_nonneg (by positivity) height_bound_with_discriminant_height_and_lattice_definitions.le
  have h_log_bound_45 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤ 21 * (Θ * Θ ^ 2) := by
    have h1 := mul_le_mul he1 n_lt_q (mul_nonneg quadratic_form_real_part_nonnegativity (sq_nonneg _)) (by norm_num)
    have reduction_coordinate_height_dichotomy : (10 ^ 6 : ℝ) ≤ Θ * Θ ^ 2 := by
      have := mul_le_mul h_theta_ge_100 (pow_le_pow_left₀ (by norm_num) h_theta_ge_100 2) (by norm_num) h_cast_nonneg_4
      norm_num at this
      linarith
    linarith
  have cardinality_bound_3 : 2 * ((Fintype.card σ : ℝ) * N') * h *
      (20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2)) ≤ 42 * (Θ ^ 4 * N' * h) := by
    have a1 := mul_le_mul_of_nonneg_left h_log_bound_45 nonneg_double_product
    have a2 : 2 * ((Fintype.card σ : ℝ) * N') * h * (21 * (Θ * Θ ^ 2)) ≤ 2 * (Θ * N') * h * (21 * (Θ * Θ ^ 2)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left transition_bound (by norm_num)) height_bound_with_discriminant_height_and_lattice_definitions.le)
        (by positivity)
    linarith
  have h_log_bound_76 : 20 * (e + 2 / sc.T) * sc.n * (eq * Real.log 2) ^ 2 + 10 / (eq * Real.log 2) ≤
      20 * e * (sc.n * (eq * Real.log 2) ^ 2) + 42 := by linarith
  have h_mul_le_mul_3 := mul_le_mul_of_nonneg_left h_log_bound_76 nonneg_double_product
  have h_pow_le_bound_3 : sc.T ^ 7 ≤ h := (pow_le_pow_right₀ analytic_approx (by norm_num)).trans h_continuous_3
  have h_pow_le_pow_27 : sc.T ^ 6 ≤ sc.T ^ 7 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have derivation_pair_in_closure : 0 ≤ h * Fintype.card σ * N' * sc.n ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le transition_matrix_existence) valuation_bound_submodule_2) (sq_nonneg _)
  have total_scale : 0 ≤ h * Fintype.card σ * N' * (e * sc.n * (eq * Real.log 2) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le transition_matrix_existence) valuation_bound_submodule_2) (mul_nonneg (mul_nonneg he0 quadratic_form_real_part_nonnegativity) (sq_nonneg _))
  have power_p_minus_one_in_closure : h ≤ h * (Fintype.card σ * N') := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le one_le_card_mul
  have h_param_14 : 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) ≤
      max CA 1000 * (h * Fintype.card σ * N' * (sc.n ^ 2 + e * sc.n * (eq * Real.log 2) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right thousand_le_max (mul_nonneg (mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le transition_matrix_existence) valuation_bound_submodule_2)
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg he0 quadratic_form_real_part_nonnegativity) (sq_nonneg _))) zero_le_one))
  have h_pow_le_19 : Θ ^ 16 ≤ Θ ^ (max CA 1000) := by
    have := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (le_trans (by norm_num) thousand_le_max : ((16 : ℕ) : ℝ) ≤ max CA 1000)
    rwa [Real.rpow_natCast] at this
  have h_rpow_nonneg_11 : 0 ≤ Θ ^ (max CA 1000) := Real.rpow_nonneg h_cast_nonneg_4 _
  have mf_height_exponent_bound : (10 ^ 4 : ℝ) ≤ Θ ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 2
    norm_num at this
    linarith
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith [hH.theta_K_power_le_T]
  · have h4 : (1 : ℝ) ≤ Θ ^ 4 := one_le_pow₀ h_defect_lower_bound
    have : (N' : ℝ) ≤ 50 * Θ ^ 4 * N' := le_mul_of_one_le_left valuation_bound_submodule_2 (by linarith)
    linarith
  · linarith
  · have h1 := pow_le_pow_left₀ (by linarith [hH.h_one_le_r]) hH.theta_K_power_le_T 2
    have h2 : Θ ^ 2 ≤ Θ ^ 25 := pow_le_pow_right₀ h_defect_lower_bound (by norm_num)
    linarith [hH.n_at_least_eight]
  · have h1 : 1 ≤ 3 * Real.sqrt ((m + 1) * Fintype.card σ) + o + 1 := by linarith
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h_size_bound_4 (by norm_num : (0 : ℝ) ≤ 10)) h1 zero_le_one
      (by positivity)
    have h3 := mul_le_mul h2 log_t_ge_one zero_le_one (mul_nonneg (by positivity) (by linarith))
    linarith
  · linarith [hP.1, r_nonneg, sqrt_n_bound_2, mul_nonneg (pow_nonneg h_cast_nonneg_4 13) h_sqrt_nonneg_11]
  · have := mul_nonneg valuation_bound_submodule_2 hD0
    have := mul_nonneg (pow_nonneg valuation_subring_integral.le 5) h_log_nonneg_47
    linarith
  · linarith
  · exact add_nonneg (mul_nonneg h_sqrt_nonneg_11 h_o_nonneg) h_delta_nonneg_2
  · exact hP.2.2.1
  · have : 0 ≤ 2 / sc.T := by positivity
    linarith
  · have : 2 / sc.T ≤ 1 / 50 := by
      rw [div_le_iff₀ valuation_subring_integral]
      linarith
    linarith
  · linarith [hP.1, logarithmic_error_bound]
  · exact one_le_ht
  · simp only [h_gamma_bound_3, hlq, h_l_eq_q]
    rw [cardinality_sqrt_inequalities.card_sigma_sigma_eq_two_card_sigma]
    linarith
  · simp only [hlq]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hH.cost_structure_2]
    have h1 := mul_le_mul h_cf_mul_theta log_two_le_theta_2 h_log_height_nonneg_2 h_cast_nonneg_4
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * N')
    linarith [hP.2.2.2.2.2.2]
  · exact cardinality_sqrt_inequalities.lower_bound_sqrt_card_product valuation_subring_integral he0
  · simp only [h_gamma_bound_3, hlq, h_l_eq_q]
    rw [cardinality_sqrt_inequalities.card_sigma_sigma_eq_two_card_sigma]
    linarith
  · have i_two_ge_one : Θ ^ 13 * Real.sqrt N' ≤ Θ ^ 13 * N' := mul_le_mul_of_nonneg_left sqrt_le_n (pow_nonneg h_cast_nonneg_4 13)
    have alpha_plus_three_le_two_pow_i_two : 10 ^ 4 * (Θ ^ 13 * N') ≤ Θ ^ 2 * (Θ ^ 13 * N') :=
      mul_le_mul_of_nonneg_right mf_height_exponent_bound (mul_nonneg (pow_nonneg h_cast_nonneg_4 13) valuation_bound_submodule_2)
    have index_type_d_lower_bound_one : Θ ^ 15 * N' ≤ Θ ^ 16 * N' := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)) valuation_bound_submodule_2
    have k_times_index_type_d_bounded_by : Θ ^ 16 * N' ≤ Θ ^ (max CA 1000) * N' := mul_le_mul_of_nonneg_right h_pow_le_19 valuation_bound_submodule_2
    have choice_cubic_bound : 100 ≤ Θ ^ 15 * N' :=
      le_trans (le_trans h_theta_ge_100 (le_self_pow₀ h_defect_lower_bound (by norm_num))) (le_mul_of_one_le_right (pow_nonneg h_cast_nonneg_4 _) hN1)
    have divides_power_of_two : 1 / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]
      exact analytic_approx
    linarith
  · have : 1 / sc.T + 2 / sc.T + 2 * (1 / sc.T) = 5 / sc.T := by ring
    linarith [hP.2.2.2.1]
  · have h_sum_bound_3 : zmod_equidistribution_main.sieve_decay_power sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
    rw [h_sum_bound_3]
    have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤
        max CA 1000 * e + sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := by
      have h1 := mul_le_mul_of_nonneg_left (h_norm_sq_bound_9.trans (by linarith : (3 / 2 : ℝ) ≤ max CA 1000)) he0
      have h2 := mul_le_mul_of_nonneg_left h_norm_sq_bound_9 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.1]
    exact cardinality_sqrt_inequalities.inequality_with_sqrt_card_product valuation_subring_integral key
  · have key : (e + 2 / sc.T + (2 * Θ) ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt 2 + 2 / sc.T ≤ 1 := by
      have h1 := mul_le_mul he1 h_norm_sq_bound_9 h_sqrt_nonneg_7 (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h_norm_sq_bound_9 (by positivity : (0 : ℝ) ≤ 2 / sc.T)
      have h3 : 5 / sc.T = 5 / 2 * (2 / sc.T) := by ring
      linarith [hP.2.2.2.2.2.1]
    have := cardinality_sqrt_inequalities.inequality_with_sqrt_card_product (σ := σ) (N := N') valuation_subring_integral key
    rwa [one_mul] at this
  · have h1 : 2048 * Θ ^ 10 ≤ Θ ^ 16 := by
      have reduction_coordinate_height_dichotomy : (2048 : ℝ) ≤ Θ ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 6
        norm_num at this
        linarith
      have := mul_le_mul_of_nonneg_right reduction_coordinate_height_dichotomy (pow_nonneg h_cast_nonneg_4 10)
      linarith [show Θ ^ 16 = Θ ^ 6 * Θ ^ 10 by ring]
    have h2 : (1 : ℝ) ≤ max CA 1000 * N' := one_le_mul_of_one_le_of_one_le (by linarith) hN1
    have h3 := le_mul_of_one_le_left h_rpow_nonneg_11 h2
    have h4 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg valuation_bound_submodule_2 hH.nonneg_5)
    linarith
  · have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ max CA 1000) (mul_nonneg valuation_bound_submodule_2 hH.h_em_nonneg)
    linarith

end spectral_character_approximation.sieve_construction_estimates.iterative_zeta_approximation_assembly
