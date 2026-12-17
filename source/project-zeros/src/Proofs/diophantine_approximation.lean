module

public import Proofs.root_monotonicity_diophantine
public import Proofs.bounded_approximation_decay
public import Proofs.diophantine_approximation_thresholds
public import Proofs.spectral_gap_equidistribution
public import Proofs.upper_bound_rat_estimate
public import Proofs.admissible_function_sieve
public import Proofs.counting_lower_bound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair

theorem sqrt_G_quadratic_bound {G M n δ δ₁ ce η e₀ L height_cardinality_instances : ℝ} (h_min_spec : 0 ≤ G) (h_comap_aeval : G ≤ M * n) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (h_sc_reaches : height_cardinality_instances = Real.sqrt n) (hδ : 0 ≤ δ) (delta_sum_nonneg : 0 ≤ δ₁) (hδ₁ : δ₁ ≤ 1) (c1_e_nonzero : 0 ≤ ce) (hce : ce ≤ η)
    (hη : η ≤ 1) (he0 : 0 ≤ e₀) (hL : 0 ≤ L) (hb : e₀ + L ≤ η) :
    ((Real.sqrt G + ((δ₁ + ce) * Real.sqrt M + e₀ + L)) ^ 2 - G + 20 * (δ + ce) * M * height_cardinality_instances) / M ≤
      30 * n * (δ + δ₁ + η) := by
  subst h_sc_reaches
  have hr : 1 ≤ Real.sqrt M := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hM
  have hp : 1 ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn
  have hM' : M = Real.sqrt M ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hn' : n = Real.sqrt n ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hG' : G = Real.sqrt G ^ 2 := (Real.sq_sqrt h_min_spec).symm
  have hg0 : 0 ≤ Real.sqrt G := Real.sqrt_nonneg _
  have hg : Real.sqrt G ≤ Real.sqrt M * Real.sqrt n := by
    rw [← Real.sqrt_mul (by linarith)]; exact Real.sqrt_le_sqrt h_comap_aeval
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < M)]
  generalize Real.sqrt G = g at hg0 hg hG' ⊢
  generalize Real.sqrt M = r at hr hM' hg ⊢
  generalize Real.sqrt n = p at hp hn' hg ⊢
  subst hM' hn' hG'
  have hu0 : 0 ≤ δ₁ + ce := by linarith
  have hu2 : δ₁ + ce ≤ 2 := by linarith
  have corollary_Q : 0 ≤ e₀ + L := by linarith
  have h_q_plus_one_bound : 1 ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul hr hp zero_le_one (by linarith : (0 : ℝ) ≤ r)]
  have hpp : p ≤ p ^ 2 := by nlinarith
  have h_r_le_r_prime : r ≤ r ^ 2 := by nlinarith
  have norm_inv_two_real_le_one : r ^ 2 ≤ r ^ 2 * p ^ 2 := by nlinarith
  have hrp : r * p ≤ r ^ 2 * p ^ 2 := by nlinarith [mul_le_mul h_r_le_r_prime hpp (by linarith) (by nlinarith)]
  have eta_decay_lt : r ^ 2 * p ≤ r ^ 2 * p ^ 2 := mul_le_mul_of_nonneg_left hpp (by positivity)
  have h1 : g * ((δ₁ + ce) * r + e₀ + L) ≤ r * p * ((δ₁ + ce) * r + e₀ + L) :=
    mul_le_mul_of_nonneg_right hg (by positivity)
  have h2 : ((δ₁ + ce) * r + e₀ + L) ^ 2 ≤ 2 * ((δ₁ + ce) * r) ^ 2 + 2 * (e₀ + L) ^ 2 := by
    nlinarith [sq_nonneg ((δ₁ + ce) * r - (e₀ + L))]
  have h4 : ((δ₁ + ce) * r) ^ 2 ≤ 2 * (δ₁ + ce) * r ^ 2 := by
    have := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ (δ₁ + ce) * r ^ 2)
    nlinarith
  have h5 : (e₀ + L) ^ 2 ≤ e₀ + L := by nlinarith
  have ceiling_quotient_formula : (δ₁ + ce) * (r ^ 2 * p) ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left eta_decay_lt hu0
  have degree_formula_local_embedding_approximation : (e₀ + L) * (r * p) ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left hrp corollary_Q
  have unit_shift_lemma : (δ₁ + ce) * r ^ 2 ≤ (δ₁ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left norm_inv_two_real_le_one hu0
  have pair_four_eq_neg_2 : (e₀ + L) * 1 ≤ (e₀ + L) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left h_q_plus_one_bound corollary_Q
  have pair_five_eq_inv : (δ + ce) * (r ^ 2 * p) ≤ (δ + ce) * (r ^ 2 * p ^ 2) := mul_le_mul_of_nonneg_left eta_decay_lt (by linarith)
  have bounded_isotropic_set_cardinality : (r ^ 2 * p ^ 2) * (6 * (δ₁ + ce) + 4 * (e₀ + L) + 20 * δ + 20 * ce) ≤
      (r ^ 2 * p ^ 2) * (30 * (δ + δ₁ + η)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [h1, h2, h4, h5, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma, pair_four_eq_neg_2, pair_five_eq_inv, bounded_isotropic_set_cardinality]

set_option maxHeartbeats 800000 in
theorem existence_of_good_approximation_diophantine_sieve_existence (hH : uniform_nonempty_property) : ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ, ∀ {B x witt_vector_root_data Θ : ℝ} {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ]
    {P : σ → grid_function_type} {m e e₃ e'' : ℕ} {U R D o δ δ₁ Λ e₀ : ℝ} (v : approximation_data_field_sieve_construction w (Box fun _ : σ => 2 ^ e)),
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card σ) →
    sc.T ^ (1 / 1000 : ℝ) / 32 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → 0 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * Θ →
    0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → m ≤ sc.n → (e : ℝ) * Real.log 2 ≤ witt_vector_root_data →
    0 ≤ δ → δ ≤ 1 → 0 ≤ δ₁ → δ₁ ≤ 1 → (∀ α, (P α).valid_encoding_structure_conditional_midpoint_protocol m 0 (subexponential_matrix.log_threshold_exponent η)) →
    shift_invariance_bounds v R D o → zmod_equidistribution_main.lwe_rounding_error_bound sc (approx_bound_fn h η P) v (3 * sc.n * Real.log sc.Y) U δ →
    (∀ ζ : ∀ α, structure_with_cell_distance_bound w sc (2 ^ e₃) (approx_bound_fn h η P α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le zmod_shift_add v (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (δ₁ * Real.sqrt (Fintype.card σ))) →
    0 ≤ Λ → Λ ≤ Θ → 0 ≤ e₀ → e₀ ≤ sc.T ^ (-(1 / 2 : ℝ)) → valuation_ordering_property v (sc.T ^ (1 / 1000 : ℝ)) Λ e₀ →
    e₃ + sc.n ≤ e → e'' + sc.n ≤ e₃ → 5 * sc.n ≤ e'' →
    Nonempty (approximation_data_admissible_function_sieve w sc h η P (fun _ : σ => 2 ^ e'') (D + h) (Θ ^ 3) (o + sc.T ^ (-(9 / 10 : ℝ)))
      (Real.sqrt (30 * sc.n * (δ + δ₁ + η)))) := by
  obtain ⟨param_zero, C₁, hsup⟩ := existence_of_bounded_approximation_zero_shift hH
  obtain ⟨term_coxbla, C₂, -, -, gram_det_result⟩ := existence_of_degree_bound_diophantine_sieve_existence hH
  obtain ⟨pi_form_sum, multi_index_state_construction⟩ := main_sieve_estimate.main_equidistribution_existence
  obtain ⟨h_composition, second_deriv_bound⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence (max pi_form_sum 8)
  refine ⟨max param_zero (max term_coxbla h_composition), max (max pi_form_sum 8) (max C₁ C₂), 1, le_rfl, fun ce hce => ?_⟩
  obtain ⟨c₁, hs1⟩ := hsup ce (le_trans (le_max_left _ _) hce)
  obtain ⟨c₂, pfaffian_as_determinant_of_submatrix⟩ := gram_det_result ce (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hce)
  obtain ⟨c₃, h_unit_valuation⟩ := second_deriv_bound ce (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hce)
  refine ⟨max (max c₁ c₂) (max c₃ 10), ?_⟩
  intro B x witt_vector_root_data Θ w sc h η σ _ _ _ P m e e₃ e'' U R D o δ δ₁ Λ e₀ v hx hS extension_defect threshold_bound_indexing_construction r_nonneg h_poly_eval_zero_2 hD0 h_derivative_extension h_o_nonneg h_bound_127
    hmn mul_le_bound_3 h_delta_nonneg_3 hδ1 delta_sum_nonneg h_sqrt_bound_10 hP log_height_rational_bound h_valuation_iff bound_monotone_exponent h_norm_nonzero scaled_sum_bound h_e0_pos h_ineq_10 infimum_related_value h_ratio_bound_6 he'' h_inv_n_le
  have hS1 : partial_rref_form ce c₁ C₁ B x witt_vector_root_data Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have hS2 : partial_rref_form ce c₂ C₂ B x witt_vector_root_data Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (by simp) le_rfl
  have det_diophantine : partial_rref_form ce c₃ (max pi_form_sum 8) B x witt_vector_root_data Θ sc h η (Fintype.card σ) := hS.mono hx (by simp) (le_max_left _ _) le_rfl
  obtain ⟨h_omega_tends_zero, sieve_remaining, h_indep_family_2, card_lower_bound_4, h_lo_bounded, -, sieve_card_bound, h_sum_bound_3, h_scaled_bound_le_threshold, height_product_bound⟩ := h_unit_valuation hx det_diophantine
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have b_field : witt_vector_root_data ≤ Θ := hS.w_le_theta
  have h_cc_nonzero : 0 < η := hS.h_eta_pos_4
  have eta_le_one : η ≤ 1 / 10000 := hS.step.eta_le_s_neg_three
  have h_inv_eta_le_theta : Θ⁻¹ ≤ η := (inv_le_comm₀ h_cc_nonzero h_cast_nonneg_4).mp hS.step.eta
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have hσ1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_sigma_theta_unit : (Fintype.card σ : ℝ) ≤ Θ := hS.step.names
  have h_log_bound_51 : Real.log (h * sc.T) ≤ Θ := hS.step.hT
  have h_log_abs_norm : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral h_indep_family_2
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have c1_nonneg : (10 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ) := by
    exact_mod_cast (by simp : 10 ≤ max (max c₁ c₂) (max c₃ 10))
  have log_sc_le_n : 10 * Real.log sc.T ≤ sc.n := by
    linarith [hS.log_bound_31, mul_le_mul_of_nonneg_right c1_nonneg h_log_nonneg_30,
      mul_le_mul_of_nonneg_left h_log_abs_norm (by positivity : (0 : ℝ) ≤ ((max (max c₁ c₂) (max c₃ 10) : ℕ) : ℝ))]
  have h_log_y_eq : 1 ≤ Real.log sc.Y := by
    have hY : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log sc.Y := Real.log_le_log (Real.exp_pos 1) hY
  have n_le_theta : (sc.n : ℝ) ≤ Θ := by
    linarith [hS.step.param_b_n_k_product, mul_le_mul_of_nonneg_left h_log_y_eq (by positivity : (0 : ℝ) ≤ sc.n)]
  have h_log_sc_le_theta : Real.log sc.T ≤ Θ := by linarith
  set t : ℝ := sc.T ^ (1 / 10 ^ 5 : ℝ) with ht
  have height_of_finite_family_nonneg : 0 < t := Real.rpow_pos_of_pos valuation_subring_integral _
  have hrp : ∀ k : ℕ, sc.T ^ ((k : ℝ) / 10 ^ 5) = t ^ k := by
    intro k; rw [ht, ← Real.rpow_natCast (sc.T ^ (1 / 10 ^ 5 : ℝ)) k, ← Real.rpow_mul valuation_subring_integral.le]; congr 1; ring
  have h_theta_4 : Θ ≤ t :=
    (le_self_pow₀ (by linarith) (lt_of_lt_of_le (by norm_num) (le_max_right pi_form_sum 8)).ne').trans h_scaled_bound_le_threshold
  have t_ge_hundred : 100 ≤ t := by linarith
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → t ^ a ≤ t ^ b := fun a b hab => pow_le_pow_right₀ height_eq_one_when_in_ring hab
  have hA : sc.T ^ (1 / 1000 : ℝ) = t ^ 100 := by rw [← hrp]; norm_num
  have half_r_s_eq : sc.T ^ (1 / 2 : ℝ) = t ^ 50000 := by rw [← hrp]; norm_num
  have h_tendsto_2 : sc.T = t ^ 100000 := by rw [← hrp]; norm_num
  have height_of_pair_u_one : 100 * t ≤ t ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right t_ge_hundred height_of_finite_family_nonneg.le
  have max_coefficient_norm : 10000 * t ≤ t ^ 3 := by
    rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right height_of_pair_u_one height_of_finite_family_nonneg.le, mul_le_mul_of_nonneg_left t_ge_hundred height_of_finite_family_nonneg.le]
  have smooth_res_compat : 100 * t ^ 100 ≤ t ^ 101 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_left t_ge_hundred (pow_nonneg height_of_finite_family_nonneg.le 100)]
  have h_mono_instance := hmono 101 100000 (by norm_num)
  have height_bound_9 := hmono 2 100 (by norm_num)
  have h_bound_le_2 := hmono 3 100 (by norm_num)
  have t_power_bound_2 : t ≤ t ^ 100 := by simpa using hmono 1 100 (by norm_num)
  have htT : t ^ 100 ≤ sc.T := by rw [h_tendsto_2]; exact hmono 100 100000 (by norm_num)
  have h_theta_le_t_2 : Θ ≤ sc.T := by linarith
  rw [hA] at extension_defect threshold_bound_indexing_construction
  have h_pow_bound_6 : sc.T ^ 4 ≤ (2 : ℝ) ^ sc.n := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have := Real.log_two_gt_d9
    push_cast
    linarith [mul_le_mul_of_nonneg_left this.le (by positivity : (0 : ℝ) ≤ sc.n)]
  have hpow2 : ∀ a b : ℕ, a + sc.n ≤ b → (2 : ℝ) ^ a * sc.T ^ 4 ≤ (2 : ℝ) ^ b := fun a b hab =>
    calc (2 : ℝ) ^ a * sc.T ^ 4 ≤ 2 ^ a * 2 ^ sc.n := mul_le_mul_of_nonneg_left h_pow_bound_6 (by positivity)
      _ = 2 ^ (a + sc.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
  have h_ce_upper : sc.e ≤ (sc.T ^ pi_form_sum)⁻¹ :=
    sieve_remaining.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (le_max_left _ _)))
  have hUT : U + 30 * Real.log sc.T ≤ sc.T / 4 := by linarith
  have h_val_bound_6 : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have a_sup_morphism_eq_top : zeta_root_condition w sc h η m 0 (subexponential_matrix.log_threshold_exponent η) (3 * sc.n * Real.log sc.Y) (U + 30 * Real.log sc.T)
      (5 * sc.n * Real.log 2) := (hs1 (w := w) hx hS1 hmn hUT).1
  have threshold_x : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_sqrt_ge_one_2 : 1 ≤ Real.sqrt sc.n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have h_sqrt_log_bound_2 : Real.sqrt sc.n ≤ sc.n := by
    linarith only [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ sc.n),
      mul_le_mul_of_nonneg_left h_sqrt_ge_one_2 (Real.sqrt_nonneg (sc.n : ℝ))]
  have h_le_t_6 : Real.sqrt sc.n ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hA]; linarith
  have h_basis_4 : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α) ≤ sc.n := fun α =>
    (pfaffian_as_determinant_of_submatrix (w := w) hx hS2 hmn hP α).trans (by exact_mod_cast hmn)
  have h_integral_sum_bound : ∀ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α) ≤ Real.sqrt sc.n ^ 2 := fun α => by
    rw [Real.sq_sqrt (by positivity)]; exact h_basis_4 α
  have tail_in_u : ∀ α : σ, Real.log ((2 ^ e : ℕ) : ℝ) + 30 * Real.log sc.T ≤ U := fun _ => by
    push_cast; rw [Real.log_pow]; linarith
  have h_pow_two_t_le_pow_two : ∀ α : σ, ((2 ^ e'' : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e₃ : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ he''
  have t_pow_four_bound : ∀ α : σ, ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 4 ≤ ((2 ^ e : ℕ) : ℝ) := fun _ => by
    push_cast; exact hpow2 _ _ h_ratio_bound_6
  have coeff_complex_height_bound : ∀ α : σ, 5 * sc.n * Real.log 2 ≤ Real.log ((2 ^ e'' : ℕ) : ℝ) := fun _ => by
    push_cast; rw [Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h_inv_n_le) (Real.log_nonneg (by norm_num))
  have h_log_two_nonneg_3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have exists_compatible_beta : 12 * Θ ≤ (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 := by
    have := Nat.le_ceil (12 * Θ / Real.log 2); rwa [div_le_iff₀ h_log_two_nonneg_3] at this
  have hku : (⌈12 * Θ / Real.log 2⌉₊ : ℝ) * Real.log 2 ≤ 12 * Θ + 1 := by
    have := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 12 * Θ / Real.log 2)) h_log_two_nonneg_3
    rw [add_mul, div_mul_cancel₀ _ h_log_two_nonneg_3.ne'] at this
    linarith [Real.log_two_lt_d9]
  have h_mem_3 : ∀ α : σ, ((2 ^ e : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) := fun _ => by
    push_cast
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    linarith
  have hQ : ∀ α : σ, 3 * sc.n * Real.log sc.Y ≤ Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ∧
      Real.log ((2 ^ ⌈12 * Θ / Real.log 2⌉₊ : ℕ) : ℝ) ≤ U - 10 * Real.log sc.T := fun _ => by
    push_cast; rw [Real.log_pow]
    exact ⟨by linarith [hS.step.param_b_n_k_product], by linarith⟩
  have hnorm : ∀ X, uniform_random_variable X → norm_from_origin (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    rw [← y_common_value_witness v X hX, half_r_s_eq]
    have h1 := spectral_character_approximation.sieve_construction_estimates.rat_bound_upper_estimates.upper_bound_rat_bound_upper_estimates r_nonneg h_o_nonneg log_height_rational_bound
    have h2 : sc.T ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num)
    have h3 := hmono 2 50000 (by norm_num)
    linarith
  have ring_equiv_mul_div_identity : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) = (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]; push_cast; rw [Real.log_pow]
  have card_log_nonneg : 0 ≤ (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) := by positivity
  have card_log_bound : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ Θ * Θ :=
    mul_le_mul h_sigma_theta_unit (mul_le_bound_3.trans b_field) (by positivity) h_cast_nonneg_4.le
  obtain ⟨s, h_sigma_over_sqrt_m⟩ : ∃ s : ℝ, s = Real.sqrt (1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ))) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [h_sigma_over_sqrt_m]; exact Real.sqrt_nonneg _
  have pfaffian_as_determinant_of_submatrix : s ^ 2 = 1 + Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) := by
    rw [h_sigma_over_sqrt_m, Real.sq_sqrt (by rw [ring_equiv_mul_div_identity]; linarith)]
  have hs1 : 1 ≤ s := by
    rw [h_sigma_over_sqrt_m]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by rw [ring_equiv_mul_div_identity]; linarith)
  have h_support_subset_7 : s ≤ 2 * Θ := by
    have hsq : s ^ 2 ≤ (2 * Θ) ^ 2 := by rw [pfaffian_as_determinant_of_submatrix, ring_equiv_mul_div_identity]; linarith [mul_le_mul_of_nonneg_left h_theta_ge_100 h_cast_nonneg_4.le]
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hs0, Real.sqrt_sq (by positivity)] at this
  have h_mul_le_26 : s ≤ sc.T := by linarith
  have log_two_nonneg : Real.log (∏ _α : σ, ((2 ^ e : ℕ) : ℝ)) ≤ s ^ 2 := by rw [pfaffian_as_determinant_of_submatrix]; linarith
  have log_ratio_bound_5 : Real.log (s / sc.T⁻¹) ≤ 2 * Real.log sc.T := by
    rw [div_inv_eq_mul]
    calc Real.log (s * sc.T) ≤ Real.log (sc.T * sc.T) :=
          Real.log_le_log (mul_pos (by linarith) valuation_subring_integral) (mul_le_mul_of_nonneg_right h_mul_le_26 valuation_subring_integral.le)
      _ = 2 * Real.log sc.T := by rw [Real.log_mul valuation_subring_integral.ne' valuation_subring_integral.ne']; ring
  have h_log_nonneg_17 : 0 ≤ Real.log (s / sc.T⁻¹) := by
    rw [div_inv_eq_mul]; exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hs1 analytic_approx)
  have defect_bound_2 : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ Θ ^ 3 := by
    have h_pow_le_pow_48 : s * (1 + Real.log (s / sc.T⁻¹)) ≤ (2 * Θ) * (1 + 2 * Θ) :=
      mul_le_mul h_support_subset_7 (by linarith) (by linarith) (by positivity)
    linarith [mul_le_mul_of_nonneg_left h_theta_ge_100 (sq_nonneg Θ), mul_le_mul_of_nonneg_left h_theta_ge_100 h_cast_nonneg_4.le]
  have theta_cubed_le_t : Θ ^ 3 ≤ sc.T := (pow_le_pow_left₀ h_cast_nonneg_4.le h_theta_4 3).trans (h_bound_le_2.trans htT)
  have hX : R + 20 * s * (1 + Real.log (s / sc.T⁻¹)) + 2 ≤ sc.T := defect_bound_2.trans theta_cubed_le_t
  have h0 : 0 < h := lt_of_lt_of_le (by positivity) height_product_bound
  have h_last_hyp_2 : D ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    have h5 : (100 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) t_ge_hundred 5
    have reduction_coordinate_height_dichotomy : 10 ^ 9 * t ≤ t ^ 6 := by rw [pow_succ]; linarith [mul_le_mul_of_nonneg_right h5 height_of_finite_family_nonneg.le]
    have h7 := hmono 6 100 (by norm_num)
    have ten_pow_bound : 10 ^ 9 * Θ ≤ sc.T ^ 2 := by rw [sq]; linarith [mul_le_mul_of_nonneg_left analytic_approx valuation_subring_integral.le]
    rw [le_div_iff₀ (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left ten_pow_bound h0.le]
  set u : ℝ := sc.T⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 valuation_subring_integral
  have h_mem_filter : sc.T * u = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
  have h_pow_le_pow_56 : u ≤ 1 / 100 := by rw [hu, one_div]; exact inv_anti₀ (by norm_num) h_sc_lower_bound
  have galois_in_zmultiples : (Fintype.card σ : ℝ) ≤ sc.T := by linarith
  have inv_pow_eq : (sc.T ^ 4)⁻¹ = u ^ 4 := (inv_pow sc.T 4).symm
  have t_u4_eq_u3 : sc.T * u ^ 4 = u ^ 3 := by rw [show sc.T * u ^ 4 = (sc.T * u) * u ^ 3 by ring, h_mem_filter, one_mul]
  have h_sc_t_u_cubed : sc.T * u ^ 3 = u ^ 2 := by rw [show sc.T * u ^ 3 = (sc.T * u) * u ^ 2 by ring, h_mem_filter, one_mul]
  have g_nonzero_tau : 0 < (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ := mul_pos (by linarith) (by positivity)
  have hτ : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ u ^ 3 := by
    rw [inv_pow_eq, ← t_u4_eq_u3]; exact mul_le_mul_of_nonneg_right galois_in_zmultiples (by positivity)
  have hτ1 : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by linarith [pow_le_one₀ hu0.le (by linarith : u ≤ 1) (n := 3)]
  have pow_bound_le_2 : ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ^ (3 / 4 : ℝ) ≤ Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge g_nonzero_tau hτ1 (by norm_num)
  have sqrt_card_bound_2 : Real.sqrt ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) ≤ u / 6 := by
    have : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ (u / 6) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left h_pow_le_pow_56 (sq_nonneg u)]
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq (by positivity)] at this
  have h_s_le_bound : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by rw [hA]; linarith
  have h_tau_in_s : (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ * sc.T ^ (1 / 1000 : ℝ) ≤ u ^ 2 := by
    calc _ ≤ u ^ 3 * sc.T := mul_le_mul hτ h_s_le_bound (Real.rpow_pos_of_pos valuation_subring_integral _).le (pow_nonneg hu0.le 3)
      _ = u ^ 2 := by rw [mul_comm]; exact h_sc_t_u_cubed
  have theta_pow_four_pos : 4 * Θ ^ 4 ≤ sc.T := by
    have h4 := pow_le_pow_left₀ h_cast_nonneg_4.le h_theta_4 4
    have h5 := hmono 5 100 (by norm_num)
    linarith [mul_le_mul_of_nonneg_left t_ge_hundred (pow_nonneg height_of_finite_family_nonneg.le 4)]
  have hκ : sqrt_three_tau_power_plus_tau_h ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ ^ 2)⁻¹ := by
    unfold sqrt_three_tau_power_plus_tau_h
    rw [show (2 * Θ ^ 2)⁻¹ = Real.sqrt (((2 * Θ ^ 2)⁻¹) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    have hsq : ((2 * Θ ^ 2)⁻¹) ^ 2 = (4 * Θ ^ 4)⁻¹ := by rw [inv_pow]; ring
    have eta_in_interval : u ≤ (4 * Θ ^ 4)⁻¹ := inv_anti₀ (by positivity) theta_pow_four_pos
    rw [hsq]
    linarith [mul_le_mul_of_nonneg_left h_pow_le_pow_56 hu0.le]
  have l_pos : 0 ≤ Λ * sqrt_three_tau_power_plus_tau_h ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) :=
    mul_nonneg h_norm_nonzero (by unfold sqrt_three_tau_power_plus_tau_h; exact Real.sqrt_nonneg _)
  have hL : Λ * sqrt_three_tau_power_plus_tau_h ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ (2 * Θ)⁻¹ := by
    calc _ ≤ Θ * (2 * Θ ^ 2)⁻¹ :=
          mul_le_mul scaled_sum_bound hκ (by unfold sqrt_three_tau_power_plus_tau_h; exact Real.sqrt_nonneg _) h_cast_nonneg_4.le
      _ = (2 * Θ)⁻¹ := by field_simp <;> ring
  have fiber_stalk_iso : e₀ ≤ (2 * Θ)⁻¹ := by
    have h1 : sc.T ^ (-(1 / 2 : ℝ)) = (t ^ 50000)⁻¹ := by rw [Real.rpow_neg valuation_subring_integral.le, half_r_s_eq]
    have h2 : 2 * Θ ≤ t ^ 50000 := by linarith [hmono 2 50000 (by norm_num)]
    rw [h1] at h_ineq_10
    exact h_ineq_10.trans (inv_anti₀ (by positivity) h2)
  have h_derivative_def : e₀ + Λ * sqrt_three_tau_power_plus_tau_h ((Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ η := by
    have : (2 * Θ)⁻¹ + (2 * Θ)⁻¹ = Θ⁻¹ := by field_simp <;> ring
    linarith
  have c1_e_nonzero : 0 ≤ zmod_equidistribution_main.sieve_decay_level3 sc := by unfold zmod_equidistribution_main.sieve_decay_level3 zmod_equidistribution_main.sieve_decay_power; positivity
  have hce : zmod_equidistribution_main.sieve_decay_level3 sc ≤ η := by
    have q_pow_scaled_lambda : zmod_equidistribution_main.sieve_decay_level3 sc ≤ zmod_equidistribution_main.sieve_decay_power sc 9 := by
      unfold zmod_equidistribution_main.sieve_decay_level3 zmod_equidistribution_main.sieve_decay_power; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
    have : zmod_equidistribution_main.sieve_decay_power sc 9 ≤ Θ ^ (max pi_form_sum 8) * zmod_equidistribution_main.sieve_decay_power sc 9 :=
      le_mul_of_one_le_left (by unfold zmod_equidistribution_main.sieve_decay_power; positivity) (one_le_pow₀ (by linarith))
    linarith
  have h_min_spec : 0 ≤ ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α) :=
    Finset.sum_nonneg (fun α _ => nonneg_additive_combinatorics_sieve_2 _ _ _)
  have h_comap_aeval : ∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α) ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc _ ≤ ∑ _α : σ, (sc.n : ℝ) := Finset.sum_le_sum (fun α _ => h_basis_4 α)
      _ = _ := by simp
  obtain ⟨st, -, -⟩ := multi_index_state_construction (q := fun _ : σ => 2 ^ e) (q₂ := fun _ : σ => 2 ^ e₃) (q'' := fun _ : σ => 2 ^ e'')
    (Q := fun _ : σ => 2 ^ ⌈12 * Θ / Real.log 2⌉₊) (S := sc.T ^ (1 / 1000 : ℝ)) (diophantine_approximation_data_diophantine_homogeneous_fraction := h * sc.T ^ 2)
    (S₁ := sc.T) (radius_val := sc.T⁻¹) (height_cardinality_instances := Real.sqrt sc.n) (s := s) (δ' := δ₁) (Λ := Λ) (e₀ := e₀)
    v h_omega_tends_zero h_ce_upper a_sup_morphism_eq_top hP threshold_x h_sqrt_ge_one_2 h_le_t_6 h_integral_sum_bound h_val_bound_6 tail_in_u h_pow_two_t_le_pow_two t_pow_four_bound coeff_complex_height_bound h_mem_3 hQ log_height_rational_bound h_valuation_iff hnorm bound_monotone_exponent infimum_related_value sieve_card_bound
    hs1 h_mul_le_26 log_two_nonneg hX h_last_hyp_2
  have h_log_le_7 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
    rw [show h * sc.T ^ 2 = (h * sc.T) * sc.T by ring, Real.log_mul (mul_pos h0 valuation_subring_integral).ne' valuation_subring_integral.ne']
    linarith
  have cast_expansion_eq : 4 * sc.T ^ 7 ≤ h := by
    have h1 : sc.T ^ 8 ≤ sc.T ^ (max pi_form_sum 8) := pow_le_pow_right₀ analytic_approx (le_max_right _ _)
    linarith [mul_le_mul_of_nonneg_left (by linarith : (4 : ℝ) ≤ sc.T) (pow_pos valuation_subring_integral 7).le]
  have h_constructible : D + 2 * sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ D + h := by
    linarith [mul_le_mul_of_nonneg_left h_log_le_7 (by positivity : (0 : ℝ) ≤ 2 * sc.T ^ 6)]
  have support_finite_2 : o + 5 * sc.T⁻¹ ≤ o + sc.T ^ (-(9 / 10 : ℝ)) := by
    have eval_sum_result : (5 : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num : (1 / 1000 : ℝ) ≤ 1 / 10)
      rw [hA] at this; linarith
    have h_sub_ne_zero : sc.T ^ (-(9 / 10 : ℝ)) = sc.T ^ (1 / 10 : ℝ) * sc.T⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add valuation_subring_integral]; norm_num
    rw [h_sub_ne_zero]
    linarith [mul_le_mul_of_nonneg_right eval_sum_result (inv_nonneg.2 valuation_subring_integral.le)]
  have h_sqrt_bound_6 : Real.sqrt (spectral_gap_threshold sc (∑ α, weighted_integral_sum_additive_combinatorics_sieve sc.n (approx_bound_fn h η P α) (approx_bound_fn h η P α)) (Fintype.card σ)
      (Real.sqrt sc.n) δ δ₁ e₀ Λ (sc.T ^ (1 / 1000 : ℝ)) / Fintype.card σ) ≤
        Real.sqrt (30 * sc.n * (δ + δ₁ + η)) := by
    apply Real.sqrt_le_sqrt
    unfold spectral_gap_threshold
    exact sqrt_G_quadratic_bound h_min_spec h_comap_aeval hσ1 hn1 rfl h_delta_nonneg_3 delta_sum_nonneg h_sqrt_bound_10 c1_e_nonzero hce (by linarith) h_e0_pos l_pos h_derivative_def
  obtain ⟨s', -⟩ := approximation_data_admissible_function_sieve.mono h_constructible defect_bound_2 support_finite_2 h_sqrt_bound_6 st
  exact ⟨s'⟩

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence
